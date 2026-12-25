(** This files contains passes we apply on the AST *before* calling the
    (concrete/symbolic) interpreter on it *)

open Types
open TypesUtils
open Expressions
open ExpressionsUtils
open LlbcAst
open Utils
open LlbcAstUtils
open Errors

let log = Logging.pre_passes_log

let statement_to_string (crate : crate) =
  let fmt_env = Print.crate_to_fmt_env crate in
  Print.statement_to_string fmt_env "" "  "

let call_to_string (crate : crate) =
  let fmt_env = Print.crate_to_fmt_env crate in
  Print.call_to_string fmt_env "  "

let fun_decl_ref_to_string (crate : crate) =
  let fmt_env = Print.crate_to_fmt_env crate in
  Print.fun_decl_ref_to_string fmt_env

let generic_args_to_string (crate : crate) (generics : generic_args) =
  let fmt_env = Print.crate_to_fmt_env crate in
  let generics, traits = Print.generic_args_to_strings fmt_env generics in
  "<" ^ String.concat ", " (generics @ traits) ^ ">"

let generic_params_to_string (crate : crate) (generics : generic_params) =
  let fmt_env = Print.crate_to_fmt_env crate in
  let generics, traits = Print.generic_params_to_strings fmt_env generics in
  "<" ^ String.concat ", " (generics @ traits) ^ ">"

(** Erase the useless body regions.

    We erase the body regions which appear in:
    - locals
    - places

    We only keep those used in function calls. *)
let erase_body_regions (crate : crate) (f : fun_decl) : fun_decl =
  let f0 = f in

  let erase_visitor =
    object
      inherit [_] map_statement

      method! visit_fn_operand _ x =
        (* Do not erase the use of body regions inside function operands *)
        x

      method! visit_RBody _ _ = RErased
      method! visit_RVar _ _ = RErased
    end
  in

  (* Map  *)
  let body =
    match f.body with
    | StructuredBody body ->
        let body =
          {
            body with
            locals =
              {
                body.locals with
                locals =
                  List.map Contexts.local_erase_regions body.locals.locals;
              };
          }
        in
        StructuredBody
          { body with body = erase_visitor#visit_block 0 body.body }
    | other -> other
  in

  let f : fun_decl = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [erase_body_regions]:\n"
    ^ Print.fun_decl_to_string env "" "  " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" "  " f];
  f

(** Replace the occurrences of [core::intrinsics::unreachable] with
    [UndefinedBehavior]. This helps with the analyzes and the symbolic
    evaluation (in particular, we stop the evaluation when encountering an
    [UndefinedBehavior] - this can help us avoid merging control-flow after a
    match for instance *)
let remove_unreachable (crate : crate) (f : fun_decl) : fun_decl =
  let impl_pat = NameMatcher.parse_pattern "core::intrinsics::unreachable" in
  let match_name = ExtractName.match_name crate in

  let is_unreachable (st : statement) : bool =
    match st.kind with
    | Call (call, _, _) -> (
        match call.func with
        | FnOpRegular { kind; _ } -> (
            match kind with
            | Fun fid ->
                let fun_decl =
                  [%silent_unwrap_opt_span] (Some st.span)
                    (FunDeclId.Map.find_opt fid crate.fun_decls)
                in
                match_name impl_pat fun_decl.item_meta.name
            | _ -> false)
        | FnOpDynamic _ -> false)
    | _ -> false
  in
  let rec update (stl : statement list) : statement list =
    match stl with
    | [] -> []
    | st :: stl ->
        if is_unreachable st then [ { st with kind = UndefinedBehavior } ]
        else st :: update stl
  in
  let visitor =
    object
      inherit [_] map_statement_base as super

      method! visit_block env b =
        let b = { b with statements = update b.statements } in
        super#visit_block env b
    end
  in
  match f.body with
  | StructuredBody body ->
      let body = { body with body = visitor#visit_block () body.body } in
      { f with body = StructuredBody body }
  | _ -> f

(** The Rust compiler generates a unique implementation of [Default] for arrays
    for every choice of length. For instance, if we write:
    {[
      let a: [u8; 32] = default ();
      let b: [u8; 64] = default ();
      ...
    ]}
    then rustc will introduce two different implementations of [Default]: an
    implementation for [u8; 32] and a different one for [u8; 64].

    For the purpose of the translation, we prefer using a single implementation
    which is generic in the length of the array. This pass thus replaces all the
    implementations of [Default<[T; N]>] with a single implementation.

    Concretely, we spot all the instances of [Default<[T; N]>] where [N] is a
    concrete array. We update the first such implementation so that it becomes
    generic in the length of the array, and replace all the other ones with this
    implementation. We also remove the useless implementations. *)
let update_array_default (crate : crate) : crate =
  let pctx = Print.crate_to_fmt_env crate in
  let impl_pat = NameMatcher.parse_pattern "core::default::Default" in
  let match_name = ExtractName.match_name crate in

  (* Helper: check whether a trait impl matches the [Default<[T; N]>] pattern,
     and if so return its array length [N]. We ignore the case where the length
     is equal to 0, because in this case rustc uses a different impl which
     doesn't require that the type of the elements also has a default
     implementation. *)
  let matches_default_array (impl : trait_impl) : constant_expr option =
    match TraitDeclId.Map.find_opt impl.impl_trait.id crate.trait_decls with
    (* The trait declaration may be missing, for instance if it was excluded *)
    | None -> None
    | Some trait_decl -> (
        if not (match_name impl_pat trait_decl.item_meta.name) then None
        else
          match impl.impl_trait.generics with
          | {
           regions = [];
           types =
             [
               TArray
                 ( TVar (Free _),
                   ({ kind = CInteger (UnsignedInteger (Usize, nv)); _ } as n),
                   _ );
             ];
           const_generics = [];
           trait_refs = _;
          }
            when Z.to_int nv != 0 -> Some n
          | _ -> None)
  in

  (* First pass: collect all the trait impls matching [Default<[T; N]>] and
     their default methods, together with the array length [N]. *)
  let impls = ref TraitImplId.Map.empty in
  let methods = ref FunDeclId.Map.empty in
  TraitImplId.Map.iter
    (fun _ (impl : trait_impl) ->
      match matches_default_array impl with
      | None -> ()
      | Some n ->
          [%ldebug
            "found a matching impl.\n - decl_generics: "
            ^ Print.generic_args_to_string pctx impl.impl_trait.generics];
          impls := TraitImplId.Map.add impl.def_id n !impls;
          [%sanity_check_opt_span] None
            (TraitMethodId.Map.cardinal impl.methods = 1);
          let meth = List.hd (TraitMethodId.Map.values impl.methods) in
          [%sanity_check_opt_span] None
            (meth.binder_params = empty_generic_params);
          let method_id = meth.binder_value.id in
          methods := FunDeclId.Map.add method_id n !methods)
    crate.trait_impls;
  let impls = !impls in
  let methods = !methods in

  (* If we didn't find any matching impl, there is nothing to do. *)
  if TraitImplId.Map.is_empty impls then crate
  else
    (* Pick the impl into which we will merge all the others.  Prefer the smallest id
       among the impls whose def_id appears in the declarations to extract, so that the
       merged impl is actually emitted. If none of the matching impls is in the
       declarations, fall back to the smallest id: the merging is still useful so that
       builtin name mappings (which match the generic pattern [@T; @N]) can resolve
       references at use sites. *)
    let decl_ids = ref TraitImplId.Set.empty in
    let collect_visitor =
      object
        inherit [_] iter_crate

        method! visit_trait_impl_id _ id =
          TraitImplId.Set.add_in_place id decl_ids
      end
    in
    List.iter
      (collect_visitor#visit_declaration_group ())
      (Option.get crate.declarations);
    let impls_in_decls =
      TraitImplId.Map.filter
        (fun id _ -> TraitImplId.Set.mem id !decl_ids)
        impls
    in
    let merged_impl_id, _ =
      if TraitImplId.Map.is_empty impls_in_decls then
        TraitImplId.Map.min_binding impls
      else TraitImplId.Map.min_binding impls_in_decls
    in
    let merged_impl =
      [%silent_unwrap_opt_span] None
        (TraitImplId.Map.find_opt merged_impl_id crate.trait_impls)
    in
    let merged_method =
      let meth = List.hd (TraitMethodId.Map.values merged_impl.methods) in
      meth.binder_value.id
    in

    (* Update the chosen merged_impl in place: make it generic in the
       array length. *)
    let merged_impl =
      let cg_id = ConstGenericVarId.zero in
      let cg : Types.constant_expr =
        { kind = CVar (Free cg_id); ty = TypesUtils.mk_usize_ty }
      in
      let elem_ty =
        match merged_impl.impl_trait.generics.types with
        | [ TArray ((TVar (Free _) as elem_ty), _, _) ] -> elem_ty
        | _ -> [%internal_error] merged_impl.item_meta.span
      in
      let generics =
        {
          merged_impl.impl_trait.generics with
          types = [ TArray (elem_ty, cg, None) ];
        }
      in
      let impl_trait = { merged_impl.impl_trait with generics } in
      let params =
        {
          merged_impl.generics with
          const_generics =
            [ { index = cg_id; name = "N"; ty = TypesUtils.mk_usize_ty } ];
        }
      in
      { merged_impl with impl_trait; generics = params }
    in

    (* Replace [merged_impl] in [crate.trait_impls] and filter out the
       other matching impls. *)
    let crate =
      {
        crate with
        trait_impls =
          TraitImplId.Map.filter_map
            (fun id impl ->
              if id = merged_impl.def_id then Some merged_impl
              else if TraitImplId.Map.mem id impls then None
              else Some impl)
            crate.trait_impls;
      }
    in

    (* Filter the functions *)
    let visit_fun id (fdecl : fun_decl) =
      match FunDeclId.Map.find_opt id methods with
      | None -> Some fdecl
      | Some _ ->
          if id = merged_method then (
            (* Update the method *)
            let cg_id = ConstGenericVarId.zero in
            let cg : Types.constant_expr =
              { kind = CVar (Free cg_id); ty = TypesUtils.mk_usize_ty }
            in
            let sg = fdecl.signature in
            [%sanity_check_opt_span] None (sg.inputs = []);
            match sg.output with
            | TArray ((TVar (Free _) as elem_ty), _, _) ->
                let generics =
                  {
                    fdecl.generics with
                    const_generics =
                      [
                        {
                          index = cg_id;
                          name = "N";
                          ty = TypesUtils.mk_usize_ty;
                        };
                      ];
                  }
                in
                let sg = { sg with output = TArray (elem_ty, cg, None) } in
                let fdecl = { fdecl with signature = sg; generics } in
                Some fdecl
            | _ -> [%internal_error] fdecl.item_meta.span)
          else (* Filter *)
            None
    in
    let filter_ids_visitor =
      object
        inherit [_] filter_decl_id

        method! visit_trait_impl_id _ id =
          match TraitImplId.Map.find_opt id impls with
          | None -> Some id
          | Some _ -> if id = merged_impl.def_id then Some id else None

        method! visit_fun_decl_id _ id =
          match FunDeclId.Map.find_opt id methods with
          | None -> Some id
          | Some _ -> if id = merged_method then Some id else None
      end
    in
    let crate =
      {
        crate with
        fun_decls = FunDeclId.Map.filter_map visit_fun crate.fun_decls;
        declarations =
          Some
            (filter_ids_visitor#visit_declaration_groups ()
               (Option.get crate.declarations));
      }
    in

    (* Update all the definitions in the crate *)
    let visitor =
      object
        inherit [_] map_crate_with_span as super

        method! visit_TraitImpl env impl_ref =
          match TraitImplId.Map.find_opt impl_ref.id impls with
          | None -> super#visit_TraitImpl env impl_ref
          | Some n ->
              super#visit_TraitImpl env
                {
                  id = merged_impl.def_id;
                  generics = { impl_ref.generics with const_generics = [ n ] };
                }

        method! visit_fn_ptr env fn_ptr =
          match fn_ptr.kind with
          | Fun fid -> begin
              match FunDeclId.Map.find_opt fid methods with
              | None -> super#visit_fn_ptr env fn_ptr
              | Some n ->
                  let fn_ptr =
                    {
                      kind = Fun merged_method;
                      generics = { fn_ptr.generics with const_generics = [ n ] };
                    }
                  in
                  super#visit_fn_ptr env fn_ptr
            end
          | _ -> super#visit_fn_ptr env fn_ptr
      end
    in
    visitor#visit_crate None crate

exception FoundStatement of statement

(** Check that loops:
    - do not contain early returns
    - do not continue/break to outer loops

    We also attempt to update the loops so that they have the proper shape (for
    instance, if a loop has returns but no breaks, we replace the returns with
    breaks, and move the returns after the loop).

    We do the following transformations:

    # Transformation 1:
    {[
      loop {
        if e {
          return;
        } else {
          continue;
        }
      }

        ~~>

      loop {
        if e {
          break;
        } else {
          continue;
        }
      };
      return;
    ]}

    # Transformation 2:
    {[
      loop {
        if e0 {
          st0;
          return;
        } else if e1 {
          st1;
          break;
        } else {
          continue;
        }
      }
      st2;
      return;

        ~~>

      loop {
        if e0 {
          st0;
          break;
        } else if e1 {
          st1;
          st2;
          break;
        } else {
          continue;
        }
      }
      return;
    ]}

    # Transformation 3:
    {[
      loop {
        if e0 {
          st0;
          return;
        } else if e1 {
          st1;
          break;
        } else {
          continue;
        }
      }
      st2;
      panic;

        ~~>

      loop {
        if e0 {
          st0;
          break;
        } else if e1 {
          st1;
          st2;
          panic;
        } else {
          continue;
        }
      }
      return;
    ]} *)
let update_loops (crate : crate) (f : fun_decl) : fun_decl =
  let f0 = f in
  let span = f.item_meta.span in

  let visitor =
    object (self)
      inherit [_] map_statement as super

      (* [after]: the list of statements coming *after* this one in this block.

         We return:
         - the list of statements resulting from updating the current statement
         - the list of statements to put after and that are yet to be updated
           (the reason is that we might have moved some of those statements
           inside the current statement).

         [cont]: the statements executed after the current block, when we exit
         it by reaching its end (those are the statements which come after the
         statements enclosing the block). This is empty for the body of the
         function and the bodies of loops.
      *)
      method update_statement ((depth, cont) : int * statement list)
          (st : statement) (after : statement list) :
          statement list * statement list =
        match st.kind with
        | Loop loop -> (
            if depth >= 1 then (
              (* Handle inner loops at depth 0 first so early returns inside
                 an inner loop are hoisted out before the enclosing loop sees
                 them. *)
              let stl0, stl1 = self#update_statement (0, cont) st after in
              List.iter
                (fun s -> if s.kind = Return then raise (FoundStatement s))
                stl0;
              (stl0, stl1))
            else
              (* Recursively update the loop.

               Note that doing this will raise an exception if we find a loop with
               an early return. *)
              try
                ( [ { st with kind = self#visit_Loop (depth + 1, []) loop } ],
                  after )
              with FoundStatement return_st ->
                (* An exception was raised: it means we found a return in the loop: attempt
                 to replace it with a break.

                 There are 2 cases:
                 - either the loop does not contain any break, in which case we
                   can simply replace the return with a break, and move the return
                   after the loop (this is transformation 1 above)
                 - or there is already a break in the loop: we can apply transformation 2
                   (resp., 3) if the statements after the loop end with a return (resp., a panic)
              *)
                (* First eliminate early returns in any inner loops so they only
                 leave top-level returns inside [loop] rather than nested returns. *)
                let loop =
                  let inner_visitor =
                    object
                      inherit [_] map_statement as super

                      method! visit_block env b =
                        let rec update (stl : statement list) : statement list =
                          match stl with
                          | [] -> []
                          | ({ kind = Loop _; _ } as st) :: stl ->
                              let stl0, stl1 =
                                self#update_statement (0, []) st stl
                              in
                              stl0 @ update stl1
                          | st :: stl ->
                              super#visit_statement env st :: update stl
                        in
                        { b with statements = update b.statements }
                    end
                  in
                  inner_visitor#visit_block () loop
                in
                let block_has_no_breaks (b : block) : bool =
                  let visitor =
                    object
                      inherit [_] iter_statement as super
                      method! visit_Loop d l = super#visit_Loop (d + 1) l
                      method! visit_Break d i = if i = d then raise Found
                    end
                  in
                  try
                    visitor#visit_block 0 b;
                    true
                  with Found -> false
                in
                if block_has_no_breaks loop then (* Transformation 1 *)
                  let block_replace (b : block) : block =
                    let visitor =
                      object
                        inherit [_] map_statement as super

                        method! visit_Loop i loop =
                          super#visit_Loop (i + 1) loop

                        method! visit_Return i =
                          [%sanity_check] span (i = 0);
                          (* Replace the return with a break *)
                          Break i
                      end
                    in
                    visitor#visit_block 0 b
                  in
                  let loop = block_replace loop in
                  let loop : statement = { st with kind = Loop loop } in
                  let loop = super#visit_statement (depth, []) loop in
                  let return : statement =
                    {
                      span = st.span;
                      statement_id =
                        StatementId.zero (* we'll refresh this later *);
                      kind = Return;
                      comments_before = [];
                    }
                  in
                  ([ loop; return ], after)
                else
                  (* Transformations 2 and 3 *)
                  (* Check if the statements executed after the loop end with a return
                   or a panic. Those are the statements which come after the loop
                   in its block, followed by the statements which come after the
                   blocks enclosing the loop (for instance, if the loop is inside
                   a branch of a match, the statements after the match).
                   We output the statements with which to replace breaks.
                *)
                  let rec decompose_after (after : statement list) :
                      statement list =
                    match after with
                    | [] ->
                        [%craise] span
                          "Early returns inside of loops are not supported yet"
                    | st :: after -> (
                        match st.kind with
                        | Return -> [ { st with kind = Break 0 } ]
                        | Panic _ | UnwindTerminate | UndefinedBehavior ->
                            [ st ]
                        | _ -> st :: decompose_after after)
                  in
                  (* The statements we copy inside the loop may contain returns (for
                   instance inside the branches of an [if then else]): we replace
                   them with breaks exiting the loop. *)
                  let returns_to_breaks (stl : statement list) : statement list
                      =
                    let visitor =
                      object
                        inherit [_] map_statement as super

                        method! visit_Loop i loop =
                          super#visit_Loop (i + 1) loop

                        method! visit_Return i = Break i
                      end
                    in
                    List.map (visitor#visit_statement 0) stl
                  in
                  let after =
                    let after_block =
                      self#visit_block (depth, [])
                        {
                          span = st.span;
                          block_id = BlockId.zero;
                          statements = after @ cont;
                        }
                    in
                    returns_to_breaks (decompose_after after_block.statements)
                  in
                  let replace (st : statement) : statement list =
                    match st.kind with
                    | Return ->
                        (* Replace the return with a break *)
                        [ { st with kind = Break 0 } ]
                    | Break i ->
                        (* Move the statements [after] before the break *)
                        [%cassert] span (i = 0)
                          "Breaks to outer loops are not supported yet";
                        after
                    | _ -> [ st ]
                  in

                  let block_visitor =
                    object (self)
                      inherit [_] map_statement_base as super

                      method! visit_Loop depth loop =
                        super#visit_Loop (depth + 1) loop

                      method! visit_block depth b =
                        (* Only replace if the depth is 0 (it means we haven't dived
                         into an inner loop) *)
                        if depth = 0 then
                          let update st =
                            replace (self#visit_statement depth st)
                          in
                          {
                            b with
                            statements =
                              List.flatten (List.map update b.statements);
                          }
                        else b
                    end
                  in

                  let loop = block_visitor#visit_block 0 loop in
                  let loop : statement = { st with kind = Loop loop } in
                  let loop = super#visit_statement (depth, []) loop in
                  (* The statements after the loop in this block are not reachable
                   anymore: we copied them before the breaks *)
                  ([ loop; return_st ], []))
        | _ -> ([ self#visit_statement (depth, after @ cont) st ], after)

      method! visit_block env (block : block) : block =
        let rec update (stl : statement list) : statement list =
          match stl with
          | [] -> []
          | st :: stl ->
              let stl0, stl1 = self#update_statement env st stl in
              stl0 @ update stl1
        in
        { block with statements = update block.statements }

      method! visit_Break env i =
        [%cassert] span (i = 0) "Breaks to outer loops are not supported yet";
        super#visit_Break env i

      method! visit_Continue env i =
        [%cassert] span (i = 0) "Continue to outer loops are not supported yet";
        super#visit_Continue env i

      method! visit_statement ((depth, _) as env) st =
        match st.kind with
        | Return ->
            [%cassert] span (depth <= 1)
              "Returns inside of nested loops are not supported yet";
            (* If we are inside a loop we need to get rid of the return.

               Note that raising an exception containing the full return
               statement allows us to use its span when moving it after the loop. *)
            if depth = 1 then raise (FoundStatement st) else st
        | _ -> super#visit_statement env st

      method! visit_Return _ =
        (* The Return case should have been caught by the [visit_statement] method *)
        [%internal_error] span
    end
  in

  (* Map  *)
  let body =
    match f.body with
    | StructuredBody body ->
        StructuredBody
          { body with body = visitor#visit_block (0, []) body.body }
    | other -> other
  in

  let f : fun_decl = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [update_loops]:\n"
    ^ Print.fun_decl_to_string env "" " " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" " " f];
  f

(** Copy the [StorageDead] statements which directly follow a loop before the
    breaks which exit this loop.

    Example:
    {[
      loop {
        ...
        if b {
          break;
        }
        ...
      }
      StorageDead x;
      StorageDead y;
      ...

        ~~>

      loop {
        ...
        if b {
          StorageDead x;
          StorageDead y;
          break;
        }
        ...
      }
      StorageDead x;
      StorageDead y;
      ...
    ]}

    The variables are then dead in all the contexts we join when computing the
    loop break context, which avoids joining their values. This is important for
    instance for the mutable borrow of the iterator of a [for] loop: if the
    iterator contains borrows (e.g., a slice iterator), the joined borrows
    contain borrows and we fail with "Nested borrows are not supported yet". *)
let push_storage_dead_into_breaks (crate : crate) (f : fun_decl) : fun_decl =
  let f0 = f in

  (* Insert [dead] before the breaks of [body] which exit its loop *)
  let insert_before_breaks (dead : statement list) (body : block) : block =
    let visitor =
      object
        inherit [_] map_statement as super
        method! visit_Loop depth loop = super#visit_Loop (depth + 1) loop

        method! visit_block depth b =
          let b = super#visit_block depth b in
          let update (st : statement) : statement list =
            match st.kind with
            | Break i when i = depth -> dead @ [ st ]
            | _ -> [ st ]
          in
          { b with statements = List.concat_map update b.statements }
      end
    in
    visitor#visit_block 0 body
  in

  (* The locals which are borrowed themselves, for instance [x] in [&x], but not
     in [&*x]: another reference may use them until they die. *)
  let borrowed =
    let ids = ref LocalId.Set.empty in
    let rec register (p : place) : unit =
      match p.kind with
      | PlaceLocal id -> ids := LocalId.Set.add id !ids
      | PlaceProjection (_, Deref) | PlaceGlobal _ -> ()
      | PlaceProjection (p, _) -> register p
    in
    let visitor =
      object
        inherit [_] iter_statement as super

        method! visit_rvalue env rv =
          (match rv with
          | RvRef (p, _, _) | RawPtr (p, _, _) -> register p
          | _ -> ());
          super#visit_rvalue env rv
      end
    in
    (match f.body with
    | StructuredBody body -> visitor#visit_block () body.body
    | _ -> ());
    !ids
  in
  (* We also look for the references which die later in the block and which are
     not used in between. *)
  let take_storage_dead (locals : local list) (stl : statement list) :
      statement list =
    let refs =
      LocalId.Set.of_list
        (List.filter_map
           (fun (l : local) ->
             match l.local_ty with
             | TRef _ when not (LocalId.Set.mem l.index borrowed) ->
                 Some l.index
             | _ -> None)
           locals)
    in
    let mentioned = ref LocalId.Set.empty in
    let mention =
      object
        inherit [_] iter_statement
        method! visit_local_id _ id = mentioned := LocalId.Set.add id !mentioned
      end
    in
    let rec take (leading : bool) (stl : statement list) : statement list =
      match stl with
      | ({ kind = StorageDead id; _ } as st) :: stl ->
          let move =
            (leading || LocalId.Set.mem id refs)
            && not (LocalId.Set.mem id !mentioned)
          in
          let dead = take leading stl in
          if move then { st with comments_before = [] } :: dead else dead
      | st :: stl ->
          mention#visit_statement () st;
          take false stl
      | [] -> []
    in
    take true stl
  in

  let visitor =
    object
      inherit [_] map_statement as super

      method! visit_block locals b =
        let b = super#visit_block locals b in
        let rec update (stl : statement list) : statement list =
          match stl with
          | [] -> []
          | ({ kind = Loop body; _ } as st) :: stl ->
              let dead = take_storage_dead locals stl in
              let st =
                if dead = [] then st
                else { st with kind = Loop (insert_before_breaks dead body) }
              in
              st :: update stl
          | st :: stl -> st :: update stl
        in
        { b with statements = update b.statements }
    end
  in

  let body =
    match f.body with
    | StructuredBody body ->
        StructuredBody
          { body with body = visitor#visit_block body.locals.locals body.body }
    | other -> other
  in
  let f = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [push_storage_dead_into_breaks]:\n"
    ^ Print.fun_decl_to_string env "" " " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" " " f];
  f

(** Kill the unnamed references that nothing uses anymore before entering a
    loop, and at the end of its iterations.

    Example:
    {[
      tmp0 := &mut *x;
      tmp1 := index_mut(move tmp0, i);
      *tmp1 := 0;
      loop { ... } // uses x, but not tmp1

        ~~>

      tmp0 := &mut *x;
      tmp1 := index_mut(move tmp0, i);
      *tmp1 := 0;
      StorageDead tmp1;
      loop { ... }
    ]}

    Charon introduces such temporaries without telling when they die. If they
    are alive upon entering the loop, [x] is mutably borrowed. An iteration
    which reads [x] ends the borrow: we then fail to join the contexts at the
    entry of the loop. For the same reason, we kill the temporaries introduced
    by an iteration before its [continue] and [break] statements. *)
let kill_dead_temporaries_around_loops (crate : crate) (f : fun_decl) : fun_decl
    =
  let f0 = f in

  (* The locals mentioned in some statements *)
  let mentioned (stl : statement list) : LocalId.Set.t =
    let ids = ref LocalId.Set.empty in
    let visitor =
      object
        inherit [_] iter_statement
        method! visit_StorageLive _ _ = ()
        method! visit_StorageDead _ _ = ()
        method! visit_local_id _ id = ids := LocalId.Set.add id !ids
      end
    in
    List.iter (visitor#visit_statement ()) stl;
    !ids
  in

  let update_body (body : fun_body) : fun_body =
    let candidates =
      LocalId.Set.of_list
        (List.filter_map
           (fun (l : local) ->
             match (l.name, l.local_ty) with
             | None, TRef (_, ty, _) when TypesUtils.ty_no_regions ty ->
                 (* We leave the borrows of borrows (e.g., of iterators) alone:
                    Rust tells when they die *)
                 Some l.index
             | _ -> None)
           body.locals.locals)
    in
    let kill (st : statement) (ids : LocalId.Set.t) : statement list =
      List.map
        (fun id -> { st with kind = StorageDead id; comments_before = [] })
        (LocalId.Set.elements ids)
    in
    (* The environment contains:
       - the locals which are used after the block we visit
       - the candidates which became alive since we entered the innermost loop
       - the locals which are used after the innermost loop, if there is one *)
    let visitor =
      object (self)
        inherit [_] map_statement as super

        method! visit_block (used, live0, after_loop) b =
          let rec update (live : LocalId.Set.t) (stl : statement list) :
              statement list =
            match stl with
            | [] -> (
                (* The block falls through: the candidates which became alive
                   inside of it die here *)
                match List.rev b.statements with
                | last :: _ when after_loop <> None ->
                    let used = LocalId.Set.union used live0 in
                    kill last (LocalId.Set.diff live used)
                | _ -> [])
            | st :: stl -> (
                let used = LocalId.Set.union used (mentioned stl) in
                match (st.kind, after_loop) with
                | StorageLive id, _ when LocalId.Set.mem id candidates ->
                    st :: update (LocalId.Set.add id live) stl
                | StorageDead id, _ ->
                    st :: update (LocalId.Set.remove id live) stl
                | Loop body, _ ->
                    let in_loop = mentioned [ st ] in
                    let dead =
                      LocalId.Set.diff live (LocalId.Set.union used in_loop)
                    in
                    let body =
                      self#visit_block
                        ( LocalId.Set.union used in_loop,
                          LocalId.Set.empty,
                          Some used )
                        body
                    in
                    kill st dead
                    @ { st with kind = Loop body }
                      :: update (LocalId.Set.diff live dead) stl
                | Continue 0, Some _ -> kill st live @ [ st ]
                | Break 0, Some after_loop ->
                    kill st (LocalId.Set.diff live after_loop) @ [ st ]
                | _ ->
                    super#visit_statement (used, live, after_loop) st
                    :: update live stl)
          in
          { b with statements = update live0 b.statements }
      end
    in
    {
      body with
      body =
        visitor#visit_block
          (LocalId.Set.empty, LocalId.Set.empty, None)
          body.body;
    }
  in

  let body =
    match f.body with
    | StructuredBody body -> StructuredBody (update_body body)
    | other -> other
  in
  let f = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [kill_dead_temporaries_around_loops]:\n"
    ^ Print.fun_decl_to_string env "" " " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" " " f];
  f

(** In the loops which contain other loops, reborrow the mutable references that
    every iteration starts by reborrowing at the end of the iterations.

    Example:
    {[
      loop {
        ...
        tmp := &mut *x;
        ... // a nested loop, over an iterator which borrows from [tmp]
        continue;
      }

        ~~>

      loop {
        ...
        tmp := &mut *x;
        ...
        end := &mut *x;
        continue;
      }
    ]}

    The borrows of [*x] which are alive at the end of the iteration end when the
    next one reborrows [*x], that is after we joined the contexts at the entry
    of the loop. The nested loops leave region abstractions over iterators which
    we do not know how to join: the new statement ends them before.

    This does not change what the function does. If a borrow is still used in
    the next iteration, we fail to translate it. *)
let reborrow_at_end_of_iterations (crate : crate) (f : fun_decl) : fun_decl =
  let f0 = f in

  let contains_loop (b : block) : bool =
    let visitor =
      object
        inherit [_] iter_statement
        method! visit_Loop _ _ = raise Found
      end
    in
    try
      visitor#visit_block () b;
      false
    with Found -> true
  in

  let update_body (body : fun_body) : fun_body =
    let new_locals = ref [] in
    let fresh_local (span : Meta.span) (local_ty : ty) : place =
      let index =
        LocalId.of_int (List.length body.locals.locals + List.length !new_locals)
      in
      new_locals :=
        { index; name = None; local_ty; span; drop_flag_for = None }
        :: !new_locals;
      { kind = PlaceLocal index; ty = local_ty }
    in

    (* The reborrows at the top level of the body of a loop, of references which
       are declared outside of it *)
    let reborrows (b : block) : (LocalId.id * place * operand) list =
      let declared = ref LocalId.Set.empty in
      let found = ref [] in
      List.iter
        (fun (st : statement) ->
          match st.kind with
          | StorageLive id -> declared := LocalId.Set.add id !declared
          | Assign
              ( _,
                RvRef
                  ( ({
                       kind =
                         PlaceProjection
                           ( { kind = PlaceLocal id; ty = TRef (_, _, RMut) },
                             Deref );
                       _;
                     } as p),
                    (BMut | BTwoPhaseMut),
                    meta ) )
            when (not (LocalId.Set.mem id !declared))
                 && not (List.exists (fun (id', _, _) -> id' = id) !found) ->
              found := (id, p, meta) :: !found
          | _ -> ())
        b.statements;
      List.rev !found
    in

    let visitor =
      object (self)
        inherit [_] map_statement as super

        method! visit_block env b =
          let update (st : statement) : statement list =
            match st.kind with
            | Loop body ->
                let env = if contains_loop body then reborrows body else [] in
                [ { st with kind = Loop (self#visit_block env body) } ]
            | Continue 0 ->
                List.concat_map
                  (fun (_, (p : place), meta) ->
                    let tmp =
                      fresh_local st.span (TRef (RErased, p.ty, RMut))
                    in
                    let id =
                      match tmp.kind with
                      | PlaceLocal id -> id
                      | _ -> [%internal_error] st.span
                    in
                    List.map
                      (fun kind -> { st with kind; comments_before = [] })
                      [
                        StorageLive id;
                        Assign (tmp, RvRef (p, BMut, meta));
                        StorageDead id;
                      ])
                  env
                @ [ st ]
            | _ -> [ super#visit_statement env st ]
          in
          { b with statements = List.concat_map update b.statements }
      end
    in
    let b = visitor#visit_block [] body.body in
    {
      body with
      body = b;
      locals =
        { body.locals with locals = body.locals.locals @ List.rev !new_locals };
    }
  in

  let body =
    match f.body with
    | StructuredBody body -> StructuredBody (update_body body)
    | other -> other
  in
  let f = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [reborrow_at_end_of_iterations]:\n"
    ^ Print.fun_decl_to_string env "" " " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" " " f];
  f

(** Inline what comes after an [if then else], a [switch] or a [match], etc.
    under certain conditions, to prevent useless joins from being performed by
    the symbolic execution.

    The main goal of this pass is to improve the quality of the generated code.
*)
let remove_useless_joins (crate : crate) (f : fun_decl) : fun_decl =
  let f0 = f in

  let rec update_block (to_inline : statement list) (block : block) :
      bool * block =
    let can_inline, statements = update_statements to_inline block.statements in
    (can_inline, { block with statements })
  and update_statements (to_inline : statement list) (ls : statement list) :
      bool * statement list =
    match ls with
    | [] -> (true, to_inline)
    | st :: ls -> (
        [%ldebug
          "ls:\n"
          ^ Print.list_to_string ~sep:"\n" (statement_to_string crate) ls];
        let can_inline, ls = update_statements to_inline ls in
        match st.kind with
        | Nop | StorageLive _ | StorageDead _ | PlaceMention _ | Borrowck _
        | Drop (_, _, _, _) -> (can_inline, st :: ls)
        | Panic _
        | UnwindTerminate
        | UndefinedBehavior
        | Return
        | UnwindResume
        | Break _
        | Continue _ -> (true, [ st ])
        | Switch (data, branches) ->
            [%ldebug "Switch: can_inline: " ^ Print.bool_to_string can_inline];
            (* Attempt to inline inside the body *)
            let to_inline, ls = if can_inline then (ls, []) else ([], ls) in
            let update b = snd (update_block to_inline b) in
            let branches = List.map update branches in
            let ls = { st with kind = Switch (data, branches) } :: ls in
            [%ldebug
              "after updating the switch:\n"
              ^ Print.list_to_string ~sep:"\n" (statement_to_string crate) ls];
            (false, ls)
        | Loop loop ->
            (* Update the inside of the loop *)
            (false, { st with kind = Loop (snd (update_block [] loop)) } :: ls)
        | Assign (_, rv) -> (
            (* We allow inlining some assignments (otherwise the pass is too restrictive) *)
            match rv with
            | Use _ | RvRef _ | RawPtr _ | NullaryOp _ | Aggregate _ ->
                (can_inline, st :: ls)
            | BinaryOp _ | UnaryOp _ | Discriminant _ | Repeat _ ->
                (false, st :: ls))
        | SetDiscriminant _ | Assert (_, _, _) | Call (_, _, _) ->
            (false, st :: ls)
        | _ ->
            [%craise] st.span
              ("unsupported statement: " ^ show_statement_kind st.kind))
  in

  let body =
    match f.body with
    | StructuredBody body ->
        StructuredBody { body with body = snd (update_block [] body.body) }
    | other -> other
  in

  let f : fun_decl = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [remove_useless_joins]:\n"
    ^ Print.fun_decl_to_string env "" " " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" " " f];
  f

(** Remove the use of shallow borrows and the storage live/dead instructions.

    Storage live/dead instructions are not used by the symbolic/concrete
    interpreter, so we can safely remove them.

    Shallow borrows are used in early versions of MIR for the sole use of the
    borrow checker (they have no runtime semantics). They are used to prevent
    match guards from changing a discriminant that is being matched on.

    For instance, let's consider the following Rust code:
    {[
      let mut x = (true, true);
      match x {
          (false, _) => 1,
          (true, _) if { x.0 = false; false } => 0,
          (_, true) => 2,
          (true, _) => 3,
      }
    ]}

    If this code was allowed, it would reach an `unreachable_unchecked` code
    path. Rust disallows this by adding a shallow borrow of each place whose
    discriminant is read, and a fake (removed before codegen) read of that
    borrow.

    We discard these in Aeneas. This does allow more code to pass the
    borrow-checker, but the UB is still correctly caught by the
    evaluator/translation hence the translation is still sound. *)
let remove_shallow_borrows_storage_live_dead (crate : crate) (f : fun_decl) :
    fun_decl =
  let f0 = f in
  let filter_in_body (argument_locals : LocalId.Set.t) (body : block) : block =
    let filtered = ref LocalId.Set.empty in

    let filter_shallow (st : statement) : statement list =
      match st.kind with
      | Assign (p, rv) -> (
          match (p.kind, rv) with
          | PlaceLocal var_id, RvRef (_, BShallow, _) ->
              (* Filter *)
              filtered := LocalId.Set.add var_id !filtered;
              []
          | _ -> [ st ])
      | _ -> [ st ]
    in

    let filter_storage (st : statement) : statement list =
      match st.kind with
      | StorageLive _ | Borrowck _ -> []
      | StorageDead loc
        when LocalId.Set.mem loc !filtered
             || LocalId.Set.mem loc argument_locals -> []
      | _ -> [ st ]
    in

    (* Filter the variables *)
    let body = map_statement filter_shallow body in
    let body = map_statement filter_storage body in

    (* Check that the filtered variables have completely disappeared from the body *)
    let check_visitor =
      object
        inherit [_] iter_statement as super

        (* Remember the span of the statement we enter *)
        method! visit_statement _ st = super#visit_statement st.span st

        method! visit_local_id span id =
          [%cassert] span
            (not (LocalId.Set.mem id !filtered))
            "Filtered variables should have completely disappeared from the \
             body"
      end
    in
    check_visitor#visit_block body.span body;

    (* Return the updated body *)
    body
  in

  let body =
    match f.body with
    | StructuredBody body ->
        let argument_locals =
          body.locals.locals |> List.tl
          |> Collections.List.prefix body.locals.arg_count
          |> List.map (fun (var : local) -> var.index)
          |> LocalId.Set.of_list
        in
        StructuredBody
          { body with body = filter_in_body argument_locals body.body }
    | other -> other
  in
  let f = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [remove_shallow_borrows]:\n"
    ^ Print.fun_decl_to_string env "" " " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" " " f];
  f

(** Strip unnecessary [PeTarget] suffixes from function and type names.

    Multi-target extraction appends [PeTarget] to per-target item names to
    disambiguate items that exist for multiple targets.

    For functions: if the function is not behind a target dispatch (its [src] is
    NOT [TargetDependentFun]), there is no ambiguity (the function is not used
    for several targets), so we remove the suffix.

    For types there is no notion of dispatch, meaning we can't use the item
    source. Instead, we compute a multi-set of base names (names without the
    [PeTarget] suffix) if a type has a suffix but its base name only appears
    once, it means there is no collision and the suffix is unnecessary. *)
let strip_unnecessary_target_suffixes (crate : crate) : crate =
  let module NameMap = Map.Make (struct
    type t = Types.name

    let compare = Types.compare_name
  end) in
  let add_name acc name =
    let base = strip_target_suffix name in
    let count =
      match NameMap.find_opt base acc with
      | Some n -> n
      | None -> 0
    in
    NameMap.add base (count + 1) acc
  in
  let get_name base_counts name =
    let base = strip_target_suffix name in
    if base = name then name
    else
      let count =
        match NameMap.find_opt base base_counts with
        | Some n -> n
        | None -> 0
      in
      if count <= 1 then base else name
  in
  (* --- Functions --- *)
  (* We also count how many non-dispatch functions share a base name.

     We shouldn't need to do this, but have to do it because of:
     https://github.com/AeneasVerif/charon/issues/1158

     Generally speaking it's a good way of being defensive against Charon's
     deduplication bugs.
  *)
  let fun_base_counts =
    FunDeclId.Map.fold
      (fun _ (f : fun_decl) acc ->
        match f.src with
        | TargetDependentFun _ -> acc
        | _ -> add_name acc f.item_meta.name)
      crate.fun_decls NameMap.empty
  in
  let fun_decls =
    FunDeclId.Map.map
      (fun (f : fun_decl) ->
        match f.src with
        | TargetDependentFun _ -> f
        | _ ->
            let name = get_name fun_base_counts f.item_meta.name in
            { f with item_meta = { f.item_meta with name } })
      crate.fun_decls
  in
  (* --- Types: strip PeTarget when the base name is unique --- *)
  let type_base_counts =
    TypeDeclId.Map.fold
      (fun _ (td : type_decl) acc -> add_name acc td.item_meta.name)
      crate.type_decls NameMap.empty
  in
  let type_decls =
    TypeDeclId.Map.map
      (fun (td : type_decl) ->
        let name = get_name type_base_counts td.item_meta.name in
        { td with item_meta = { td.item_meta with name } })
      crate.type_decls
  in
  { crate with fun_decls; type_decls }

(** Remove all occurrences of certain compiler-internal marker traits.

    These traits have no semantic content relevant to verification:
    - [Sized], [MetaSized], [PointeeSized]: type size plumbing
    - [Destruct]: carries drop information
    - [Pointee], [Thin]: pointer metadata plumbing
    - [Send], [Sync]: thread-safety markers
    - [Unpin]: pin-projection marker
    - [Tuple]: identifies tuples for use in the [Fn] family of traits
    - [TrivialClone]: internal marker trait used for some optimizations
    - [Allocator]: unstable API for custom allocators, present on Box/Vec/etc
      but not exposed to stable users

    When we will actually need to reason about these, we will capture their
    semantic content through separation logic predicates.

    We filter out the trait declarations, their impls, their associated items,
    and all references (trait refs, clauses, type constraints, parent clauses).
*)
let filter_marker_traits (crate : crate) : crate =
  let pats =
    List.map NameMatcher.parse_pattern
      [
        "core::marker::Sized";
        "core::marker::MetaSized";
        "core::marker::PointeeSized";
        "core::marker::Destruct";
        "core::ptr::metadata::Pointee";
        "core::ptr::metadata::Thin";
        "core::marker::Send";
        "core::marker::Sync";
        "core::marker::Unpin";
        "core::marker::Tuple";
        "core::clone::TrivialClone";
        "core::alloc::Allocator";
      ]
  in
  (* Collect the trait decl ids to filter *)
  let filtered_ids =
    TraitDeclId.Map.fold
      (fun id (decl : trait_decl) acc ->
        if
          List.exists
            (fun pat -> ExtractName.match_name crate pat decl.item_meta.name)
            pats
        then TraitDeclId.Set.add id acc
        else acc)
      crate.trait_decls TraitDeclId.Set.empty
  in
  if TraitDeclId.Set.is_empty filtered_ids then crate
  else
    let is_filtered_id id = TraitDeclId.Set.mem id filtered_ids in
    let is_filtered_ref (tr : poly_trait_ref) : bool =
      is_filtered_id tr.binder_value.trait_decl_ref.id
    in
    let is_filtered_clause (clause : trait_param) : bool =
      is_filtered_id clause.trait.binder_value.id
    in
    let check_not_filtered_type_constraint
        (c : trait_type_constraint region_binder) : unit =
      if is_filtered_id c.binder_value.trait_ref.trait_decl_ref.id then
        let span = c.binder_value.trait_ref.trait_decl_ref in
        [%craise_opt_span] None
          ("Unexpected trait type constraint referencing a filtered marker \
            trait (id: "
          ^ TraitDeclId.to_string span.id
          ^ ")")
    in
    (* Remove the trait decls and their impls from declarations and maps *)
    let filtered_impl_ids =
      TraitImplId.Map.fold
        (fun id (impl : trait_impl) acc ->
          if is_filtered_id impl.impl_trait.id then TraitImplId.Set.add id acc
          else acc)
        crate.trait_impls TraitImplId.Set.empty
    in
    let fun_source_is_filtered (src : fun_source) : bool =
      match src with
      | TraitDefaultFun (trait_ref, _) -> is_filtered_id trait_ref.id
      | TraitImplFun (impl_ref, trait_ref, _, _) ->
          TraitImplId.Set.mem impl_ref.id filtered_impl_ids
          || is_filtered_id trait_ref.id
      | _ -> false
    in
    let global_source_is_filtered (src : global_source) : bool =
      match src with
      | TraitDefaultGlobal (trait_ref, _) -> is_filtered_id trait_ref.id
      | TraitImplGlobal (impl_ref, trait_ref, _, _) ->
          TraitImplId.Set.mem impl_ref.id filtered_impl_ids
          || is_filtered_id trait_ref.id
      | _ -> false
    in
    let filtered_global_ids =
      GlobalDeclId.Map.fold
        (fun id (decl : global_decl) acc ->
          if global_source_is_filtered decl.src then GlobalDeclId.Set.add id acc
          else acc)
        crate.global_decls GlobalDeclId.Set.empty
    in
    let filtered_fun_ids =
      FunDeclId.Map.fold
        (fun id (decl : fun_decl) acc ->
          let initializer_is_filtered =
            match fun_decl_global_initializer decl with
            | None -> false
            | Some global -> GlobalDeclId.Set.mem global.id filtered_global_ids
          in
          if fun_source_is_filtered decl.src || initializer_is_filtered then
            FunDeclId.Set.add id acc
          else acc)
        crate.fun_decls FunDeclId.Set.empty
    in
    let declarations =
      List.filter_map
        (fun (g : declaration_group) ->
          match g with
          | TraitDeclGroup (NonRecGroup id) ->
              if is_filtered_id id then None else Some g
          | TraitDeclGroup (RecGroup ids) ->
              let ids = List.filter (fun id -> not (is_filtered_id id)) ids in
              if ids <> [] then Some (TraitDeclGroup (RecGroup ids)) else None
          | TraitImplGroup (NonRecGroup id) ->
              if TraitImplId.Set.mem id filtered_impl_ids then None else Some g
          | TraitImplGroup (RecGroup ids) ->
              let ids =
                List.filter
                  (fun id -> not (TraitImplId.Set.mem id filtered_impl_ids))
                  ids
              in
              if ids <> [] then Some (TraitImplGroup (RecGroup ids)) else None
          | FunGroup (NonRecGroup id) ->
              if FunDeclId.Set.mem id filtered_fun_ids then None else Some g
          | FunGroup (RecGroup ids) ->
              let ids =
                List.filter
                  (fun id -> not (FunDeclId.Set.mem id filtered_fun_ids))
                  ids
              in
              if ids <> [] then Some (FunGroup (RecGroup ids)) else None
          | GlobalGroup (NonRecGroup id) ->
              if GlobalDeclId.Set.mem id filtered_global_ids then None
              else Some g
          | GlobalGroup (RecGroup ids) ->
              let ids =
                List.filter
                  (fun id -> not (GlobalDeclId.Set.mem id filtered_global_ids))
                  ids
              in
              if ids <> [] then Some (GlobalGroup (RecGroup ids)) else None
          | MixedGroup g -> (
              let is_filtered_item (id : item_id) =
                match id with
                | IdFun id -> FunDeclId.Set.mem id filtered_fun_ids
                | IdGlobal id -> GlobalDeclId.Set.mem id filtered_global_ids
                | IdTraitDecl id -> is_filtered_id id
                | IdTraitImpl id -> TraitImplId.Set.mem id filtered_impl_ids
                | _ -> false
              in
              match g with
              | NonRecGroup id ->
                  if is_filtered_item id then None else Some (MixedGroup g)
              | RecGroup ids ->
                  let ids =
                    List.filter (fun id -> not (is_filtered_item id)) ids
                  in
                  if ids <> [] then Some (MixedGroup (RecGroup ids)) else None)
          | _ -> Some g)
        (Option.get crate.declarations)
    in
    let trait_decls =
      TraitDeclId.Map.filter
        (fun id _ -> not (is_filtered_id id))
        crate.trait_decls
    in
    let trait_impls =
      TraitImplId.Map.filter
        (fun id _ -> not (TraitImplId.Set.mem id filtered_impl_ids))
        crate.trait_impls
    in
    let global_decls =
      GlobalDeclId.Map.filter
        (fun id _ -> not (GlobalDeclId.Set.mem id filtered_global_ids))
        crate.global_decls
    in
    let fun_decls =
      FunDeclId.Map.filter
        (fun id _ -> not (FunDeclId.Set.mem id filtered_fun_ids))
        crate.fun_decls
    in
    let crate =
      {
        crate with
        declarations = Some declarations;
        trait_decls;
        trait_impls;
        global_decls;
        fun_decls;
      }
    in
    let visitor =
      object (self)
        inherit [_] map_crate as super

        method! visit_generic_args env (args : generic_args) =
          let args = super#visit_generic_args env args in
          {
            args with
            trait_refs =
              List.filter (fun tr -> not (is_filtered_ref tr)) args.trait_refs;
          }

        method! visit_generic_params env (params : generic_params) =
          let params = super#visit_generic_params env params in
          List.iter check_not_filtered_type_constraint
            params.trait_type_constraints;
          {
            params with
            trait_clauses =
              List.filter
                (fun c -> not (is_filtered_clause c))
                params.trait_clauses;
          }

        method! visit_trait_ref_kind env (kind : trait_ref_kind) =
          match kind with
          | BuiltinOrAuto (data, parent_refs, types, vtable) ->
              let parent_refs =
                List.filter (fun tr -> not (is_filtered_ref tr)) parent_refs
              in
              let parent_refs =
                List.map
                  (self#visit_region_binder self#visit_trait_ref env)
                  parent_refs
              in
              let types =
                AssocTypeId.Map.map
                  (fun t -> self#visit_trait_assoc_ty_impl env t)
                  types
              in
              let vtable = Option.map (self#visit_global_decl_ref env) vtable in
              BuiltinOrAuto (data, parent_refs, types, vtable)
          | _ -> super#visit_trait_ref_kind env kind

        method! visit_trait_decl env (decl : trait_decl) =
          let decl = super#visit_trait_decl env decl in
          {
            decl with
            implied_clauses =
              List.filter
                (fun c -> not (is_filtered_clause c))
                decl.implied_clauses;
          }

        method! visit_trait_impl env (impl_ : trait_impl) =
          let impl_ = super#visit_trait_impl env impl_ in
          {
            impl_ with
            implied_trait_refs =
              List.filter
                (fun tr -> not (is_filtered_ref tr))
                impl_.implied_trait_refs;
          }
      end
    in
    visitor#visit_crate () crate

(** Under [-core-models-lib], remove the [Eq] marker method (named
    [assert_fields_are_eq] in current rustc, formerly
    [assert_receiver_is_total_eq]) from the [core::cmp::Eq] trait declaration,
    from any impls of [Eq], and drop the corresponding function declarations.
    This is a Rust-only, [#[doc(hidden)]] method with an empty default body that
    Aeneas's own standard library handles via a hand-tuned override; an external
    library like [core_models] doesn't model it, so emitting an impl field for
    it would not typecheck against [core_models]'s [Eq] structure. *)
let filter_eq_assert_fields_method (crate : crate) : crate =
  if not !Config.core_models_lib then crate
  else
    let mctx = NameMatcher.ctx_from_crate crate in
    let pat = NameMatcher.parse_pattern "core::cmp::Eq" in
    let match_config =
      {
        NameMatcher.map_vars_to_vars = true;
        match_with_trait_decl_refs = Config.match_patterns_with_trait_decl_refs;
      }
    in
    let eq_id =
      TraitDeclId.Map.fold
        (fun id (decl : trait_decl) acc ->
          if
            acc = None
            && NameMatcher.match_name mctx match_config pat decl.item_meta.name
          then Some id
          else acc)
        crate.trait_decls None
    in
    match eq_id with
    | None -> crate
    | Some eq_id ->
        (* The method is named [assert_fields_are_eq] in current rustc; older
           versions called it [assert_receiver_is_total_eq]. Match either so the
           pass is robust across charon updates. *)
        let method_names =
          [ "assert_fields_are_eq"; "assert_receiver_is_total_eq" ]
        in
        let eq_decl = TraitDeclId.Map.find eq_id crate.trait_decls in
        let filtered_method_ids =
          TraitMethodId.Map.fold
            (fun mid (m : trait_method binder) acc ->
              if List.mem m.binder_value.name method_names then
                TraitMethodId.Set.add mid acc
              else acc)
            eq_decl.methods TraitMethodId.Set.empty
        in
        if TraitMethodId.Set.is_empty filtered_method_ids then crate
        else
          let trait_decls =
            TraitDeclId.Map.update eq_id
              (function
                | None -> None
                | Some (d : trait_decl) ->
                    Some
                      {
                        d with
                        methods =
                          TraitMethodId.Map.filter
                            (fun mid _ ->
                              not
                                (TraitMethodId.Set.mem mid filtered_method_ids))
                            d.methods;
                      })
              crate.trait_decls
          in
          (* Collect fun_decl_ids backing the filtered methods of every [Eq]
             trait impl, and strip those methods from the impl's method map. *)
          let dropped_fun_decl_ids = ref FunDeclId.Set.empty in
          let trait_impls =
            TraitImplId.Map.map
              (fun (impl : trait_impl) ->
                if impl.impl_trait.id <> eq_id then impl
                else
                  let methods =
                    TraitMethodId.Map.filter
                      (fun mid (m : fun_decl_ref binder) ->
                        if TraitMethodId.Set.mem mid filtered_method_ids then begin
                          dropped_fun_decl_ids :=
                            FunDeclId.Set.add m.binder_value.id
                              !dropped_fun_decl_ids;
                          false
                        end
                        else true)
                      impl.methods
                  in
                  { impl with methods })
              crate.trait_impls
          in
          let fun_decls =
            FunDeclId.Map.filter
              (fun id _ -> not (FunDeclId.Set.mem id !dropped_fun_decl_ids))
              crate.fun_decls
          in
          let declarations =
            List.filter_map
              (fun (g : declaration_group) ->
                match g with
                | FunGroup (NonRecGroup id) ->
                    if FunDeclId.Set.mem id !dropped_fun_decl_ids then None
                    else Some g
                | FunGroup (RecGroup ids) ->
                    let ids =
                      List.filter
                        (fun id ->
                          not (FunDeclId.Set.mem id !dropped_fun_decl_ids))
                        ids
                    in
                    if ids = [] then None else Some (FunGroup (RecGroup ids))
                | MixedGroup g -> (
                    let is_dropped (id : item_id) =
                      match id with
                      | IdFun id -> FunDeclId.Set.mem id !dropped_fun_decl_ids
                      | _ -> false
                    in
                    match g with
                    | NonRecGroup id ->
                        if is_dropped id then None else Some (MixedGroup g)
                    | RecGroup ids ->
                        let ids =
                          List.filter (fun id -> not (is_dropped id)) ids
                        in
                        if ids = [] then None
                        else Some (MixedGroup (RecGroup ids)))
                | _ -> Some g)
              (Option.get crate.declarations)
          in
          let declarations = Some declarations in
          { crate with trait_decls; trait_impls; fun_decls; declarations }

(* Remove the type aliases from the type declarations and declaration groups *)
let filter_type_aliases (crate : crate) : crate =
  let type_decl_is_alias (ty : type_decl) =
    match ty.kind with
    | Alias _ -> true
    | _ -> false
  in
  (* Whether the declaration group has a single entry that is a type alias.
     Type aliases should not be in recursive groups so we also ensure this doesn't
     happen. *)
  let decl_group_is_single_alias = function
    | TypeGroup (NonRecGroup id) ->
        type_decl_is_alias (TypeDeclId.Map.find id crate.type_decls)
    | TypeGroup (RecGroup ids) ->
        List.iter
          (fun id ->
            let ty = TypeDeclId.Map.find id crate.type_decls in
            if type_decl_is_alias ty then
              [%craise] ty.item_meta.span
                "found a type alias within a recursive group; this is \
                 unexpected")
          ids;
        false
    | _ -> false
  in
  {
    crate with
    type_decls =
      TypeDeclId.Map.filter
        (fun _id ty -> not (type_decl_is_alias ty))
        crate.type_decls;
    declarations =
      Some
        (List.filter
           (fun decl -> not (decl_group_is_single_alias decl))
           (Option.get crate.declarations));
  }

(** Refresh the statement ids to make sure they are unique *)
let refresh_statement_ids (_ : crate) (f : fun_decl) : fun_decl =
  (* Map  *)
  let body =
    match f.body with
    | StructuredBody body ->
        let _, gen_id = StatementId.fresh_stateful_generator () in

        (* Visit the rvalue *)
        let visitor =
          object
            inherit [_] map_statement
            method! visit_statement_id _ _ = gen_id ()
          end
        in

        StructuredBody { body with body = visitor#visit_block () body.body }
    | other -> other
  in
  { f with body }

(** We simplify statements of the shape:
    {[
      x := from_str<'_>(const ("Error"));
      StorageDead ...;
      panic(core::panicking::panic_fmt)

        ~>

      panic(core::panicking::panic_fmt)
    ]}

    as well as:
    {[
      s := &promoted_const;
      x := from_str<'_>(move s);
      StorageDead ...;
      panic(core::panicking::panic_fmt)

        ~>

      panic(core::panicking::panic_fmt)
    ]}

    TODO: remove *)
let simplify_panics (crate : crate) (f : fun_decl) : fun_decl =
  let pats =
    [
      "core::fmt::{core::fmt::Arguments<'a>}::from_str";
      "core::fmt::{core::fmt::Arguments<'a>}::from_str_nonconst";
    ]
  in
  let pats = List.map (fun p -> (NameMatcher.parse_pattern p, ())) pats in
  (* TODO: we shouldn't need to use a names map *)
  let names_map = NameMatcher.NameMatcherMap.of_list pats in
  let match_ctx = Charon.NameMatcher.ctx_from_crate crate in
  let is_from_str (d : fun_decl) =
    let config = ExtractName.default_match_config in
    NameMatcher.NameMatcherMap.mem match_ctx config d.item_meta.name names_map
  in

  let visitor =
    object (self)
      inherit [_] map_statement

      method! visit_block env (block : block) =
        let is_from_str_call (st : statement) : bool =
          match st.kind with
          | Call ({ func = FnOpRegular { kind = Fun fid; _ }; _ }, _, _) -> (
              match FunDeclId.Map.find_opt fid crate.fun_decls with
              | Some decl -> is_from_str decl
              | None -> false)
          | _ -> false
        in

        let rec skip_storage_dead (stl : statement list) : statement list =
          match stl with
          | st :: stl -> (
              match st.kind with
              | StorageDead _ -> skip_storage_dead stl
              | _ -> st :: stl)
          | [] -> []
        in

        let is_str_global_ref (st : statement) : bool =
          match st.kind with
          | Assign
              ( _,
                RvRef
                  ( {
                      kind = PlaceGlobal _;
                      ty = TAdt { builtin = Some TStr; _ };
                    },
                    _,
                    _ ) ) -> true
          | _ -> false
        in

        let rec update (stl : statement list) : statement list =
          match stl with
          | [] -> []
          | st_str :: st0 :: stl
            when is_str_global_ref st_str && is_from_str_call st0 -> (
              match skip_storage_dead stl with
              | ({ kind = Panic _; _ } as st1) :: stl1 ->
                  self#visit_statement env st1 :: update stl1
              | _ -> self#visit_statement env st_str :: update (st0 :: stl))
          | st0 :: stl when is_from_str_call st0 -> (
              match skip_storage_dead stl with
              | st1 :: stl1 -> (
                  match st1.kind with
                  | Panic _ -> self#visit_statement env st1 :: update stl1
                  | _ -> self#visit_statement env st0 :: update stl)
              | [] -> self#visit_statement env st0 :: update stl)
          | st0 :: stl -> self#visit_statement env st0 :: update stl
        in
        { block with statements = update block.statements }
    end
  in

  let body =
    match f.body with
    | StructuredBody body ->
        StructuredBody { body with body = visitor#visit_block () body.body }
    | other -> other
  in
  { f with body }

(** This micro-pass introduces intermediate assignments to access the global
    values in order to simplify the semantics.

    Whenever we access a constant, we introduce a shared borrow and a
    dereference. Ex.:

    {[
      let x = copy C;

        ~~>

      let tmp = &C;
      let x = copy *tmp;
      StorageDead tmp;
    ]}

    The temporary is fresh and the statement we decompose is its only use: it is
    dead right after this statement, which is why we end its storage there.
    Doing so is a no-op for the program (no later statement mentions [tmp]) but
    it matters for the symbolic execution: [tmp] holds a shared borrow of the
    (static) loan of the global, and if the value of the global itself contains
    borrows (e.g., [const C: &str]) this is a nested borrow, which the joins (in
    particular at the exits of the loops) don't support. Once [tmp] is dropped
    no borrow refers to this loan anymore, and the region abstraction which
    holds it is removed from the context like the abstraction of any other
    unused shared loan. The values which were copied out of the global are not
    affected: they are copies and borrow from other loans.

    Remark: we use the crate to lookup the type of the globals.

    TODO: generalize the evaluation of globals in the symbolic interpreter. *)
let decompose_global_accesses (crate : crate) (f : fun_decl) : fun_decl =
  (* Map  *)
  let body =
    match f.body with
    | StructuredBody body -> (
        let new_locals = ref [] in
        let _, gen =
          LocalId.mk_stateful_generator_starting_at_id
            (LocalId.of_int (List.length body.locals.locals))
        in
        let fresh_local ty =
          let local =
            {
              index = gen ();
              (* The types of the locals must have erased regions (this
                 includes the static region) *)
              local_ty = TypesUtils.ty_erase_regions ty;
              name = None;
              span = f.item_meta.span;
              drop_flag_for = None;
            }
          in
          new_locals := local :: !new_locals;
          local.index
        in

        (* Function to decompose the operands in a statement *)
        let decompose_in_statement (st : statement) : statement list =
          let span = st.span in
          let new_statements = ref [] in
          (* The statements which end the storage of the temporaries *)
          let dead_statements = ref [] in

          (* Visit the rvalue *)
          let visitor =
            object
              inherit [_] map_statement as super
              method! visit_place _ p = super#visit_place p.ty p

              method! visit_PlaceGlobal ty gref =
                (* Compute the type of the reference *)
                let ref_ty = TRef (RErased, ty, RShared) in

                (* Introduce the intermediate reference *)
                let local_id =
                  let local_id = fresh_local ref_ty in
                  let metadata = Constant mk_unit_const in
                  let st =
                    {
                      span;
                      statement_id = StatementId.zero;
                      kind =
                        Assign
                          ( { kind = PlaceLocal local_id; ty = ref_ty },
                            RvRef
                              ( { kind = PlaceGlobal gref; ty },
                                BShared,
                                metadata ) );
                      comments_before = [];
                    }
                  in
                  new_statements := st :: !new_statements;
                  let dead =
                    {
                      span;
                      statement_id = StatementId.zero;
                      kind = StorageDead local_id;
                      comments_before = [];
                    }
                  in
                  dead_statements := dead :: !dead_statements;
                  local_id
                in

                (* Finally we can update the place *)
                PlaceProjection
                  ({ kind = PlaceLocal local_id; ty = ref_ty }, Deref)
            end
          in

          let kind =
            match st.kind with
            | Assign (lv, rv) -> Assign (lv, visitor#visit_rvalue mk_unit_ty rv)
            | Assert ({ cond; expected; check_kind }, on_failure, on_unwind) ->
                let cond = visitor#visit_operand mk_unit_ty cond in
                Assert ({ cond; expected; check_kind }, on_failure, on_unwind)
            | Call (({ func; args; _ } as call), dest, on_unwind) ->
                let func = visitor#visit_fn_operand mk_unit_ty func in
                let args = List.map (visitor#visit_operand mk_unit_ty) args in
                Call ({ call with func; args }, dest, on_unwind)
            | SetDiscriminant _ | StorageLive _ | StorageDead _ | PlaceMention _
            | Drop (_, _, _, _)
            | Panic _
            | UnwindTerminate
            | UndefinedBehavior
            | Return
            | UnwindResume
            | Break _
            | Continue _
            | Nop
            | Switch _
            | Loop _ -> st.kind
            | _ ->
                [%craise] st.span
                  ("unsupported statement: " ^ show_statement_kind st.kind)
          in
          let st = { st with kind } in

          List.rev (st :: !new_statements) @ !dead_statements
        in

        (* Visit all the statements and decompose the operands *)
        try
          let body_body = map_statement decompose_in_statement body.body in
          StructuredBody
            {
              body with
              body = body_body;
              locals =
                {
                  body.locals with
                  locals = body.locals.locals @ List.rev !new_locals;
                };
            }
        with CFailure error ->
          let mctx = Charon.NameMatcher.ctx_from_crate crate in
          let fmt_env = Print.crate_to_fmt_env crate in
          let name = Print.name_to_string fmt_env f.item_meta.name in
          let name_pattern =
            try
              let c : Charon.NameMatcher.to_pat_config =
                {
                  tgt = TkPattern;
                  use_trait_decl_refs = ExtractName.match_with_trait_decl_refs;
                }
              in
              let pat =
                LlbcAstUtils.name_to_pattern (Some f.item_meta.span) mctx c
                  f.item_meta.name
              in
              Charon.NameMatcher.pattern_to_string { tgt = TkPattern } pat
            with CFailure _ ->
              "(could not compute the name pattern due to a different error)"
          in
          [%save_error_opt_span] error.span
            ("Failure when pre- processing: " ^ name
           ^ "; ignoring its body.\nName pattern: '" ^ name_pattern ^ "'");
          OpaqueBody)
    | other -> other
  in
  { f with body }

(** Charon introduces vtables for the traits which support dyn. We do not want
    to translate the corresponding type and global declarations. Moreover, the
    presence of those declarations leads to mutually recursive groups of traits
    and types. This micro-pass filters these definitions. *)
let remove_vtables (crate : crate) : crate =
  let global_src_is_vtable (src : global_source) : bool =
    match src with
    | VTableInstanceGlobal _ -> true
    | _ -> false
  in
  let fun_src_is_vtable (src : fun_source) : bool =
    match src with
    | VTableShimFun -> true
    | GlobalInitializerFun global -> (
        match GlobalDeclId.Map.find_opt global.id crate.global_decls with
        | Some global -> global_src_is_vtable global.src
        | None -> false)
    | _ -> false
  in
  let type_src_is_vtable (src : type_source) : bool =
    match src with
    | VTableType _ -> true
    | _ -> false
  in

  (* Filter the groups.

     We detect mixed groups which combine trait declarations and their corresponding
     vtable types, and remove the vtable types (and convert the group to a homogeneous
     group if possible). We also filter the globals (and the functions corresponding
     to their implementation) introduced for the vtables.
  *)
  let declarations =
    List.filter_map
      (fun (g : declaration_group) ->
        match g with
        | GlobalGroup g -> (
            (* Filter the vtables *)
            let keep (id : global_decl_id) : bool =
              match GlobalDeclId.Map.find_opt id crate.global_decls with
              | None -> true
              | Some d -> not (global_src_is_vtable d.src)
            in
            match g with
            | RecGroup ids ->
                let ids = List.filter keep ids in
                if ids <> [] then Some (GlobalGroup (RecGroup ids)) else None
            | NonRecGroup id ->
                if keep id then Some (GlobalGroup (NonRecGroup id)) else None)
        | FunGroup g -> (
            (* Filter the vtables *)
            let keep (id : fun_decl_id) : bool =
              match FunDeclId.Map.find_opt id crate.fun_decls with
              | None -> true
              | Some d -> not (fun_src_is_vtable d.src)
            in
            match g with
            | RecGroup ids ->
                let ids = List.filter keep ids in
                if ids <> [] then Some (FunGroup (RecGroup ids)) else None
            | NonRecGroup id ->
                if keep id then Some (FunGroup (NonRecGroup id)) else None)
        | TypeGroup g -> (
            (* Filter the vtables *)
            let keep (id : type_decl_id) : bool =
              match TypeDeclId.Map.find_opt id crate.type_decls with
              | None -> true
              | Some d -> not (type_src_is_vtable d.src)
            in
            match g with
            | RecGroup ids ->
                let ids = List.filter keep ids in
                if ids <> [] then Some (TypeGroup (RecGroup ids)) else None
            | NonRecGroup id ->
                if keep id then Some (TypeGroup (NonRecGroup id)) else None)
        | MixedGroup g -> (
            (* If the group is a mutually recursive group, filter the vtable types
               and check if the resulting group is only made of trait declarations.

               TODO: we should check whether the resulting group is recursive or not.
            *)
            match g with
            | RecGroup ids ->
                let keep (id : type_decl_id) : bool =
                  match TypeDeclId.Map.find_opt id crate.type_decls with
                  | None -> true
                  | Some d -> not (type_src_is_vtable d.src)
                in
                let ids =
                  List.filter
                    (fun (id : item_id) ->
                      match id with
                      | IdType id -> keep id
                      | _ -> true)
                    ids
                in
                (* Note that the resulting group shouldn't be empty, but we can
                   still support this case *)
                if ids = [] then None
                else if
                  List.for_all
                    (fun (id : item_id) ->
                      match id with
                      | IdTraitDecl _ -> true
                      | _ -> false)
                    ids
                then
                  (* There only remains trait ids *)
                  let ids =
                    List.map
                      (fun (id : item_id) ->
                        match id with
                        | IdTraitDecl id -> id
                        | _ -> raise (Failure "Unreachable"))
                      ids
                  in
                  (* If the resulting group is a singleton, check whether
                     it is recursive *)
                  match ids with
                  | [ id ] ->
                      let is_rec =
                        match TraitDeclId.Map.find_opt id crate.trait_decls with
                        | None ->
                            (* don't know so by default we consider it to be recursive *)
                            true
                        | Some d ->
                            (* We count the number of occurrences of the id of the trait
                             decl itself - if it's > 1 then it means it is recursive
                             (there is one occurrence for the [def_id] field) *)
                            let found = ref 0 in
                            let visitor =
                              object (self)
                                inherit [_] iter_trait_decl

                                method! visit_trait_ref_contents _
                                    { kind; trait_decl_ref = _ } =
                                  (* We ignore the [trait_decl_ref] which refer
                                     to the trait declaration itself if this is
                                     an occurrence of [Self] *)
                                  self#visit_trait_ref_kind () kind

                                method! visit_trait_decl_id _ id' =
                                  if id' = id then found := !found + 1
                              end
                            in
                            visitor#visit_trait_decl () { d with vtable = None };
                            !found > 1
                      in
                      if is_rec then Some (TraitDeclGroup (RecGroup [ id ]))
                      else Some (TraitDeclGroup (NonRecGroup id))
                  | _ -> Some (TraitDeclGroup (RecGroup ids))
                else Some (MixedGroup (RecGroup ids))
            | _ -> Some (MixedGroup g))
        | _ -> Some g)
      (Option.get crate.declarations)
  in

  (* *)
  let type_decls =
    TypeDeclId.Map.filter
      (fun _ (d : type_decl) -> not (type_src_is_vtable d.src))
      crate.type_decls
  in

  let global_decls =
    GlobalDeclId.Map.filter
      (fun _ (d : global_decl) -> not (global_src_is_vtable d.src))
      crate.global_decls
  in

  let fun_decls =
    FunDeclId.Map.filter
      (fun _ (d : fun_decl) -> not (fun_src_is_vtable d.src))
      crate.fun_decls
  in

  let trait_decls =
    TraitDeclId.Map.map
      (fun (d : trait_decl) ->
        (* Remove the vtable *)
        { d with vtable = None })
      crate.trait_decls
  in

  {
    crate with
    declarations = Some declarations;
    type_decls;
    global_decls;
    fun_decls;
    trait_decls;
  }

let name_is_valid (n : string) : bool =
  let is_valid_char c =
    (c >= 'a' && c <= 'z')
    || (c >= 'A' && c <= 'Z')
    || (c >= '0' && c <= '9')
    || c = '_'
  in
  String.for_all is_valid_char n

(** The basename introduced by Charon for impl types (see
    https://github.com/AeneasVerif/charon/issues/1013) is an invalid name: we
    detect this case here and use a valid name instead. As it only happens for
    inputs of type `impl Trait` we use `Impl` as a basename. *)
let rename_type_vars (crate : crate) : crate =
  let visitor =
    object
      inherit [_] map_crate as super

      method! visit_generic_params env generics =
        (* Explore the types and rename them *)
        let num_renames =
          List.length
            (List.filter
               (fun (p : type_param) -> not (name_is_valid p.name))
               generics.types)
        in
        let rename =
          if num_renames > 1 then (
            let index = ref 0 in
            fun () ->
              let i = !index in
              index := !index + 1;
              "Impl" ^ string_of_int i)
          else fun () -> "Impl"
        in
        let types =
          List.map
            (fun (p : type_param) ->
              let name = if name_is_valid p.name then p.name else rename () in
              { p with name })
            generics.types
        in
        super#visit_generic_params env { generics with types }
    end
  in
  visitor#visit_crate () crate

(** Simplify calls to:
    - the blanket [IntoIterator::into_iter] implementation (we replace it with
      an assignment)
    - the blanket [TryInto::try_into] implementation (we replace it with a call
      to the [try_from] method of the required [TryFrom] clause)

    TODO: remove once we have partial monomorphization *)
let simplify_trait_calls (crate : crate) : crate =
  (* Create a map from pattern to method *)
  (* Blanket definition for [into_iter] *)
  let into_iter_pat =
    NameMatcher.parse_pattern
      "core::iter::traits::collect::{core::iter::traits::collect::IntoIterator<@I, \
       @Item, @I>}::into_iter"
  in
  (* Blanket definition for [try_into] *)
  let try_into_pat =
    NameMatcher.parse_pattern
      "core::convert::{core::convert::TryInto<@T, @U, @Error>}::try_into"
  in
  let match_pattern = ExtractName.match_name crate in
  let is_blanket_into_iter = match_pattern into_iter_pat in
  let is_blanket_try_into = match_pattern try_into_pat in

  let try_replace_call (super_visit : unit -> statement_kind) (span : Meta.span)
      (call : call) (dest : place) (on_unwind : block) : statement_kind =
    match call.func with
    | FnOpRegular { kind = Fun fid; generics } -> (
        match FunDeclId.Map.find_opt fid crate.fun_decls with
        | Some d
          when List.length generics.trait_refs > 0 && List.length call.args > 0
          ->
            if is_blanket_into_iter d.item_meta.name then (
              (* Replace the call by an assignment *)
              [%sanity_check] span (List.length call.args = 1);
              let arg = Use (List.hd call.args, NoRetag) in
              Assign (dest, arg))
            else if is_blanket_try_into d.item_meta.name then (
              [%ldebug
                "- call: " ^ call_to_string crate call ^ "\n- generics: "
                ^ generic_args_to_string crate generics];
              (* There should be a single trait ref implementing [TryFrom] *)
              match generics.trait_refs with
              | [ trait_ref ] -> (
                  [%sanity_check] span (trait_ref.binder_regions = []);
                  (* There are two cases depending on whether this is an impl or not *)
                  match trait_ref.binder_value.kind with
                  | TraitImpl { id = impl_id; generics = impl_generics } ->
                      (* Lookup the impl to retrieve the method id *)
                      let impl =
                        [%unwrap_with_span] span
                          (TraitImplId.Map.find_opt impl_id crate.trait_impls)
                          "Internal error"
                      in
                      (* The TryFrom trait has a single method (try_from) *)
                      let method_ref =
                        [%unwrap_with_span] span
                          (List.nth_opt
                             (TraitMethodId.Map.values impl.methods)
                             0)
                          "Internal error"
                      in

                      [%sanity_check] span
                        (method_ref.binder_params = empty_generic_params);

                      [%ldebug
                        "- call: " ^ call_to_string crate call
                        ^ "\n- generics: "
                        ^ generic_args_to_string crate generics
                        ^ "\n- impl.generic_params: "
                        ^ generic_params_to_string crate impl.generics
                        ^ "\n- impl_generics: "
                        ^ generic_args_to_string crate impl_generics
                        ^ "\n- method_ref.binder_params: "
                        ^ generic_params_to_string crate
                            method_ref.binder_params
                        ^ "\n- method_ref.binder_value: "
                        ^ fun_decl_ref_to_string crate method_ref.binder_value
                        ^ "\n "];

                      (* Instantiate *)
                      let subst =
                        [%add_loc] Substitute.make_subst_from_generics
                          (Some span) impl.generics impl_generics
                          (UnknownTrait "UNREACHABLE")
                      in
                      let generics =
                        Substitute.generic_args_substitute subst
                          method_ref.binder_value.generics
                      in

                      (* *)
                      let kind = Fun method_ref.binder_value.id in
                      let func = FnOpRegular { kind; generics } in
                      Call ({ call with func }, dest, on_unwind)
                  | _ ->
                      (* TODO: *)
                      super_visit ())
              | _ -> [%internal_error] span)
            else super_visit ()
        | _ -> super_visit ())
    | _ -> super_visit ()
  in

  (* The map visitor to simplify the calls *)
  let visitor =
    object
      inherit [_] map_crate as super

      (* Keep track of the last span *)
      method! visit_statement _ st = super#visit_statement (Some st.span) st

      method! visit_Call span call dest on_unwind =
        try_replace_call
          (fun _ -> super#visit_Call span call dest on_unwind)
          (Option.get span) call dest on_unwind
    end
  in
  let crate = visitor#visit_crate None crate in

  (* Re-compute the set of used trait impls and fun declarations: by simplifying
     the calls we may have filtered some annoying ones

     Remark: the way we explore the crate is slightly approximative below.
     We should improve it.
  *)
  let used_impls = ref TraitImplId.Set.empty in
  let impls_to_explore = ref [] in
  let used_funs = ref FunDeclId.Set.empty in

  (* First explore the transparent functions *)
  let visitor =
    object
      inherit [_] iter_statement

      method! visit_trait_impl_id _ id =
        if not (TraitImplId.Set.mem id !used_impls) then (
          used_impls := TraitImplId.Set.add id !used_impls;
          impls_to_explore := id :: !impls_to_explore)

      method! visit_fun_decl_id _ id =
        used_funs := FunDeclId.Set.add id !used_funs
    end
  in
  FunDeclId.Map.iter
    (fun _ (f : fun_decl) ->
      if f.item_meta.is_local then visitor#visit_fun_decl_id () f.def_id;
      match f.body with
      | StructuredBody body -> visitor#visit_block () body.body
      | TargetDispatchBody targets ->
          List.iter
            (fun ((_ : string), (fdr : Types.fun_decl_ref)) ->
              visitor#visit_fun_decl_id () fdr.id)
            targets
      | _ -> ())
    crate.fun_decls;

  GlobalDeclId.Map.iter
    (fun _ (d : global_decl) -> visitor#visit_constant_expr () d.value)
    crate.global_decls;

  TraitDeclId.Map.iter
    (fun _ (d : trait_decl) ->
      TraitMethodId.Map.iter
        (fun _ (d : trait_method binder) ->
          Option.iter
            (fun (default : fun_decl_ref) ->
              visitor#visit_fun_decl_id () default.id)
            d.binder_value.default)
        d.methods)
    crate.trait_decls;

  (* Add the local trait impls *)
  TraitImplId.Map.iter
    (fun _ (d : trait_impl) ->
      if d.item_meta.is_local then visitor#visit_trait_impl_id () d.def_id)
    crate.trait_impls;

  (* Explore the impls *)
  while !impls_to_explore <> [] do
    let id = List.hd !impls_to_explore in
    impls_to_explore := List.tl !impls_to_explore;
    match TraitImplId.Map.find_opt id crate.trait_impls with
    | None -> ()
    | Some impl ->
        List.iter
          (visitor#visit_region_binder visitor#visit_trait_ref ())
          impl.implied_trait_refs;
        TraitMethodId.Map.iter
          (fun _ (x : fun_decl_ref binder) ->
            visitor#visit_fun_decl_id () x.binder_value.id)
          impl.methods
  done;

  (* Filter the declaration groups we want to extract *)
  let keep_group (gr : declaration_group) : bool =
    match gr with
    | TraitImplGroup (NonRecGroup id) ->
        if TraitImplId.Set.mem id !used_impls then true else false
    | TraitImplGroup (RecGroup ids) ->
        if List.exists (fun id -> TraitImplId.Set.mem id !used_impls) ids then
          true
        else false
    | FunGroup (NonRecGroup id) ->
        if FunDeclId.Set.mem id !used_funs then true else false
    | FunGroup (RecGroup ids) ->
        if List.exists (fun id -> FunDeclId.Set.mem id !used_funs) ids then true
        else false
    | _ -> true
  in
  let declarations =
    Some (List.filter keep_group (Option.get crate.declarations))
  in

  (* *)
  { crate with declarations }

(** Repair the return lifetime of closure trait implementations.

    Charon sometimes fails to retrieve the lifetime constraints between the
    captured state and the output of a closure. When the captured fields use
    exactly one lifetime ['a], this temporary (ad-hoc) fix changes:
    {[
      call_mut<'a, 'b, 'c>(v@1 : &'c mut closure<'a, 'b>) -> &'b T
    ]}
    to:
    {[
      call_mut<'a, 'b, 'c>(v@1 : &'c mut closure<'a, 'b>) -> &'a T
    ]}

    The same repair applies to [call] and [call_once].

    See https://github.com/AeneasVerif/aeneas/issues/804 and
    https://github.com/AeneasVerif/charon/issues/1040.

    TODO: remove once the Charon issue is fixed. *)
let fix_closure_lifetimes (crate : crate) (f : fun_decl) : fun_decl =
  (* Decompose the type of the first argument (it should be the state).
     Look at the captured fields and return the unique lifetime mentioned
     therein, if there is one. Note that the closure adt may have lifetimes
     params not used in its fields. *)
  let find_input_region (ty : ty) =
    match ty with
    | TAdt { id; generics; builtin = None }
    | TRef (_, TAdt { id; generics; builtin = None }, _) -> (
        match TypeDeclId.Map.find_opt id crate.type_decls with
        | Some ({ src = ClosureType _; _ } as decl) -> (
            let fields =
              Substitute.type_decl_get_instantiated_variants_fields_types
                f.item_meta.span decl generics
              |> List.concat_map snd
            in
            let regions = ref RegionSet.empty in
            let visitor =
              object
                inherit [_] iter_ty
                method! visit_region _ r = regions := RegionSet.add r !regions
              end
            in
            List.iter (visitor#visit_ty ()) fields;
            match RegionSet.elements !regions with
            | [ RVar (Free _ as rid) ] -> Some rid
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match f.signature.inputs with
  | [] -> f
  | first_input :: _ -> (
      match (find_input_region first_input, f.signature.output) with
      | Some input_rid, TRef (RVar _, ref_ty, kind) ->
          (* TODO: support more cases for the output? *)
          let output = TRef (RVar input_rid, ref_ty, kind) in
          (* Remark: we don't have to remove the region we substitute from the region
             parameters *)
          let signature = { f.signature with output } in
          let f = { f with signature } in
          [%ltrace
            let env = Print.crate_to_fmt_env crate in
            "Updated: " ^ Print.fun_decl_to_string env "" " " f];
          f
      | _, _ -> f)

(** Fill in erased lifetime arguments on closure types in function signatures.

    For example, the user may write:
    {[
      fn f<'a>(x: &'a u8) -> impl Fn() -> u8 + 'a {
        move || *x
      }
    ]}
    Charon resolves the opaque [impl Fn()] return type to the generated closure
    type, but leaves its lifetime argument erased:
    {[
      struct f::closure<'a> {
        _0 : &'a u8,
      }

      fn f<'a>(x : &'a u8) -> make::closure<'_>
    ]}
    The return type should instead be [f::closure<'a>].

    We can repair the signature when it binds exactly one region parameter: in
    that case every erased region argument of a closure type must refer to that
    region. With several region parameters, we cannot determine which lifetime
    the closure captured and leave the signature unchanged. Also note that the
    closure type may be nested inside another type, such as
    [Map<Range<i32>, f::closure<'_>>], so we have to be quite general.

    This complements [fix_closure_lifetimes], which repairs the generated
    closure methods rather than the function creating the closure.

    See https://github.com/AeneasVerif/charon/issues/1040 and
    https://github.com/AeneasVerif/aeneas/issues/1207.

    TODO: remove once the Charon issue is fixed. *)
let fix_closure_signature_regions (crate : crate) (f : fun_decl) : fun_decl =
  match f.generics.regions with
  | [ rp ] ->
      (* Only one region parameter: we can eventually fix *)
      let region = RVar (Free rp.index) in
      let updated = ref false in
      let is_closure_ty (id : TypeDeclId.id) : bool =
        match TypeDeclId.Map.find_opt id crate.type_decls with
        | Some { src = ClosureType _; _ } -> true
        | _ -> false
      in
      let visitor =
        object
          inherit [_] map_ty as super

          method! visit_TAdt env tref =
            let tref =
              if is_closure_ty tref.id then
                let regions =
                  List.map
                    (fun region0 ->
                      match region0 with
                      | RErased ->
                          updated := true;
                          region
                      | _ -> region0)
                    tref.generics.regions
                in
                { tref with generics = { tref.generics with regions } }
              else tref
            in
            super#visit_TAdt env tref
        end
      in
      let inputs = List.map (visitor#visit_ty ()) f.signature.inputs in
      let output = visitor#visit_ty () f.signature.output in
      if !updated then begin
        let signature = { f.signature with inputs; output } in
        let f = { f with signature } in
        [%ltrace
          let env = Print.crate_to_fmt_env crate in
          "Updated: " ^ Print.fun_decl_to_string env "" " " f];
        f
      end
      else f
  | _ -> f

(** Replace the reads of anonymous constants (i.e., the promoted constants) with
    calls to their initializers. Ex.:

    {[
      // Before
      x := copy { promoted_const }

          ~~>

      // After
      tmp := promoted_const ();
      x := move tmp
    ]}

    We need to introduce an auxiliary variable (rather than directly
    transforming the above statement into [x := promoted_const ()]) because the
    anonymous constant may appear anywhere in the statement, and in particular
    inside an arbitrary place. For instance, we may have to read a field of the
    constant through a dereference, like in [x := copy (( *promoted_const).f)]:
    we then generate:
    {[
      tmp := promoted_const ();
      x := copy (( *tmp).f)
    ]}

    This transformation is valid because the initializers of the anonymous
    constants are not allowed to have side effects: evaluating the initializer
    at the place where the constant is read (possibly several times) is thus
    equivalent to reading a value which was computed once and for all.

    We preserve the global declarations of the anonymous constants: we simply
    ignore them at extraction time (the calls to their initializers are later
    inlined, see [PureMicroPassesGeneral.inline_anon_const_initializers]).

    Remark: the new statements all have the id 0: this pass requires to refresh
    the ids later. *)
let anon_consts_to_calls (crate : crate) : crate =
  (* Retrieve the anonymous constants and their initializers *)
  let anon_consts =
    GlobalDeclId.Map.filter_map
      (fun _ (g : global_decl) ->
        match g.global_kind with
        | AnonConst -> Charon.GAstUtils.init_fun_id_of_global g
        | _ -> None)
      crate.global_decls
  in
  let update_fun (f : fun_decl) : fun_decl =
    match f.body with
    | StructuredBody body ->
        let new_locals = ref [] in
        let _, gen =
          LocalId.mk_stateful_generator_starting_at_id
            (LocalId.of_int (List.length body.locals.locals))
        in
        let fresh_local ty =
          let local =
            {
              index = gen ();
              (* The types of the locals must have erased regions (this
                 includes the static region) *)
              local_ty = TypesUtils.ty_erase_regions ty;
              name = None;
              span = f.item_meta.span;
              drop_flag_for = None;
            }
          in
          new_locals := local :: !new_locals;
          local.index
        in
        let update_statement (st : statement) : statement list =
          let span = st.span in
          let new_statements = ref [] in
          (* Introduce a call to the initializer of the anonymous constant, if
             the global is one *)
          let call_initializer (gref : global_decl_ref) (ty : ty) : place option
              =
            match GlobalDeclId.Map.find_opt gref.id anon_consts with
            | Some init_id ->
                let dest = { kind = PlaceLocal (fresh_local ty); ty } in
                let call =
                  {
                    func =
                      FnOpRegular
                        { kind = Fun init_id; generics = gref.generics };
                    args = [];
                    safety = Inherit;
                  }
                in
                let on_unwind =
                  { span; block_id = BlockId.zero; statements = [] }
                in
                new_statements :=
                  {
                    span;
                    statement_id = StatementId.zero;
                    kind = Call (call, dest, on_unwind);
                    comments_before = [];
                  }
                  :: !new_statements;
                Some dest
            | None -> None
          in
          let visitor =
            object
              inherit [_] map_statement as super

              (* The nested statements are handled by [map_statement] *)
              method! visit_block _ b = b

              method! visit_Constant env (cv : constant_expr) =
                match cv.kind with
                | CGlobal gref -> (
                    match call_initializer gref cv.ty with
                    | Some dest -> Move dest
                    | None -> super#visit_Constant env cv)
                | _ -> super#visit_Constant env cv

              method! visit_place env (p : place) =
                match p.kind with
                | PlaceGlobal gref -> (
                    match call_initializer gref p.ty with
                    | Some dest -> dest
                    | None -> super#visit_place env p)
                | _ -> super#visit_place env p
            end
          in
          let st = visitor#visit_statement () st in
          List.rev (st :: !new_statements)
        in
        let body_body = map_statement update_statement body.body in
        let body =
          StructuredBody
            {
              body with
              body = body_body;
              locals =
                {
                  body.locals with
                  locals = body.locals.locals @ List.rev !new_locals;
                };
            }
        in
        { f with body }
    | _ -> f
  in
  { crate with fun_decls = FunDeclId.Map.map update_fun crate.fun_decls }

(** The anonymous constants (i.e., the promoted constants) are replaced with
    calls to their initializers by [anon_consts_to_calls]. The output type of
    those initializers contains erased regions: we replace them with fresh
    region parameters (and update the call sites accordingly) so that we can
    treat them like normal function calls. *)
let fix_anon_const_initializers (crate : crate) (f : fun_decl) : fun_decl =
  let is_anon_const_initializer =
    fun_decl_is_anon_const_initializer crate.global_decls
  in
  (* Count the erased regions in the output of a function *)
  let count_erased (ty : ty) : int =
    let n = ref 0 in
    let visitor =
      object
        inherit [_] iter_ty
        method! visit_RErased _ = incr n
      end
    in
    visitor#visit_ty () ty;
    !n
  in
  (* Update the calls to the anonymous constant initializers *)
  let visitor =
    object
      inherit [_] map_statement as super

      method! visit_fn_ptr env (fn_ptr : fn_ptr) =
        match fn_ptr.kind with
        | Fun fid -> (
            match FunDeclId.Map.find_opt fid crate.fun_decls with
            | Some callee when is_anon_const_initializer callee ->
                let n = count_erased callee.signature.output in
                let regions =
                  fn_ptr.generics.regions @ List.init n (fun _ -> RErased)
                in
                { fn_ptr with generics = { fn_ptr.generics with regions } }
            | _ -> super#visit_fn_ptr env fn_ptr)
        | _ -> super#visit_fn_ptr env fn_ptr
    end
  in
  let body =
    match f.body with
    | StructuredBody body ->
        StructuredBody { body with body = visitor#visit_block () body.body }
    | body -> body
  in
  let f = { f with body } in
  (* Update the signature *)
  if is_anon_const_initializer f then
    let new_regions = ref [] in
    let next_index =
      ref
        (List.fold_left
           (fun n (rp : region_param) -> max n (RegionId.to_int rp.index + 1))
           0 f.generics.regions)
    in
    let visitor =
      object
        inherit [_] map_ty

        method! visit_RErased _ =
          let index = RegionId.of_int !next_index in
          incr next_index;
          new_regions :=
            {
              index;
              name = None;
              variance = VaUnknown;
              mutability = LtUnknown;
              late_bound = false;
            }
            :: !new_regions;
          RVar (Free index)
      end
    in
    let output = visitor#visit_ty () f.signature.output in
    let regions = f.generics.regions @ List.rev !new_regions in
    {
      f with
      signature = { f.signature with output };
      generics = { f.generics with regions };
    }
  else f

(** Drop items marked with hax's [late_skip] attribute.

    Hax annotates several internal helpers — the [const _: () = { … }] wrappers
    around its decoration functions, the [fn future] helper it inserts inside
    every [ensures] block, … — with
    [#[_hax::json("{\"ItemStatus\":{\"Included\":{\"late_skip\":true}}}")]]. The
    marker tells consumers "this item is hax-internal, don't include it in the
    extracted output". This pass acts on that marker by filtering every
    top-level decl list of the {b LLBC} crate, before Pure translation runs —
    that way translation, spec/proof-obligation production and extraction all
    see a consistent crate with no late_skip items.

    The [_hax::json] payload is parsed via {!HaxAttributes.parse_attr}; this
    module just decides whether each item should be kept. *)
module HaxLateSkipFilterPrePass = struct
  module A = LlbcAst
  module T = Types

  (** [true] iff the item should be dropped: it carries [late_skip] and is NOT
      also a decoration fn (i.e. doesn't carry a [Uid]). Decoration fns have
      [late_skip + Uid] but are consumed by {!HaxProducer.produce} *)
  let drop_item (attr_info : Charon.Meta.attr_info) : bool =
    let payloads =
      List.filter_map HaxAttributes.parse_attr attr_info.attributes
    in
    let has_late_skip = List.mem HaxAttributes.Late_skip payloads in
    let has_uid =
      List.exists
        (function
          | HaxAttributes.Uid _ -> true
          | _ -> false)
        payloads
    in
    has_late_skip && not has_uid

  let is_late_skip_fun (decls : A.fun_decl A.FunDeclId.Map.t)
      (id : A.FunDeclId.id) : bool =
    match A.FunDeclId.Map.find_opt id decls with
    | None -> false
    | Some d -> drop_item d.item_meta.attr_info

  let is_late_skip_global (decls : A.global_decl A.GlobalDeclId.Map.t)
      (id : A.GlobalDeclId.id) : bool =
    match A.GlobalDeclId.Map.find_opt id decls with
    | None -> false
    | Some d -> drop_item d.item_meta.attr_info

  let is_late_skip_type (decls : T.type_decl T.TypeDeclId.Map.t)
      (id : T.TypeDeclId.id) : bool =
    match T.TypeDeclId.Map.find_opt id decls with
    | None -> false
    | Some d -> drop_item d.item_meta.attr_info

  let is_late_skip_trait_decl (decls : A.trait_decl T.TraitDeclId.Map.t)
      (id : T.TraitDeclId.id) : bool =
    match T.TraitDeclId.Map.find_opt id decls with
    | None -> false
    | Some d -> drop_item d.item_meta.attr_info

  let is_late_skip_trait_impl (decls : A.trait_impl T.TraitImplId.Map.t)
      (id : T.TraitImplId.id) : bool =
    match T.TraitImplId.Map.find_opt id decls with
    | None -> false
    | Some d -> drop_item d.item_meta.attr_info

  (** Filter the ids inside one [g_declaration_group]. Returns [None] if the
      group becomes empty. *)
  let filter_group (is_dropped : 'id -> bool) (g : 'id A.g_declaration_group) :
      'id A.g_declaration_group option =
    match g with
    | NonRecGroup id -> if is_dropped id then None else Some (NonRecGroup id)
    | RecGroup ids -> (
        match List.filter (fun id -> not (is_dropped id)) ids with
        | [] -> None
        | xs -> Some (RecGroup xs))

  let filter_declaration (crate : A.crate) (d : A.declaration_group) :
      A.declaration_group option =
    let wrap ctor g = Option.map ctor g in
    match d with
    | FunGroup g ->
        wrap
          (fun g -> A.FunGroup g)
          (filter_group (is_late_skip_fun crate.fun_decls) g)
    | GlobalGroup g ->
        wrap
          (fun g -> A.GlobalGroup g)
          (filter_group (is_late_skip_global crate.global_decls) g)
    | TypeGroup g ->
        wrap
          (fun g -> A.TypeGroup g)
          (filter_group (is_late_skip_type crate.type_decls) g)
    | TraitDeclGroup g ->
        wrap
          (fun g -> A.TraitDeclGroup g)
          (filter_group (is_late_skip_trait_decl crate.trait_decls) g)
    | TraitImplGroup g ->
        wrap
          (fun g -> A.TraitImplGroup g)
          (filter_group (is_late_skip_trait_impl crate.trait_impls) g)
    | MixedGroup g ->
        (* A mixed (mutually-recursive, cross-kind) group: dispatch each item to
           the per-kind check, so a late_skip item buried in such a group is
           dropped from the declaration list too (keeping it consistent with the
           filtered [crate.*_decls] maps). *)
        let is_late_skip_item (id : item_id) : bool =
          match id with
          | IdFun id -> is_late_skip_fun crate.fun_decls id
          | IdGlobal id -> is_late_skip_global crate.global_decls id
          | IdType id -> is_late_skip_type crate.type_decls id
          | IdTraitDecl id -> is_late_skip_trait_decl crate.trait_decls id
          | IdTraitImpl id -> is_late_skip_trait_impl crate.trait_impls id
        in
        wrap (fun g -> A.MixedGroup g) (filter_group is_late_skip_item g)

  (** Run the pass on an LLBC crate. *)
  let run (crate : A.crate) : A.crate =
    if not (Config.spec_config_is_hax ()) then crate
    else
      let n_funs_before = A.FunDeclId.Map.cardinal crate.fun_decls in
      let n_globals_before = A.GlobalDeclId.Map.cardinal crate.global_decls in
      let n_types_before = T.TypeDeclId.Map.cardinal crate.type_decls in
      let n_decls_before = List.length (Option.get crate.declarations) in
      let fun_decls =
        A.FunDeclId.Map.filter
          (fun _ (d : A.fun_decl) -> not (drop_item d.item_meta.attr_info))
          crate.fun_decls
      in
      let global_decls =
        A.GlobalDeclId.Map.filter
          (fun _ (d : A.global_decl) -> not (drop_item d.item_meta.attr_info))
          crate.global_decls
      in
      let type_decls =
        T.TypeDeclId.Map.filter
          (fun _ (d : T.type_decl) -> not (drop_item d.item_meta.attr_info))
          crate.type_decls
      in
      let trait_decls =
        T.TraitDeclId.Map.filter
          (fun _ (d : A.trait_decl) -> not (drop_item d.item_meta.attr_info))
          crate.trait_decls
      in
      let trait_impls =
        T.TraitImplId.Map.filter
          (fun _ (d : A.trait_impl) -> not (drop_item d.item_meta.attr_info))
          crate.trait_impls
      in
      let declarations =
        List.filter_map (filter_declaration crate)
          (Option.get crate.declarations)
      in
      let n_dropped_funs = n_funs_before - A.FunDeclId.Map.cardinal fun_decls in
      let n_dropped_globals =
        n_globals_before - A.GlobalDeclId.Map.cardinal global_decls
      in
      let n_dropped_types =
        n_types_before - T.TypeDeclId.Map.cardinal type_decls
      in
      let n_dropped_decls = n_decls_before - List.length declarations in
      let declarations = Some declarations in
      let total =
        n_dropped_funs + n_dropped_globals + n_dropped_types + n_dropped_decls
      in
      if total > 0 then
        [%ldebug
          Printf.sprintf
            "late-skip-pass: dropped %d fn(s), %d global(s), %d type(s), %d \
             decl-group(s)"
            n_dropped_funs n_dropped_globals n_dropped_types n_dropped_decls];
      {
        crate with
        fun_decls;
        global_decls;
        type_decls;
        trait_decls;
        trait_impls;
        declarations;
      }
end

(** Replace the regions in the types of function items with ['static].

    A function item is a zero-sized value which holds no borrow, but its type
    may bind regions, e.g. [for<'a> Vec::len<'a, T>] when [Vec::len] is given to
    [Option::map_or], which the interpreter and the type analyses don't support.
    The regions of such a type are irrelevant. *)
let erase_fn_item_regions (crate : crate) : crate =
  let static =
    object
      inherit [_] map_ty
      method! visit_region _ _ = RStatic
    end
  in
  let visitor =
    object
      inherit [_] map_crate

      method! visit_TFnDef _ (b : fn_ptr region_binder) =
        TFnDef
          {
            b with
            binder_regions = [];
            binder_value =
              {
                b.binder_value with
                generics = static#visit_generic_args () b.binder_value.generics;
              };
          }
    end
  in
  visitor#visit_crate () crate

(** Replace unsupported type arguments (e.g., [fn() -> T] or [dyn Trait]) inside
    zero-sized [core::marker::PhantomData<T>] with [()], so
    [PhantomData<fn() -> K>] does not fail with "Arrow types are not supported
    yet". *)
let erase_phantom_data_args (crate : crate) : crate =
  let is_phantom_data_name (name : name) : bool =
    match name with
    | [ PeIdent ("core", _); PeIdent ("marker", _); PeIdent ("PhantomData", _) ]
      -> true
    | _ -> false
  in
  let phantom_ids =
    TypeDeclId.Map.fold
      (fun id (decl : type_decl) acc ->
        if is_phantom_data_name decl.item_meta.name then
          TypeDeclId.Set.add id acc
        else acc)
      crate.type_decls TypeDeclId.Set.empty
  in
  if TypeDeclId.Set.is_empty phantom_ids then crate
  else
    let has_unsupported_ty (ty : ty) : bool =
      let found = ref false in
      let checker =
        object
          inherit [_] iter_ty
          method! visit_TFnPtr _ _ = found := true
          method! visit_TDynTrait _ _ = found := true
        end
      in
      checker#visit_ty () ty;
      !found
    in
    let unit_ty = mk_unit_ty in
    let visitor =
      object
        inherit [_] map_crate as super

        method! visit_type_decl_ref env (tref : type_decl_ref) =
          if tref.builtin = None && TypeDeclId.Set.mem tref.id phantom_ids then
            if List.exists has_unsupported_ty tref.generics.types then
              {
                tref with
                generics =
                  {
                    empty_generic_args with
                    types = List.map (fun _ -> unit_ty) tref.generics.types;
                  };
              }
            else super#visit_type_decl_ref env tref
          else super#visit_type_decl_ref env tref
      end
    in
    visitor#visit_crate () crate

(** Expand the drops which run code with effects into calls to their drop glue.

    Aeneas translates a drop as a no-op, which is unsound if the drop runs code
    with effects (see {!DropsAnalysis}). For instance, if [G] or one of its
    fields implements [Drop],
    {[
      drop [ G :: drop_glue ] g
    ]}
    becomes:
    {[
      drop(g) with code {
        tmp0 = &mut g;
        tmp1 = G::drop_glue(move tmp0);
        storage_dead(tmp0);
        storage_dead(tmp1);
      }
    ]}
    The glue is a function that Charon translates like the others: it calls
    [Drop::drop], then drops the fields.

    We store the code to run in the [on_unwind] block of the [Drop] statement:
    Aeneas does not support unwinding and never evaluates these blocks
    otherwise. The interpreter evaluates the code if the value was not moved out
    (see [InterpStatements]). We leave the block empty when the drop runs no
    code with effects, or when we do not have the code of the glue: the
    interpreter then checks the drop with [InterpDrops.check_drop].

    Remark: the new statements all have the id 0: this pass requires to refresh
    the ids later. *)
let expand_drops (crate : crate) (f : fun_decl) : fun_decl =
  match f.body with
  | StructuredBody body ->
      let span = f.item_meta.span in
      let fmt_env = Print.crate_to_fmt_env crate in
      let dctx = DropsAnalysis.mk_ctx crate (Print.ty_to_string fmt_env) in
      let new_locals = ref [] in
      let _, gen =
        LocalId.mk_stateful_generator_starting_at_id
          (LocalId.of_int (List.length body.locals.locals))
      in
      let fresh_local (ty : ty) : LocalId.id * place =
        let local =
          {
            index = gen ();
            local_ty = TypesUtils.ty_erase_regions ty;
            name = None;
            span;
            drop_flag_for = None;
          }
        in
        new_locals := local :: !new_locals;
        (local.index, { kind = PlaceLocal local.index; ty = local.local_ty })
      in
      let mk_block (statements : statement list) : block =
        { span; block_id = BlockId.zero; statements }
      in
      let mk_statement (kind : statement_kind) : statement =
        { span; statement_id = StatementId.zero; kind; comments_before = [] }
      in
      let expand (fn_ptr : fn_ptr) (p : place) : statement list =
        match DropsAnalysis.glue_effect span dctx fn_ptr p.ty with
        | GlueNoEffect | GlueUnknown -> []
        | GlueEffect ->
            let ref_id, ref_place = fresh_local (TRef (RErased, p.ty, RMut)) in
            let unit_id, unit_place = fresh_local mk_unit_ty in
            let call =
              {
                func = FnOpRegular fn_ptr;
                args = [ Move ref_place ];
                safety = Inherit;
              }
            in
            [
              mk_statement
                (Assign (ref_place, RvRef (p, BMut, Constant mk_unit_const)));
              mk_statement (Call (call, unit_place, mk_block []));
              mk_statement (StorageDead ref_id);
              mk_statement (StorageDead unit_id);
            ]
      in
      let update_statement (st : statement) : statement list =
        match st.kind with
        | Drop (p, fn_ptr, kind, _) ->
            let code = expand fn_ptr p in
            [
              {
                st with
                kind =
                  Drop (p, fn_ptr, kind, { (mk_block code) with span = st.span });
              };
            ]
        | _ -> [ st ]
      in
      let body_body = map_statement update_statement body.body in
      let body =
        StructuredBody
          {
            body with
            body = body_body;
            locals =
              {
                body.locals with
                locals = body.locals.locals @ List.rev !new_locals;
              };
          }
      in
      { f with body }
  | _ -> f

(** Detach the drop glue that the expanded drops call (see {!expand_drops}) from
    the implementations of [Destruct], which {!filter_marker_traits} removes. *)
let detach_called_drop_glue (crate : crate) : crate =
  let ids = ref FunDeclId.Set.empty in
  let visitor =
    object
      inherit [_] iter_statement as super

      method! visit_statement env st =
        (match st.kind with
        | Drop (_, { kind = Fun fid; _ }, _, code) when code.statements <> [] ->
            ids := FunDeclId.Set.add fid !ids
        | _ -> ());
        super#visit_statement env st
    end
  in
  FunDeclId.Map.iter
    (fun _ (f : fun_decl) ->
      match f.body with
      | StructuredBody body -> visitor#visit_block () body.body
      | _ -> ())
    crate.fun_decls;
  let fun_decls =
    FunDeclId.Map.mapi
      (fun fid (f : fun_decl) ->
        if FunDeclId.Set.mem fid !ids then
          (* The name [G::{impl Destruct for G}::drop_glue] becomes
             [G::drop_glue] *)
          let name =
            List.filter
              (function
                | PeImpl _ | PeBuiltin _ -> false
                | _ -> true)
              f.item_meta.name
            @ [ PeIdent ("drop_glue", Disambiguator.zero) ]
          in
          { f with src = NormalFun; item_meta = { f.item_meta with name } }
        else f)
      crate.fun_decls
  in
  { crate with fun_decls }

(** Rewrite [dest = copy/move (p.metadata)] where [p : &[T]] into a call to
    [core::slice::{[@T]}::len(p)]. Rust emits [PtrMetadata] for slice patterns
    such as [let [x] = slice else { ... }]. *)
let lower_slice_ptr_metadata (crate : crate) (f : fun_decl) : fun_decl =
  let slice_len_pat = NameMatcher.parse_pattern "core::slice::{[@T]}::len" in
  let match_name = ExtractName.match_name crate in
  let slice_len_id =
    FunDeclId.Map.fold
      (fun id (decl : fun_decl) acc ->
        match acc with
        | Some _ -> acc
        | None ->
            if match_name slice_len_pat decl.item_meta.name then Some id
            else None)
      crate.fun_decls None
  in
  match (slice_len_id, f.body) with
  | Some slice_len_id, StructuredBody body ->
      let visitor =
        object
          inherit [_] map_statement as super

          method! visit_statement env (st : statement) =
            match st.kind with
            | Assign
                ( dest,
                  Use
                    ( ( Copy
                          { kind = PlaceProjection (subplace, PtrMetadata); _ }
                      | Move
                          { kind = PlaceProjection (subplace, PtrMetadata); _ }
                        ),
                      _ ) ) -> (
                match subplace.ty with
                | TRef (r, TSlice (elem_ty, _), RShared) ->
                    let call =
                      {
                        func =
                          FnOpRegular
                            {
                              kind = Fun slice_len_id;
                              generics =
                                {
                                  empty_generic_args with
                                  regions = [ r ];
                                  types = [ elem_ty ];
                                };
                            };
                        args = [ Copy subplace ];
                        safety = Inherit;
                      }
                    in
                    let on_unwind =
                      {
                        span = st.span;
                        block_id = BlockId.zero;
                        statements = [];
                      }
                    in
                    { st with kind = Call (call, dest, on_unwind) }
                | _ -> super#visit_statement env st)
            | _ -> super#visit_statement env st
        end
      in
      let body = { body with body = visitor#visit_block () body.body } in
      { f with body = StructuredBody body }
  | _ -> f

(** Rewrite [Option::<&mut U>::as_deref_mut(&mut opt)] into an inline match
    reborrowing [Some(&mut **x)] / [None]. Avoids instantiating the generic
    parameter [T] of [Option::as_deref_mut] with a mutable borrow [&mut U]. *)
let lower_option_as_deref_mut (crate : crate) (f : fun_decl) : fun_decl =
  let pat =
    NameMatcher.parse_pattern
      "core::option::{core::option::Option<@T>}::as_deref_mut"
  in
  let match_name = ExtractName.match_name crate in
  match f.body with
  | StructuredBody body ->
      let locals_rev = ref (List.rev body.locals.locals) in
      let next_local_id = ref (List.length body.locals.locals) in
      let fresh_local (ty : ty) : local_id =
        let id = LocalId.of_int !next_local_id in
        incr next_local_id;
        locals_rev :=
          {
            index = id;
            local_ty = TypesUtils.ty_erase_regions ty;
            name = None;
            span = f.item_meta.span;
            drop_flag_for = None;
          }
          :: !locals_rev;
        id
      in
      let mk_st span kind =
        { span; statement_id = StatementId.zero; kind; comments_before = [] }
      in
      let unit_tref =
        {
          id = TypeDeclId.zero;
          generics = empty_generic_args;
          builtin = Some TTuple;
        }
      in
      let unit_op = Constant { kind = CAdt (None, []); ty = TAdt unit_tref } in
      let visitor =
        object
          inherit [_] map_statement as super

          method! visit_statement env (st : statement) =
            match st.kind with
            | Call
                ( {
                    func = FnOpRegular { kind = Fun fid; generics };
                    args = [ (Move arg_p | Copy arg_p) ];
                    _;
                  },
                  dest,
                  _ ) -> (
                match FunDeclId.Map.find_opt fid crate.fun_decls with
                | Some decl when match_name pat decl.item_meta.name -> (
                    match (generics.types, arg_p.ty, dest.ty) with
                    | ( [ TRef (_, inner_ty, RMut); _ ],
                        TRef (_, (TAdt opt_in_tref as opt_in_ty), RMut),
                        TAdt opt_out_tref ) ->
                        let span = st.span in
                        let deref_arg_p =
                          {
                            kind = PlaceProjection (arg_p, Deref);
                            ty = opt_in_ty;
                          }
                        in
                        let v_none = VariantId.of_int 0 in
                        let v_some = VariantId.of_int 1 in
                        let none_block =
                          {
                            span;
                            block_id = BlockId.zero;
                            statements =
                              [
                                mk_st span
                                  (Assign
                                     ( dest,
                                       Aggregate
                                         ( AggregatedAdt
                                             (opt_out_tref, Some v_none, None),
                                           [] ) ));
                              ];
                          }
                        in
                        let field_p =
                          {
                            kind =
                              PlaceProjection
                                ( deref_arg_p,
                                  Field (Some v_some, FieldId.of_int 0) );
                            ty = TRef (RErased, inner_ty, RMut);
                          }
                        in
                        let reborrow_p =
                          {
                            kind = PlaceProjection (field_p, Deref);
                            ty = inner_ty;
                          }
                        in
                        let tmp_ty = TRef (RErased, inner_ty, RMut) in
                        let tmp_id = fresh_local tmp_ty in
                        let tmp_p = { kind = PlaceLocal tmp_id; ty = tmp_ty } in
                        let some_block =
                          {
                            span;
                            block_id = BlockId.zero;
                            statements =
                              [
                                mk_st span (StorageLive tmp_id);
                                mk_st span
                                  (Assign
                                     (tmp_p, RvRef (reborrow_p, BMut, unit_op)));
                                mk_st span
                                  (Assign
                                     ( dest,
                                       Aggregate
                                         ( AggregatedAdt
                                             (opt_out_tref, Some v_some, None),
                                           [ Move tmp_p ] ) ));
                                mk_st span (StorageDead tmp_id);
                              ];
                          }
                        in
                        let discr_ty = TScalar (TInteger (Signed Isize)) in
                        let switch_data =
                          {
                            scrutinee = SwitchDiscriminant deref_arg_p;
                            branches =
                              [
                                ( {
                                    kind = CDiscriminant (opt_in_tref, v_none);
                                    ty = discr_ty;
                                  },
                                  BranchId.of_int 0 );
                                ( {
                                    kind = CDiscriminant (opt_in_tref, v_some);
                                    ty = discr_ty;
                                  },
                                  BranchId.of_int 1 );
                              ];
                            fallback = None;
                          }
                        in
                        {
                          st with
                          kind = Switch (switch_data, [ none_block; some_block ]);
                        }
                    | _ -> super#visit_statement env st)
                | _ -> super#visit_statement env st)
            | _ -> super#visit_statement env st
        end
      in
      let new_body = visitor#visit_block () body.body in
      let body =
        {
          body with
          locals = { body.locals with locals = List.rev !locals_rev };
          body = new_body;
        }
      in
      { f with body = StructuredBody body }
  | _ -> f

(** Rewrite [bool::then(cond, f)] into
    [if cond { Some(f.call_once(())) } else { None }]. Avoids instantiating
    [bool::then]'s generic return type [T] with a shared borrow returned by a
    closure, whose local region would otherwise end before returning. We keep
    the calls whose return type holds no region: the join of the branches of a
    switch is more demanding than a call. *)
let lower_bool_then (crate : crate) (f : fun_decl) : fun_decl =
  let pat = NameMatcher.parse_pattern "core::bool::{bool}::then" in
  let match_name = ExtractName.match_name crate in
  match f.body with
  | StructuredBody body ->
      let locals_rev = ref (List.rev body.locals.locals) in
      let next_local_id = ref (List.length body.locals.locals) in
      let fresh_local (ty : ty) : local_id =
        let id = LocalId.of_int !next_local_id in
        incr next_local_id;
        locals_rev :=
          {
            index = id;
            local_ty = TypesUtils.ty_erase_regions ty;
            name = None;
            span = f.item_meta.span;
            drop_flag_for = None;
          }
          :: !locals_rev;
        id
      in
      let mk_st span kind =
        { span; statement_id = StatementId.zero; kind; comments_before = [] }
      in
      let unit_tref =
        {
          id = TypeDeclId.zero;
          generics = empty_generic_args;
          builtin = Some TTuple;
        }
      in
      let unit_ty = TAdt unit_tref in
      let has_regions (ty : ty) : bool =
        let visitor =
          object
            inherit [_] iter_ty
            method! visit_region _ _ = raise Utils.Found
          end
        in
        try
          visitor#visit_ty () ty;
          false
        with Utils.Found -> true
      in
      let visitor =
        object
          inherit [_] map_statement as super

          method! visit_statement env (st : statement) =
            match st.kind with
            | Call
                ( {
                    func = FnOpRegular { kind = Fun fid; generics };
                    args = [ cond_op; f_op ];
                    _;
                  },
                  dest,
                  on_unwind ) -> (
                match FunDeclId.Map.find_opt fid crate.fun_decls with
                | Some decl when match_name pat decl.item_meta.name -> (
                    match (generics.types, generics.trait_refs, dest.ty) with
                    | [ ret_ty; _f_ty ], fn_once_poly :: _, TAdt opt_out_tref
                      when has_regions ret_ty -> (
                        let fn_once_ref = fn_once_poly.binder_value in
                        let call_once_mid =
                          match
                            TraitDeclId.Map.find_opt
                              fn_once_ref.trait_decl_ref.id crate.trait_decls
                          with
                          | Some tdecl ->
                              TraitMethodId.Map.fold
                                (fun mid (m : trait_method binder) acc ->
                                  if m.binder_value.name = "call_once" then
                                    Some mid
                                  else acc)
                                tdecl.methods None
                          | None -> None
                        in
                        match call_once_mid with
                        | Some call_once_mid ->
                            let span = st.span in
                            let v_none = VariantId.of_int 0 in
                            let v_some = VariantId.of_int 1 in
                            let false_block =
                              {
                                span;
                                block_id = BlockId.zero;
                                statements =
                                  [
                                    mk_st span
                                      (Assign
                                         ( dest,
                                           Aggregate
                                             ( AggregatedAdt
                                                 ( opt_out_tref,
                                                   Some v_none,
                                                   None ),
                                               [] ) ));
                                  ];
                              }
                            in
                            let unit_id = fresh_local unit_ty in
                            let unit_p =
                              { kind = PlaceLocal unit_id; ty = unit_ty }
                            in
                            let res_id = fresh_local ret_ty in
                            let res_p =
                              { kind = PlaceLocal res_id; ty = ret_ty }
                            in
                            let call_once =
                              {
                                func =
                                  FnOpRegular
                                    {
                                      kind =
                                        TraitMethod (fn_once_ref, call_once_mid);
                                      generics = empty_generic_args;
                                    };
                                args = [ f_op; Move unit_p ];
                                safety = Inherit;
                              }
                            in
                            let true_block =
                              {
                                span;
                                block_id = BlockId.zero;
                                statements =
                                  [
                                    mk_st span (StorageLive unit_id);
                                    mk_st span
                                      (Assign
                                         ( unit_p,
                                           Aggregate
                                             ( AggregatedAdt
                                                 (unit_tref, None, None),
                                               [] ) ));
                                    mk_st span (StorageLive res_id);
                                    mk_st span
                                      (Call (call_once, res_p, on_unwind));
                                    mk_st span
                                      (Assign
                                         ( dest,
                                           Aggregate
                                             ( AggregatedAdt
                                                 ( opt_out_tref,
                                                   Some v_some,
                                                   None ),
                                               [ Move res_p ] ) ));
                                    mk_st span (StorageDead res_id);
                                    mk_st span (StorageDead unit_id);
                                  ];
                              }
                            in
                            let switch_data =
                              {
                                scrutinee = SwitchValue cond_op;
                                branches =
                                  [
                                    ( { kind = CBool false; ty = TScalar TBool },
                                      BranchId.of_int 0 );
                                    ( { kind = CBool true; ty = TScalar TBool },
                                      BranchId.of_int 1 );
                                  ];
                                fallback = None;
                              }
                            in
                            {
                              st with
                              kind =
                                Switch (switch_data, [ false_block; true_block ]);
                            }
                        | None -> super#visit_statement env st)
                    | _ -> super#visit_statement env st)
                | _ -> super#visit_statement env st)
            | _ -> super#visit_statement env st
        end
      in
      let new_body = visitor#visit_block () body.body in
      let body =
        {
          body with
          locals = { body.locals with locals = List.rev !locals_rev };
          body = new_body;
        }
      in
      { f with body = StructuredBody body }
  | _ -> f

(** Replace [Break k] (for [k >= 1]) with the enclosing loop's exit sequence
    when that exit sequence terminates with [Return] or [Panic] and contains no
    [Break]/[Continue]. This turns outer-loop breaks generated by Charon's
    control-flow reconstruction for sequential [for] loops with [?] into
    [Return] statements that [update_loops] can then eliminate. *)
let eliminate_outer_breaks (_crate : crate) (f : fun_decl) : fun_decl =
  let has_break_or_continue (stl : statement list) : bool =
    let found = ref false in
    let v =
      object
        inherit [_] iter_statement
        method! visit_Break _ _ = found := true
        method! visit_Continue _ _ = found := true
      end
    in
    List.iter (v#visit_statement ()) stl;
    !found
  in
  let rec truncate_at_terminator (stl : statement list) : statement list option
      =
    match stl with
    | [] -> None
    | st :: rest -> (
        match st.kind with
        | Return | Panic _ | UnwindTerminate | UndefinedBehavior -> Some [ st ]
        | _ -> (
            match truncate_at_terminator rest with
            | Some tl -> Some (st :: tl)
            | None -> None))
  in
  match f.body with
  | StructuredBody body ->
      let visitor =
        object (self)
          inherit [_] map_statement as super

          method update_block (loop_exits : statement list option list)
              (cont : statement list) (b : block) : block =
            let rec go (stl : statement list) : statement list =
              match stl with
              | [] -> []
              | st :: rest -> (
                  match st.kind with
                  | Break k when k >= 1 -> (
                      match List.nth_opt loop_exits k with
                      | Some (Some exit_stl) -> exit_stl
                      | _ -> st :: go rest)
                  | Loop inner ->
                      let exit_opt =
                        match truncate_at_terminator (rest @ cont) with
                        | Some exit_stl
                          when not (has_break_or_continue exit_stl) ->
                            Some exit_stl
                        | _ -> None
                      in
                      let inner =
                        self#update_block (exit_opt :: loop_exits) [] inner
                      in
                      { st with kind = Loop inner } :: go rest
                  | Switch (data, branches) ->
                      let branches =
                        List.map
                          (self#update_block loop_exits (rest @ cont))
                          branches
                      in
                      { st with kind = Switch (data, branches) } :: go rest
                  | _ ->
                      super#visit_statement (loop_exits, rest @ cont) st
                      :: go rest)
            in
            { b with statements = go b.statements }
        end
      in
      let body = { body with body = visitor#update_block [] [] body.body } in
      { f with body = StructuredBody body }
  | _ -> f

(** For closures capturing a shared reference by shared reference (e.g.
    [&'outer &'inner [T]]) and returning a shared reference [&'out U] where both
    [('outer : 'out)] and [('inner : 'out)] appear in [regions_outlives], drop
    the spurious [('outer : 'out)] constraint. Because [&'inner [T]] is [Copy],
    the returned borrow only depends on ['inner]; keeping [('outer : 'out)]
    causes Aeneas to end ['out] as soon as the temporary closure capture ends.
*)
let prune_spurious_closure_outer_ref_outlives (crate : crate) : crate =
  let outer_regions_of_closure (tdecl : type_decl) : (region * region) list =
    match tdecl.kind with
    | Struct fields ->
        List.filter_map
          (fun (fld : field) ->
            match fld.field_ty with
            | TRef (r_outer, TRef (r_inner, _, RShared), RShared)
              when r_outer <> r_inner -> Some (r_outer, r_inner)
            | TRef (r_inner, TSlice _, RShared) ->
                (* Edition 2024 captures [digests: &'a [D]] directly as [&'a [D]]. *)
                Some (r_inner, r_inner)
            | _ -> None)
          fields
    | _ -> []
  in
  let update_outlives (pairs : (region * region) list)
      (outlives : (region * region) region_binder list) :
      (region * region) region_binder list =
    let has_outlives r1 r2 =
      List.exists
        (fun (ob : (region * region) region_binder) ->
          ob.binder_value = (r1, r2))
        outlives
    in
    let filtered =
      List.filter
        (fun (ob : (region * region) region_binder) ->
          let r1, r2 = ob.binder_value in
          not
            (List.exists
               (fun (_, r_inner) ->
                 r1 <> r_inner && r2 <> r1 && has_outlives r_inner r2)
               pairs))
        outlives
    in
    (* Also tie any output region [r_out] with [('inner : 'out)] to ['inner]
       by adding [('out : 'inner)] so they share one region group. *)
    let extra =
      List.concat_map
        (fun (ob : (region * region) region_binder) ->
          let r1, r2 = ob.binder_value in
          if
            List.exists (fun (_, r_inner) -> r1 = r_inner) pairs
            && r1 <> r2
            && (not (List.exists (fun (r_outer, _) -> r2 = r_outer) pairs))
            && not (has_outlives r2 r1)
          then [ { ob with binder_value = (r2, r1) } ]
          else [])
        filtered
    in
    filtered @ extra
  in
  let closure_pairs : (region * region) list TypeDeclId.Map.t =
    TypeDeclId.Map.fold
      (fun id (tdecl : type_decl) acc ->
        match tdecl.src with
        | ClosureType _ ->
            let pairs = outer_regions_of_closure tdecl in
            if pairs <> [] then TypeDeclId.Map.add id pairs acc else acc
        | _ -> acc)
      crate.type_decls TypeDeclId.Map.empty
  in
  if TypeDeclId.Map.is_empty closure_pairs then crate
  else
    let type_decls =
      TypeDeclId.Map.mapi
        (fun id (tdecl : type_decl) ->
          match TypeDeclId.Map.find_opt id closure_pairs with
          | Some pairs ->
              {
                tdecl with
                generics =
                  {
                    tdecl.generics with
                    outlives = update_outlives pairs tdecl.generics.outlives;
                  };
              }
          | None -> tdecl)
        crate.type_decls
    in
    let fun_decls =
      FunDeclId.Map.map
        (fun (f : fun_decl) ->
          match f.signature.inputs with
          | TAdt tref :: _ -> (
              match TypeDeclId.Map.find_opt tref.id closure_pairs with
              | Some _
                when match
                       (TypeDeclId.Map.find tref.id crate.type_decls).src
                     with
                     | ClosureType info -> info.kind <> FnOnce
                     | _ -> false ->
                  (* The body of the closure is in [call] or [call_mut], which
                     keep the constraints, and this function calls it: it needs
                     the same constraints *)
                  f
              | Some _
                when match f.signature.output with
                     | TRef (_, _, RShared) -> false
                     | _ -> true ->
                  (* The output may hold several of the captured references *)
                  f
              | Some pairs ->
                  (* Substitute closure decl's region vars with tref's regions *)
                  let tdecl = TypeDeclId.Map.find tref.id crate.type_decls in
                  let subst_r r =
                    match r with
                    | RVar (Free rid) -> (
                        let idx = RegionId.to_int rid in
                        match List.nth_opt tref.generics.regions idx with
                        | Some r' -> r'
                        | None -> r)
                    | _ -> r
                  in
                  let pairs =
                    List.map (fun (a, b) -> (subst_r a, subst_r b)) pairs
                  in
                  ignore tdecl;
                  {
                    f with
                    generics =
                      {
                        f.generics with
                        outlives = update_outlives pairs f.generics.outlives;
                      };
                  }
              | None -> f)
          | _ -> f)
        crate.fun_decls
    in
    { crate with type_decls; fun_decls }

(** Let the temporaries of a large body share their storage.

    The interpreter keeps a binding for every local, and rebuilds the
    environment at every step, so that its cost is the product of the number of
    statements and of the number of locals. Unrolled code (for instance the
    seven rounds of a vectorized hash function) has thousands of temporaries,
    each of which lives for a few statements.

    This is a linear-scan register allocation: a temporary whose only
    [StorageLive] and only [StorageDead] are in the same block, in this order,
    takes the place of a dead temporary of the same type. Charon ends the
    references that it introduces for the array accesses at the end of the body:
    as a reference has no destructor, we end it after its last use instead. We
    only do this in the bodies which have many locals, to leave the other
    translations unchanged. *)
let share_temporaries (_ : crate) (f : fun_decl) : fun_decl =
  let threshold = 500 in
  match f.body with
  | StructuredBody body when List.length body.locals.locals > threshold ->
      let lives = Hashtbl.create 1000 in
      let deads = Hashtbl.create 1000 in
      let count tbl id =
        Hashtbl.replace tbl id
          (1 + Option.value ~default:0 (Hashtbl.find_opt tbl id))
      in
      let counter =
        object
          inherit [_] iter_statement
          method! visit_StorageLive _ id = count lives id
          method! visit_StorageDead _ id = count deads id
        end
      in
      counter#visit_block () body.body;
      let locals = Hashtbl.create 1000 in
      List.iteri
        (fun i (l : local) ->
          if
            i > body.locals.arg_count && l.name = None && l.drop_flag_for = None
          then Hashtbl.add locals l.index l.local_ty)
        body.locals.locals;
      let once id =
        Hashtbl.mem locals id
        && Hashtbl.find_opt lives id = Some 1
        && Hashtbl.find_opt deads id = Some 1
      in
      (* The storage of every temporary, and the dead storage of every type *)
      let storage = Hashtbl.create 1000 in
      let free = Hashtbl.create 100 in
      let visitor =
        object (self)
          inherit [_] map_statement as super

          method! visit_local_id _ id =
            Option.value ~default:id (Hashtbl.find_opt storage id)

          method! visit_block env b =
            let dead_here = Hashtbl.create 100 in
            List.iter
              (fun (st : statement) ->
                match st.kind with
                | StorageDead id -> Hashtbl.replace dead_here id ()
                | _ -> ())
              b.statements;
            (* Move the ends of the references after their last uses *)
            let last_use = Hashtbl.create 100 in
            List.iteri
              (fun i (st : statement) ->
                match st.kind with
                | StorageDead _ -> ()
                | _ ->
                    let uses =
                      object
                        inherit [_] iter_statement

                        method! visit_local_id _ id =
                          Hashtbl.replace last_use id i
                      end
                    in
                    uses#visit_statement () st)
              b.statements;
            let ended = Hashtbl.create 100 in
            let movable id =
              once id && Hashtbl.mem last_use id
              &&
              match Hashtbl.find locals id with
              | TRef _ -> true
              | _ -> false
            in
            List.iter
              (fun (st : statement) ->
                match st.kind with
                | StorageDead id when movable id ->
                    Hashtbl.add ended (Hashtbl.find last_use id) st
                | _ -> ())
              b.statements;
            let statements =
              List.concat
                (List.mapi
                   (fun i (st : statement) ->
                     match st.kind with
                     | StorageDead id when movable id -> []
                     | _ -> st :: Hashtbl.find_all ended i)
                   b.statements)
            in
            let update (st : statement) =
              match st.kind with
              | StorageLive id when once id && Hashtbl.mem dead_here id ->
                  let ty = Hashtbl.find locals id in
                  (match Hashtbl.find_opt free ty with
                  | Some (id' :: ids) ->
                      Hashtbl.replace free ty ids;
                      Hashtbl.replace storage id id'
                  | _ -> Hashtbl.replace storage id id);
                  self#visit_statement env st
              | StorageDead id when Hashtbl.mem storage id ->
                  let st = self#visit_statement env st in
                  let ty = Hashtbl.find locals id in
                  let ids =
                    Option.value ~default:[] (Hashtbl.find_opt free ty)
                  in
                  Hashtbl.replace free ty (Hashtbl.find storage id :: ids);
                  st
              | _ -> super#visit_statement env st
            in
            { b with statements = List.map update statements }
        end
      in
      let block = visitor#visit_block () body.body in
      let is_used (l : local) =
        match Hashtbl.find_opt storage l.index with
        | Some id -> id = l.index
        | None -> true
      in
      (* Number the locals without gaps: the passes which introduce locals take
         the number of locals as the next free index *)
      let renumbering = Hashtbl.create 1000 in
      let locals =
        List.mapi
          (fun i (l : local) ->
            let index = LocalId.of_int i in
            Hashtbl.add renumbering l.index index;
            { l with index })
          (List.filter is_used body.locals.locals)
      in
      let renumber =
        object
          inherit [_] map_statement
          method! visit_local_id _ id = Hashtbl.find renumbering id
        end
      in
      let block = renumber#visit_block () block in
      let locals = { body.locals with locals } in
      { f with body = StructuredBody { body with locals; body = block } }
  | _ -> f

let apply_passes (crate : crate) : crate =
  let crate = prune_spurious_closure_outer_ref_outlives crate in
  let crate = erase_phantom_data_args crate in
  let crate = erase_fn_item_regions crate in
  (* Passes that apply to the whole crate *)
  let crate = update_array_default crate in
  let crate = anon_consts_to_calls crate in
  (* Passes that apply to individual function bodies *)
  let function_passes =
    [
      ("fix_closure_lifetimes", fix_closure_lifetimes);
      ("fix_closure_signature_regions", fix_closure_signature_regions);
      ("fix_anon_const_initializers", fix_anon_const_initializers);
      ("erase_body_regions", erase_body_regions);
      ("expand_drops", expand_drops);
      ("lower_slice_ptr_metadata", lower_slice_ptr_metadata);
      ("lower_option_as_deref_mut", lower_option_as_deref_mut);
      ("lower_bool_then", lower_bool_then);
      ("remove_unreachable", remove_unreachable);
      ("share_temporaries", share_temporaries);
      ("eliminate_outer_breaks", eliminate_outer_breaks);
      ("update_loop", update_loops);
      ("kill_dead_temporaries_around_loops", kill_dead_temporaries_around_loops);
      ("reborrow_at_end_of_iterations", reborrow_at_end_of_iterations);
      ("push_storage_dead_into_breaks", push_storage_dead_into_breaks);
      ("remove_useless_joins", remove_useless_joins);
      ( "remove_shallow_borrows_storage_live_dead",
        remove_shallow_borrows_storage_live_dead );
      ("simplify_panics", simplify_panics);
      ("decompose_global_accesses", decompose_global_accesses);
      ("refresh_statement_ids", refresh_statement_ids);
    ]
  in
  (* Attempt to apply a pass: if it fails we replace the body by [None] *)
  let apply_function_pass (pass_name : string)
      (pass : crate -> fun_decl -> fun_decl) (f : fun_decl) =
    try
      let f = pass crate f in
      [%ltrace
        let env = Print.crate_to_fmt_env crate in
        "After applying [" ^ pass_name ^ "]:\n"
        ^ Print.fun_decl_to_string env "" " " f];
      f
    with CFailure e ->
      (* The error was already registered, we don't need to register it twice.
         However, we replace the body of the function, and save an error to
         report to the user the fact that we will ignore the function body *)
      let fmt = Print.crate_to_fmt_env crate in
      let name = Print.name_to_string fmt f.item_meta.name in
      [%save_error] f.item_meta.span
        ("Ignoring the body of '" ^ name ^ "' because of previous error");
      let msg =
        Errors.format_error_message_with_file_line e.file e.line e.span e.msg
      in
      { f with body = ErrorBody { span = f.item_meta.span; msg } }
  in
  let fun_decls : fun_decl FunDeclId.Map.t =
    let num_decls = FunDeclId.Map.cardinal crate.fun_decls in
    ProgressBar.with_reporter num_decls "Applied prepasses: " (fun report ->
        FunDeclId.Map.map
          (fun f ->
            [%ltrace
              let env = Print.crate_to_fmt_env crate in
              "Before applying the prepasses:\n"
              ^ Print.fun_decl_to_string env "" " " f];
            let f : fun_decl =
              List.fold_left
                (fun f (name, pass) -> apply_function_pass name pass f)
                f function_passes
            in
            report 1;
            f)
          crate.fun_decls)
  in
  let crate = { crate with fun_decls } in
  let crate = detach_called_drop_glue crate in
  let crate = strip_unnecessary_target_suffixes crate in
  let crate = filter_eq_assert_fields_method crate in
  let crate = filter_marker_traits crate in
  let crate = filter_type_aliases crate in
  let crate = HaxLateSkipFilterPrePass.run crate in
  let crate = remove_vtables crate in
  let crate = rename_type_vars crate in
  let crate = simplify_trait_calls crate in
  [%ltrace "After pre-passes:\n" ^ Print.crate_to_string crate ^ "\n"];
  crate
