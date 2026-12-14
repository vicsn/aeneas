(** Abstract external functions.

    With [-abstract-externals PATTERN], the opaque functions whose names match
    [PATTERN] are not extracted as axioms. Instead, they become the fields of a
    generated structure (an explicit dictionary, like the instances we generate
    for traits), and every definition which uses them, directly or transitively,
    takes this structure as its first explicit parameter.

    For instance, given:
    {[
      fn hash(x: u32) -> u32; // opaque
      fn combine(x: u32, y: u32) -> u32 { hash(x) ^ hash(y) }
    ]}
    we generate:
    {[
      structure Externals where
        hash : U32 -> RustM U32

      def combine (ext : Externals) (x y : U32) : RustM U32 := do
        let i <- ext.hash x
        ...
    ]}

    A generic function gets one field per instantiation used by the extracted
    definitions: the field holds the function at these generic arguments. The
    field is named after the function if there is a single instantiation, and is
    suffixed with [_0], [_1]... (in the order of the generic arguments)
    otherwise. The generic arguments of a call must be closed: they can't refer
    to the type parameters, const generics or trait clauses of the caller. The
    fields of two instantiations are independent, which is weaker than what Rust
    guarantees (one function for every instantiation), hence sound.

    The fields have the types we would give to the axioms: they live in the
    [RustM] monad, and the backward functions are merged with the forward
    function, so a proof can't rely on an external never failing. Abstracting an
    external is only meaningful if the Rust function is a deterministic function
    of its visible arguments: it must not read hidden state (random numbers,
    [Cell], atomics, metrics, I/O...).

    We implement this in two steps:
    - {!prepare_crate} works on the LLBC crate before the translation: it
      selects the functions and inserts a placeholder struct declaration in the
      crate, so that the struct goes through the usual translation and
      extraction pipeline (names, type infos, declaration groups...).
    - {!apply} works on the pure definitions after the micro-passes: it updates
      the types of the struct fields, computes the set of definitions which need
      the structure, and adds the parameter and the arguments. *)

open Types
open LlbcAst
open TranslateCore

let log = Logging.translate_log

(** Information computed by {!prepare_crate} *)
type info = {
  struct_id : TypeDeclId.id;  (** The id of the generated structure *)
  struct_span : Meta.span;
  funs : string FunDeclId.Map.t;
      (** The abstracted functions, with the base name of their fields *)
}

(** A field of the generated structure: an abstracted function at some generic
    arguments (empty if the function is not generic) *)
type field_info = {
  fid : FunDeclId.id;
  generics : Pure.generic_args;
  name : string;
  ty : Pure.ty;
}

let struct_basename = "Externals"
let param_basename = "ext"

(** Compute the field name of an abstracted function from its name: we drop the
    crate name and join the remaining elements with underscores. *)
let field_name_of_fun (crate : crate) (d : fun_decl) : string =
  let mctx = Charon.NameMatcher.ctx_from_crate crate in
  let name = ExtractName.name_to_simple_name mctx d.item_meta.name in
  let name =
    match name with
    | _ :: (_ :: _ as rest) -> rest
    | _ -> name
  in
  String.concat "_" name

(** Check that we support abstracting a function *)
let check_selected_fun (crate : crate) (d : fun_decl) : unit =
  let span = d.item_meta.span in
  let name () =
    Print.name_to_string (Print.crate_to_fmt_env crate) d.item_meta.name
  in
  if LlbcAstUtils.body_is_translatable d.body then
    [%craise] span
      ("-abstract-externals: the function '" ^ name ()
     ^ "' has a body: only opaque functions can be abstracted (use Charon's \
        --opaque option to hide its body)");
  match d.src with
  | NormalFun -> ()
  | _ ->
      [%craise] span
        ("-abstract-externals: the function '" ^ name ()
       ^ "' is not a top-level function or an inherent method: only those can \
          be abstracted for now")

(** Select the functions to abstract, and insert a placeholder declaration for
    the structure in the crate. We update the field types after the translation
    to pure, in {!apply}. *)
let prepare_crate (crate : crate) (patterns : string list) : crate * info option
    =
  if patterns = [] then (crate, None)
  else
    let pats =
      List.map (fun p -> (p, Charon.NameMatcher.parse_pattern p)) patterns
    in
    let funs =
      List.filter
        (fun (d : fun_decl) ->
          List.exists
            (fun (_, pat) -> ExtractName.match_name crate pat d.item_meta.name)
            pats)
        (FunDeclId.Map.values crate.fun_decls)
    in
    (* Warn about the patterns which match nothing *)
    List.iter
      (fun (p, pat) ->
        if
          not
            (List.exists
               (fun (d : fun_decl) ->
                 ExtractName.match_name crate pat d.item_meta.name)
               funs)
        then
          [%warn_opt_span] None
            ("-abstract-externals: the pattern '" ^ p
           ^ "' doesn't match any function"))
      pats;
    if funs = [] then (crate, None)
    else (
      List.iter (check_selected_fun crate) funs;
      let first = List.hd funs in
      let struct_span = first.item_meta.span in
      (* Compute the field names and check that they are unique *)
      let names = List.map (field_name_of_fun crate) funs in
      let _ =
        List.fold_left
          (fun set n ->
            if Collections.StringSet.mem n set then
              [%craise] struct_span
                ("-abstract-externals: two abstracted functions map to the \
                  field name '" ^ n ^ "'");
            Collections.StringSet.add n set)
          Collections.StringSet.empty names
      in
      (* Create the declaration *)
      let struct_id =
        TypeDeclId.of_int
          (List.fold_left
             (fun m id -> max m (TypeDeclId.to_int id + 1))
             0
             (TypeDeclId.Map.keys crate.type_decls))
      in
      (* The structure belongs to the crate we extract, even if some of the
         abstracted functions come from other crates *)
      let name =
        [
          PeIdent (crate.name, Disambiguator.zero);
          PeIdent (struct_basename, Disambiguator.zero);
        ]
      in
      (* Check that there isn't already a type with this name *)
      TypeDeclId.Map.iter
        (fun _ (d : type_decl) ->
          if d.item_meta.name = name then
            [%craise] d.item_meta.span
              ("-abstract-externals: the crate already defines a type named '"
             ^ struct_basename ^ "'"))
        crate.type_decls;
      let attr_info : Meta.attr_info =
        { attributes = []; inline = None; rename = None; public = true }
      in
      let item_meta : item_meta =
        {
          first.item_meta with
          name;
          source_text = None;
          attr_info;
          is_local = true;
          started_from = true;
          is_extern = false;
          opacity = Transparent;
          lang_item = None;
          diagnostic_item = None;
          has_errors = false;
        }
      in
      let fields =
        List.map2
          (fun (d : fun_decl) n : field ->
            {
              span = d.item_meta.span;
              attr_info;
              field_name = n;
              is_positional = false;
              field_ty = TypesUtils.mk_unit_ty;
            })
          funs names
      in
      let decl : type_decl =
        {
          def_id = struct_id;
          item_meta;
          generics = TypesUtils.empty_generic_params;
          src = NormalType;
          kind = Struct fields;
          layout = [];
          ptr_metadata = NoMetadata;
          marker_traits = None;
        }
      in
      (* Insert the declaration group after the last group which declares a
         type used in the signatures of the abstracted functions *)
      let used_types = ref TypeDeclId.Set.empty in
      let visitor =
        object
          inherit [_] iter_fun_sig

          method! visit_type_decl_id _ id =
            used_types := TypeDeclId.Set.add id !used_types
        end
      in
      List.iter
        (fun (d : fun_decl) -> visitor#visit_fun_sig () d.signature)
        funs;
      let declarations = Option.get crate.declarations in
      let group_declares_used_type (g : declaration_group) : bool =
        match g with
        | TypeGroup (NonRecGroup id) -> TypeDeclId.Set.mem id !used_types
        | TypeGroup (RecGroup ids) ->
            List.exists (fun id -> TypeDeclId.Set.mem id !used_types) ids
        | _ -> false
      in
      let last_index =
        List.fold_left
          (fun (i, last) g ->
            (i + 1, if group_declares_used_type g then i else last))
          (0, -1) declarations
        |> snd
      in
      let declarations =
        let rec insert i gl =
          if i = 0 then TypeGroup (NonRecGroup struct_id) :: gl
          else
            match gl with
            | g :: gl -> g :: insert (i - 1) gl
            | [] -> [ TypeGroup (NonRecGroup struct_id) ]
        in
        insert (last_index + 1) declarations
      in
      let crate =
        {
          crate with
          type_decls =
            TypeDeclId.Map.of_list
              ((struct_id, decl) :: TypeDeclId.Map.bindings crate.type_decls);
          declarations = Some declarations;
        }
      in
      let funs =
        FunDeclId.Map.of_list
          (List.map2 (fun (d : fun_decl) n -> (d.def_id, n)) funs names)
      in
      (crate, Some { struct_id; struct_span; funs }))

(** Collect the ids of the functions referenced by an expression *)
let referenced_funs (e : Pure.texpr) : FunDeclId.Set.t =
  let ids = ref FunDeclId.Set.empty in
  let visitor =
    object
      inherit [_] Pure.iter_expr
      method! visit_FunId _ id = ids := FunDeclId.Set.add id !ids
    end
  in
  visitor#visit_texpr () e;
  !ids

(** Check that generic arguments, or a type, are closed: they don't refer to
    type variables, const generic variables or trait clauses. *)
let closed_visitor () =
  object
    inherit [_] Pure.iter_expr
    method! visit_TVar _ _ = raise Exit
    method! visit_CgVar _ _ = raise Exit
    method! visit_Clause _ _ = raise Exit
    method! visit_Self _ = raise Exit
    method! visit_TError _ = raise Exit
  end

let generic_args_are_closed (g : Pure.generic_args) : bool =
  try
    (closed_visitor ())#visit_generic_args () g;
    true
  with Exit -> false

let ty_is_closed (ty : Pure.ty) : bool =
  try
    (closed_visitor ())#visit_ty () ty;
    true
  with Exit -> false

(** Collect the calls to the abstracted functions in an expression: the
    function, its generic arguments and the type of the function at these
    arguments *)
let referenced_instances (info : info) (e : Pure.texpr) :
    (FunDeclId.id * Pure.generic_args * Pure.ty) list =
  let insts = ref [] in
  let visitor =
    object
      inherit [_] Pure.iter_expr as super

      method! visit_texpr env (e : Pure.texpr) =
        match e.e with
        | Qualif { id = FunOrOp (Fun (FromLlbc (FunId fid, _))); generics }
          when FunDeclId.Map.mem fid info.funs ->
            insts := (fid, generics, e.ty) :: !insts
        | _ -> super#visit_texpr env e
    end
  in
  visitor#visit_texpr () e;
  !insts

(** Collect the ids of the functions referenced by the bodies of a function and
    its auxiliary definitions *)
let translation_referenced_funs (t : pure_fun_translation) : FunDeclId.Set.t =
  List.fold_left
    (fun ids (d : Pure.fun_decl) ->
      match d.body with
      | None -> ids
      | Some body -> FunDeclId.Set.union ids (referenced_funs body.body))
    FunDeclId.Set.empty
    ((t.f :: t.loops) @ t.bodies)

(** Update a function definition so that it takes the structure as its first
    input, and update the references to the abstracted functions and to the
    functions which need the structure. *)
let update_fun_decl (info : info) (fields : field_info list) (ext_ty : Pure.ty)
    (closure : FunDeclId.Set.t) (d : Pure.fun_decl) : Pure.fun_decl =
  let span = d.item_meta.span in
  match d.body with
  | None ->
      [%craise] span
        "-abstract-externals: internal error: expected a definition with a body"
  | Some body ->
      (* The bodies are closed: we open the binder of the inputs, add the new
         input, then close the binder again *)
      let _, fresh_fvar_id = Pure.FVarId.fresh_stateful_generator () in
      let _, inputs, body_e =
        PureUtils.open_binders fresh_fvar_id span body.inputs body.body
      in
      let ext : Pure.fvar =
        { id = fresh_fvar_id (); basename = Some param_basename; ty = ext_ty }
      in
      let ext_e = PureUtils.mk_texpr_from_fvar ext in
      let visitor =
        object
          inherit [_] Pure.map_expr as super

          method! visit_texpr env (e : Pure.texpr) =
            match e.e with
            | Qualif { id = FunOrOp (Fun (FromLlbc (FunId fid, _))); _ }
              when FunDeclId.Set.mem fid closure ->
                (* Pass the structure *)
                let f : Pure.texpr = { e = e.e; ty = TArrow (ext_ty, e.ty) } in
                [%add_loc] PureUtils.mk_app span f ext_e
            | Qualif { id = FunOrOp (Fun (FromLlbc (FunId fid, lp))); generics }
              when FunDeclId.Map.mem fid info.funs ->
                [%sanity_check] span (lp = None);
                (* Project the field *)
                let field_id =
                  let rec find i (fields : field_info list) =
                    match fields with
                    | [] ->
                        [%craise] span
                          "-abstract-externals: internal error: no field for \
                           an instantiation of an abstracted function"
                    | f :: fields ->
                        if
                          f.fid = fid
                          && Pure.compare_generic_args f.generics generics = 0
                        then FieldId.of_int i
                        else find (i + 1) fields
                  in
                  find 0 fields
                in
                let proj : Pure.qualif =
                  {
                    id = Proj { adt_id = TAdtId info.struct_id; field_id };
                    generics = PureUtils.empty_generic_args;
                  }
                in
                let f : Pure.texpr =
                  { e = Qualif proj; ty = TArrow (ext_ty, e.ty) }
                in
                [%add_loc] PureUtils.mk_app span f ext_e
            | _ -> super#visit_texpr env e
        end
      in
      let body_e = visitor#visit_texpr () body_e in
      let inputs = PureUtils.mk_tpat_from_fvar None ext :: inputs in
      let inputs, body_e = PureUtils.close_binders span inputs body_e in
      let signature =
        { d.signature with inputs = ext_ty :: d.signature.inputs }
      in
      { d with signature; body = Some { inputs; body = body_e } }

(** Apply the transformation to the translated definitions.

    Return the updated type and function definitions, the set of functions which
    take the structure as input, and the types of the fields. *)
let apply (trans_ctx : trans_ctx) (info : info)
    (type_decls : Pure.type_decl list) (fun_decls : pure_fun_translation list)
    (trait_impls : Pure.trait_impl list) :
    Pure.type_decl list
    * pure_fun_translation list
    * FunDeclId.Set.t
    * Pure.ty list =
  let span = info.struct_span in
  let name_of (d : Pure.fun_decl) = name_to_string trans_ctx d.item_meta.name in
  let translations =
    FunDeclId.Map.of_list
      (List.map (fun (t : pure_fun_translation) -> (t.f.def_id, t)) fun_decls)
  in
  (* Collect the instantiations of the abstracted functions, together with
     the name of a definition which uses each of them *)
  let instances =
    List.concat_map
      (fun (t : pure_fun_translation) ->
        List.concat_map
          (fun (d : Pure.fun_decl) ->
            match d.body with
            | None -> []
            | Some body ->
                List.map
                  (fun (fid, generics, ty) -> (fid, generics, ty, d))
                  (referenced_instances info body.body))
          ((t.f :: t.loops) @ t.bodies))
      fun_decls
  in
  (* Compute the fields *)
  let fields_of_fun ((fid, base) : FunDeclId.id * string) : field_info list =
    match FunDeclId.Map.find_opt fid translations with
    | None ->
        let d = FunDeclId.Map.find fid trans_ctx.fun_ctx.fun_decls in
        [%craise] d.item_meta.span
          ("-abstract-externals: could not translate the signature of '"
          ^ name_to_string trans_ctx d.item_meta.name
          ^ "'")
    | Some t ->
        let sg = t.f.signature in
        if sg.generics = PureUtils.empty_generic_params then
          [
            {
              fid;
              generics = PureUtils.empty_generic_args;
              name = base;
              ty = PureUtils.mk_arrows sg.inputs sg.output;
            };
          ]
        else
          (* One field per instantiation *)
          let insts =
            List.filter_map
              (fun (fid', generics, ty, (user : Pure.fun_decl)) ->
                if fid' <> fid then None
                else (
                  if not (generic_args_are_closed generics && ty_is_closed ty)
                  then
                    [%craise] user.item_meta.span
                      ("-abstract-externals: '" ^ name_of user
                     ^ "' calls the generic function '" ^ name_of t.f
                     ^ "' with generic arguments which refer to its own type \
                        parameters, const generics or trait clauses: only \
                        closed instantiations can be abstracted");
                  Some (generics, ty)))
              instances
          in
          let insts =
            List.sort_uniq
              (fun (g0, _) (g1, _) -> Pure.compare_generic_args g0 g1)
              insts
          in
          (* Sanity check: the calls with the same generic arguments have the
             same type *)
          List.iter
            (fun (fid', generics, ty, (user : Pure.fun_decl)) ->
              if fid' = fid then
                let ty' =
                  snd
                    (List.find
                       (fun (g, _) -> Pure.compare_generic_args g generics = 0)
                       insts)
                in
                if Pure.compare_ty ty ty' <> 0 then
                  [%craise] user.item_meta.span
                    ("-abstract-externals: two calls to '" ^ name_of t.f
                   ^ "' with the same generic arguments have different types"))
            instances;
          if insts = [] then
            [%warn_opt_span] (Some t.f.item_meta.span)
              ("-abstract-externals: the generic function '" ^ name_of t.f
             ^ "' is never called: the structure has no field for it");
          let single = List.length insts = 1 in
          List.mapi
            (fun i (generics, ty) ->
              let name =
                if single then base else base ^ "_" ^ string_of_int i
              in
              { fid; generics; name; ty })
            insts
  in
  let fields =
    List.concat_map fields_of_fun (FunDeclId.Map.bindings info.funs)
  in
  (* Check that the field names are unique *)
  let _ =
    List.fold_left
      (fun set (f : field_info) ->
        if Collections.StringSet.mem f.name set then
          [%craise] span
            ("-abstract-externals: two fields of the generated structure are \
              named '" ^ f.name ^ "'");
        Collections.StringSet.add f.name set)
      Collections.StringSet.empty fields
  in
  let type_decls =
    List.map
      (fun (d : Pure.type_decl) ->
        if d.def_id <> info.struct_id then d
        else
          match d.kind with
          | Struct (f0 :: _) ->
              let fields =
                List.map
                  (fun (f : field_info) : Pure.field ->
                    { f0 with field_name = Some f.name; field_ty = f.ty })
                  fields
              in
              { d with kind = Struct fields }
          | _ -> [%internal_error] span)
      type_decls
  in
  if
    not
      (List.exists
         (fun (d : Pure.type_decl) -> d.def_id = info.struct_id)
         type_decls)
  then
    [%craise] span
      "-abstract-externals: could not translate the generated structure";
  let ext_ty : Pure.ty =
    TAdt (TAdtId info.struct_id, PureUtils.empty_generic_args)
  in
  (* Compute the set of functions which need the structure: those which
     reference an abstracted function or a function which needs the structure
     (we iterate until we reach a fixed point, which takes care of the
     recursive definitions) *)
  let references = FunDeclId.Map.map translation_referenced_funs translations in
  let rec compute (needs : FunDeclId.Set.t) : FunDeclId.Set.t =
    let needs' =
      FunDeclId.Map.fold
        (fun fid refs needs ->
          if
            (not (FunDeclId.Set.mem fid needs))
            && not (FunDeclId.Set.disjoint refs needs)
          then FunDeclId.Set.add fid needs
          else needs)
        references needs
    in
    if FunDeclId.Set.equal needs needs' then needs else compute needs'
  in
  let selected = FunDeclId.Set.of_list (FunDeclId.Map.keys info.funs) in
  let closure = FunDeclId.Set.diff (compute selected) selected in
  [%ltrace
    "- closure:\n"
    ^ String.concat "\n"
        (List.map
           (fun fid -> name_of (FunDeclId.Map.find fid translations).f)
           (FunDeclId.Set.elements closure))];
  (* Check that we support all the functions in the closure *)
  FunDeclId.Set.iter
    (fun fid ->
      let d = (FunDeclId.Map.find fid translations).f in
      let span = d.item_meta.span in
      if d.is_global_decl_body then
        [%craise] span
          ("-abstract-externals: the initializer of a global uses an \
            abstracted function, which is not supported for now (definition: '"
         ^ name_of d ^ "')");
      match d.src with
      | NormalFun -> ()
      | _ ->
          [%craise] span
            ("-abstract-externals: the function '" ^ name_of d
           ^ "' uses an abstracted function but is not a top-level function or \
              an inherent method, which is not supported for now"))
    closure;
  List.iter
    (fun (impl : Pure.trait_impl) ->
      List.iter
        (fun ((_, _, m) : _ * _ * Pure.fun_decl_ref Pure.binder) ->
          if FunDeclId.Set.mem m.binder_value.fun_id closure then
            [%craise] impl.item_meta.span
              ("-abstract-externals: the trait implementation '"
              ^ name_to_string trans_ctx impl.item_meta.name
              ^ "' has a method which uses an abstracted function, which is \
                 not supported for now"))
        impl.methods)
    trait_impls;
  (* Update the definitions *)
  let update = update_fun_decl info fields ext_ty closure in
  let fun_decls =
    List.filter_map
      (fun (t : pure_fun_translation) ->
        if FunDeclId.Set.mem t.f.def_id selected then None
        else if FunDeclId.Set.mem t.f.def_id closure then
          Some
            {
              f = update t.f;
              loops = List.map update t.loops;
              bodies = List.map update t.bodies;
            }
        else Some t)
      fun_decls
  in
  ( type_decls,
    fun_decls,
    closure,
    List.map (fun (f : field_info) -> f.ty) fields )

(** Remove the abstracted functions from the crate and the translation context,
    so that we don't extract them, and check that the definitions which take the
    structure as input are extracted after it. *)
let hide_abstracted_funs (trans_ctx : trans_ctx) (info : info)
    (closure : FunDeclId.Set.t) (field_tys : Pure.ty list) : trans_ctx =
  let crate = trans_ctx.crate in
  let is_abstracted id = FunDeclId.Map.mem id info.funs in
  let is_struct (g : declaration_group) =
    match g with
    | TypeGroup (NonRecGroup id) -> id = info.struct_id
    | _ -> false
  in
  let declarations =
    List.filter
      (fun (g : declaration_group) ->
        match g with
        | FunGroup (NonRecGroup id) -> not (is_abstracted id)
        | _ -> not (is_struct g))
      (Option.get crate.declarations)
  in
  (* Insert the structure after the last group which declares a type used by
     the fields: the generic arguments of the fields may use types which are
     not in the signatures of the abstracted functions *)
  let declarations =
    let used = ref TypeDeclId.Set.empty in
    let visitor =
      object
        inherit [_] Pure.iter_expr
        method! visit_TAdtId _ id = used := TypeDeclId.Set.add id !used
      end
    in
    List.iter (visitor#visit_ty ()) field_tys;
    let declares_used (g : declaration_group) =
      match g with
      | TypeGroup (NonRecGroup id) -> TypeDeclId.Set.mem id !used
      | TypeGroup (RecGroup ids) ->
          List.exists (fun id -> TypeDeclId.Set.mem id !used) ids
      | _ -> false
    in
    let last =
      snd
        (List.fold_left
           (fun (i, last) g -> (i + 1, if declares_used g then i else last))
           (0, -1) declarations)
    in
    List.concat
      (List.mapi
         (fun i g ->
           if i = last then [ g; TypeGroup (NonRecGroup info.struct_id) ]
           else [ g ])
         declarations)
    |> fun gl ->
    if last < 0 then TypeGroup (NonRecGroup info.struct_id) :: gl else gl
  in
  (* If we extract everything to a single file, the structure must be
     extracted before the functions which use it *)
  (if not !Config.split_files then
     let rec check (gl : declaration_group list) =
       match gl with
       | [] -> ()
       | TypeGroup (NonRecGroup id) :: _ when id = info.struct_id -> ()
       | FunGroup g :: gl ->
           let ids =
             match g with
             | NonRecGroup id -> [ id ]
             | RecGroup ids -> ids
           in
           List.iter
             (fun id ->
               if FunDeclId.Set.mem id closure then
                 let d = FunDeclId.Map.find id crate.fun_decls in
                 [%craise] d.item_meta.span
                   ("-abstract-externals: the function '"
                   ^ name_to_string trans_ctx d.item_meta.name
                   ^ "' is declared before a type used by the abstracted \
                      functions: use -split-files"))
             ids;
           check gl
       | _ :: gl -> check gl
     in
     check declarations);
  let crate = { crate with declarations = Some declarations } in
  let fun_ctx =
    {
      trans_ctx.fun_ctx with
      to_extract =
        FunDeclId.Map.filter
          (fun id _ -> not (is_abstracted id))
          trans_ctx.fun_ctx.to_extract;
    }
  in
  { trans_ctx with crate; fun_ctx }
