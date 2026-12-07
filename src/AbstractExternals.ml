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
        hash : U32 -> Result U32

      def combine (ext : Externals) (x y : U32) : Result U32 := do
        let i <- ext.hash x
        ...
    ]}

    The fields have the types we would give to the axioms: they live in the
    [Result] monad, and the backward functions are merged with the forward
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
  funs : FieldId.id FunDeclId.Map.t;
      (** The abstracted functions, with the field which holds them *)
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
  (match d.src with
  | NormalFun | InherentImplFun _ -> ()
  | _ ->
      [%craise] span
        ("-abstract-externals: the function '" ^ name ()
       ^ "' is not a top-level function or an inherent method: only those can \
          be abstracted for now"));
  let g = d.generics in
  if g.types <> [] || g.const_generics <> [] || g.trait_clauses <> [] then
    [%craise] span
      ("-abstract-externals: the function '" ^ name ()
     ^ "' is generic: only functions without type parameters, const generics \
        or trait clauses can be abstracted for now")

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
        {
          attributes = [];
          inline = None;
          rename = None;
          public = true;
          exported = true;
        }
      in
      let item_meta : item_meta =
        {
          first.item_meta with
          name;
          source_text = None;
          attr_info;
          is_local = true;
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
          monomorphic_layouts = [];
          ptr_metadata = NoMetadata;
          marker_traits = None;
        }
      in
      (* Insert the declaration group after the last group which declares a
         type used in the signatures of the abstracted functions *)
      let used_types = ref TypeDeclId.TreeSet.empty in
      let visitor =
        object
          inherit [_] iter_fun_sig

          method! visit_type_decl_id _ id =
            used_types := TypeDeclId.TreeSet.add id !used_types
        end
      in
      List.iter
        (fun (d : fun_decl) -> visitor#visit_fun_sig () d.signature)
        funs;
      let declarations = Option.get crate.declarations in
      let group_declares_used_type (g : declaration_group) : bool =
        match g with
        | TypeGroup (NonRecGroup id) -> TypeDeclId.TreeSet.mem id !used_types
        | TypeGroup (RecGroup ids) ->
            List.exists (fun id -> TypeDeclId.TreeSet.mem id !used_types) ids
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
          (List.mapi
             (fun i (d : fun_decl) -> (d.def_id, FieldId.of_int i))
             funs)
      in
      (crate, Some { struct_id; struct_span; funs }))

(** Collect the ids of the functions referenced by an expression *)
let referenced_funs (e : Pure.texpr) : FunDeclId.TreeSet.t =
  let ids = ref FunDeclId.TreeSet.empty in
  let visitor =
    object
      inherit [_] Pure.iter_expr
      method! visit_FunId _ id = ids := FunDeclId.TreeSet.add id !ids
    end
  in
  visitor#visit_texpr () e;
  !ids

(** Collect the ids of the functions referenced by the bodies of a function and
    its auxiliary definitions *)
let translation_referenced_funs (t : pure_fun_translation) : FunDeclId.TreeSet.t
    =
  List.fold_left
    (fun ids (d : Pure.fun_decl) ->
      match d.body with
      | None -> ids
      | Some body -> FunDeclId.TreeSet.union ids (referenced_funs body.body))
    FunDeclId.TreeSet.empty
    ((t.f :: t.loops) @ t.bodies)

(** Update a function definition so that it takes the structure as its first
    input, and update the references to the abstracted functions and to the
    functions which need the structure. *)
let update_fun_decl (info : info) (ext_ty : Pure.ty)
    (closure : FunDeclId.TreeSet.t) (d : Pure.fun_decl) : Pure.fun_decl =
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
              when FunDeclId.TreeSet.mem fid closure ->
                (* Pass the structure *)
                let f : Pure.texpr = { e = e.e; ty = TArrow (ext_ty, e.ty) } in
                [%add_loc] PureUtils.mk_app span f ext_e
            | Qualif { id = FunOrOp (Fun (FromLlbc (FunId fid, lp))); _ }
              when FunDeclId.Map.mem fid info.funs ->
                [%sanity_check] span (lp = None);
                (* Project the field *)
                let field_id = FunDeclId.Map.find fid info.funs in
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

    Return the updated type and function definitions, as well as the set of
    abstracted functions (which must not be extracted). *)
let apply (trans_ctx : trans_ctx) (info : info)
    (type_decls : Pure.type_decl list) (fun_decls : pure_fun_translation list)
    (trait_impls : Pure.trait_impl list) :
    Pure.type_decl list * pure_fun_translation list * FunDeclId.TreeSet.t =
  let span = info.struct_span in
  let name_of (d : Pure.fun_decl) = name_to_string trans_ctx d.item_meta.name in
  let translations =
    FunDeclId.Map.of_list
      (List.map (fun (t : pure_fun_translation) -> (t.f.def_id, t)) fun_decls)
  in
  (* Compute the field types *)
  let field_ty fid =
    match FunDeclId.Map.find_opt fid translations with
    | None ->
        let d = FunDeclId.Map.find fid trans_ctx.fun_ctx.fun_decls in
        [%craise] d.item_meta.span
          ("-abstract-externals: could not translate the signature of '"
          ^ name_to_string trans_ctx d.item_meta.name
          ^ "'")
    | Some t ->
        let sg = t.f.signature in
        if sg.generics <> PureUtils.empty_generic_params then
          [%craise] t.f.item_meta.span
            ("-abstract-externals: the function '" ^ name_of t.f
           ^ "' is generic");
        PureUtils.mk_arrows sg.inputs sg.output
  in
  let field_tys =
    FieldId.Map.of_list
      (List.map
         (fun (fid, field_id) -> (field_id, field_ty fid))
         (FunDeclId.Map.bindings info.funs))
  in
  let type_decls =
    List.map
      (fun (d : Pure.type_decl) ->
        if d.def_id <> info.struct_id then d
        else
          match d.kind with
          | Struct fields ->
              let fields =
                List.mapi
                  (fun i (f : Pure.field) ->
                    {
                      f with
                      field_ty = FieldId.Map.find (FieldId.of_int i) field_tys;
                    })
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
  let rec compute (needs : FunDeclId.TreeSet.t) : FunDeclId.TreeSet.t =
    let needs' =
      FunDeclId.Map.fold
        (fun fid refs needs ->
          if
            (not (FunDeclId.TreeSet.mem fid needs))
            && not (FunDeclId.TreeSet.disjoint refs needs)
          then FunDeclId.TreeSet.add fid needs
          else needs)
        references needs
    in
    if FunDeclId.TreeSet.equal needs needs' then needs else compute needs'
  in
  let selected = FunDeclId.TreeSet.of_list (FunDeclId.Map.keys info.funs) in
  let closure = FunDeclId.TreeSet.diff (compute selected) selected in
  [%ltrace
    "- closure:\n"
    ^ String.concat "\n"
        (List.map
           (fun fid -> name_of (FunDeclId.Map.find fid translations).f)
           (FunDeclId.TreeSet.elements closure))];
  (* Check that we support all the functions in the closure *)
  FunDeclId.TreeSet.iter
    (fun fid ->
      let d = (FunDeclId.Map.find fid translations).f in
      let span = d.item_meta.span in
      if d.is_global_decl_body then
        [%craise] span
          ("-abstract-externals: the initializer of a global uses an \
            abstracted function, which is not supported for now (definition: '"
         ^ name_of d ^ "')");
      match d.src with
      | NormalFun | InherentImplFun _ -> ()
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
          if FunDeclId.TreeSet.mem m.binder_value.fun_id closure then
            [%craise] impl.item_meta.span
              ("-abstract-externals: the trait implementation '"
              ^ name_to_string trans_ctx impl.item_meta.name
              ^ "' has a method which uses an abstracted function, which is \
                 not supported for now"))
        impl.methods)
    trait_impls;
  (* Update the definitions *)
  let update = update_fun_decl info ext_ty closure in
  let fun_decls =
    List.filter_map
      (fun (t : pure_fun_translation) ->
        if FunDeclId.TreeSet.mem t.f.def_id selected then None
        else if FunDeclId.TreeSet.mem t.f.def_id closure then
          Some
            {
              f = update t.f;
              loops = List.map update t.loops;
              bodies = List.map update t.bodies;
            }
        else Some t)
      fun_decls
  in
  (type_decls, fun_decls, closure)

(** Remove the abstracted functions from the crate and the translation context,
    so that we don't extract them, and check that the definitions which take the
    structure as input are extracted after it. *)
let hide_abstracted_funs (trans_ctx : trans_ctx) (info : info)
    (closure : FunDeclId.TreeSet.t) : trans_ctx =
  let crate = trans_ctx.crate in
  let is_abstracted id = FunDeclId.Map.mem id info.funs in
  let declarations =
    List.filter
      (fun (g : declaration_group) ->
        match g with
        | FunGroup (NonRecGroup id) -> not (is_abstracted id)
        | _ -> true)
      (Option.get crate.declarations)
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
               if FunDeclId.TreeSet.mem id closure then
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
