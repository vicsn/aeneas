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
    otherwise. The fields of two instantiations are independent, which is weaker
    than what Rust guarantees (one function for every instantiation), hence
    sound. If a call instantiates the function with arguments which refer to the
    type parameters, const generics or trait clauses of the caller (e.g.
    [Builder::<H>::build] called in [fn f<H: Hasher>]), the function instead
    gets a single field which holds it at all its instantiations: the type of
    the field is quantified over the generic parameters of the function, like
    the methods of the structures we generate for traits, and every call applies
    the field to its generic arguments.

    With [-abstract-types PATTERN], the opaque types which match [PATTERN]
    become type parameters of the structure, instead of axiomatized types. Every
    definition which mentions them, directly or through its callees, takes them
    as implicit type parameters. The types must not appear in type declarations,
    traits, globals or other opaque functions.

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
  types : (TypeDeclId.id * string) list;
      (** The abstracted types, with the names of the type parameters, in the
          order of the parameters of the structure *)
}

(** A field of the generated structure: an abstracted function at some generic
    arguments (empty if the function is not generic) *)
type field_info = {
  fid : FunDeclId.id;
  generics : Pure.generic_args;
  name : string;
  ty : Pure.ty;
  generic_sig : Pure.fun_sig option;
      (** [Some sg] if the field holds the function at all its instantiations:
          the type of the field is quantified over the generic parameters of
          [sg] *)
  for_impl : TraitImplId.id option;
      (** [Some impl] if the field holds an abstracted default method at the
          instance of [impl], quantified over the generic parameters of the
          implementation: the instance of [impl] uses the field, which must not
          take the instance itself *)
}

(** The implementation whose instance a call to a default method uses, if any,
    with the generic arguments of the instance *)
let self_impl_of_generics (impls : TraitImplId.Set.t) (g : Pure.generic_args) :
    (TraitImplId.id * Pure.generic_args) option =
  List.find_map
    (fun (tr : Pure.trait_ref) ->
      match tr.trait_id with
      | TraitImpl (id, g) when TraitImplId.Set.mem id impls -> Some (id, g)
      | _ -> None)
    g.trait_refs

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
  | NormalFun | TraitImplFun _ | TraitDefaultFun _ -> ()
  | _ ->
      [%craise] span
        ("-abstract-externals: the function '" ^ name ()
       ^ "' is not a top-level function, an inherent method, a trait method \
          implementation or a default trait method: only those can be \
          abstracted for now")

(** Select the items whose names match one of the patterns, and warn about the
    patterns which match nothing *)
let select_items (option : string) (kind : string) (crate : crate)
    (patterns : string list) (items : 'a list) (name : 'a -> name) : 'a list =
  let pats =
    List.map (fun p -> (p, Charon.NameMatcher.parse_pattern p)) patterns
  in
  let matches pat d = ExtractName.match_name crate pat (name d) in
  List.iter
    (fun (p, pat) ->
      if not (List.exists (matches pat) items) then
        [%warn_opt_span] None
          (option ^ ": the pattern '" ^ p ^ "' doesn't match any " ^ kind))
    pats;
  List.filter (fun d -> List.exists (fun (_, pat) -> matches pat d) pats) items

(** Check that we support abstracting a type *)
let check_selected_type (crate : crate) (d : type_decl) : unit =
  let span = d.item_meta.span in
  let name () =
    Print.name_to_string (Print.crate_to_fmt_env crate) d.item_meta.name
  in
  (match d.kind with
  | Opaque -> ()
  | _ ->
      [%craise] span
        ("-abstract-types: the type '" ^ name ()
       ^ "' has a body: only opaque types can be abstracted (use Charon's \
          --opaque option to hide its body)"));
  if d.generics <> TypesUtils.empty_generic_params then
    [%craise] span
      ("-abstract-types: the type '" ^ name ()
     ^ "' has generic parameters: only types without parameters can be \
        abstracted")

(** Check that the abstracted types only appear in function signatures and
    bodies: the type declarations, traits, globals and opaque functions which
    mention them can't take them as parameters. The abstracted functions take
    them as parameters of the structure, and we check the other functions after
    the translation. *)
let check_type_uses (crate : crate) (types : TypeDeclId.Set.t)
    (funs : FunDeclId.Set.t) : unit =
  let fmt_env = Print.crate_to_fmt_env crate in
  let visitor =
    object
      inherit [_] iter_trait_impl

      method! visit_type_decl_id _ id =
        if TypeDeclId.Set.mem id types then raise Exit
    end
  in
  let mentions visit =
    try
      visit ();
      false
    with Exit -> true
  in
  let error span kind name =
    [%craise] span
      ("-abstract-types: the " ^ kind ^ " '"
      ^ Print.name_to_string fmt_env name
      ^ "' mentions an abstracted type, which is supported only in the \
         signatures and bodies of functions")
  in
  TypeDeclId.Map.iter
    (fun id (d : type_decl) ->
      if
        (not (TypeDeclId.Set.mem id types))
        && mentions (fun () -> visitor#visit_type_decl () d)
      then error d.item_meta.span "type" d.item_meta.name)
    crate.type_decls;
  TraitDeclId.Map.iter
    (fun _ (d : trait_decl) ->
      if mentions (fun () -> visitor#visit_trait_decl () d) then
        error d.item_meta.span "trait" d.item_meta.name)
    crate.trait_decls;
  TraitImplId.Map.iter
    (fun _ (d : trait_impl) ->
      if mentions (fun () -> visitor#visit_trait_impl () d) then
        error d.item_meta.span "trait implementation" d.item_meta.name)
    crate.trait_impls;
  GlobalDeclId.Map.iter
    (fun _ (d : global_decl) ->
      if mentions (fun () -> visitor#visit_global_decl () d) then
        error d.item_meta.span "global" d.item_meta.name)
    crate.global_decls;
  FunDeclId.Map.iter
    (fun id (d : fun_decl) ->
      if
        (not (FunDeclId.Set.mem id funs))
        && (not (LlbcAstUtils.body_is_translatable d.body))
        && mentions (fun () -> visitor#visit_fun_sig () d.signature)
      then error d.item_meta.span "opaque function" d.item_meta.name)
    crate.fun_decls

(** Select the functions to abstract, and insert a placeholder declaration for
    the structure in the crate. We update the field types after the translation
    to pure, in {!apply}. *)
let prepare_crate (crate : crate) (patterns : string list)
    (type_patterns : string list) : crate * info option =
  if patterns = [] && type_patterns = [] then (crate, None)
  else
    let funs =
      select_items "-abstract-externals" "function" crate patterns
        (FunDeclId.Map.values crate.fun_decls) (fun (d : fun_decl) ->
          d.item_meta.name)
    in
    let types =
      select_items "-abstract-types" "type" crate type_patterns
        (TypeDeclId.Map.values crate.type_decls) (fun (d : type_decl) ->
          d.item_meta.name)
    in
    if funs = [] then (
      if types <> [] then
        [%craise] (List.hd types).item_meta.span
          "-abstract-types: the abstracted types are parameters of the \
           structure of the abstracted functions: use -abstract-externals too";
      (crate, None))
    else (
      List.iter (check_selected_fun crate) funs;
      List.iter (check_selected_type crate) types;
      check_type_uses crate
        (TypeDeclId.Set.of_list
           (List.map (fun (d : type_decl) -> d.def_id) types))
        (FunDeclId.Set.of_list (List.map (fun (d : fun_decl) -> d.def_id) funs));
      (* The names of the type parameters *)
      let type_names =
        List.map
          (fun (d : type_decl) ->
            let mctx = Charon.NameMatcher.ctx_from_crate crate in
            match
              List.rev (ExtractName.name_to_simple_name mctx d.item_meta.name)
            with
            | n :: _ -> n
            | [] -> "T")
          types
      in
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
          generics =
            {
              TypesUtils.empty_generic_params with
              types =
                List.mapi
                  (fun i n : type_param ->
                    {
                      index = TypeVarId.of_int i;
                      name = n;
                      variance = Invariant;
                    })
                  type_names;
            };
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
      let types =
        List.map2 (fun (d : type_decl) n -> (d.def_id, n)) types type_names
      in
      (crate, Some { struct_id; struct_span; funs; types }))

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

(** Replace the abstracted types with type variables *)
let subst_types_visitor (info : info) (tvar : int -> Pure.ty) =
  let index =
    TypeDeclId.Map.of_list (List.mapi (fun i (id, _) -> (id, i)) info.types)
  in
  object
    inherit [_] Pure.map_expr as super

    method! visit_TAdt env id generics =
      match id with
      | TAdtId a when TypeDeclId.Map.mem a index ->
          tvar (TypeDeclId.Map.find a index)
      | _ -> super#visit_TAdt env id generics
  end

(** Does a function definition mention an abstracted type? *)
let mentions_types (info : info) (d : Pure.fun_decl) : bool =
  let types = TypeDeclId.Set.of_list (List.map fst info.types) in
  let visitor =
    object
      inherit [_] Pure.iter_expr
      method! visit_TAdtId _ id = if TypeDeclId.Set.mem id types then raise Exit
    end
  in
  try
    List.iter (visitor#visit_ty ()) d.signature.inputs;
    visitor#visit_ty () d.signature.output;
    Option.iter
      (fun (b : Pure.fun_body) -> visitor#visit_texpr () b.body)
      d.body;
    false
  with Exit -> true

(** Update a function definition: if it is in [closure], it takes the structure
    as its first input, and if it is in [typed], it takes the abstracted types
    as its last (implicit) type parameters. We update the references to the
    abstracted functions and to the functions which need the structure or the
    types. *)
let update_fun_decl (info : info) (fields : field_info list)
    (closure : FunDeclId.Set.t) (typed : FunDeclId.Set.t) (d : Pure.fun_decl) :
    Pure.fun_decl =
  let span = d.item_meta.span in
  let needs_ext = FunDeclId.Set.mem d.def_id closure in
  let needs_types = FunDeclId.Set.mem d.def_id typed in
  (* The new type parameters *)
  let sg = d.signature in
  let offset =
    List.fold_left
      (fun m (p : Pure.type_param) -> max m (TypeVarId.to_int p.index + 1))
      0 sg.generics.types
  in
  let new_params =
    if needs_types then
      List.mapi
        (fun i (_, name) : Pure.type_param ->
          { index = TypeVarId.of_int (offset + i); name })
        info.types
    else []
  in
  let type_args =
    List.map (fun (p : Pure.type_param) -> Pure.TVar (Free p.index)) new_params
  in
  let ext_generics = { PureUtils.empty_generic_args with types = type_args } in
  let ext_ty : Pure.ty = TAdt (TAdtId info.struct_id, ext_generics) in
  let subst = subst_types_visitor info (fun i -> List.nth type_args i) in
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
        object (self)
          inherit [_] Pure.map_expr as super
          method! visit_TAdt env id generics = subst#visit_TAdt env id generics

          method! visit_texpr env (e : Pure.texpr) =
            match e.e with
            | Qualif
                { id = FunOrOp (Fun (FromLlbc (FunId fid, _))) as id; generics }
              when FunDeclId.Set.mem fid closure || FunDeclId.Set.mem fid typed
              ->
                let generics = self#visit_generic_args env generics in
                let generics =
                  if FunDeclId.Set.mem fid typed then
                    { generics with types = generics.types @ type_args }
                  else generics
                in
                let ty = self#visit_ty env e.ty in
                if FunDeclId.Set.mem fid closure then
                  (* Pass the structure *)
                  let f : Pure.texpr =
                    { e = Qualif { id; generics }; ty = TArrow (ext_ty, ty) }
                  in
                  [%add_loc] PureUtils.mk_app span f ext_e
                else { e = Qualif { id; generics }; ty }
            | Qualif { id = FunOrOp (Fun (FromLlbc (FunId fid, lp))); generics }
              when FunDeclId.Map.mem fid info.funs ->
                [%sanity_check] span (lp = None);
                (* Project the field *)
                (* A call to a default method at the instance of an
                   implementation which has its own field *)
                let impls_with_field =
                  TraitImplId.Set.of_list
                    (List.filter_map
                       (fun (f : field_info) ->
                         if f.fid = fid then f.for_impl else None)
                       fields)
                in
                let self_impl =
                  self_impl_of_generics impls_with_field generics
                in
                let field_id =
                  let rec find i (fields : field_info list) =
                    match fields with
                    | [] ->
                        [%craise] span
                          "-abstract-externals: internal error: no field for \
                           an instantiation of an abstracted function"
                    | f :: fields ->
                        let ok =
                          f.fid = fid
                          &&
                          match (self_impl, f.for_impl) with
                          | Some (id, _), Some id' -> id = id'
                          | Some _, None | None, Some _ -> false
                          | None, None ->
                              Option.is_some f.generic_sig
                              || Pure.compare_generic_args f.generics generics
                                 = 0
                        in
                        if ok then FieldId.of_int i else find (i + 1) fields
                  in
                  find 0 fields
                in
                (* The projection of a field which holds a generic function
                   carries the generic arguments of the call (or of the
                   instance, for the field of an implementation), which we
                   extract after the projection *)
                let generics =
                  let fi = List.nth fields (FieldId.to_int field_id) in
                  match (self_impl, fi.generic_sig) with
                  | Some (_, g), Some _ -> self#visit_generic_args env g
                  | None, Some _ -> self#visit_generic_args env generics
                  | _, None -> ext_generics
                in
                let proj : Pure.qualif =
                  {
                    id = Proj { adt_id = TAdtId info.struct_id; field_id };
                    generics;
                  }
                in
                let f : Pure.texpr =
                  {
                    e = Qualif proj;
                    ty = TArrow (ext_ty, self#visit_ty env e.ty);
                  }
                in
                [%add_loc] PureUtils.mk_app span f ext_e
            | _ -> super#visit_texpr env e
        end
      in
      let body_e = visitor#visit_texpr () body_e in
      let inputs = List.map (visitor#visit_tpat ()) inputs in
      let inputs =
        if needs_ext then PureUtils.mk_tpat_from_fvar None ext :: inputs
        else inputs
      in
      let inputs, body_e = PureUtils.close_binders span inputs body_e in
      let sg_inputs = List.map (subst#visit_ty ()) sg.inputs in
      let signature : Pure.fun_sig =
        {
          sg with
          generics = { sg.generics with types = sg.generics.types @ new_params };
          explicit_info =
            {
              sg.explicit_info with
              explicit_types =
                sg.explicit_info.explicit_types
                @ List.map (fun _ -> Pure.Implicit) new_params;
            };
          known_from_trait_refs =
            {
              sg.known_from_trait_refs with
              known_types =
                sg.known_from_trait_refs.known_types
                @ List.map (fun _ -> Pure.Unknown) new_params;
            };
          inputs = (if needs_ext then ext_ty :: sg_inputs else sg_inputs);
          output = subst#visit_ty () sg.output;
        }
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
  (* The abstracted functions which implement trait methods in the
     implementations we extract: the instances refer to them at the generic
     parameters of the implementations *)
  let impl_referenced =
    List.fold_left
      (fun set (impl : Pure.trait_impl) ->
        List.fold_left
          (fun set ((_, _, m) : _ * _ * Pure.fun_decl_ref Pure.binder) ->
            if FunDeclId.Map.mem m.binder_value.fun_id info.funs then
              FunDeclId.Set.add m.binder_value.fun_id set
            else set)
          set impl.methods)
      FunDeclId.Set.empty trait_impls
  in
  (* The instances also use the abstracted implementations of trait methods,
     at the generic arguments of the implementations *)
  let instances =
    instances
    @ List.concat_map
        (fun (impl : Pure.trait_impl) ->
          List.filter_map
            (fun ((_, _, m) : _ * _ * Pure.fun_decl_ref Pure.binder) ->
              let fid = m.binder_value.fun_id in
              match FunDeclId.Map.find_opt fid translations with
              | Some t when FunDeclId.Map.mem fid info.funs ->
                  let generics = m.binder_value.fun_generics in
                  let sg =
                    PureUtils.fun_sig_substitute
                      (PureUtils.make_subst_from_generics t.f.signature.generics
                         generics)
                      t.f.signature
                  in
                  let ty =
                    if m.binder_generics = PureUtils.empty_generic_params then
                      PureUtils.mk_arrows sg.inputs sg.output
                    else (* Open: the method has its own parameters *)
                      TVar (Free (TypeVarId.of_int 0))
                  in
                  Some (fid, generics, ty, t.f)
              | _ -> None)
            impl.methods)
        trait_impls
  in
  (* An abstracted default method which a generic implementation uses (e.g. the
     default `Encode::encode` in `impl<T: Write> Encode for T`) takes the
     instance of the implementation: a field quantified over the parameters of
     the method would make the instance refer to itself. Such a method gets a
     field per implementation, quantified over the parameters of the
     implementation instead. *)
  let impl_default_fields =
    List.concat_map
      (fun (impl : Pure.trait_impl) ->
        if impl.generics = PureUtils.empty_generic_params then []
        else
          List.filter_map
            (fun ((_, _, m) : _ * _ * Pure.fun_decl_ref Pure.binder) ->
              let fid = m.binder_value.fun_id in
              match FunDeclId.Map.find_opt fid translations with
              | Some t
                when FunDeclId.Map.mem fid info.funs
                     && (match t.f.src with
                        | TraitDefaultFun _ -> true
                        | _ -> false)
                     && Option.is_some
                          (self_impl_of_generics
                             (TraitImplId.Set.singleton impl.def_id)
                             m.binder_value.fun_generics) ->
                  let next_ty = ref (List.length impl.generics.types) in
                  let extra_types = ref [] in
                  let types_args =
                    List.map2
                      (fun (tp : Pure.type_param) (arg : Pure.ty) ->
                        match arg with
                        | TVar (Bound _) ->
                            let index = TypeVarId.of_int !next_ty in
                            incr next_ty;
                            extra_types := { tp with index } :: !extra_types;
                            Pure.TVar (Free index)
                        | _ -> arg)
                      t.f.signature.generics.types
                      m.binder_value.fun_generics.types
                  in
                  let extra_types = List.rev !extra_types in
                  let next_cg =
                    ref (List.length impl.generics.const_generics)
                  in
                  let extra_cgs = ref [] in
                  let cgs_args =
                    List.map2
                      (fun (cg : Pure.const_generic_param)
                           (arg : Pure.const_generic) ->
                        match arg with
                        | Pure.CgVar (Bound _) ->
                            let index = ConstGenericVarId.of_int !next_cg in
                            incr next_cg;
                            extra_cgs := { cg with index } :: !extra_cgs;
                            Pure.CgVar (Free index)
                        | _ -> arg)
                      t.f.signature.generics.const_generics
                      m.binder_value.fun_generics.const_generics
                  in
                  let extra_cgs = List.rev !extra_cgs in
                  let next_tc = ref (List.length impl.generics.trait_clauses) in
                  let extra_tcs = ref [] in
                  let extra_llbc_tcs = ref [] in
                  let prelim_subst =
                    PureUtils.make_subst_from_generics t.f.signature.generics
                      {
                        m.binder_value.fun_generics with
                        types = types_args;
                        const_generics = cgs_args;
                      }
                  in
                  let tcs_args =
                    List.map2
                      (fun (tc : Pure.trait_param) (arg : Pure.trait_ref) ->
                        match arg.trait_id with
                        | Clause (Bound _) ->
                            let clause_id = TraitClauseId.of_int !next_tc in
                            incr next_tc;
                            let generics =
                              PureUtils.generic_args_substitute prelim_subst
                                tc.generics
                            in
                            let new_tc = { tc with clause_id; generics } in
                            extra_tcs := new_tc :: !extra_tcs;
                            (match
                               List.find_opt
                                 (fun (c : Types.trait_param) ->
                                   c.clause_id = tc.clause_id)
                                 t.f.signature.llbc_generics.trait_clauses
                             with
                            | Some c ->
                                extra_llbc_tcs :=
                                  { c with clause_id } :: !extra_llbc_tcs
                            | None -> ());
                            ({
                               trait_id = Clause (Free clause_id);
                               trait_decl_ref =
                                 {
                                   arg.trait_decl_ref with
                                   decl_generics = generics;
                                 };
                             }
                              : Pure.trait_ref)
                        | _ -> arg)
                      t.f.signature.generics.trait_clauses
                      m.binder_value.fun_generics.trait_refs
                  in
                  let extra_tcs = List.rev !extra_tcs in
                  let extra_llbc_tcs = List.rev !extra_llbc_tcs in
                  let full_generics : Pure.generic_args =
                    {
                      types = types_args;
                      const_generics = cgs_args;
                      trait_refs = tcs_args;
                    }
                  in
                  let inst =
                    PureUtils.fun_sig_substitute
                      (PureUtils.make_subst_from_generics t.f.signature.generics
                         full_generics)
                      t.f.signature
                  in
                  let generics : Pure.generic_params =
                    {
                      types = impl.generics.types @ extra_types;
                      const_generics = impl.generics.const_generics @ extra_cgs;
                      trait_clauses = impl.generics.trait_clauses @ extra_tcs;
                    }
                  in
                  let explicit_info : Pure.explicit_info =
                    {
                      explicit_types =
                        impl.explicit_info.explicit_types
                        @ List.map (fun _ -> Pure.Implicit) extra_types;
                      explicit_const_generics =
                        impl.explicit_info.explicit_const_generics
                        @ List.map (fun _ -> Pure.Implicit) extra_cgs;
                    }
                  in
                  let llbc_generics : Types.generic_params =
                    {
                      impl.llbc_generics with
                      trait_clauses =
                        impl.llbc_generics.trait_clauses @ extra_llbc_tcs;
                    }
                  in
                  let sg : Pure.fun_sig =
                    {
                      t.f.signature with
                      generics;
                      explicit_info;
                      llbc_generics;
                      inputs = inst.inputs;
                      output = inst.output;
                    }
                  in
                  Some (fid, impl.def_id, sg)
              | _ -> None)
            impl.methods)
      trait_impls
  in
  let has_impl_field fid impl_id =
    List.exists (fun (f, i, _) -> f = fid && i = impl_id) impl_default_fields
  in
  let instances =
    List.filter
      (fun (fid, generics, _, _) ->
        match
          self_impl_of_generics
            (TraitImplId.Set.of_list
               (List.map (fun (_, i, _) -> i) impl_default_fields))
            generics
        with
        | Some (impl_id, _) -> not (has_impl_field fid impl_id)
        | None -> true)
      instances
  in
  (* Compute the fields *)
  let fields_of_fun ((fid, base) : FunDeclId.id * string) : field_info list =
    let impl_fields =
      List.filter_map
        (fun (fid', impl_id, (sg : Pure.fun_sig)) ->
          if fid' <> fid then None
          else
            Some
              {
                fid;
                generics = PureUtils.empty_generic_args;
                name = base ^ "_impl" ^ TraitImplId.to_string impl_id;
                ty = PureUtils.mk_arrows sg.inputs sg.output;
                generic_sig = Some sg;
                for_impl = Some impl_id;
              })
        impl_default_fields
    in
    impl_fields
    @
    if
      impl_fields <> []
      && not (List.exists (fun (fid', _, _, _) -> fid' = fid) instances)
    then []
    else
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
                generic_sig = None;
                for_impl = None;
              };
            ]
          else if
            List.exists
              (fun (fid', generics, ty, _) ->
                fid' = fid
                && not (generic_args_are_closed generics && ty_is_closed ty))
              instances
          then (
            (* One field for all the instantiations *)
            let ty = PureUtils.mk_arrows sg.inputs sg.output in
            if info.types <> [] && mentions_types info t.f then
              [%craise] t.f.item_meta.span
                ("-abstract-externals: the generic function '" ^ name_of t.f
               ^ "' is called with generic arguments which refer to the \
                  parameters of the caller, and its signature mentions an \
                  abstracted type, which is not supported for now");
            [
              {
                fid;
                generics = PureUtils.empty_generic_args;
                name = base;
                ty;
                generic_sig = Some sg;
                for_impl = None;
              };
            ])
          else
            (* One field per instantiation *)
            let insts =
              List.filter_map
                (fun (fid', generics, ty, (user : Pure.fun_decl)) ->
                  if fid' <> fid then None
                  else (
                    [%sanity_check] user.item_meta.span
                      (generic_args_are_closed generics && ty_is_closed ty);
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
                         (fun (g, _) ->
                           Pure.compare_generic_args g generics = 0)
                         insts)
                  in
                  if Pure.compare_ty ty ty' <> 0 then
                    [%craise] user.item_meta.span
                      ("-abstract-externals: two calls to '" ^ name_of t.f
                     ^ "' with the same generic arguments have different types"
                      ))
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
                { fid; generics; name; ty; generic_sig = None; for_impl = None })
              insts
  in
  let fields =
    List.concat_map fields_of_fun (FunDeclId.Map.bindings info.funs)
  in
  abstract_externals_generic_fields :=
    Some
      ( info.struct_id,
        FieldId.Map.of_list
          (List.filter_map
             (fun (i, (f : field_info)) ->
               Option.map (fun sg -> (FieldId.of_int i, sg)) f.generic_sig)
             (List.mapi (fun i f -> (i, f)) fields)) );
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
  (* In the structure, the abstracted types are its type parameters *)
  let struct_fields =
    let subst =
      subst_types_visitor info (fun i -> TVar (Free (TypeVarId.of_int i)))
    in
    List.map
      (fun (f : field_info) -> { f with ty = subst#visit_ty () f.ty })
      fields
  in
  let abstracted_types = List.map fst info.types in
  let type_decls =
    List.filter
      (fun (d : Pure.type_decl) -> not (List.mem d.def_id abstracted_types))
      type_decls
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
                  struct_fields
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
  (* A trait implementation needs the structure if one of its methods does, or
     is abstracted, or if it refers to an implementation which needs it: its
     instance then takes the structure as a parameter. A function which refers
     to such an implementation needs the structure as well. *)
  let impl_refs_visitor =
    object
      inherit [_] Pure.iter_expr as super

      (* The arguments of an instance may refer to other instances *)
      method! visit_TraitImpl env id generics =
        env := TraitImplId.Set.add id !env;
        super#visit_TraitImpl env id generics
    end
  in
  let impl_references =
    FunDeclId.Map.map
      (fun (t : pure_fun_translation) ->
        let refs = ref TraitImplId.Set.empty in
        List.iter
          (fun (d : Pure.fun_decl) ->
            Option.iter
              (fun (b : Pure.fun_body) ->
                impl_refs_visitor#visit_texpr refs b.body)
              d.body)
          ((t.f :: t.loops) @ t.bodies);
        !refs)
      translations
  in
  let impl_impl_references (impl : Pure.trait_impl) =
    let refs = ref TraitImplId.Set.empty in
    List.iter (impl_refs_visitor#visit_trait_ref refs) impl.parent_trait_refs;
    List.iter
      (fun ((_, _, m) : _ * _ * Pure.fun_decl_ref Pure.binder) ->
        impl_refs_visitor#visit_generic_args refs m.binder_value.fun_generics)
      impl.methods;
    !refs
  in
  let rec compute_with_impls (needs : FunDeclId.Set.t)
      (impls : TraitImplId.Set.t) : FunDeclId.Set.t * TraitImplId.Set.t =
    let impls' =
      List.fold_left
        (fun impls (impl : Pure.trait_impl) ->
          if
            List.exists
              (fun ((_, _, m) : _ * _ * Pure.fun_decl_ref Pure.binder) ->
                FunDeclId.Set.mem m.binder_value.fun_id needs)
              impl.methods
            || not (TraitImplId.Set.disjoint (impl_impl_references impl) impls)
          then TraitImplId.Set.add impl.def_id impls
          else impls)
        impls trait_impls
    in
    let needs' =
      FunDeclId.Map.fold
        (fun fid refs needs ->
          if TraitImplId.Set.disjoint refs impls' || FunDeclId.Set.mem fid needs
          then needs
          else FunDeclId.Set.add fid needs)
        impl_references (compute needs)
    in
    if FunDeclId.Set.equal needs needs' && TraitImplId.Set.equal impls impls'
    then (needs, impls)
    else compute_with_impls needs' impls'
  in
  let with_ext, ext_impls = compute_with_impls selected TraitImplId.Set.empty in
  let closure = FunDeclId.Set.diff with_ext selected in
  if info.types <> [] && not (TraitImplId.Set.is_empty ext_impls) then
    [%craise] span
      "-abstract-externals: a trait implementation uses an abstracted function \
       (directly or not), which is not supported with -abstract-types for now";
  (* Compute the set of functions which need the abstracted types: those which
     mention them, the users of the structure, and their callers *)
  let typed =
    if info.types = [] then FunDeclId.Set.empty
    else
      let mentioning =
        FunDeclId.Map.fold
          (fun fid (t : pure_fun_translation) set ->
            if
              (not (FunDeclId.Set.mem fid selected))
              && List.exists (mentions_types info) ((t.f :: t.loops) @ t.bodies)
            then FunDeclId.Set.add fid set
            else set)
          translations FunDeclId.Set.empty
      in
      FunDeclId.Set.diff
        (compute (FunDeclId.Set.union mentioning closure))
        selected
  in
  [%ltrace
    "- closure:\n"
    ^ String.concat "\n"
        (List.map
           (fun fid -> name_of (FunDeclId.Map.find fid translations).f)
           (FunDeclId.Set.elements closure))];
  (* Check that we support all the functions in the closure *)
  let closure_and_typed = FunDeclId.Set.union closure typed in
  FunDeclId.Set.iter
    (fun fid ->
      let d = (FunDeclId.Map.find fid translations).f in
      let span = d.item_meta.span in
      if d.is_global_decl_body then
        [%craise] span
          ("-abstract-externals: the initializer of a global uses an \
            abstracted function or type, which is not supported for now \
            (definition: '" ^ name_of d ^ "')");
      match d.src with
      | NormalFun | TraitImplFun _ | TraitDefaultFun _ -> ()
      | _ ->
          [%craise] span
            ("-abstract-externals: the function '" ^ name_of d
           ^ "' uses an abstracted function or type but is not a top-level \
              function, an inherent method or a trait method, which is not \
              supported for now"))
    closure_and_typed;
  List.iter
    (fun (impl : Pure.trait_impl) ->
      List.iter
        (fun ((_, _, m) : _ * _ * Pure.fun_decl_ref Pure.binder) ->
          if FunDeclId.Set.mem m.binder_value.fun_id typed then
            [%craise] impl.item_meta.span
              ("-abstract-externals: the trait implementation '"
              ^ name_to_string trans_ctx impl.item_meta.name
              ^ "' has a method which uses an abstracted type, which is not \
                 supported for now"))
        impl.methods)
    trait_impls;
  (* Record what the extraction of the trait implementations needs *)
  abstract_externals_impls :=
    Some
      {
        ext_struct = info.struct_id;
        ext_impls;
        ext_funs = closure;
        ext_fields =
          List.filter_map
            (fun (i, (f : field_info)) ->
              if FunDeclId.Set.mem f.fid impl_referenced && f.for_impl = None
              then
                let sg = (FunDeclId.Map.find f.fid translations).f.signature in
                let generics =
                  if Option.is_some f.generic_sig then None else Some f.generics
                in
                Some (f.fid, generics, FieldId.of_int i, sg.explicit_info)
              else None)
            (List.mapi (fun i f -> (i, f)) fields);
        ext_impl_fields =
          List.filter_map
            (fun (i, (f : field_info)) ->
              Option.map
                (fun impl_id -> (f.fid, impl_id, FieldId.of_int i))
                f.for_impl)
            (List.mapi (fun i f -> (i, f)) fields);
      };
  (* Update the definitions *)
  let update = update_fun_decl info fields closure typed in
  let fun_decls =
    List.filter_map
      (fun (t : pure_fun_translation) ->
        if FunDeclId.Set.mem t.f.def_id selected then None
        else if FunDeclId.Set.mem t.f.def_id closure_and_typed then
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
    List.map (fun (f : field_info) -> f.ty) struct_fields )

(** Remove the abstracted functions and types from the crate and the translation
    context, so that we don't extract them, and check that the definitions which
    take the structure as input are extracted after it. *)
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
        | TypeGroup (NonRecGroup id) when List.mem_assoc id info.types -> false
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
    (* The fields which hold generic functions are quantified over their trait
       clauses *)
    let used_traits =
      match !abstract_externals_generic_fields with
      | None -> TraitDeclId.Set.empty
      | Some (_, sigs) ->
          FieldId.Map.fold
            (fun _ (sg : Pure.fun_sig) set ->
              List.fold_left
                (fun set (c : Pure.trait_param) ->
                  visitor#visit_generic_args () c.generics;
                  TraitDeclId.Set.add c.trait_id set)
                set sg.generics.trait_clauses)
            sigs TraitDeclId.Set.empty
    in
    let declares_used (g : declaration_group) =
      match g with
      | TypeGroup (NonRecGroup id) -> TypeDeclId.Set.mem id !used
      | TypeGroup (RecGroup ids) ->
          List.exists (fun id -> TypeDeclId.Set.mem id !used) ids
      | TraitDeclGroup (NonRecGroup id) -> TraitDeclId.Set.mem id used_traits
      | TraitDeclGroup (RecGroup ids) ->
          List.exists (fun id -> TraitDeclId.Set.mem id used_traits) ids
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
  let type_ctx =
    {
      trans_ctx.type_ctx with
      to_extract =
        TypeDeclId.Map.filter
          (fun id _ -> not (List.mem_assoc id info.types))
          trans_ctx.type_ctx.to_extract;
    }
  in
  { trans_ctx with crate; fun_ctx; type_ctx }
