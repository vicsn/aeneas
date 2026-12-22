(** Analyze the code that the drops of values run.

    Aeneas translates a [drop] as a no-op. This is sound only if the drop runs
    no code with effects: the [Drop::drop] method of a user type can update the
    values it can reach through borrows, panic or loop forever. We use the
    analysis below to detect the drops which may run such code. We translate
    some of them as calls to [Drop::drop] (see [PrePasses.expand_drops]), and
    reject the others (see [InterpDrops]).

    In generic code, we assume that the type parameters are instantiated with
    types whose drop code has no effects, so that dropping a value of type [T]
    is a no-op. We check this assumption at every place where the crate
    instantiates the type parameters of a function or of a trait implementation
    (see [InterpDrops.check_instantiations]). *)

open Types
open LlbcAst

exception Found_borrow

(** The analysis context *)
type ctx = {
  crate : crate;
  drop_impls : (TypeDeclId.id * trait_impl) list;
      (** The implementations of [Drop], indexed by the type they implement
          [Drop] for. *)
  name_ctx : Charon.NameMatcher.ctx;
  ty_to_string : ty -> string;
}

(** Return the implementations of [Drop], indexed by the type they implement
    [Drop] for. *)
let compute_drop_impls (crate : crate) : (TypeDeclId.id * trait_impl) list =
  let is_drop_trait (id : TraitDeclId.id) : bool =
    match TraitDeclId.Map.find_opt id crate.trait_decls with
    | Some decl -> decl.item_meta.lang_item = Some RustcLangItemDrop
    | None -> false
  in
  TraitImplId.Map.fold
    (fun _ (impl : trait_impl) acc ->
      if is_drop_trait impl.impl_trait.id then
        (* With [--monomorphize-mut], the trait itself may be specialized to the
           type and have no [Self] parameter left: use the type of the receiver
           of the method. *)
        let self_ty =
          match TraitMethodId.Map.bindings impl.methods with
          | [ (_, fref) ] -> (
              match
                FunDeclId.Map.find_opt fref.binder_value.id crate.fun_decls
              with
              | Some { signature = { inputs = [ TRef (_, ty, _) ]; _ }; _ } ->
                  Some ty
              | _ -> None)
          | _ -> None
        in
        match (self_ty, impl.impl_trait.generics.types) with
        | Some (TAdt { id; builtin = None; _ }), _
        | None, TAdt { id; builtin = None; _ } :: _ -> (id, impl) :: acc
        | _ -> acc
      else acc)
    crate.trait_impls []

(** Return the implementation of [Drop] for a type, if there is one *)
let find_drop_impl (ctx : ctx) (id : TypeDeclId.id) : trait_impl option =
  List.find_map
    (fun (id', impl) -> if TypeDeclId.equal_id id id' then Some impl else None)
    ctx.drop_impls

(** Return [true] if the user passed the type to [-assume-pure-drop]: its drop
    code has no effect that the translation should see (for instance it only
    wipes the memory of the value). *)
let is_assumed_drop (ctx : ctx) (id : TypeDeclId.id) : bool =
  match TypeDeclId.Map.find_opt id ctx.crate.type_decls with
  | None -> false
  | Some def ->
      List.exists
        (fun pat ->
          Charon.NameMatcher.match_name ctx.name_ctx
            { map_vars_to_vars = false; match_with_trait_decl_refs = false }
            pat def.item_meta.name)
        !Config.assume_pure_drops

let mk_ctx (crate : crate) (ty_to_string : ty -> string) : ctx =
  {
    crate;
    drop_impls = compute_drop_impls crate;
    name_ctx = Charon.NameMatcher.ctx_from_crate crate;
    ty_to_string;
  }

(** The maximal depth of the type analysis. Beyond this depth we report that the
    drop may have effects: this can only happen with polymorphic recursion. *)
let max_depth = 64

(** Check whether a type has drop code of its own, without looking at its fields
    or type arguments.

    Return [Some reason] if dropping a value of this type may run code with
    effects. Return [None] if the drop code of the type (if there is some) only
    drops the values it owns, that is its fields or the values of its type
    arguments. *)
let ty_own_drop_code (ctx : ctx) (ty : ty) : string option =
  let ty_may_hold_borrow (ty : ty) : bool =
    let visitor =
      object
        inherit [_] iter_ty as super

        method! visit_TRef env r ty kind =
          if kind = RMut then raise Found_borrow;
          super#visit_TRef env r ty kind

        method! visit_region _ _ = raise Found_borrow
      end
    in
    try
      visitor#visit_ty () ty;
      false
    with Found_borrow -> true
  in
  let ty_str () = ctx.ty_to_string ty in
  match ty with
  | TAdt { id; builtin = None; _ } -> (
      if is_assumed_drop ctx id then None
      else if Option.is_some (find_drop_impl ctx id) then
        Some ("the type `" ^ ty_str () ^ "` implements `Drop`")
      else
        match TypeDeclId.Map.find_opt id ctx.crate.type_decls with
        | None ->
            Some ("the drop code of the type `" ^ ty_str () ^ "` is unknown")
        | Some def -> (
            match def.kind with
            | Struct _ | Enum _ | Union _ -> None
            | Opaque ->
                (* The library types which have a model in the standard library
                   of Aeneas only drop the values they own *)
                let open ExtractName in
                let open ExternalNames in
                if
                  NameMatcherMap.mem ctx.name_ctx def.item_meta.name
                    (external_types_map ())
                then None
                else if not (ty_may_hold_borrow ty) then
                  (* The drop code can not reach a value that the translation
                     tracks. That it returns is part of the assumptions about
                     opaque items. *)
                  None
                else
                  Some
                    ("the type `" ^ ty_str ()
                   ^ "` is opaque and its drop code is unknown")
            | Alias _ | TDeclError _ ->
                Some ("the drop code of the type `" ^ ty_str () ^ "` is unknown")
            ))
  | TAdt { builtin = Some _; _ } -> None
  | TVar _ ->
      (* We check at the instantiation sites that the type parameters are
         instantiated with types whose drop code has no effects *)
      None
  | TTraitType _ ->
      (* Like a type parameter: we check the type arguments of the instances *)
      None
  | TDynTrait _ ->
      Some
        ("the trait object type `" ^ ty_str ()
       ^ "` may hide a type which implements `Drop`")
  | TScalar _
  | TNever
  | TRef _
  | TRawPtr _
  | TFnPtr _
  | TFnDef _
  | TPtrMetadata _
  | TArray _
  | TSlice _ -> None
  | TPattern _ | TError _ ->
      Some ("the drop code of the type `" ^ ty_str () ^ "` is unknown")

(** Return the types of the values that a value of the given type owns: the
    types of its fields, or the type arguments of the library types. Dropping a
    reference, a raw pointer or a [ManuallyDrop] does not drop the value it
    points to. *)
let ty_owned_tys (span : Meta.span) (ctx : ctx) (ty : ty) : ty list =
  match ty with
  | TAdt { id; builtin = None; generics } -> (
      match TypeDeclId.Map.find_opt id ctx.crate.type_decls with
      | None -> []
      | Some def -> (
          if def.item_meta.lang_item = Some RustcLangItemManuallyDrop then []
          else
            match def.kind with
            | Struct _ | Enum _ ->
                List.concat_map snd
                  (Substitute.type_decl_get_instantiated_variants_fields_types
                     span def generics)
            (* The fields of a union are never dropped *)
            | Union _ -> []
            | Opaque ->
                (* With [--monomorphize-mut], the arguments of the type may be
                   part of its name: [Vec::<Guard<_>>] *)
                List.concat_map
                  (function
                    | PeInstantiated b -> b.binder_value.types
                    | _ -> [])
                  def.item_meta.name
                @ generics.types
            | Alias _ | TDeclError _ -> []))
  | TAdt { builtin = Some _; generics; _ } -> generics.types
  | TArray (ty, _, _) | TSlice (ty, _) -> [ ty ]
  | _ -> []

(** Check whether dropping a value of the given type may run code with effects.
    Return [Some reason] if so. *)
let ty_drop_code (span : Meta.span) (ctx : ctx) (ty : ty) : string option =
  let rec check (depth : int) (visited : ty list) (ty : ty) : string option =
    if List.mem ty visited then None
    else if depth > max_depth then
      Some ("the type `" ^ ctx.ty_to_string ty ^ "` is too deeply nested")
    else
      match ty_own_drop_code ctx ty with
      | Some reason -> Some reason
      | None ->
          List.find_map
            (check (depth + 1) (ty :: visited))
            (ty_owned_tys span ctx ty)
  in
  check 0 [] ty

(** Whether the drop glue that a [Drop] statement calls runs code with effects.

    Charon gives the body of the drop glue of most types: it calls [Drop::drop]
    if the type implements it, then drops the fields. *)
type glue_effect =
  | GlueNoEffect  (** The glue only drops values whose glue has no effect *)
  | GlueEffect  (** The glue calls a user implementation of [Drop] *)
  | GlueUnknown  (** We do not have the code of (a part of) the glue *)

let glue_effect (span : Meta.span) (ctx : ctx) (fp : fn_ptr) (ty : ty) :
    glue_effect =
  let join a b =
    match (a, b) with
    | GlueUnknown, _ | _, GlueUnknown -> GlueUnknown
    | GlueEffect, _ | _, GlueEffect -> GlueEffect
    | GlueNoEffect, GlueNoEffect -> GlueNoEffect
  in
  let assumed (ty : ty) : bool =
    match ty with
    | TAdt { id; builtin = None; _ } -> is_assumed_drop ctx id
    | _ -> false
  in
  let rec of_glue (visited : FunDeclId.Set.t) (fp : fn_ptr) (ty : ty) :
      glue_effect =
    (* The type tells whether the glue reaches an implementation of [Drop]. The
       body then tells whether we have all the code to run. *)
    if assumed ty || ty_drop_code span ctx ty = None then GlueNoEffect
    else
      match fp.kind with
      | Fun fid when FunDeclId.Set.mem fid visited -> GlueNoEffect
      | Fun fid -> (
          match FunDeclId.Map.find_opt fid ctx.crate.fun_decls with
          | Some { body = StructuredBody body; _ } ->
              of_block (FunDeclId.Set.add fid visited) body.body
          | _ -> GlueUnknown)
      | TraitMethod _ -> GlueUnknown
  and of_block visited (b : block) : glue_effect =
    List.fold_left
      (fun acc st -> join acc (of_statement visited st))
      GlueNoEffect b.statements
  and of_statement visited (st : statement) : glue_effect =
    match st.kind with
    | Drop (p, fp, _, _) -> of_glue visited fp p.ty
    | Call _ -> GlueEffect
    | Switch (_, branches) ->
        List.fold_left
          (fun acc b -> join acc (of_block visited b))
          GlueNoEffect branches
    | Loop b -> of_block visited b
    | _ -> GlueNoEffect
  in
  of_glue FunDeclId.Set.empty fp ty
