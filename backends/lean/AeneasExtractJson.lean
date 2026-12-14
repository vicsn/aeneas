module
public import Aeneas.Extract.Extract
public import Lean.Data.Json
public section

/-! # Exporting the models of a Lean library as a list of external names

`lake exe extract_json MODULE OUTPUT [--prefix PREFIX]...` imports `MODULE` and writes to `OUTPUT`
the models registered with `rust_type`, `rust_fun`, `rust_const`, `rust_trait` and
`rust_trait_impl` in the modules whose names start with one of the `PREFIX`es (by default, the
first component of `MODULE`). The file has the format which Aeneas reads with its
`-external-names` option, so that a project can model the items of the crates it depends on
(`bytes::Bytes`, ...) in its own Lean library, without rebuilding Aeneas: the models of the
library of Aeneas are left out, as Aeneas already ships them.

Build `MODULE` first (`lake build MODULE`). -/

open Lean

namespace Aeneas.Extract.Json

def bools (l : List Bool) : Json := .arr (l.map Json.bool).toArray

def opt (k : String) (v : Option Json) : List (String × Json) :=
  match v with
  | none => []
  | some v => [(k, v)]

def field (rust extract : String) : Json :=
  Json.mkObj [("rust", Json.str rust), ("extract", Json.str extract)]

def extractName (x : Option String) : String := x.getD "ERROR_MISSING_FIELD"

def TypeInfo.toJson (mod pat : String) (info : TypeInfo) : Json :=
  let body : Option Json :=
    match info.body with
    | .unknown | .opaque => none
    | .struct fields =>
      some (Json.mkObj [("kind", Json.str "struct"),
        ("fields", Json.arr (fields.map fun f => field f.rust f.extract).toArray)])
    | .enum variants =>
      some (Json.mkObj [("kind", Json.str "enum"),
        ("variants", Json.arr (variants.map fun v => field v.rust v.extract).toArray),
        ("prefix_variant_names", Json.bool info.prefixVariantNames)])
  let mutRegions : List (String × Json) :=
    if info.mutRegions.isEmpty then []
    else [("mut_regions", Json.arr (info.mutRegions.map fun (n : Nat) => Lean.ToJson.toJson n))]
  Json.mkObj ([("rust_pattern", Json.str pat), ("extract_name", Json.str (extractName info.extract))]
    ++ opt "keep_params" (info.keepParams.map bools) ++ mutRegions
    ++ opt "body" body ++ [("lean_module", Json.str mod)])

def FunInfo.toJson (mod pat : String) (info : FunInfo) : Json :=
  Json.mkObj ([("rust_pattern", Json.str pat), ("extract_name", Json.str (extractName info.extract))]
    ++ opt "keep_params" (info.keepParams.map bools)
    ++ opt "keep_trait_clauses" (info.keepTraitClauses.map bools)
    ++ [("can_fail", Json.bool info.canFail), ("lift", Json.bool info.lift),
        ("has_default", Json.bool info.hasDefault), ("lean_module", Json.str mod)])

def ConstInfo.toJson (mod pat : String) (info : ConstInfo) : Json :=
  Json.mkObj [("rust_pattern", Json.str pat), ("extract_name", Json.str (extractName info.extract)),
    ("can_fail", Json.bool info.canFail), ("lean_module", Json.str mod)]

def TraitImpl.toJson (mod pat : String) (info : TraitImpl) : Json :=
  Json.mkObj ([("rust_pattern", Json.str pat), ("extract_name", Json.str (extractName info.extract))]
    ++ opt "keep_params" (info.keepParams.map bools)
    ++ opt "keep_trait_clauses" (info.keepTraitClauses.map bools)
    ++ [("lean_module", Json.str mod)])

def TraitDecl.toJson (mod pat : String) (info : TraitDecl) : Json :=
  Json.mkObj [("rust_pattern", Json.str pat), ("extract_name", Json.str (extractName info.extract)),
    ("lean_module", Json.str mod)]

/-- The rows of the `trait_items` bucket for a trait declaration. -/
def TraitDecl.items (pat : String) (info : TraitDecl) : List Json :=
  let item (kind : String) (rest : List (String × Json)) : Json :=
    Json.mkObj ([("trait", Json.str pat), ("kind", Json.str kind)] ++ rest)
  (info.parentClauses.zipIdx.map fun (n, i) =>
      item "parent_clause" [("pos", Lean.ToJson.toJson i), ("extract", Json.str n)])
  ++ (info.constsInfo.map fun c =>
      item "const" [("rust", Json.str c.rust), ("extract", Json.str c.extract)])
  ++ (info.typesInfo.map fun t =>
      item "type" [("rust", Json.str t.rust), ("extract", Json.str t.extract)])
  ++ (info.methodsInfo.map fun m => item "method" [("rust", Json.str m.rust),
      ("extract", Json.str m.extract),
      ("has_default", Json.bool (info.defaultMethods.contains m.extract))])

/-- The entries of an attribute which come from the modules selected by `keep`, with the name of
their module, sorted by pattern. Two entries for the same pattern are an error. -/
def entries {α} [Inhabited α] [ToMessageData α] (attr : Attribute α) (env : Environment)
    (keep : Name → Bool) : IO (Array (String × String × α)) := do
  let mut out : Array (String × Span × α) := #[]
  let mut mods : Std.HashMap String String := {}
  for h : idx in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]
    if keep mod then
      for e in attr.ext.ext.getModuleEntries env idx do
        let (pat, span, info) := match e with
          | .global a => a
          | .scoped _ a => a
        out := out.push (pat, span, info)
        mods := mods.insert pat mod.toString
  let sorted ← sortDescriptors out
  return sorted.map fun (pat, _, info) => (pat, mods.getD pat "", info)

/-- The list of external names of the models in the modules selected by `keep`. -/
def toJson (env : Environment) (keep : Name → Bool) : IO Json := do
  let types ← entries rustTypes env keep
  let funs ← entries rustFuns env keep
  let consts ← entries rustConsts env keep
  let decls ← entries rustTraitDecls env keep
  let impls ← entries rustTraitImpls env keep
  return Json.mkObj [
    ("types", Json.arr (types.map fun (p, m, i) => TypeInfo.toJson m p i)),
    ("functions", Json.arr (funs.map fun (p, m, i) => FunInfo.toJson m p i)),
    ("globals", Json.arr (consts.map fun (p, m, i) => ConstInfo.toJson m p i)),
    ("trait_decls", Json.arr (decls.map fun (p, m, i) => TraitDecl.toJson m p i)),
    ("trait_items", Json.arr (decls.toList.flatMap (fun (p, _, i) => TraitDecl.items p i)).toArray),
    ("trait_impls", Json.arr (impls.map fun (p, m, i) => TraitImpl.toJson m p i))]

/-- Import `module` and write the list of external names of the models in the modules whose
names start with one of `prefixes` to `filename`. -/
def writeToFile (module : Name) (prefixes : List Name) (filename : System.FilePath) :
    IO Unit := do
  let env ← Lean.importModules #[{ module }] {} 0 (loadExts := true)
  let json ← toJson env fun m => prefixes.any (·.isPrefixOf m)
  IO.FS.writeFile filename (json.pretty ++ "\n")

end Aeneas.Extract.Json

open Aeneas.Extract.Json

@[extern "lean_enable_initializer_execution"]
private unsafe opaque enableInitializerExecutionUnsafe : BaseIO Unit
@[implemented_by enableInitializerExecutionUnsafe]
private opaque enableInitializerExecution : BaseIO Unit

def usage : String :=
  "usage: lake exe extract_json MODULE OUTPUT [--prefix PREFIX]..."

def main (args : List String) : IO UInt32 := do
  let parse (s : String) : Name := s.toName
  let rec prefixes : List String → Except String (List Name)
    | [] => .ok []
    | "--prefix" :: p :: rest => return parse p :: (← prefixes rest)
    | arg :: _ => .error s!"unexpected argument: {arg}"
  match args with
  | module :: output :: rest =>
    match prefixes rest with
    | .error msg =>
      IO.eprintln s!"{msg}\n{usage}"
      return 1
    | .ok ps =>
      let module := parse module
      let ps := if ps.isEmpty then [.mkSimple (module.components.headD module).toString] else ps
      enableInitializerExecution.toIO
      initSearchPath (← findSysroot)
      writeToFile module ps output
      return 0
  | _ =>
    IO.eprintln usage
    return 1
