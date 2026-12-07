import Lean

/-! Export the kernel statements and interpreting definitions for comparison
with the reviewed reference fingerprints. Binder names and expression metadata
carry no meaning here. Constant names, levels, and binder annotations are kept. -/

open Lean

structure SnapshotSpec where
  theorem_names : List String
  frozen_definitions : List String
  frozen_inductives : Option (List String)
  deriving FromJson

private def node (tag : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ fields)

private def nameJson (name : Name) : Json := toJson name.toString

private partial def levelJson : Level → Json
  | .zero => node "zero"
  | .succ u => node "succ" #[levelJson u]
  | .max u v => node "max" #[levelJson u, levelJson v]
  | .imax u v => node "imax" #[levelJson u, levelJson v]
  | .param n => node "param" #[nameJson n]
  | .mvar n => node "mvar" #[nameJson n.name]

private def binderJson : BinderInfo → Json
  | .default => toJson "explicit"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instance"

private partial def exprJson : Expr → Json
  | .bvar i => node "bound" #[toJson i]
  | .fvar id => node "free" #[nameJson id.name]
  | .mvar id => node "mvar" #[nameJson id.name]
  | .sort l => node "sort" #[levelJson l]
  | .const name levels => node "const" #[nameJson name, toJson (levels.map levelJson)]
  | .app f a => node "app" #[exprJson f, exprJson a]
  | .lam _ type body info => node "lambda" #[binderJson info, exprJson type, exprJson body]
  | .forallE _ type body info => node "forall" #[binderJson info, exprJson type, exprJson body]
  | .letE _ type value body nondep => node "let" #[exprJson type, exprJson value, exprJson body, toJson nondep]
  | .lit (.natVal n) => node "nat" #[toJson n]
  | .lit (.strVal s) => node "string" #[toJson s]
  | .mdata _ expr => exprJson expr
  | .proj name i expr => node "proj" #[nameJson name, toJson i, exprJson expr]

private def constantJson (info : ConstantVal) : Json :=
  node "constant" #[nameJson info.name, toJson (info.levelParams.map nameJson), exprJson info.type]

private def lookup (env : Environment) (name : Name) : IO ConstantInfo :=
  match env.find? name with
  | some info => pure info
  | none => throw (IO.userError s!"Missing declaration {name}")

private def exportTheorem (env : Environment) (name : Name) : IO Json := do
  match ← lookup env name with
  | .thmInfo info => return node "theorem" #[constantJson info.toConstantVal]
  | _ => throw (IO.userError s!"Expected theorem {name}")

private def exportDefinition (env : Environment) (name : Name) : IO Json := do
  match ← lookup env name with
  | .defnInfo info =>
    return node "definition" #[constantJson info.toConstantVal, exprJson info.value]
  | _ => throw (IO.userError s!"Expected interpreting definition {name}")

private def exportInductive (env : Environment) (name : Name) : IO Json := do
  let .inductInfo info ← lookup env name | throw (IO.userError s!"Expected inductive {name}")
  let constructors ← info.ctors.mapM fun ctor => do
    let .ctorInfo c ← lookup env ctor | throw (IO.userError s!"Expected constructor {ctor}")
    return node "constructor" #[constantJson c.toConstantVal, toJson c.numParams, toJson c.numFields]
  return node "inductive"
    #[constantJson info.toConstantVal, toJson info.numParams, toJson info.numIndices, toJson constructors]

def main (args : List String) : IO Unit := do
  let [path, module] := args | throw (IO.userError "Expected a configuration path and import module")
  let spec : SnapshotSpec ← IO.ofExcept
    (fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile path))))
  let inductives := spec.frozen_inductives.getD []
  let names := spec.theorem_names ++ spec.frozen_definitions ++ inductives
  unless !spec.theorem_names.isEmpty && names.length == names.eraseDups.length do
    throw (IO.userError "Invalid or overlapping frozen comparison declarations")
  initSearchPath (← findSysroot)
  let env ← importModules (loadExts := false) #[{ module := module.toName }] {}
  for name in spec.theorem_names do
    IO.println (Json.arr #[toJson name, ← exportTheorem env name.toName]).compress
  for name in spec.frozen_definitions do
    IO.println (Json.arr #[toJson name, ← exportDefinition env name.toName]).compress
  for name in inductives do
    IO.println (Json.arr #[toJson name, ← exportInductive env name.toName]).compress
