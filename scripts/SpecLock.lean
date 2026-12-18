import Lean

open Lean

-- Metadata can contain elaborator annotations. It is not part of the kernel term.
private partial def withoutMetadata (expr : Expr) : Expr :=
  expr.replace fun
    | .mdata _ body => some (withoutMetadata body)
    | _ => none

private def declarationKind : ConstantInfo → String
  | .defnInfo info => match info.hints with
    | .abbrev => "abbrev"
    | _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def declarationRecord (info : ConstantInfo) : Json :=
  let body := match info with
    | .defnInfo val => some val.value
    | .opaqueInfo val => some val.value
    | _ => none
  Json.mkObj [
    ("name", toJson info.name.toString),
    ("kind", toJson (declarationKind info)),
    ("universes", toJson (info.levelParams.map reprStr)),
    ("type", toJson (reprStr (withoutMetadata info.type))),
    ("body", toJson (body.map (reprStr ∘ withoutMetadata)))]

-- Module ownership, rather than a namespace prefix, includes private and generated
-- declarations (such as structure constructors/projections and equation lemmas).
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := args.toArray.map String.toName
  let env ← importModules (modules.map fun name => { module := name }) {}
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains env.header.moduleNames[idx]! then
        IO.println (declarationRecord info).compress
