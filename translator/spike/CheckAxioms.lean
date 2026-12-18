import StreamLib
import StreamLib.Spec
import StreamLib.Blocks.AxisRegister
import StreamLib.Netlist.Basic
import StreamLib.Netlist.Fifo4
import StreamLib.Netlist.Fifo8
import StreamLib.Netlist.Simple
import StreamLib.Netlist.Skid
import StreamLib.Netlist.SkidRefinement
import StreamLib.Spec.Chan
import StreamLib.Spec.Contracts
import StreamLib.Spec.Stage
import Lean

open Lean Elab Command

run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut count : Nat := 0
  let mut failed := false
  for (name, info) in env.constants.toList do
    if (`StreamLib).isPrefixOf name && info.isTheorem then
      count := count + 1
      let axioms ← Lean.collectAxioms name
      logInfo m!"{name}: {axioms.toList}"
      let forbidden := axioms.filter (fun ax => !allowed.contains ax)
      if !forbidden.isEmpty then
        logError m!"{name} depends on forbidden axioms: {forbidden.toList}"
        failed := true
  if failed then
    throwError "Axiom allowlist check failed."
  if count == 0 then
    logInfo "No theorems yet."
  else
    logInfo m!"Axiom allowlist check passed for {count} theorem(s)."
