import Lake
open Lake DSL

package «lean-stream» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.37.0"

@[default_target]
lean_lib StreamLib where

lean_exe netlistSim where
  root := `StreamLib.Netlist.Simulate
