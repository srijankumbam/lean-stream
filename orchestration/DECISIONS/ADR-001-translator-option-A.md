# ADR-001: Gate G1, translator Option A

Date: 2026-12-17. Status: accepted (orchestrator; G1 is a technical gate, the plan's default was Option A).

## Decision
Option A: each benchmark block gets a hand-written Lean model with symbolic parameters (StreamLib/Blocks/), linked to
the real Verilog by (1) per-instance refinement proofs against Yosys-elaborated netlists translated to Lean, at
sampled parameter points, and (2) Verilator differential testing at the same points.
Front ends: Yosys `read_verilog` for Verilog-2001 blocks; the bundled `yosys-slang` plugin for SystemVerilog blocks
(the ITCH parser). Both produce the same Yosys JSON netlist.

## Evidence
- T-003: CIRCT/Moore, Sparkle's SystemVerilog parser, slang's elaborated AST, Yosys (`-defer`, `$paramod`),
  InfiniVerif and LeanHardware all specialize parameters per instance. None keeps them symbolic.
- T-007: VerilLean (Option D) evaluates parameters to concrete values, has no Verilog parser, and rejects
  `generate for`. Not viable.
- T-008: all 9 shortlisted blocks are read by Yosys 0.72 (natively, or through yosys-slang for the ITCH parser).

## Consequences
- The paper's trusted base includes the hand-written parametric models; they are checked against the RTL at many
  concrete points in two independent ways, and the paper says so.
- T-006 (Codex spike) now tests feasibility of Option A on axis_register, not the choice.
