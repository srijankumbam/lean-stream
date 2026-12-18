# lean-stream

Lean 4 library of cycle-bounded latency and backpressure theorems for valid/ready streaming hardware,
applied to existing third-party Verilog. Work in progress.

- Plan: [research/RESEARCH_PLAN.md](research/RESEARCH_PLAN.md)
- Agent rules: [AGENTS.md](AGENTS.md)
- Current state: [orchestration/STATUS.md](orchestration/STATUS.md)

## Layout
| Path | Contents |
|---|---|
| `StreamLib/Spec/` | Definitions and theorem statements (locked by `spec.lock` once frozen) |
| `StreamLib/Proofs/`, `StreamLib/Tactics/`, `StreamLib/Blocks/` | Proofs, automation, parametric block models |
| `translator/` | Yosys JSON to Lean |
| `bench/` | Pinned third-party RTL, pre-registration, Verilator harness |
| `baseline/` | SymbiYosys / rIC3 encodings and sweep scripts |
| `eval/` | Evaluation scripts and `results/` |
| `paper/`, `artifact/` | Paper sources, reproduction package |
| `orchestration/` | Task tickets, agent reports, reviews, decision records |
| `research/` | Plan, audit, literature notes |

## Toolchain
- Lean `v4.37.0` (via elan), Mathlib `v4.37.0`. Build: `lake exe cache get && lake build`.
- Yosys, SymbiYosys, Verilator, rIC3: OSS CAD Suite (2026-12-17) in WSL Ubuntu at `~/tools/oss-cad-suite`, called through `scripts/eda.sh`.
