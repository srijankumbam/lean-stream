# ADR-003: Novelty statement widened to six nearest neighbors

Date: 2026-12-18. Status: accepted. The student delegated the open decisions ("go ahead with whatever you need to
do"), and the orchestrator took the recommendation from the literature reviews.

## Context
`research/RESEARCH_PLAN.md` section 1 named four nearest neighbors (Lilac, OptiLean, NoC-Out, InfiniVerif) and
requires the novelty statement to match the paper's related-work section word for word. T-004 found two further
Lean 4 works that a reviewer would raise. CircuitProver (Lean 4, parameterized designs, a reusable proof library) was
read in full in T-007. Graphiti (Lean 4, valid/ready dataflow circuits) was read in full in the project's December 17
gap check.
T-007's full-text reads also sharpened the OptiLean row.

## Decision
The novelty statement names six neighbors. None combines all four properties of the claim:

| Neighbor | Missing |
|---|---|
| Lilac (ASPLOS 2026) | machine-checked proofs (it uses a type system and an SMT solver), backpressure (input-dependent timing must use latency-insensitive interfaces), latency bounds (it checks hazard freedom), existing Verilog (its own HDL) |
| OptiLean (Huawei, Dec 2026) | Verilog input, arbitrary backpressure (it assumes bounded fairness and a credit limit), FIFO-depth parameterization (array sizes are proved one at a time), a reusable valid/ready library |
| NoC-Out (Aug 2026, Rocq) | output backpressure, cycle bounds, channel-size parameterization |
| InfiniVerif (HKUST, NeurIPS 2026 workshop) | cycle bounds (its deadlock freedom means eventual response), parameterized results (its translator keeps parameters symbolic, but every case study is one fixed configuration), a reusable theory (its proofs are per-design LLM output) |
| CircuitProver (HKUST, Jul 2026, Lean 4) | Verilog input (it translates Chisel), cycle bounds, backpressure, handshake, FIFO or arbiter results in its reusable library |
| Graphiti (ASPLOS 2026, Lean 4) | cycle bounds (it proves functional refinement of dataflow graphs), latency-bounded composition (it has no latency-insensitive composition theory), existing Verilog (its own dataflow components) |

Evidence per row: **all six neighbors were read in full text.**
- **OptiLean, NoC-Out, CircuitProver:** `research/reports/T-007` sections 2.1, 2.2 and 2.4. The two additions to the
  OptiLean row come from App. D (`BoundedFair`, `CreditLimit 2`) and App. F (per-size array proofs).
- **Lilac, InfiniVerif, Graphiti:** the project's gap checks of December 17, 2026, kept in the private research notes
  (not in the public repository).
  - Lilac: type system plus SMT, with no proof assistant. Its latency-abstract interfaces cover static timing only;
    input-dependent timing must use latency-insensitive interfaces.
  - InfiniVerif: full PDF read. A CIRCT translator keeps parameters symbolic, but each case study is one fixed
    configuration. "Deadlock freedom" means eventual response, and no bounded-latency theorem is stated.
  - Graphiti: functional refinement of abstract dataflow graphs. It has no latency-insensitive composition theory,
    and deadlock avoidance is left to an unverified buffer-placement step.
- Correction (2026-12-18): an earlier version of this ADR marked Lilac, InfiniVerif and Graphiti as read at abstract
  level only. That came from the public reports T-004 and T-005, which did not know of the earlier full-text checks.

## Where it is kept in sync (word for word)
1. `research/RESEARCH_PLAN.md`, section 1 (repository copy).
2. The project's private research-plan copy, section 1 only.
3. `paper/sections/related.tex`, "The gap" paragraph. The six neighbors are in bold in Table I.

## Consequences
- Any later change to a row is made in all three places at once.
- Only Lu and Zhao (xMAS plus network calculus) remain at abstract level among the works in Table I; their full text
  was not accessible.
