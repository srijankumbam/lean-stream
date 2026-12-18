# Status

Updated 2026-12-18 by Claude (orchestrator). Resumed after the 2026-12-17 usage pause.

## Phase 0 (setup): in progress
| Item | State |
|---|---|
| D0 workstation | Done: Lean v4.37.0 + Mathlib v4.37.0 (cache fetched); OSS CAD Suite 2026-12-17 in WSL (Yosys 0.72, Verilator 5.055, sby, rIC3, abc, bitwuzla, boolector, z3) |
| Agent models | Codex `gpt-6.2-sol` high effort; Antigravity `gemini-4-hydrogen-high` |
| Repository | T-001 done: initial commit b194bae (38 files; CI, hygiene and axiom checks pass, verified by Claude). T-001b done: public at https://github.com/srijankumbam/lean-stream (main = b194bae); first CI run in progress |
| Spec draft (WP3) | v2 after adversarial review R-001 (F-1 off-by-one fixed; F-2 composition via new `StallBound` with two candidate composition statements; F-3 `NoLongStall` replaces `ReadyWithin`; F-4 `StreamContract` bundle + `NonVacuous`, contracts generalized to α→β). Builds. Awaiting the student's G2 sign-off |
| T-002 benchmark pool | Done: 16-block pool, 9-block shortlist (skidbuffer, axis_register, axis_pipeline_register, axis_srl_fifo, axis_fifo, axis_arb_mux, axis_adapter, a BaseJump credit block, an MIT ITCH parser). research/reports/T-002_benchmark_pool.md. Not frozen: pre-registration needs the student. |
| T-003 translator options B/C | Done: CIRCT, Sparkle's parser, slang (elaborated AST), Yosys, InfiniVerif/LeanHardware all specialize parameters. Recommends Option A. research/reports/T-003_translator_options.md |
| T-004 LID / elastic / xMAS prior art | Done (abstract level): gap holds. See research/reports/T-004_lid_elastic_prior_art.md |
| T-005 ecosystem prior art | Done (abstract level): gap holds. See research/reports/T-005_ecosystems_prior_art.md |
| T-006 Option A spike | Done: Yosys JSON -> Lean netlist translator (177 lines); 0 mismatches vs Verilator over 10,000 cycles on skid, simple, FIFO-4, FIFO-8; full one-step refinement of the 8-bit skid netlist to the parametric `AxisRegister.stage` model (reset deasserted). Verified by Claude |

## Full-text results (T-007) and benchmarks (T-008)
- T-007 read 9 sources in full: nothing closes the gap. Sharper novelty: OptiLean (no Verilog; bounded-fairness and
  credit-limited backpressure; router proofs n = 2..10 only), NoC-Out (sink consumes immediately; eventual delivery;
  1-flit channels), CircuitProver (Chisel input; no timing, handshake, FIFO or arbiter lemmas). Lu & Zhao (TCAD 2018 /
  TOMACS 2017) still unread: needs institutional IEEE/ACM access.
- T-008: all 9 shortlisted blocks verified against source with pinned commits; Yosys reads all of them (ITCH parser via
  yosys-slang). basejump_stl license is Solderpad 0.51 (T-002 said BSD). Pre-registration draft:
  research/reports/T-008_PREREGISTRATION_draft.md, awaiting the student's review and freeze.

## Literature findings to act on (from T-004, T-005)
- Gap holds at abstract level. Full-text reads still required before the novelty table is frozen: OptiLean,
  NoC-Out, Fjfj (PLDI 2025), CircuitProver (now described as having a reusable Lean library for parameterized
  hardware: must check what it covers), Carloni 2001, Krstić et al. 2006, GeNoC TODAES 2012, Vigil, CktFormalizer.
- New must-cite related work: xMAS + network calculus (Lu & Zhao, TOMACS 2017 / TCAD 2018: analytical worst-case
  delay under credit backpressure, not mechanized); NCCoq (Coq network calculus, Boyer/Roux: mechanized delay bounds
  for packet networks); xMAS and GeNoC in ACL2; SELF / synchronous elastic networks; Vigil (SJTU, Dec 2026: SMT-based
  unbounded liveness on SystemVerilog).
- Possible translator Option D for G1: VerilLean (Lean 4 Verilog semantics, companion to OOPSLA 2025 VerilRocq).
- Watch list additions: Vigil, VerilLean, OptiLean's now-public repository (huawei-csl/optilean).
- Full-text reads need a tool that can fetch PDFs; Antigravity's headless runs can't. Claude's web-fetch agent can.

| T-009 spec review | Done: R-001, 8 findings (2 critical, 2 high), all with Lean witnesses; applied in spec v2 |
| Pre-registration | Frozen: commit 30117f4 (local, not yet pushed) |

| Worker session | `lean-worker` (Claude): all direct work. W-001 done: draft extensions BeatMap, Arbiter, Credit, FifoOccupancy (StreamLib/Spec/), wired into StreamLib/Spec.lean; build + check_all pass (121 theorems); G2 guide section 7.1-7.4. Open student questions: arbiter source assumptions, credit honesty assumption, credit constants (sweep-derived), beat-map composition. Now on R-003 (G2 academic review, Choice 7 fix) |
| T-010 translator v1 | Codex run finished; report orchestration/reports/T-010.codex.md; NOT yet verified |
| T-011 baseline harness | Antigravity run finished; report orchestration/reports/T-011.antigravity.md; NOT yet verified |

| 2026-12-18 dispatch | Worker: finish R-003, then verify T-010/T-011 (V-001). Codex T-013: parametric models of the 1:1 blocks + per-instance netlist refinements. Antigravity T-014: hand-written invariant cost for the 45 induction failures (quota 100% / 79% weekly at dispatch) |

| V-001 (worker) | T-010 VERIFIED WITH ISSUES (rerun byte-identical; 500k cycles, 0 mismatches; issues -> T-016). T-011 VERIFIED WITH ISSUES (closed-window monitors correct; reorder mutant caught; issues -> T-017; IC3/PDR is the main comparator). check_all currently fails only on T-013's in-progress StreamLib/Refinement/Trial.lean |
| Proof plan | orchestration/PROOF_PLAN.md (worker): layers L0-L6, per-block constants, review obligations O-1..O-7, tickets P-1..P-14 in 3 lanes. P-1 DONE as T-018 (Codex): 30 theorems + 3 automation tools (simp set, stall_arith, bool_cases), 187 manual proof lines; its own checks pass. check_all is blocked by forbidden axiom dependencies in T-013's in-progress refinement proofs: check when T-013 reports. Notes: REG_TYPE=1 has no constant stall bound (can't satisfy the bundle); the REG_TYPE=2 pipeline is the composition showcase; FIFOs are proved once through an abstract list FIFO plus ObsEquiv |
| Queued | T-015 (Codex, spec.lock) after the worker applies v3; T-016 (Codex, translator follow-ups) after T-015; T-017 (Antigravity, 4 more baseline wrappers + cleanup) after T-014 |

| Paper (WP9) | First draft: paper/main.tex (IEEEtran), sections/background.tex, sections/related.tex (13-row comparison table), refs.bib (51 entries, all checked via Crossref/DataCite/arXiv API; SELF DOI corrected to ...1147077), CITATIONS.md. Not compiled: no TeX on the machine. Pending student decisions: widen the novelty statement to CircuitProver + Graphiti; install TeX |

| T-013 (Codex) | Done: models for skidbuffer, axis_register 0/1/2, pipeline, srl/ram FIFO; refinements for 11 of 15 instances + AdapterBypass; Srl16, Fifo4/16/64 open (route via the abstract FIFO, P-7). check_all passes (642 theorems, orchestrator rerun). Worker verifying (V-002) |
| T-014 (Antigravity) | Done: strengthening invariants for the induction failures (per-slot loops; ~40-line potential for pipeline latency); 243 jobs (183 PASS); 15/15 negative checks FAIL as expected. Worker verifying (V-002) |
| V-002 (worker) | T-013 VERIFIED WITH ISSUES (12 refinements genuine; 247 manual lines plus ~527 shared tooling; the open FIFO models replay T-010 traces with 0 mismatches; the open refinements move to P-14). T-014 VERIFIED WITH ISSUES (sound and non-vacuous; cost presentation unfair: unique text ~249 lines, not 578; depth wording; threats) -> T-022. INCIDENT: a harness script overwrote baseline/invariants/invariant_metrics.json; restored, but byte identity can't be proven because baseline/ is untracked. Commit batch is overdue |
| 2026-12-18 proof lanes | Codex: T-019 (P-2 seq plumbing/closure/ObsEquiv), T-020 (P-6 small-block contracts), T-021 (P-5 bridge + reactive env). Antigravity: T-017 (4 more baseline wrappers). Queued: T-016 (translator follow-ups), import wiring after T-019..T-021, then P-3 (headline), P-7 (G3), P-4 |

## Gates
- G1 (translator option): DECIDED, Option A (ADR-001). VerilLean ruled out (T-007). T-006 tests feasibility.
- G2 R-003 FINAL (worker): agrees with R-002 on all 7 choices. The v3 diff (R-003 section 3) adds `NoSpurious` to the general composition statement plus closure statements; the stall-based statement becomes the headline. The 81-pair sweep finds violations only of the v2 general statement. APPROVED 2026-12-18 ("Approve all"): ADR-002. Spec v3 APPLIED by the worker (build + check_all pass, 234 theorems). spec.lock DONE (T-015): 291 elaborated declarations; `--check` passes (orchestrator rerun); a statement mutation fails and a docstring mutation passes, as designed; hooked into check_all + CI. Full check_all to be rerun after T-013 finishes (it was editing files during T-015's runs).
- G2 (spec sign-off): CONDITIONALLY APPROVED by the student ("As long as those choices will hold up under academic review go ahead"). Condition check: Antigravity R-002 (T-012) + worker academic review. Final if no choice is DOES NOT HOLD; then ADR-002 and spec.lock.
  R-002 (Antigravity) result: choices 1-6 HOLD WITH MITIGATION; choice 7 DOES NOT HOLD (`SeqLatencyGeneralStatement` false, Lean counterexample). G2 NOT final. R-003 (DRAFT, orchestration/reviews/R-003.md): choice 7 refutation independently proved (R-003/Exp1_SeqGeneralRefuted.lean); spec-v3 diff (add `a.NoSpurious` + closure statements) typechecks; SeqLatencyStallStatement survives (argument only). Remaining: fold in zoo-sweep results (R-003/run_output.txt, finished, unread), proofread, summary. Credit sweep at decimation d=2 (not saved elsewhere): at C0=3 (below threshold 4) the smallest stall constant was 3 at horizons 6 and 8, then 4 at 10 and 11. Inconclusive. C0 >= L0+R+d is tight only for d=1 so far; sufficient for d=2. Record this in R-003 and the W-001 handover note on resume. The student reviews the v3 diff before G2 is final.

## Known issues
- Codex's Windows sandbox runs commands as a separate user (`codexsandboxoffline`). That user can't reach the WSL
  Ubuntu distro (EDA tools), and files it creates (the empty `.git`) are owned by the wrong account. T-001 stopped
  with nothing committed. Resolved: the student approved running Codex unsandboxed (`-s danger-full-access`).
- Antigravity headless runs can't approve shell commands; research tickets run with web and file tools only.
  Tickets that need a shell (harnesses, sweeps) need an allow-rule decision from the student.
