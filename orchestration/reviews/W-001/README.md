# W-001: sanity experiments for the spec extensions

Scratch work by the worker Claude session, not part of the library (not built by `lake build`, not run by
`scripts/check_all.sh`). It checks the four draft extension files in `StreamLib/Spec/` on small concrete models.

Run: `bash orchestration/reviews/W-001/run.sh` (about 5 minutes; output of the last run is in `run_output.txt`).
`run.sh` appends each experiment to `Sim.lean` (shared bounded-run simulator and imports) and checks the result with
`lake env lean`.

Each sweep reports the **smallest** constant that holds on every run up to a horizon `H`, over all valid and ready
masks of length `H` (the arbiter uses 3000 random runs per configuration). A constant that stays the same as `H`
grows is evidence for a true bound; one that grows with `H` shows no constant exists. These are bounded checks,
not proofs.

| File | Proved (Lean, no `sorry`) | Bounded-run results |
|---|---|---|
| `Exp1_BeatMap.lean` | `BeatMapReducesStatement` (1:1 case = existing contracts); `NonVacuousMap` witness | upsizer 4:1 and 2:1, with and without early `last`: `L = 1`, `A = 0`, `C = 1`, refines chunking. Downsizer 1:4 (tkeep-like lengths too): `L = 4`, `A = 3`, `C = 4`; `StallBound` constant grows with `H` (4, 6), so no constant |
| `Exp2_Arbiter.lean` | `ArbStage.NonVacuous` witness for the toy round robin | smallest `W` = `(n - 1) * P + n` for `n = 2, 3`, `P = 1..3`; merge-safe on every run; without continuity, starvation: smallest `W` = `H` (10, 20, 40) |
| `Exp3_Credit.lean` | `CreditSender.NonVacuous` witness for the BaseJump sender model | sender: `CreditSafe`, `PassThrough` on all runs including dishonest credit returns; `CreditLive` on honest runs; liveness fails on some dishonest runs (counter wraps). Link: no overflow when `C0 ≤ D`, overflow when `C0 > D`; latency = receiver's; acceptance within `Lr + R + 1`; stall constant `R + d` when `C0 ≥ L0 + R + d` (receivers with `L0 = 1` and `L0 = 2`); grows with `H` just below the threshold for `d = 1`; deadlock when `C0 < d` |
| `Exp4_FifoOccupancy.lean` | `OccupancyToLatencyStatement`; `LatencyBound L → LatencyOccupancyBound L`; `NonVacuousQueued` witness | `srlFifo n`, `n = 1..5`: `L0 = 1` at every depth; plain `L = max 1 (n - 1)` |

The toy models are not the benchmark RTL. `rrLock` has a registered grant like `arbiter.v` but not
`axis_arb_mux`'s input and output registers; the width converters are simplified `axis_adapter`s. `bsgSender` follows
`bsg_ready_to_credit_flow_converter` and `bsg_counter_up_down_variable` line by line, including the wrapping counter.
