# Proof plan (WP4): from channel lemmas to the nine block contracts

Author: worker Claude session, 2026-12-18. Updated 2026-12-18 with the findings of V-002. Basis: spec v3, signed off in ADR-002 and locked by `spec.lock`; the
block models that T-013 has written so far in `StreamLib/Blocks/`; reviews R-001, R-002, R-003 and V-001.
This is the roadmap Codex executes as proof tickets (P-1 to P-14, section 5).

Ground rules for every proof ticket:
- Proofs go in `StreamLib/Proofs/`. A ticket that needs a spec change stops and reports instead (`spec.lock`).
- The forbidden list is the same as for the library: no `sorry`, `admit`, `axiom`, `native_decide` or
  `implemented_by`. `#print axioms` must show at most `propext`, `Classical.choice` and `Quot.sound`.
- `lake build --wfail` and `bash scripts/check_all.sh` must pass.
- Each ticket reports manual proof lines per theorem (RQ3 evidence). **RQ3 reporting rule (V-002):** report manual
  per-block or per-instance proof lines separately from shared tooling, which is a one-time cost and is never
  amortized silently. Baseline from T-013: 247 manual per-instance refinement lines, against about 527 lines of shared
  tooling (`ProofTools`, `SrlProofTools`, `ParallelMuxProofTools`) plus the `graph_cells.py` generator.
- **Post-reset seeds (V-002, V2-1).** A block's reset leaves unreset payload registers (RAM, data registers) with
  arbitrary values. The netlist refinements therefore reach the model's *seeded* post-reset state
  (`afterReset … .init`, payload arbitrary), not the single canonical `init`. Every contract proof for a block model
  must hold for **every** post-reset seed. Either state the contract for the seeded stage, quantified over the
  payload arguments of `afterReset`, or prove a generic payload-independence lemma once and apply it. A proof for
  one fixed `init` alone does not close the reset-to-contract chain and is sent back.
- No trial files under `StreamLib/`: `check_all.sh` builds every file there (V-001, issue T10-4).

## 1. Layers and the lemma dependency graph

```
L0  Chan arithmetic ──► L1  deadline / window lemmas ──► L3  composition theorems ──► L5  block contracts
        │                         ▲                          ▲   (headline: SeqLatencyStall)     ▲
        └──► L2  seq identification ┘                          │                                  │
                                    L4  extensions (BeatMap, FifoOccupancy, Credit, Arbiter) ───────┘
L6  obligations from the reviews (bridge, closed-loop Env, reset reachability), beside L3 to L5
```

### L0. Channel arithmetic (`Proofs/Chan.lean`)
All of these are about one `Chan`, by induction on `t`. Several already exist in scratch form in
`orchestration/reviews/W-001` and `R-003` and can be ported.
- `count_succ`, `count_mono`, `count_succ_le` (count grows by at most 1 per cycle), `count_le` (`count t ≤ t`).
- `transfers_length : (c.transfers t).length = c.count t` (proved in W-001 Exp1). `transfers_prefix_mono`
  (`a ≤ b → transfers a <+: transfers b`). `transfers_getElem` (the `k`-th transfer is the data at the cycle where
  `TransferAt k`).
- `stallCount_mono`; `stalls_add` (`a ≤ b ≤ c → stalls a c = stalls a b + stalls b c`); `stalls_le_len`
  (`stalls a b ≤ b - a`); `stalls_succ` (proved in R-003 Exp1).
- `transferAt_unique` (index `k` fires at most once). `exists_transferAt_of_count_lt` (if `count a ≤ k < count b`,
  then `TransferAt k t` for some `t` in `[a, b)`). `count_lt_of_transferAt`.
- `sourceStable_burst`: under `SourceStable`, if `valid t` holds and there is no transfer in `[t, u)`, then `valid`
  stays high and `data` is constant on `[t, u]`. The burst lemma that R-001 F-2 and R-003 section 1.2 rely on.

### L1. Deadline and window lemmas (`Proofs/Window.lean`)
These turn every timing contract into a statement about one concrete cycle, which is what makes the composition
proofs short.
- `fireTime_le_of_latency` (key lemma, R-003 section 1.3): `s.LatencyBound L`, `TransferAt k tIn` on the input and
  `TransferAt k t1` on the output give `t1 ≤ tIn + L + out.stalls tIn t1`. Proof: otherwise `T := t1 - 1` meets the
  deadline condition, a contradiction.
- `fireTime_le_of_accept`: the same for `AcceptBound`.
- `accept_of_window`: acceptance follows from "at most `A` non-stall cycles while waiting". Proved in R-003 Exp1;
  port it. `latency_of_window`: the latency analogue.
- `latency0_of_fire`, `capacity0_of_fire`: proved in R-003 Exp1.
- `nonStalls_of_noLongStall`: a window of `n` cycles with `NoLongStall r` has at least `n / r` non-stall cycles. This
  is the arithmetic behind the bridge (L6).

### L2. Sequential-composition plumbing (`Proofs/Seq.lean`)
- `midEnv a b e`: the environment that `a` sees inside `a ⨾ b` (downstream ready = `b.bwd`), and `bEnv a b e` (input
  = `a`'s output). `seq_state`: `(a.seq b).state e t = (a.state (midEnv a b e) t, b.state (bEnv a b e) t)`.
- Channel identities: `(a.seq b).inChan e = a.inChan (midEnv …)`, `(a.seq b).outChan e = b.outChan (bEnv …)`, and
  the middle channel `a.outChan (midEnv …) = b.inChan (bEnv …)`. These are the only lemmas that unfold `seq`.
- `seq_mid_admissible`: `a.OutStable` and an admissible outer environment make `b`'s environment admissible.

### L3. Composition theorems (`Proofs/Compose.lean`), one per spec statement
| Statement | Depends on | Difficulty |
|---|---|---|
| `SeqRefinesStatement` | L2, prefix lemmas | low |
| `SeqOutStableStatement` | L2 | low |
| `SeqCapacityStatement` | L2 (counts add) | low |
| `RefinesNoSpuriousStatement` | L0 (proved in R-003 `ProposedV3.lean`; port it) | done |
| `NonVacuousOfBoundsStatement` | L0, L1 (always-ready sink, constant source) | low |
| **`SeqLatencyStallStatement`** (headline) | L1 `fireTime_le_of_latency`, `stalls_add`, L2 | medium |
| `SeqLatencyGeneralStatement` (v3) | L0 burst lemma, L1, L2, `NoSpurious` | high (burst counting) |
| `SeqContractStatement` | all of the above | low once they exist |

The argument for the headline theorem: item `k` leaves `a` at `t1`, with `t1 ≤ tIn + La + mid.stalls[tIn, t1)` (L1).
`b`'s `StallBound` gives `mid.stalls[tIn, t1) ≤ Bb + out.stalls[tIn, t1)`. Then `b`'s latency from `t1` finishes the
chain, and the two output-stall windows do not overlap. The general statement needs the burst count: at most `Ca`
stall bursts in the latency case and `Ca + 1` in the acceptance case (R-003 section 1.2).

### L4. Extensions
- **BeatMap** (`Proofs/BeatMap.lean`). Port `BeatMapReducesStatement` (proved in W-001 Exp1). Then
  `SeqLatencyMapStatement` follows the headline argument, plus one lemma: the beat of `a` whose transfer completes
  `b`'s beat `j` was itself completed at `tIn`. This uses `PrefixMono Fa`, `Nb.Mono` and `Refines`.
- **FifoOccupancy**. Port `OccupancyToLatencyStatement` (proved in W-001 Exp4).
- **Credit** (`Proofs/Credit.lean`). Plumbing for `creditLink` (as in L2: sender state, receiver state, pipe,
  decimation counter). Then the statements in order of difficulty: `CreditLinkNoOverflowStatement` (an invariant:
  sent − dequeued < `C0` whenever the sender sends), `CreditLinkLatencyStatement` (the middle channel never stalls,
  so it is admissible and the receiver's latency carries over), `CreditLinkAcceptStatement` (a pulse-counting
  lemma: pulse `p` is emitted at the `p·d`-th dequeue), and `CreditLinkThroughputStatement` (hardest; R + d from
  sweeps, ADR-002 answer (c)).
- **Arbiter**. No generic composition theorem. The work is per block (section 2).

### L5. Block contracts. Section 2.

### L6. Obligations from the reviews. Section 3.

## 2. Per-block contract instantiation

Constants come from three independent sources that agree: the bounded sweeps (R-001 Exp3, W-001, R-003 zoo), the
smallest constants with SymbiYosys counterexamples (T-011 tight bounds), and the composition theorems. "Proof route"
says whether a block is proved directly or through a composition theorem. "Derived" means the bundle comes from
`SeqContractStatement` rather than a direct proof.

| Block model (`StreamLib/Blocks/`) | Contract | C | L | A | B | Other | Proof route |
|---|---|---|---|---|---|---|---|
| `AxisRegister.bypass` (REG_TYPE 0) | `StreamContract id` | 0 | 0 | 0 | 0 | | direct; trivial (in fire = out fire) |
| `AxisRegister` simple (REG_TYPE 1) | individual contracts only | 1 | 1 | 1 | none | `NoSpurious` | direct window proofs. It inserts a bubble after every item, so it has **no constant stall bound and can never satisfy the `StreamContract` bundle**. It is the case the v3 general statement exists for. |
| `AxisRegister.stage` (REG_TYPE 2, skid) | `StreamContract id` | 2 | 1 | 1 | 1 | | direct |
| `SkidBuffer.comb` (OPT_OUTREG 0) | `StreamContract id` | 1 | 0 | 1 | 1 | | direct |
| `SkidBuffer.reg` (OPT_OUTREG 1; low power on or off) | `StreamContract id` | 2 | 1 | 1 | 1 | | direct |
| `AxisPipelineRegister.chain` REG_TYPE 2, LENGTH n | `StreamContract id` | 2n | 2n − 1 | n | n | | **derived** by induction on `n` with `SeqContractStatement`; the composition showcase. The SymbiYosys tight bounds match: `LAT = 2n − 1`, `ACC = n`. |
| chain with REG_TYPE 1, LENGTH n | individual contracts | n | max(1, 2(n − 1)) | n | none | | the v3 general statement gives a quadratic bound; prove the tight `2(n − 1)` directly and report both (RQ2) |
| `AxisSrlFifo` DEPTH n | `StreamContract id` + `OccupancyContract` | n | max(1, n − 1) | 1 | 1 | `L0 = 1` | via the abstract FIFO (below) |
| `AxisFifo` DEPTH n, RAM_PIPELINE 1 | `StreamContract id` + `OccupancyContract` | cap + 2 | cap + 1 | 1 | 1 | `L0 = 2` | via the abstract FIFO. Here **cap = `2 ^ addrWidth n`**: the model rounds the RAM up to a power of two, so for non-power-of-two `n` the constants use the rounded capacity. T-011 only checked powers of two; re-check one non-power-of-two point with SymbiYosys. |
| `axis_arb_mux` (model not written yet) | `ArbContract` | n + 2 (one input register per port + output skid) | | | | `W` from proof (toy model: `(n − 1)·P + n`, plus register cycles) | direct; largest single proof |
| `axis_adapter` up, down, bypass (not written yet) | `BeatMapContract` (bypass: `StreamContract id`) | | up 1–2, down ratio + 1 | up 0–1, down ratio − 1 | | | direct; constants from T-017 sweeps |
| `bsg_ready_to_credit_flow_converter` (not written yet) | `CreditSenderContract` | | | | | `C0 = credit_initial_p`, `d = decimation_p`, `Cmax = credit_max_val_p` | direct and short (ready is `cnt ≠ 0`); W-001 Exp3 has the model |
| `parser_top` (not written yet) | `BeatMapContract` | | | | | | `SeqLatencyMapStatement` over models of `moldudp64_rx` and `itch_parser` (ADR-002 (d)) |

**Abstract FIFO (the main proof-reuse device).**
1. Define `QueueFifo cap L0` in `Proofs/AbstractFifo.lean`: a list-backed queue with a given capacity and
   empty-latency `L0`.
2. Prove its whole contract set once, for every `cap`: `StreamContract`, `OccupancyContract` and `StallBound 1`
   (R-002's three FIFO facts).
3. Prove a transfer lemma: if two stages have identical channel traces for every environment, every contract
   transfers between them (`ObsEquiv`, section 4).
4. For each FIFO model, prove `ObsEquiv` with the right `QueueFifo` through a simulation relation (its pointers or
   SRL count, mapped to the queue). This keeps the parametric FIFO proof (gate G3) to one hard proof plus two
   simulations.

## 3. Proof obligations from the reviews (R-002, R-003, V-001)

| # | Obligation | Where | Statement (proposal, section 4) |
|---|---|---|---|
| O-1 | Bridge to absolute bounds: `LatencyBound L → FairLatencyBound r (L*r + r - 1)`, and the same for acceptance | `Proofs/Fair.lean` | `latency_to_fair` |
| O-2 | Closed-loop environment soundness: every causal reactive environment (a sink whose ready may depend on the current valid and data; a source that reacts to past readies) induces an open-loop `Env` with identical channel traces | `Proofs/Reactive.lean` | `reactive_induces_env` |
| O-3 | Reset reachability: from arbitrary register values, the block's reset sequence reaches a netlist state related to `init`. `axis_fifo` needs **two** reset edges (its depth registers sample stale pointers on the first; see the `AxisFifo.lean` docstring). Unreset datapath registers must be existential in the relation. | per instance in `StreamLib/Refinement/`, with T-013's method | `resetReaches` |
| O-4 | The three FIFO facts (R-002 choice 6) | abstract FIFO, section 2 | contracts of `QueueFifo` |
| O-5 | Index-based timing contracts are meaningful only with `Refines`. This is a wording obligation for the paper, not a proof: always state contracts as a bundle. | paper | none |
| O-6 | X-sensitivity of the netlists (V-001 T10-2) | T-016 (translator side, not a proof) | none |
| O-7 | Credit constants: claim tightness only where proved (ADR-002 (c)). Optional `d = 1` tightness: below `C0 = L0 + R + 1`, no constant stall bound exists. | `Proofs/Credit.lean`, optional | `credit_threshold_tight_d1` |

## 4. Proposed shared helper statements (not spec; not to be added to `StreamLib/Spec/`)

These are proposals for `StreamLib/Proofs/`. Codex may rename or split them. Lean signatures are sketches; implicit
arguments are omitted.

```lean
-- L0
theorem Chan.transfers_length (c : Chan α) (t : Nat) : (c.transfers t).length = c.count t
theorem Chan.transfers_prefix_mono (c : Chan α) {a b : Nat} (h : a ≤ b) : c.transfers a <+: c.transfers b
theorem Chan.stalls_add (c : Chan α) {a b d : Nat} (h₁ : a ≤ b) (h₂ : b ≤ d) :
    c.stalls a d = c.stalls a b + c.stalls b d
theorem Chan.stalls_le_len (c : Chan α) (a b : Nat) : c.stalls a b ≤ b - a
theorem Chan.exists_transferAt (c : Chan α) {a b k : Nat} (h₁ : c.count a ≤ k) (h₂ : k < c.count b) :
    ∃ t, a ≤ t ∧ t < b ∧ c.TransferAt k t
theorem Chan.sourceStable_burst (c : Chan α) (hs : c.SourceStable) {t u : Nat} (hv : c.valid t = true)
    (hno : ∀ s, t ≤ s → s < u → c.fire s = false) : ∀ s, t ≤ s → s ≤ u → c.valid s = true ∧ c.data s = c.data t
-- L1
theorem Stage.fireTime_le_of_latency (h : s.LatencyBound L) (he : s.Admissible e)
    (hin : (s.inChan e).TransferAt k tIn) (hout : (s.outChan e).TransferAt k t1) :
    t1 ≤ tIn + L + (s.outChan e).stalls tIn t1
theorem Stage.accept_of_window (A : Nat) (h : ∀ e, s.Admissible e → ∀ t, e.inValid t = true → ∀ n,
    (∀ u, t ≤ u → u < t + n → (s.inChan e).fire u = false) → n ≤ A + (s.outChan e).stalls t (t + n)) :
    s.AcceptBound A
-- L2
def Stage.midEnv (a : Stage σ α β) (b : Stage τ β γ) (e : Env α) : Env α
theorem Stage.seq_inChan  : (a.seq b).inChan e  = a.inChan (Stage.midEnv a b e)
theorem Stage.seq_outChan : (a.seq b).outChan e = b.outChan (Stage.bEnv a b e)
theorem Stage.seq_mid     : (a.outChan (Stage.midEnv a b e)) = b.inChan (Stage.bEnv a b e)
-- Trace equivalence transfers contracts (used by the abstract FIFO and by refinement)
def Stage.ObsEquiv (s : Stage σ α β) (s' : Stage σ' α β) : Prop :=
  ∀ e, s.inChan e = s'.inChan e ∧ s.outChan e = s'.outChan e
theorem Stage.streamContract_of_obsEquiv (h : s.ObsEquiv s') :
    StreamContract s F C L A B → StreamContract s' F C L A B
-- O-1
theorem Stage.latency_to_fair (h : s.LatencyBound L) (hr : 0 < r) : s.FairLatencyBound r (L * r + r - 1)
-- O-2 (one formulation; a source is a function of past readies, a sink of the current valid and data and the past)
structure Reactive (α : Type) where
  src  : List Bool → Bool × α
  sink : List (Bool × α) → Bool × α → Bool
theorem Stage.reactive_induces_env (s : Stage σ α β) (r : Reactive α) :
    ∃ e : Env α, ClosedLoopTrace s r = (s.inChan e, s.outChan e)
-- O-3 (per netlist instance; `Related` is T-013's state relation)
theorem resetReaches (q : RegisterValuation) : Related (resetSeq g q) blockModel.init
```

## 5. Ticket split, order and parallelism

Sizes are relative ("one run" = one Codex session of the T-010/T-013 size).

| Ticket | Content | Needs | Size | Lane |
|---|---|---|---|---|
| **P-1** | L0 and L1, plus the automation: a `@[simp]` set `chan_simps` for `count`, `stalls`, `fire` and `stall` unfolding; a `stall_arith` tactic (unfold, then `omega`); a `bool_cases` tactic (case on the Boolean state and signal atoms, then `decide`/`simp`); and the per-block "state equation" lemma pattern from R-003 Exp1 (`inFire`, `outStall`, `next` as `rfl` lemmas). **Build first**: every later ticket uses it. | spec.lock | 1 run | A |
| **P-2** | L2 plumbing; `SeqRefines`, `SeqOutStable`, `SeqCapacity`, `RefinesNoSpurious`, `NonVacuousOfBounds`; the `ObsEquiv` transfer lemma | P-1 | 1 run | A |
| **P-3** | **Headline** `SeqLatencyStallStatement`, then `SeqContractStatement` | P-2 | 1 run | A |
| **P-4** | v3 `SeqLatencyGeneralStatement` (burst counting) | P-2 | 1 run, risky | C |
| **P-5** | O-1 bridge; O-2 reactive environment | P-1 | 1 run | C |
| **P-6** | Small blocks: bypass, simple register, skid register, both skid buffers (all low-power variants). Contracts quantified over every post-reset seed (`afterReset` payload arguments), per the ground rule. | P-1 | 1 run | B |
| **P-7** | Abstract FIFO with all its contracts (O-4); simulations for `AxisSrlFifo` and `AxisFifo`, for every post-reset seed (arbitrary RAM and pipeline payload). **Gate G3.** G3 concerns the Lean models only; the open netlist refinements (P-14) do not block it. | P-1, P-2 (ObsEquiv) | 2 runs | B |
| **P-8** | Pipeline chains: REG_TYPE 2 derived by `SeqContract` induction; REG_TYPE 1 tight bound proved directly | P-3, P-6 | 1 run | A |
| **P-9** | BeatMap: port the reduction; `SeqLatencyMapStatement`; adapter models (up, down, bypass) and their `BeatMapContract`s | P-3 (pattern) | 2 runs | A |
| **P-10** | Credit: BaseJump sender model and `CreditSenderContract`; link plumbing; no-overflow, latency, acceptance; throughput last | P-2 | 2 runs | C |
| **P-11** | `axis_arb_mux` model (with input registers and output skid) and `ArbContract`; find `W` | P-1 | 2–3 runs | B |
| **P-12** | `parser_top`: models of `moldudp64_rx` and `itch_parser`, their beat-mapped contracts, composition | P-9 | 2–3 runs | A |
| **P-13** | O-3 reset reachability for every instance (Netlist side, with T-013's method) | T-013 done | 1 run | C |
| **P-14** | Netlist-to-model refinements: (a) **the 4 open T-013 instances** Srl16, Fifo4, Fifo16, Fifo64 (route below); (b) arbiter, adapter, credit and parser instances (T-013 pattern); (c) one `encode_surjective` lemma per block family, so the reset theorems quantify over raw register vectors (V2-2) | the matching models | 2–3 runs | B |

**P-14 route for the open FIFO refinements (V-002).** This is a netlist-to-model gap, not a P-7/G3 item. V-002
replayed T-010's 10,000-cycle traces through the four models with 0 mismatches, so the models are right and only the
proofs are missing.
1. Fifo4 first. Normalize the pointer width (`addrWidth 4 = 2` by `decide` or `simp [addrWidth]`) before any bit-vector
   reasoning, and do not use `bv_decide`: its native-reduction axiom fails the allowlist. Use `BitVec.toNat` with
   `omega` and finite case splits.
2. Prove one generic lemma for the Yosys `memory_map` pattern (per-slot write enable plus read mux tree), parameterized
   by address width, so the netlist slice equals `Function.update` / `mem (addr % cap)`. Prove one more for the
   one-hot `$pmux` read (extend `ParallelMuxProofTools`).
3. Split `stepRelated` per register group (pointers, status depths, RAM, read pipeline). Each group is discharged by its
   lemma instead of one whole-netlist `simp`; that causes the `whnf` heartbeat timeouts at depths 16 and 64.
4. `axis_fifo` reset: prove `resetRelated` per edge and compose two edges (`resetTwiceRelated`) to reach
   `AxisFifo.afterReset`.

**Lanes.**
- Lane A (core theory, the critical path to the headline): P-1 → P-2 → P-3 → P-8 → P-9 → P-12.
- Lane B (blocks): P-6 starts right after P-1; then P-7 (G3); then P-11; then P-14.
- Lane C (second Codex lane, or Claude): P-5 and P-4 after P-1/P-2; then P-10; then P-13.

So three lanes are busy from the moment P-1 lands, and nothing waits on the riskiest proof (P-4), which nothing
else depends on. If only one Codex lane runs, the order is P-1, P-2, P-3, P-6, P-7 (G3), P-8, then the rest. That
puts the headline theorem and the FIFO gate first.

**Where automation pays off.** The `bool_cases` / state-equation pattern removed most manual work in R-003 Exp1, and
it is what P-6, P-11 and P-14 need. The `stall_arith` tactic is used in every timing proof. Build both in P-1 and
measure their effect: proof lines with and without them are RQ3 data.

**Review.** Each ticket's report goes to a short Claude review (as V-001), checking statement fidelity against
`spec.lock`, axioms, and that no proof weakens a hypothesis.

## 6. Trusted base (for the paper's threats-to-validity section)

What a reader must trust beyond Lean's kernel, for the end-to-end claim "this third-party Verilog satisfies the
contract":
1. **The specification** (`StreamLib/Spec/`, locked by `spec.lock`): that the contracts say what the paper says
   they say. This is mitigated by the reviews R-001 to R-003 and by the non-vacuity witnesses.
2. **Yosys elaboration and lowering** (`read_verilog` / `read_slang`, `prep`, `flatten`, `memory_map`, `opt_expr`) and
   the **translator** (`translator/`) from Yosys JSON to `StreamLib.Netlist` graphs. Mitigated by T-010
   differential testing against Verilator (0 mismatches, reproduced in V-001).
3. **The `Netlist.Graph` cell semantics** (23 cell types), with zero completion of X values and uninitialized
   registers (T-010 trusted assumption; X-sensitivity is tested in T-016).
4. **The hand-written port maps** in the refinement proofs (`skidInputs`, `axisInputs`, `axisOutputs`, and
   successors): the order in which netlist port bits are matched to model signals (V-002, V2-3). Until the maps are
   generated from the netlist JSON port list, or checked against the port names in `Gen.*`, they are trusted. A wrong
   order would most likely make a proof fail rather than pass.
5. **Parameter values outside the sampled instances**: the symbolic block models stand for the RTL there (Option A,
   ADR-001). They are checked by refinement at every sampled point and by trace replay (V-002).
6. **The reset discipline**: one synchronous reset at start-up (two edges for `axis_fifo`), with no mid-stream reset
   (R-002 choice 4). Reset reachability is proved per instance (O-3, P-13); contracts hold for every post-reset seed
   (ground rule).

