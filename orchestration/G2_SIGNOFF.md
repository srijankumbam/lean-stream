# G2 sign-off guide: spec v3

> **Signed off on 2026-12-18** (orchestration/DECISIONS/ADR-002-G2-spec-signoff.md). The student approved spec v2
> conditionally on 2026-12-17 ("As long as those choices will hold up under academic review go ahead"). Two
> academic reviews (R-002, R-003) found choice 7 false as written, so spec v3 fixes it. The student answered
> "Approve all" on 2026-12-18. The final answers are in section 8. The statements are now locked by `spec.lock`.

Gate G2 is the student's sign-off on the definitions and theorem statements in `StreamLib/Spec/`. After sign-off,
`spec.lock` freezes them. Agents then write proofs against them and can't change what is proved. Later changes need a
decision record (ADR) that the student approves.

This guide explains each definition in plain language, then lists the design choices you're approving. Spec v2 already
includes every fix from the adversarial review (`orchestration/reviews/R-001.md`).

## 1. The model in one paragraph

Time is a sequence of clock cycles 0, 1, 2, ... A **channel** (`Chan`) is three signals over time: `valid`, `ready` and
`data`. A **transfer** happens in a cycle where `valid` and `ready` are both high. A **stall** is a cycle where `valid`
is high but `ready` is low: the sender has data and the receiver refuses it. That is backpressure. A **stage** (`Stage`)
is a synchronous circuit with one input channel and one output channel, written as a state machine. The
**environment** (`Env`) is everything outside the stage: what the upstream sender offers each cycle, and when the
downstream receiver is ready. Every theorem holds for *all* environments in which the upstream sender obeys one rule.

## 2. Definitions (file `Chan.lean`)

| Name | Meaning |
|---|---|
| `fire t` | A transfer happens at cycle `t`. |
| `stall t` | Data is offered at cycle `t` but not accepted. |
| `count t` | How many transfers happened before cycle `t`. The transfer at cycle `t`, if any, is number `count t`. |
| `transfers t` | The list of data values transferred before cycle `t`, oldest first. |
| `stalls a b` | Number of stall cycles in the window from `a` up to, but not including, `b`. |
| `TransferAt k t` | Transfer number `k` happens at cycle `t`. |
| `SourceStable` | The AXI-Stream rule for senders: once `valid` goes high, it stays high with the same data until the transfer happens. This is the only assumption about the upstream sender. |
| `NoLongStall r` | The receiver never stalls for `r` cycles in a row. Used only by the optional fairness-based bound. |

## 3. Stages (file `Stage.lean`)

A stage has a start state (`init`) and three functions:
- `fwd`: from the state and the input `valid`/`data`, compute the output `valid`/`data`. **It cannot see the downstream
  `ready`.** This is the AXI rule "valid must not depend on ready", and it's what makes chaining stages well-defined.
- `bwd`: compute the input `ready`. It *may* depend on the downstream `ready` in the same cycle (as a bypass register
  does).
- `next`: the next state.

`seq a b` (written `a ⨾ b`) chains two stages: `a`'s output feeds `b`'s input.

## 4. Contracts (file `Contracts.lean`)

All of these are stated "for every admissible environment", meaning every environment whose upstream sender obeys
`SourceStable`. The downstream `ready` can be anything.

| Contract | Plain meaning |
|---|---|
| `Refines s F` | Safety. What comes out is, in order, a prefix of `F` applied to what went in. For a buffer, `F` is the identity: nothing dropped, duplicated or reordered. |
| `Capacity s n` | At most `n` items are inside the stage at any moment. |
| `OutStable s` | The stage's own output obeys the AXI sender rule, so another stage can safely consume it. |
| `LatencyBound s L` | If item `k` enters at cycle `tIn`, it has left by cycle `T` whenever `T ≥ tIn + L + (downstream stalls from tIn through T)`. Every cycle the receiver refuses data pushes the deadline back one cycle; nothing else may. If the receiver refuses forever, no deadline applies, so the theorem stays true and meaningful under any backpressure. |
| `AcceptBound s A` | If the sender offers data at cycle `t`, the stage accepts it within `A` cycles, plus one cycle for each downstream stall in the window. This rules out a stage that simply stops accepting. |
| `StallBound s B` | Over any window, the stage refuses its sender at most `B` more cycles than its receiver refuses it. True with a small `B` for wires, skid buffers and FIFOs; false for a register that inserts a bubble after every item. |
| `FairLatencyBound s r G` | If the receiver never stalls `r` cycles in a row, every item leaves within `G` cycles. A plain absolute bound for readers who prefer one. |
| `NonVacuous s` | Some admissible run actually moves an item in and out. Blocks the trick where a stage that never accepts anything satisfies every other contract. |
| `StreamContract` | All of the above bundled together. A block is "verified" only when it satisfies the whole bundle. |

## 5. Composition statements (the library's main theorems)

These are stated in the spec and proved later in `StreamLib/Proofs/`.
- `SeqRefinesStatement`: if `a` and `b` are each safe, `a ⨾ b` is safe.
- `SeqLatencyGeneralStatement`: latency of `a ⨾ b` is at most `La + Lb + Ca × Ab` (`Ca` = capacity of `a`, `Ab` =
  acceptance bound of `b`). Valid even for bubble-inserting stages.
- `SeqLatencyStallStatement`: when `b` has a stall bound `Bb`, latency is at most `La + Lb + Bb`. This gives latency
  linear in the number of stages for skid buffers and FIFOs.

The review proved that the "obvious" bounds `La + Lb` and `La + Lb + Cb` are **false** (Lean counterexamples in
`orchestration/reviews/R-001/Exp2_LatencyComposition.lean`). The two statements above are the reviewer's corrected
candidates. If a proof attempt finds one false, it is revised through an ADR.

## 6. Choices you are approving

1. **Stall-relative latency** as the primary latency notion, with a closed window `[tIn, T]`. The alternative,
   fairness-based absolute bounds, is kept as a secondary contract.
2. **The only environment assumption is AXI source stability.** Downstream readiness is completely arbitrary.
3. **"valid must not depend on ready"** is built into the `Stage` structure. RTL that violates it can't be modeled.
   All 9 pre-registered blocks obey it. Seven are single-input stages; `axis_arb_mux` and the credit converter use
   the extension interfaces `ArbStage` and `CreditSender` (section 7), which keep the same rule.
4. **No reset input.** `init` is the state just after reset is released. Each block model states its reset state.
5. **One output beat per input beat** for the timing contracts. The width converter and the ITCH parser need a
   beat-mapping extension, drafted in section 7.1.
6. **FIFO latency grows with depth**: `L` is linear in `n`, since items queued earlier must leave first. The claim is
   "a cycle bound for every depth `n`", not "a bound independent of `n`". An occupancy-aware companion theorem gives
   the sharp version.
7. **The two composition statements above** are the library's headline theorems, as candidates.

## 7. Spec extensions (drafted in W-001; they add to the spec and change nothing above)

Four new files, each with plain-language comments. None of them changes `Chan.lean`, `Stage.lean` or `Contracts.lean`.
Each one was checked on small concrete models in `orchestration/reviews/W-001/` (scratch, not part of the library).
The numbers below come from those bounded runs. They are evidence, not proofs.

### 7.1 Beat mapping (file `BeatMap.lean`): width converters and the ITCH parser

Some blocks don't turn one input beat into one output beat. The 8-to-32 width converter needs four input bytes (fewer
if `tlast` ends the packet early) for one output word. The 32-to-8 converter turns one word into up to four bytes.
The ITCH parser turns a whole message into one command, and some messages into none. Which input beat finishes an
output beat depends on the data (`tlast`, `tkeep`, message type), not on timing.

So a **beat map** `N` says how many output beats the input received so far has fully determined. For a block whose
functional spec is `F`, `N` is just "the length of `F` of the input so far". The new contracts:
- `LatencyBoundMap`: once an input beat completes output beat `j`, that output beat leaves within `L` cycles plus
  downstream stalls. For a downsizer `L` includes the width ratio, since the bytes leave one per cycle.
- `CapacityMap`: at most `n` determined output beats are waiting inside. Half-built words don't count.
- `NonVacuousMap`, and the bundle `BeatMapContract`.
- `Refines`, `OutStable` and `AcceptBound` are used unchanged.

With the one-to-one map, each new contract is **exactly** the old one. This is proved in
`W-001/Exp1_BeatMap.lean` (`beatMapReduces`). `StallBound` is left out of the bundle on purpose: a 32-to-8 downsizer
refuses input three cycles in four with no downstream stall, so it fails `StallBound` for every constant. The runs
confirm this: the needed constant grows with run length. Toy results: upsizer `L = 1`, `A = 0`; downsizer `L = 4`,
`A = 3`.

**You are approving:** the beat map as a function of the input data, with `N = length of F` in the bundle.
**Left open:** composing two beat-mapped stages (needed only if `parser_top` isn't proved as one stage) and a
rate-aware stall bound for downsizers.

### 7.2 Arbiter bounded wait (file `Arbiter.lean`): `axis_arb_mux`

An arbiter has several inputs and one output, so it gets its own structure, `ArbStage n`, with `n` input channels.
The AXI rule is still built in: the output's `valid` can't depend on downstream `ready`.

`axis_arb_mux` keeps a port's grant until that port sends the last beat of its packet. If the port stops sending in
the middle of a packet, every other port waits forever, even with the output always ready (review R-001 F-7). So
bounded wait needs three assumptions about the senders, all stated explicitly:
1. a packet-end flag `isLast` on the data (the `tlast` bit),
2. a maximum packet length `P`,
3. no long pauses inside a packet: once a packet has started, the next beat is offered within `gap` cycles.

`BoundedWait W`: if port `i` offers data at cycle `t`, it is accepted within `W` cycles plus downstream stalls.
`RefinesMerge` (safety): each output beat comes from some port. Per port, nothing is dropped, duplicated or
reordered, and packets from different ports are never interleaved. Safety does **not** need assumptions 1-3.
`NonVacuous` requires that every port, on its own, can get data through. That rules out an arbiter that ignores a
port.

Toy round-robin model: the smallest `W` was `(n - 1) * P + n` (every other port sends one maximal packet, plus one
cycle per handover). Packets were never interleaved. Without assumption 3 the wait grows without bound (starvation
reproduced). The exact `W` for `axis_arb_mux` is fixed when its proof is written, since its input and output
registers add a few cycles.

**You are approving:** the three sender assumptions and `ArbStage` as the arbiter interface.

### 7.3 Credit links (file `Credit.lean`): `bsg_ready_to_credit_flow_converter`

In a credit link, the sender starts with `C0` credits, one per free slot in the receiver. It sends only while it
holds a credit, and the receiver returns a credit pulse for every `d` slots it frees (`d` is `decimation_p`). The
forward channel has no `ready`, so a beat the receiver can't take is simply lost. The BaseJump block is the sender
side: it is ready exactly when its credit counter isn't zero.

Sender contracts:
- `CreditSafe`: it never sends a beat it has no credit for, so outstanding credits never exceed `C0`. A credit
  returned in one cycle can be used from the next. This must hold even if the receiver misbehaves.
- `CreditLive`: if it holds a credit and data is offered, it accepts at once. This assumes the receiver returns
  credits honestly. The runs show this assumption is needed: over-returning makes the hardware counter wrap.
- `PassThrough`: it adds no buffering or delay. `NonVacuous` requires sending beat number `C0`, which can only happen
  with a returned credit.

`creditLink` closes the loop between the sender and any receiver `Stage`, with return latency `R`, and is itself a
`Stage`. So every contract in section 4 applies to the whole link. The loop is well-defined because a credit only
reaches the sender's counter register, never its `valid` or `ready` in the same cycle. Four statements (candidates,
like section 5):
- **No overflow:** if `C0` is at most the receiver's room `D`, no beat is ever lost.
- **Latency:** the link's latency is the receiver's latency.
- **Acceptance:** data is accepted within one credit round trip (`receiver latency + R + 1`) plus downstream stalls.
  This needs `C0 ≥ d`; with fewer credits the receiver can empty without ever completing a pulse, and the link stops
  for good (reproduced).
- **Throughput:** if the credits cover the round trip (`C0 ≥ L0 + R + d`, with `L0` the receiver's empty latency
  from 7.4), the link refuses its sender at most `R + d` cycles more than downstream refuses it: full speed whenever
  downstream allows. Below that threshold the runs show no constant works. The constant `R + d` was found by the
  runs, and it did not change when the receiver's latency did.

The runs also show overflow when `C0 > D`, as expected.

**You are approving:** the sender as its own structure with a credit input, the honesty assumption for liveness, and
the link modeled as one `Stage`.

### 7.4 Occupancy-aware FIFO latency (file `FifoOccupancy.lean`)

Section 6 item 6 says FIFO latency must grow with depth, because items queued earlier leave first. The sharp version
counts the queue instead: an item that finds `o` items already inside leaves within `L0 + o` cycles plus downstream
stalls, where `L0` is the latency through an empty FIFO. `L0` does not depend on depth.

On the shift-register FIFO model, `L0 = 1` at every depth from 1 to 5, while the plain latency constant is
`depth - 1`. Together with `Capacity n`, the new statement gives back the plain bound `LatencyBound (L0 + n)`. This
is proved in `W-001/Exp4_FifoOccupancy.lean`. A second non-vacuity condition, `NonVacuousQueued`, requires a run
where an item really does wait behind another one. That rules out stages that never queue.

**You are approving:** occupancy measured as "accepted so far minus delivered so far" at the cycle the item enters.

## 8. Final decisions (ADR-002, 2026-12-18)

1. **Spec v3** (R-003 section 3). `SeqLatencyGeneralStatement` was false in v2: a stage that emits beats it never
   received breaks it (Lean counterexample in `orchestration/reviews/R-003/Exp1_SeqGeneralRefuted.lean`). It now
   assumes `NoSpurious` (a stage never outputs more beats than it has accepted). That follows from `Refines id`, so
   real blocks lose nothing. New statements: `RefinesNoSpuriousStatement`, `SeqCapacityStatement`,
   `SeqOutStableStatement`, `NonVacuousOfBoundsStatement`, and `SeqContractStatement`, so the whole `StreamContract`
   bundle composes. `SeqRefinesStatement` and `SeqLatencyStallStatement` are unchanged.
2. **Headline theorem:** `SeqLatencyStallStatement` (latency linear in the number of stages).
3. **(a) Arbiter:** the three source assumptions are accepted. The mid-packet starvation of `axis_arb_mux` is
   reported as an evaluation finding (RQ5).
4. **(b) Credit:** honest credit return is assumed for liveness only. Safety needs no assumption.
5. **(c) Credit constants:** the stall constant `R + d` and the threshold `C0 ≥ L0 + R + d` are proof targets, and
   each statement claims only a sufficient condition. Tightness is claimed only where proved. Bounded runs suggest the
   threshold is tight for `d = 1` and are inconclusive for `d = 2`.
6. **(d) Beat-map composition is in scope**, because `parser_top` is `moldudp64_rx` followed by `itch_parser`. New
   statement: `SeqLatencyMapStatement` in `BeatMap.lean`.

The mitigations for choices 1-6 (R-002, R-003) are follow-up proof obligations and wording requirements, tracked in
`orchestration/STATUS.md`.

## Sign-off record

Done on 2026-12-18 (ADR-002). Any later change to a statement in `StreamLib/Spec/` needs a new ADR that the student
approves, and a regenerated `spec.lock`.
