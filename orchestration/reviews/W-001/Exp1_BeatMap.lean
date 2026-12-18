/-
W-001 Experiment 1: beat-mapped timing contracts (`StreamLib/Spec/BeatMap.lean`). Appended to `Sim.lean` by
`run.sh`. Scratch, not part of the library.

  1. Proof of `BeatMapReducesStatement`: with `N = List.length` the beat-mapped contracts are exactly the existing
     ones.
  2. Toy upsizer (`r` input items per output word, a word also ends early at a `last` item; like `axis_adapter`
     8 -> 32 with `tlast`) and toy downsizer (one input word of 1..r bytes, sent one byte per cycle; like
     `axis_adapter` 32 -> 8 with `tkeep`). Bounded sweeps give the smallest `L` for `LatencyBoundMap`, `A` for
     `AcceptBound`, `C` for `CapacityMap`, and `B` for `StallBound`; the downsizer's `B` grows with the horizon, which
     is why `StallBound` is not in `BeatMapContract`.
  3. `NonVacuousMap` witness for the upsizer.
-/

open StreamLib

namespace W001.Exp1

/-! ### 1. The 1:1 case reduces to `Contracts.lean` -/

theorem transfers_length {α : Type} (c : Chan α) : ∀ t, (c.transfers t).length = c.count t
  | 0 => rfl
  | t + 1 => by
    simp only [Chan.transfers, Chan.count, List.length_append, transfers_length c t]
    split <;> simp

theorem completesAt_oneToOne {α : Type} (c : Chan α) (j tIn : Nat) :
    c.CompletesAt BeatMap.oneToOne j tIn ↔ c.TransferAt j tIn := by
  simp only [Chan.CompletesAt, Chan.TransferAt, BeatMap.oneToOne, transfers_length]
  constructor
  · rintro ⟨hf, h1, h2⟩
    simp only [Chan.count, hf, ite_true] at h2
    exact ⟨hf, by omega⟩
  · rintro ⟨hf, hc⟩
    refine ⟨hf, by omega, ?_⟩
    simp only [Chan.count, hf, ite_true]
    omega

theorem beatMapReduces : BeatMapReducesStatement := by
  intro σ α β s n L
  refine ⟨?_, ?_, ?_⟩
  · simp only [Stage.CapacityMap, Stage.Capacity, BeatMap.oneToOne, transfers_length]
  · simp only [Stage.LatencyBoundMap, Stage.LatencyBound, completesAt_oneToOne]
  · simp only [Stage.NonVacuousMap, Stage.NonVacuous, completesAt_oneToOne]

/-! ### 2. Toy width converters -/

/-- Upsizer: collects input items into a word of `r` items, or fewer if an item satisfies `last`. The finished word
goes to an output register; the input is ready unless this item would finish a word while the output register stays
full. Item values are the source's item indices, so `last` is a pattern over item indices. -/
def upsizer (r : Nat) (last : Nat → Bool) : Stage (List Nat × Option (List Nat)) Nat (List Nat) where
  init := ([], none)
  fwd st _ _ := match st.2 with | some w => (true, w) | none => (false, [])
  bwd st _ x outR := !(st.1.length + 1 == r || last x) || st.2.isNone || outR
  next st v x outR :=
    let out1 := if outR then none else st.2
    let completes := st.1.length + 1 == r || last x
    let ready := !completes || st.2.isNone || outR
    if v && ready then
      (if completes then ([], some (st.1 ++ [x])) else (st.1 ++ [x], out1))
    else (st.1, out1)

/-- Output words determined by the first `k` items (the upsizer's beat map `N`, as a function of `k`). -/
def upWords (r : Nat) (last : Nat → Bool) (k : Nat) : Nat := Id.run do
  let mut words := 0
  let mut fill := 0
  for i in [0:k] do
    fill := fill + 1
    if fill == r || last i then
      words := words + 1
      fill := 0
  return words

/-- Downsizer: input item `x` is a word of `len x` bytes (`1 ≤ len x ≤ r`), sent one byte per cycle. State: current
word, next byte position, bytes left. The input is ready when the current word is done or its last byte leaves now. -/
def downsizer (len : Nat → Nat) : Stage (Nat × Nat × Nat) Nat (Nat × Nat) where
  init := (0, 0, 0)
  fwd st _ _ := (st.2.2 > 0, (st.1, st.2.1))
  bwd st _ _ outR := st.2.2 == 0 || (st.2.2 == 1 && outR)
  next st v x outR :=
    let ready := st.2.2 == 0 || (st.2.2 == 1 && outR)
    let st1 := if st.2.2 > 0 && outR then (st.1, st.2.1 + 1, st.2.2 - 1) else st
    if v && ready then (x, 0, len x) else st1

def downBytes (len : Nat → Nat) (k : Nat) : Nat := ((List.range k).map len).sum

open W001.Sim in
def reportUp (r : Nat) (lastMask H : Nat) : String :=
  let last := fun i => bit lastMask i
  let s := upsizer r last
  let N := upWords r last
  let l := sweepMax s H fun run => minLatMap (counts run) N
  let a := sweepMax s H fun run => minAccept (counts run)
  let c := sweepMax s H fun run => minCapMap (counts run) N
  let b := sweepMax s H fun run => minStall (counts run)
  s!"upsizer r={r} lastMask={lastMask} H={H}: L={l} A={a} C={c} B={b}"

open W001.Sim in
def reportDown (lens : List Nat) (H : Nat) : String :=
  let len := fun i => lens.getD (i % lens.length) 1
  let s := downsizer len
  let N := downBytes len
  let l := sweepMax s H fun run => minLatMap (counts run) N
  let a := sweepMax s H fun run => minAccept (counts run)
  let c := sweepMax s H fun run => minCapMap (counts run) N
  let b := sweepMax s H fun run => minStall (counts run)
  s!"downsizer lens={lens} H={H}: L={l} A={a} C={c} B={b}"

-- Upsizer, 4 items per word, no early `last`; and with `last` on items 1 and 4 (words of 2, 3, ... items).
#eval reportUp 4 0 8
#eval reportUp 4 0b10010 8
#eval reportUp 2 0 8
-- Downsizer: words of 4 bytes; words of 1..4 bytes (tkeep-like). `B` grows with H: no constant StallBound.
#eval reportDown [4] 6
#eval reportDown [4] 8
#eval reportDown [1, 4, 2, 3] 8

/-- Safety on bounded runs: the upsizer's output words, in order, are a prefix of the chunking of its input. -/
def chunk (r : Nat) (last : Nat → Bool) (xs : List Nat) : List (List Nat) := Id.run do
  let mut out := []
  let mut cur := []
  for x in xs do
    cur := cur ++ [x]
    if cur.length == r || last x then
      out := out ++ [cur]
      cur := []
  return out

open W001.Sim in
def upRefinesOk (r lastMask H : Nat) : Bool :=
  let last := fun i => bit lastMask i
  sweepAll (upsizer r last) H fun run =>
    let outs := (List.range run.outV.size).filterMap fun t =>
      if run.outV[t]! && run.outR[t]! then some run.outD[t]! else none
    let nIn := (List.range run.inV.size).countP fun t => run.inV[t]! && run.inR[t]!
    outs <+: chunk r last (List.range nIn)

#eval ("upsizer refines chunking (r=4, last on items 1,4), H=8", upRefinesOk 4 0b10010 8)

/-! ### 3. Non-vacuity witness

Upstream always offers item `0`, downstream always ready, words of 2 items. Items enter at cycles 0 and 1; the
second completes output word 0, which leaves at cycle 2. -/

def upEnv : Env Nat := { inValid := fun _ => true, inData := fun _ => 0, outReady := fun _ => true }

def up2 := upsizer 2 (fun _ => false)

theorem up2_nonVacuousMap : up2.NonVacuousMap (fun xs => xs.length / 2) := by
  refine ⟨upEnv, ?_, 1, 2, ?_, ?_⟩
  · intro t _
    exact ⟨rfl, rfl⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide⟩


#print axioms beatMapReduces
#print axioms up2_nonVacuousMap

end W001.Exp1
