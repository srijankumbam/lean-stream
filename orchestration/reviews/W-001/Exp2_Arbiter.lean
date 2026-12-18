/-
W-001 Experiment 2: arbiter interface and stall-relative bounded wait (`StreamLib/Spec/Arbiter.lean`). Appended to
`Sim.lean` by `run.sh`. Scratch, not part of the library.

Toy model `rrLock n`: packet-locking round robin with a registered grant (as in `arbiter.v` with `ARB_BLOCK = 1`,
`ARB_BLOCK_ACK = 1`) and one output register. It is not `axis_arb_mux` (which adds per-port input registers and an
output skid buffer); it checks that the contract shape is satisfiable, non-vacuous, and fails exactly where R-001 F-7
says it must.

  1. Random sweeps (sources obey assumptions (a)-(c) by construction): the smallest `W` for `BoundedWait`, for
     `n = 2, 3` and `P = 1, 2, 3`, and a merge-safety check (per-port order, no interleaved packets).
  2. Starvation witness (R-001 F-7): drop intra-packet continuity and the smallest `W` grows with the horizon.
  3. `ArbStage.NonVacuous` witness for `rrLock 2`.
-/

open StreamLib

namespace W001.Exp2

/-- Data on port `i`: `(port, sequence number on that port, last)`. -/
abbrev Beat := Nat × Nat × Bool

def isLastBeat (x : Beat) : Bool := x.2.2

/-- Round-robin pick among requesting ports, starting after `ptr`. -/
def pick {n : Nat} (ptr : Nat) (vs : Fin n → Bool) : Option (Fin n) :=
  let dist := fun (j : Fin n) => (j.val + n - (ptr + 1) % n) % n
  ((List.finRange n).filter vs).foldl (fun best j =>
    match best with
    | none => some j
    | some b => if dist j < dist b then some j else some b) none

/-- State: grant (held until a `last` beat transfers), round-robin pointer, output register. -/
def rrLock (n : Nat) : ArbStage n (Option (Fin n) × Nat × Option Beat) Beat Beat where
  init := (none, n - 1, none)
  fwd st _ _ := match st.2.2 with | some x => (true, x) | none => (false, (0, 0, false))
  bwd st _ _ outR i := st.1 == some i && (st.2.2.isNone || outR)
  next st vs ds outR :=
    let out1 := if outR then none else st.2.2
    match st.1 with
    | some g =>
      if vs g && (st.2.2.isNone || outR) then
        let x := ds g
        (if isLastBeat x then none else some g, if isLastBeat x then g.val else st.2.1, some x)
      else (some g, st.2.1, out1)
    | none => (pick st.2.1 vs, st.2.1, out1)

/-! ### Reactive packet sources and a bounded simulator -/

/-- Deterministic pseudo-random bits. -/
def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

structure ArbRun where
  inV  : Array (Array Bool)   -- [t][i]
  inR  : Array (Array Bool)
  outV : Array Bool
  outR : Array Bool
  outD : Array Beat
  okSources : Bool            -- generated sources satisfied MaxPacket and continuity

/-- Simulate `H` cycles. Port `i` offers at cycle `t` if it is stalled (AXI rule), or in the middle of a packet and
`cont` holds (continuity, gap 0), or its random bit is set. A beat is `last` if its random bit says so or the packet
has reached `P` beats. Downstream ready is random with probability about `rp / 8`. -/
def simArb (n P H seed rp : Nat) (cont : Bool) : ArbRun := Id.run do
  let s := rrLock n
  let mut st := s.init
  let mut x := seed
  let mut pend : Array Bool := Array.replicate n false
  let mut seq : Array Nat := Array.replicate n 0
  let mut openB : Array Nat := Array.replicate n 0
  let mut lastBits : Array Bool := Array.replicate n false
  let mut r : ArbRun := ⟨#[], #[], #[], #[], #[], true⟩
  for _ in [0:H] do
    let mut vs : Array Bool := #[]
    let mut ds : Array Beat := #[]
    for i in [0:n] do
      x := lcg x
      let vbit := (x >>> 40) % 2 == 1
      x := lcg x
      let lbit := (x >>> 40) % 2 == 1
      -- the data of a pending offer must not change (AXI rule)
      let lb := if pend[i]! then lastBits[i]! else lbit
      lastBits := lastBits.set! i lb
      let v := pend[i]! || (cont && openB[i]! > 0) || vbit
      vs := vs.push v
      ds := ds.push (i, seq[i]!, lb || openB[i]! + 1 == P)
    x := lcg x
    let rdy := (x >>> 40) % 8 < rp
    let vf : Fin n → Bool := fun i => vs[i.val]!
    let df : Fin n → Beat := fun i => ds[i.val]!
    let o := s.fwd st vf df
    let irs := (List.finRange n).map fun i => s.bwd st vf df rdy i
    r := { r with inV := r.inV.push vs, inR := r.inR.push irs.toArray, outV := r.outV.push o.1,
                  outR := r.outR.push rdy, outD := r.outD.push o.2 }
    for i in [0:n] do
      let fire := vs[i]! && irs[i]!
      pend := pend.set! i (vs[i]! && !irs[i]!)
      if fire then
        seq := seq.set! i (seq[i]! + 1)
        openB := openB.set! i (if ds[i]!.2.2 then 0 else openB[i]! + 1)
        if openB[i]! ≥ P then r := { r with okSources := false }
    st := s.next st vf df rdy
  return r

/-- Smallest `W` for `BoundedWait` on this run, over all ports. -/
def minWait (n : Nat) (r : ArbRun) : Nat := Id.run do
  let H := r.outV.size
  let os := W001.Sim.prefixCount (fun t => r.outV[t]! && !r.outR[t]!) H
  let mut best := 0
  for i in [0:n] do
    let ic := W001.Sim.prefixCount (fun t => r.inV[t]![i]! && r.inR[t]![i]!) H
    for t in [0:H] do
      if r.inV[t]![i]! then
        for T in [t:H] do
          if !(ic[t]! < ic[T + 1]!) then
            let need := T + 1 - t - (os[T + 1]! - os[t]!)
            if need > best then best := need
  return best

/-- Merge safety on a run: per port, output beats appear in sequence order 0, 1, 2, ...; and consecutive output
beats from different ports only after a `last` beat. -/
def mergeOk (n : Nat) (r : ArbRun) : Bool := Id.run do
  let mut nextSeq : Array Nat := Array.replicate n 0
  let mut prev : Option Beat := none
  let mut ok := true
  for t in [0:r.outV.size] do
    if r.outV[t]! && r.outR[t]! then
      let x := r.outD[t]!
      if x.2.1 != nextSeq[x.1]! then ok := false
      nextSeq := nextSeq.set! x.1 (nextSeq[x.1]! + 1)
      match prev with
      | some p => if p.1 != x.1 && !p.2.2 then ok := false
      | none => pure ()
      prev := some x
  return ok

def sweepArb (n P H samples rp : Nat) : String := Id.run do
  let mut w := 0
  let mut safe := true
  let mut srcOk := true
  for k in [0:samples] do
    let r := simArb n P H (k * 7919 + 17) rp true
    w := max w (minWait n r)
    safe := safe && mergeOk n r
    srcOk := srcOk && r.okSources
  return s!"rrLock n={n} P={P} H={H} ({samples} runs, ready≈{rp}/8): min W = {w}, merge-safe = {safe}, sources ok = {srcOk}"

#eval sweepArb 2 1 16 3000 4
#eval sweepArb 2 2 16 3000 4
#eval sweepArb 2 3 16 3000 4
#eval sweepArb 3 2 16 3000 4
#eval sweepArb 3 3 20 3000 4
#eval sweepArb 2 3 16 3000 8
#eval sweepArb 3 3 20 3000 8

/-! ### 2. Starvation without intra-packet continuity (R-001 F-7)

Port 0 sends one non-last beat, then never offers again (its packet never ends). Port 1 offers from cycle 0 and
downstream is always ready. The grant stays with port 0, so port 1 waits for the whole horizon: the smallest `W`
grows with `H`, so no constant `W` exists. This env violates `PacketContinuous`, so it is excluded by
`PacketAdmissible`, as intended. -/

def starveEnv : ArbEnv 2 Beat :=
  { inValid := fun i t => if i.val = 0 then t == 0 else true
    inData := fun i _ => if i.val = 0 then (0, 0, false) else (1, 0, true)
    outReady := fun _ => true }

def starveWait (H : Nat) : Nat := Id.run do
  let s := rrLock 2
  let mut best := 0
  for t in [0:H] do
    -- port 1 offers at t; is it accepted by cycle H - 1?
    let accepted := (List.range (H - t)).any fun d => (s.inChan starveEnv 1).fire (t + d)
    if !accepted then best := max best (H - t)
  return best

#eval ("starvation without continuity: min W at H = 10, 20, 40", starveWait 10, starveWait 20, starveWait 40)

/-! ### 3. Non-vacuity witness for `rrLock 2`: each port alone, always offering single-beat packets. -/

def soloEnv (i : Fin 2) : ArbEnv 2 Beat :=
  { inValid := fun j _ => j == i, inData := fun _ _ => (0, 0, true), outReady := fun _ => true }

theorem openBeats_allLast {α : Type} (c : Chan α) (isLast : α → Bool) (h : ∀ t, isLast (c.data t) = true) :
    ∀ t, c.openBeats isLast t = 0
  | 0 => rfl
  | t + 1 => by
    simp only [Chan.openBeats, h t, ite_true, openBeats_allLast c isLast h t]
    split <;> rfl

theorem rrLock2_nonVacuous : (rrLock 2).NonVacuous isLastBeat 1 0 := by
  intro i
  have hAdm : (rrLock 2).PacketAdmissible isLastBeat 1 0 (soloEnv i) := by
    refine ⟨?_, ?_⟩
    · intro j t hst
      simp only [Chan.stall, Bool.and_eq_true] at hst
      exact ⟨by simpa [ArbStage.inChan, soloEnv] using hst.1, rfl⟩
    · intro j
      have h0 := openBeats_allLast ((rrLock 2).inChan (soloEnv i) j) isLastBeat (fun _ => rfl)
      refine ⟨fun t => by rw [h0 t]; decide, fun t ht => by rw [h0 t] at ht; omega⟩
  refine ⟨soloEnv i, hAdm, fun j hj t => by simp [soloEnv, hj], ?_⟩
  match i with
  | 0 => exact ⟨1, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  | 1 => exact ⟨1, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩


#print axioms rrLock2_nonVacuous

end W001.Exp2
