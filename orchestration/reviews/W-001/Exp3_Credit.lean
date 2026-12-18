/-
W-001 Experiment 3: credit links (`StreamLib/Spec/Credit.lean`). Appended to `Sim.lean` by `run.sh`. Scratch, not
part of the library.

Model `bsgSender C0 d w` of `bsg_ready_to_credit_flow_converter` (`credit_initial_p = C0`, `decimation_p = d`, counter
width `w`): `ready_and_o = (cnt != 0)`, `v_o = v_i & ready_and_o`, `cnt <= cnt - v_o + (credit_i ? d : 0)` modulo
`2^w`, exactly as `bsg_counter_up_down_variable` computes it (so an over-returning receiver makes it wrap).

  1. Sender contracts on bounded runs, over all valid masks and all credit masks (honest or not): `CreditSafe` and
     `PassThrough` always; `CreditLive` on honest runs; and a dishonest run where the counter wraps and liveness
     fails, which is why `CreditLive` assumes `CreditBounded`.
  2. Link sweeps (`creditLink` with a depth-`D` FIFO receiver, return latency `R`, decimation `d`): no overflow when
     `C0 ≤ D`, an overflow when `C0 > D`, the smallest latency, acceptance and stall constants, and a deadlock when
     `C0 < d`. Above the threshold `C0 ≥ L0 + R + d` the smallest stall constant is `R + d`; just below it (d = 1)
     the constant grows with the horizon.
  2b. The same with a receiver of empty latency 2 (FIFO then skid register): the stall constant is still `R + d`.
  3. `CreditSender.NonVacuous` witness.
-/

open StreamLib

namespace W001.Exp3

def bsgSender (C0 d w : Nat) : CreditSender Nat Nat where
  init := C0 % 2 ^ w
  fwd c v x := (v && c != 0, x)
  bwd c _ _ := c != 0
  next c v _ cr := (c - (if v && c != 0 then 1 else 0) + (if cr then d else 0)) % 2 ^ w

/-! ### 1. Sender contracts -/

/-- One bounded sender run: returns per-cycle `(inValid, inReady, outValid, credit)`. Reactive admissible source as
in `Sim.simulate`. -/
def simSender (s : CreditSender Nat Nat) (vMask cMask H : Nat) : Array (Bool × Bool × Bool × Bool) := Id.run do
  let mut st := s.init
  let mut pend := false
  let mut sent := 0
  let mut out := #[]
  for t in [0:H] do
    let v := pend || W001.Sim.bit vMask t
    let cr := W001.Sim.bit cMask t
    let ir := s.bwd st v sent
    let ov := (s.fwd st v sent).1
    out := out.push (v, ir, ov, cr)
    pend := v && !ir
    if v && ir then sent := sent + 1
    st := s.next st v sent cr
  return out

/-- `(safe, passThrough, honest, live)` on one run. -/
def senderChecks (C0 d Cmax : Nat) (run : Array (Bool × Bool × Bool × Bool)) : Bool × Bool × Bool × Bool := Id.run do
  let H := run.size
  let oc := W001.Sim.prefixCount (fun t => run[t]!.2.2.1) H
  let cc := W001.Sim.prefixCount (fun t => run[t]!.2.2.2) H
  let mut safe := true
  let mut pass := true
  let mut honest := true
  let mut live := true
  for t in [0:H] do
    let (v, ir, ov, _) := run[t]!
    if oc[t + 1]! > C0 + d * cc[t]! then safe := false
    if ov != (v && ir) then pass := false
    if C0 + d * cc[t]! > Cmax + oc[t]! then honest := false
    if v && oc[t]! < C0 + d * cc[t]! && !(v && ir) then live := false
  if C0 + d * cc[H]! > Cmax + oc[H]! then honest := false
  return (safe, pass, honest, live)

/-- Over all valid and credit masks: safe and pass-through on every run; live on every honest run. Also reports
whether some dishonest run breaks liveness. -/
def sweepSender (C0 d Cmax w H : Nat) : String := Id.run do
  let s := bsgSender C0 d w
  let mut safe := true
  let mut pass := true
  let mut liveHonest := true
  let mut liveFailsDishonest := false
  let mut honestRuns := 0
  for v in [0:1 <<< H] do
    for c in [0:1 <<< H] do
      let (sa, pa, ho, li) := senderChecks C0 d Cmax (simSender s v c H)
      safe := safe && sa
      pass := pass && pa
      if ho then
        honestRuns := honestRuns + 1
        liveHonest := liveHonest && li
      else if !li then liveFailsDishonest := true
  return s!"bsgSender C0={C0} d={d} Cmax={Cmax} w={w} H={H}: CreditSafe={safe} PassThrough={pass} CreditLive(honest, {honestRuns} runs)={liveHonest} liveness fails on some dishonest run={liveFailsDishonest}"

#eval sweepSender 2 1 3 2 8
#eval sweepSender 3 2 4 3 8
#eval sweepSender 1 1 1 1 8

/-! ### 2. Link sweeps -/

/-- R-001's FIFO model as receiver: output is the head, ready is "not full" (so `ReadyWhenRoom D` holds). -/
def fifoRcv (depth : Nat) : Stage (List Nat) Nat Nat where
  init := []
  fwd q _ d0 := match q with | [] => (false, d0) | x :: _ => (true, x)
  bwd q _ _ _ := q.length < depth
  next q inV inD outR :=
    let inR := q.length < depth
    let outV := !q.isEmpty
    let popped := if outR && outV then q.tail else q
    if inV && inR then popped ++ [inD] else popped

/-- Simulate a link and also record overflow (a stall on `CreditLink.midChan`). -/
def simLink (C0 d w D R vMask rMask H : Nat) : W001.Sim.Run Nat × Bool := Id.run do
  let snd := bsgSender C0 d w
  let rcv := fifoRcv D
  let s := creditLink snd rcv R d
  let mut st := s.init
  let mut pend := false
  let mut sent := 0
  let mut overflow := false
  let mut r : W001.Sim.Run Nat := ⟨#[], #[], #[], #[], #[]⟩
  for t in [0:H] do
    let v := pend || W001.Sim.bit vMask t
    let rdy := W001.Sim.bit rMask t
    let o := s.fwd st v sent
    let ir := s.bwd st v sent rdy
    let m := snd.fwd st.1 v sent
    if m.1 && !rcv.bwd st.2.1 m.1 m.2 rdy then overflow := true
    r := { inV := r.inV.push v, inR := r.inR.push ir, outV := r.outV.push o.1, outR := r.outR.push rdy,
           outD := r.outD.push o.2 }
    pend := v && !ir
    st := s.next st v sent rdy
    if v && ir then sent := sent + 1
  return (r, overflow)

/-- Over all masks: any overflow, and the smallest `L` (`LatencyBound`), `A` (`AcceptBound`), `B` (`StallBound`). -/
def sweepLink (C0 d D R H : Nat) : String := Id.run do
  let w := 4
  let mut ovf := false
  let mut l := 0
  let mut a := 0
  let mut b := 0
  let mut inOrder := true
  for v in [0:1 <<< H] do
    for rm in [0:1 <<< H] do
      let (run, o) := simLink C0 d w D R v rm H
      let c := W001.Sim.counts run
      ovf := ovf || o
      l := max l (W001.Sim.minLat c)
      a := max a (W001.Sim.minAccept c)
      b := max b (W001.Sim.minStall c)
      -- data leaves in order 0, 1, 2, ... (Refines id on the link)
      let outs := (List.range H).filterMap fun t =>
        if run.outV[t]! && run.outR[t]! then some run.outD[t]! else none
      inOrder := inOrder && outs == List.range outs.length
  let lr := max 1 (D - 1)
  let throughputCase := decide (1 + R + d ≤ C0)
  return s!"link C0={C0} d={d} D={D} R={R} H={H}: overflow={ovf} inOrder={inOrder} L={l} (receiver Lr={lr}) A={a} (Lr+R+1={lr + R + 1}) B={b} (C0 ≥ L0+R+d: {throughputCase})"

-- No overflow, credits cover the round trip (L0 = 1 for this FIFO).
#eval sweepLink 2 1 2 0 8
#eval sweepLink 3 1 3 1 8
#eval sweepLink 4 1 4 2 8
#eval sweepLink 4 2 4 1 8
-- Separate B = R + d from B = C0 - 1: extra credits, deeper receiver, and a longer horizon. Result: B = R + d.
#eval sweepLink 4 1 4 0 8
#eval sweepLink 4 1 5 1 8
#eval sweepLink 5 1 5 1 8
#eval sweepLink 5 2 5 1 8
#eval sweepLink 3 1 3 1 9
-- Credits below the round trip: B grows with the horizon (throughput below 1).
#eval sweepLink 1 1 2 1 6
#eval sweepLink 1 1 2 1 8
#eval sweepLink 2 1 3 2 6
#eval sweepLink 2 1 3 2 8
-- Just below the threshold: for d = 1 B grows with the horizon (threshold tight); for d = 2 see the notes.
#eval sweepLink 2 1 2 1 6
#eval sweepLink 2 1 2 1 8
#eval sweepLink 3 2 3 1 8
-- Over-provisioned credits (C0 > D): the receiver overflows.
#eval sweepLink 3 1 2 0 6
-- Deadlock when C0 < d: the receiver drains without completing a pulse; A grows with the horizon.
#eval sweepLink 1 2 2 0 6
#eval sweepLink 1 2 2 0 8

/-! ### 2b. A receiver with empty latency 2 (FIFO then a registered skid buffer, R-001's `skidReg`)

`B` stays `R + d`, not `L0 + R + d - 1`: the throughput constant does not depend on the receiver's latency. The
composite satisfies `ReadyWhenRoom D` (the FIFO is ready whenever fewer than `D` items are inside the whole receiver). -/

def skidReg (d0 : Nat) : Stage (Bool × Nat × Bool × Nat) Nat Nat where
  init := (false, d0, false, d0)
  fwd st _ _ := (st.2.2.1, st.2.2.2)
  bwd st _ _ _ := !st.1
  next st inV inD outR :=
    let rV := st.1; let rD := st.2.1; let oV := st.2.2.1; let oD := st.2.2.2
    let oReady := !rV
    let rVNext := if (inV && oReady) && (oV && !outR) then true else if outR then false else rV
    let rDNext := if oReady then inD else rD
    let oVNext := if !oV || outR then (inV || rV) else oV
    let oDNext := if !oV || outR then (if rV then rD else inD) else oD
    (rVNext, rDNext, oVNext, oDNext)

def rcv2 (D : Nat) := Stage.seq (fifoRcv D) (skidReg 0)

#eval ("fifo;skid receiver, depth 3: min L0", W001.Sim.sweepMax (rcv2 3) 7 fun r => W001.Sim.minLatOcc (W001.Sim.counts r))

def sweepLink2 (C0 d D R H : Nat) : String := Id.run do
  let mut a := 0
  let mut b := 0
  for v in [0:1 <<< H] do
    for rm in [0:1 <<< H] do
      let run := W001.Sim.simulate (creditLink (bsgSender C0 d 4) (rcv2 D) R d) v rm H
      let c := W001.Sim.counts run
      a := max a (W001.Sim.minAccept c)
      b := max b (W001.Sim.minStall c)
  return s!"link(fifo;skid, L0=2) C0={C0} d={d} D={D} R={R} H={H}: A={a} B={b} (R+d={R + d})"

#eval sweepLink2 4 1 4 1 8
#eval sweepLink2 4 2 4 0 8

/-! ### 3. Non-vacuity witness

`C0 = 1`, `d = 1`, `Cmax = 2`, width 2. Upstream always offers; one credit returns at cycle 0. Beat 0 goes at cycle
0, the credit makes beat 1 (number `C0`) go at cycle 1. -/

def nvEnv : CreditEnv Nat := { inValid := fun _ => true, inData := fun _ => 0, creditIn := fun t => t == 0 }

theorem nvCredits_le_one : ∀ t, (CreditSender.creditChan nvEnv).count t ≤ 1
  | 0 => by decide
  | 1 => by decide
  | t + 2 => by
    have h := nvCredits_le_one (t + 1)
    simp only [Chan.count, Chan.fire, CreditSender.creditChan, nvEnv] at h ⊢
    simp at h ⊢
    omega

theorem bsg_nonVacuous : (bsgSender 1 1 2).NonVacuous 1 1 2 := by
  refine ⟨nvEnv, ?_, ?_, 1, 1, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · intro t _
    exact ⟨rfl, rfl⟩
  · intro t
    have := nvCredits_le_one t
    omega


#print axioms bsg_nonVacuous

end W001.Exp3
