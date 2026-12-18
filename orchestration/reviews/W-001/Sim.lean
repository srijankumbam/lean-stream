/-
W-001 shared bounded-run simulator (scratch, not part of the library). Each experiment file inlines a copy of this
section because scratch files are not built as a library; keep the copies identical.

The source is reactive and admissible by construction: at cycle `t` it offers if it was stalled at `t - 1` (AXI rule)
or if bit `t` of `vMask` is set, and the item it offers is the number of items it has sent so far. So every mask gives
a run that satisfies `Stage.Admissible`, with distinct data per item.
-/
import StreamLib.Spec.BeatMap
import StreamLib.Spec.Arbiter
import StreamLib.Spec.Credit
import StreamLib.Spec.FifoOccupancy

open StreamLib

namespace W001.Sim

def bit (m t : Nat) : Bool := ((m >>> t) &&& 1) == 1

structure Run (β : Type) where
  inV  : Array Bool
  inR  : Array Bool
  outV : Array Bool
  outR : Array Bool
  outD : Array β

def simulate {σ β : Type} (s : Stage σ Nat β) (vMask rMask H : Nat) : Run β := Id.run do
  let mut st := s.init
  let mut pend := false
  let mut sent := 0
  let mut r : Run β := ⟨#[], #[], #[], #[], #[]⟩
  for t in [0:H] do
    let v := pend || bit vMask t
    let rdy := bit rMask t
    let o := s.fwd st v sent
    let ir := s.bwd st v sent rdy
    r := { inV := r.inV.push v, inR := r.inR.push ir, outV := r.outV.push o.1, outR := r.outR.push rdy,
           outD := r.outD.push o.2 }
    let nxt := s.next st v sent rdy
    pend := v && !ir
    if v && ir then sent := sent + 1
    st := nxt
  return r

/-- `pre[t]` = number of cycles `s < t` with `f s`. -/
def prefixCount (f : Nat → Bool) (H : Nat) : Array Nat := Id.run do
  let mut a := #[0]
  let mut c := 0
  for t in [0:H] do
    if f t then c := c + 1
    a := a.push c
  return a

structure Counts where
  H : Nat
  ic : Array Nat   -- input transfers before t
  oc : Array Nat   -- output transfers before t
  is : Array Nat   -- input stalls before t
  os : Array Nat   -- output stalls before t
  inFire : Nat → Bool
  inV : Nat → Bool

def counts {β : Type} (r : Run β) : Counts :=
  let H := r.inV.size
  let iF := fun t => r.inV[t]! && r.inR[t]!
  let iS := fun t => r.inV[t]! && !r.inR[t]!
  let oF := fun t => r.outV[t]! && r.outR[t]!
  let oS := fun t => r.outV[t]! && !r.outR[t]!
  { H, ic := prefixCount iF H, oc := prefixCount oF H, is := prefixCount iS H, os := prefixCount oS H,
    inFire := iF, inV := fun t => r.inV[t]! }

/-- Smallest `L` for which `LatencyBoundMap N L` holds on this run (within the horizon). `N k` = output beats
determined by the first `k` input items. -/
def minLatMap (c : Counts) (N : Nat → Nat) : Nat := Id.run do
  let mut best := 0
  for tIn in [0:c.H] do
    if c.inFire tIn then
      let k := c.ic[tIn]!
      if N k < N (k + 1) then
        let j := N (k + 1) - 1
        for T in [tIn:c.H] do
          if !(j < c.oc[T + 1]!) then
            let need := T + 1 - tIn - (c.os[T + 1]! - c.os[tIn]!)
            if need > best then best := need
  return best

def minLat (c : Counts) : Nat := minLatMap c id

/-- Smallest `L0` for `LatencyOccupancyBound` on this run. -/
def minLatOcc (c : Counts) : Nat := Id.run do
  let mut best := 0
  for tIn in [0:c.H] do
    if c.inFire tIn then
      let k := c.ic[tIn]!
      let occ := c.ic[tIn]! - c.oc[tIn]!
      for T in [tIn:c.H] do
        if !(k < c.oc[T + 1]!) then
          let need := T + 1 - tIn - occ - (c.os[T + 1]! - c.os[tIn]!)
          if need > best then best := need
  return best

/-- Smallest `A` for `AcceptBound`. -/
def minAccept (c : Counts) : Nat := Id.run do
  let mut best := 0
  for t in [0:c.H] do
    if c.inV t then
      for T in [t:c.H] do
        if !(c.ic[t]! < c.ic[T + 1]!) then
          let need := T + 1 - t - (c.os[T + 1]! - c.os[t]!)
          if need > best then best := need
  return best

/-- Smallest `B` for `StallBound`. -/
def minStall (c : Counts) : Nat := Id.run do
  let mut best := 0
  for a in [0:c.H + 1] do
    for b in [a:c.H + 1] do
      let need := (c.is[b]! - c.is[a]!) - (c.os[b]! - c.os[a]!)
      if need > best then best := need
  return best

/-- Smallest `n` for `CapacityMap N n`. -/
def minCapMap (c : Counts) (N : Nat → Nat) : Nat := Id.run do
  let mut best := 0
  for t in [0:c.H + 1] do
    let need := N c.ic[t]! - c.oc[t]!
    if need > best then best := need
  return best

/-- Maximum of a per-run metric over all `vMask, rMask < 2^H`. -/
def sweepMax {σ β : Type} (s : Stage σ Nat β) (H : Nat) (m : Run β → Nat) : Nat :=
  (List.range (1 <<< H)).foldl (fun acc v =>
    (List.range (1 <<< H)).foldl (fun acc r => max acc (m (simulate s v r H))) acc) 0

/-- Conjunction of a per-run check over all masks. -/
def sweepAll {σ β : Type} (s : Stage σ Nat β) (H : Nat) (p : Run β → Bool) : Bool :=
  (List.range (1 <<< H)).all fun v => (List.range (1 <<< H)).all fun r => p (simulate s v r H)

end W001.Sim
