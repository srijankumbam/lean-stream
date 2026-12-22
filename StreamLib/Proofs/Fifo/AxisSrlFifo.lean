import StreamLib.Proofs.Fifo.Trace
import StreamLib.Blocks.AxisSrlFifo

namespace StreamLib.AxisSrlFifo

variable {w depth : Nat}

/-- Active SRL slots are the reverse of the oldest-first queue. All remaining
    slots are unrestricted, including a retained memory of any length. -/
structure Related (s : State w depth) (q : List (BitVec (w + 1))) : Prop where
  count : s.count.toNat = q.length
  full : s.full = decide (q.length = depth)
  empty : s.empty = q.isEmpty
  slots : q.reverse <+: s.data

private theorem countModulus : depth < 2 ^ (Nat.log2 depth + 1) := Nat.lt_log2_self

private theorem countOne : (1 : BitVec (Nat.log2 depth + 1)).toNat = 1 :=
  BitVec.toNat_one (by omega)

private theorem relatedInit (hd : 0 < depth) (mem : List (BitVec (w + 1))) :
    Related (afterReset w depth mem).init [] := by
  constructor <;> simp [afterReset, show 0 ≠ depth by omega]

private theorem relatedReady {s : State w depth} {q : List (BitVec (w + 1))}
    (h : Related s q) (hb : q.length ≤ depth) (v : Bool) (d : BitVec (w + 1)) (r : Bool) :
    (QueueFifo depth _).bwd q v d r = (stage w depth).bwd s v d r := by
  change decide (q.length < depth) = !s.full
  rw [h.full]
  by_cases he : q.length = depth <;> simp [he, show q.length < depth ↔ q.length ≠ depth by omega]

private theorem relatedValid {s : State w depth} {q : List (BitVec (w + 1))}
    (h : Related s q) (v : Bool) (d : BitVec (w + 1)) :
    ((QueueFifo depth _).fwd q v d).1 = ((stage w depth).fwd s v d).1 := by
  exact congrArg (! ·) h.empty.symm

private theorem relatedData {s : State w depth} {q : List (BitVec (w + 1))}
    (h : Related s q) (hb : q.length ≤ depth) (v : Bool) (d : BitVec (w + 1))
    (hv : ((QueueFifo depth _).fwd q v d).1 = true) :
    ((QueueFifo depth _).fwd q v d).2 = ((stage w depth).fwd s v d).2 := by
  cases q with
  | nil => contradiction
  | cons x xs =>
    have hn : s.count.toNat = xs.length + 1 := h.count
    have hsub : (s.count - 1).toNat = xs.length := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, countOne, hn]; omega), countOne, hn]
      omega
    have hmod : xs.length < 2 ^ (Nat.log2 (depth - 1) + 1) := by
      have := Nat.lt_log2_self (n := depth - 1)
      simp only [List.length_cons] at hb
      omega
    have hp : (xs.reverse ++ [x]) <+: s.data := by simpa using h.slots
    have hi : xs.length < (xs.reverse ++ [x]).length := by simp
    have hg := hp.getElem hi
    rw [List.getElem_append_right (by simp)] at hg
    simp at hg
    change x = s.data[(s.count - 1).toNat % (2 ^ (Nat.log2 (depth - 1) + 1))]?.getD 0
    rw [hsub, Nat.mod_eq_of_lt hmod, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hp.length_le)]
    simpa using hg

private theorem relatedStep (hd : 1 < depth) {s : State w depth} {q : List (BitVec (w + 1))}
    (h : Related s q) (hb : q.length ≤ depth) (v : Bool) (d : BitVec (w + 1)) (r : Bool) :
    Related (nextState s v d r) ((QueueFifo depth _).next q v d r) := by
  have hmod : depth < 2 ^ (Nat.log2 depth + 1) := countModulus
  have hzero : (s.count == 0) = decide (q.length = 0) := by
    simp [BEq.beq, BitVec.toNat_eq, h.count]
  have hone : (s.count == 1) = decide (q.length = 1) := by
    simp [BEq.beq, BitVec.toNat_eq, h.count]
  have hlast : (s.count == BitVec.ofNat _ (depth - 1)) = decide (q.length = depth - 1) := by
    simp [BEq.beq, BitVec.toNat_eq, h.count,
      Nat.mod_eq_of_lt (show depth - 1 < 2 ^ (Nat.log2 depth + 1) by omega)]
  have hready := relatedReady h hb v d r
  change decide (q.length < depth) = !s.full at hready
  have hcount := h.count
  have hslots := h.slots
  have hfull := h.full
  have hempty := h.empty
  have hinc (hi : q.length < depth) : (s.count + 1).toNat = q.length + 1 := by
    rw [BitVec.toNat_add, hcount, countOne, Nat.mod_eq_of_lt (by omega)]
  have hdec (hi : 0 < q.length) : (s.count - 1).toNat = q.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, countOne, hcount]; omega), hcount, countOne]
  cases q with
  | nil =>
    have hd0 : 0 < depth := by omega
    have hne0 : 0 ≠ depth := by omega
    have hne1 : 1 ≠ depth := by omega
    have hnm : 0 ≠ depth - 1 := by omega
    have hi := hinc (by simpa using hd0)
    cases v <;> cases r <;> constructor <;>
      simp only [nextState, QueueFifo, hfull, hempty, hzero, hlast] <;>
      simp_all [List.prefix_take_iff, -BitVec.toNat_add] <;> omega
  | cons x xs =>
    have hprefix : xs.reverse <+: s.data := by
      exact (List.prefix_append _ _).trans (by simpa using hslots)
    have hb' : xs.length + 1 ≤ depth := hb
    by_cases hspace : xs.length + 1 < depth
    · have hnfull : xs.length + 1 ≠ depth := by omega
      have hi := hinc hspace
      have hde := hdec (by simp)
      cases v <;> cases r <;> constructor <;>
        simp only [nextState, QueueFifo, hfull, hempty, hzero, hone, hlast] <;>
        simp [hnfull, hspace, hcount, List.prefix_take_iff, List.reverse_append,
          -BitVec.toNat_sub, -BitVec.toNat_add] <;> (try omega) <;> simp_all <;>
        (try omega) <;> cases xs <;> simp_all
    · have hfull' : xs.length + 1 = depth := by omega
      have hde := hdec (by simp)
      cases v <;> cases r <;> constructor <;>
        simp only [nextState, QueueFifo, hfull, hempty, hzero, hone, hlast] <;>
        simp [hfull', hcount, -BitVec.toNat_sub, -BitVec.toNat_add] <;>
        (try omega) <;> simp_all <;> (try omega) <;> cases xs <;> simp_all <;> omega

theorem relatedState (hd : 1 < depth) (mem : List (BitVec (w + 1))) (e : Env (BitVec (w + 1))) (t : Nat) :
    Related ((afterReset w depth mem).state e t) ((QueueFifo depth _).state e t) := by
  induction t with
  | zero => exact relatedInit (by omega) mem
  | succ t ih =>
    exact relatedStep hd ih (QueueFifo.length_le e t) (e.inValid t) (e.inData t) (e.outReady t)

theorem validObsEquiv (hd : 1 < depth) (mem : List (BitVec (w + 1))) :
    (QueueFifo depth _).ValidObsEquiv (afterReset w depth mem) := by
  intro e
  constructor
  · unfold Stage.inChan
    congr 1
    funext t
    exact relatedReady (relatedState hd mem e t) (QueueFifo.length_le e t) _ _ _
  · constructor
    · funext t
      exact relatedValid (relatedState hd mem e t) (e.inValid t) (e.inData t)
    · rfl
    · intro t ht
      exact relatedData (relatedState hd mem e t) (QueueFifo.length_le e t) (e.inValid t) (e.inData t) ht

theorem maskedObsEquiv (hd : 1 < depth) (mem : List (BitVec (w + 1))) :
    ((QueueFifo depth _).maskInvalid 0).ObsEquiv ((afterReset w depth mem).maskInvalid 0) :=
  Stage.obsEquiv_maskInvalid (validObsEquiv hd mem) 0

theorem streamContract (hd : 1 < depth) (mem : List (BitVec (w + 1))) :
    StreamContract (afterReset w depth mem) id depth (max 1 (depth - 1)) 1 1 :=
  Stage.streamContract_of_validObsEquiv (validObsEquiv hd mem)
    (QueueFifo.streamContract hd ⟨0⟩)

theorem occupancyContract (hd : 1 < depth) (mem : List (BitVec (w + 1))) :
    OccupancyContract (afterReset w depth mem) depth 1 :=
  Stage.occupancyContract_of_validObsEquiv (validObsEquiv hd mem)
    (QueueFifo.occupancyContract hd ⟨0⟩)

#print axioms relatedState
#print axioms validObsEquiv
#print axioms maskedObsEquiv
#print axioms streamContract
#print axioms occupancyContract

end StreamLib.AxisSrlFifo
