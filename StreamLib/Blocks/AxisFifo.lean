import StreamLib.Spec.Stage

namespace StreamLib.AxisFifo

/-- Address width for DEPTH >= 2, with KEEP disabled. The RTL rounds RAM
    capacity up to a power of two. -/
def addrWidth (depth : Nat) : Nat := Nat.log2 (depth - 1) + 1

abbrev Pointer (depth : Nat) := BitVec (addrWidth depth + 1)

structure State (w depth : Nat) where
  wr : Pointer depth
  commit : Pointer depth
  rd : Pointer depth
  statusDepth : Pointer depth
  statusCommit : Pointer depth
  mem : Nat → BitVec (w + 1)
  pipe0Valid : Bool
  pipe0Data : BitVec (w + 1)
  pipe1Valid : Bool
  pipe1Data : BitVec (w + 1)
  frame : Bool

def capacity (depth : Nat) : Nat := 2 ^ addrWidth depth

def full {w depth : Nat} (s : State w depth) : Bool :=
  s.wr == (s.rd ^^^ BitVec.ofNat _ (capacity depth))

def nextState {w depth : Nat} (s : State w depth) (v : Bool) (d : BitVec (w + 1))
    (r : Bool) : State w depth :=
  let write := v && !full s
  let move := r || !s.pipe1Valid
  let read := move || !s.pipe0Valid
  let nonempty := s.commit != s.rd
  { wr := if write then s.wr + 1 else s.wr
    commit := if write then s.wr + 1 else s.commit
    rd := if read && nonempty then s.rd + 1 else s.rd
    statusDepth := s.wr - s.rd
    statusCommit := s.commit - s.rd
    mem := fun i => if write && i == s.wr.toNat % capacity depth then d else s.mem i
    pipe0Valid := if read then nonempty else s.pipe0Valid
    pipe0Data := if read then s.mem (s.rd.toNat % capacity depth) else s.pipe0Data
    pipe1Valid := if move then s.pipe0Valid else s.pipe1Valid
    pipe1Data := if move then s.pipe0Data else s.pipe1Data
    frame := if write then !d.getLsbD 0 else s.frame }

/-- Normal FIFO, FRAME_FIFO=0, OUTPUT_FIFO_ENABLE=0, RAM_PIPELINE=1,
    KEEP/ID/DEST/USER/PAUSE/MARK_WHEN_FULL disabled, TLAST enabled.
    Reset clears pointers and pipeline valids. Status depth registers sample
    the old pointer differences even during reset, so a second reset edge
    clears both. RAM and pipeline payloads are unreset; zero is the cold
    two-state completion, and a later reset can retain arbitrary RAM values.
    Reads into invalid pipeline stages still copy RAM or the preceding stage. -/
def stage (w depth : Nat) : Stage (State w depth) (BitVec (w + 1)) (BitVec (w + 1)) where
  init := ⟨0, 0, 0, 0, 0, (fun _ => 0), false, 0, false, 0, false⟩
  fwd := fun s _ _ => (s.pipe1Valid, s.pipe1Data)
  bwd := fun s _ _ _ => !full s
  next := nextState

theorem transferWitness :
    let s := stage 8 4
    let q := s.next s.init true 257 true
    let q' := s.next q false 0 true
    s.bwd s.init true 257 true = true ∧
      s.fwd (s.next q' false 0 true) false 0 = (true, 257) := by decide

/-- Reset for two edges clears pointers, status counts, and valids. The RAM
    and both pipeline words are the retained post-edge payloads. -/
def afterReset (w depth : Nat) (mem : Nat → BitVec (w + 1)) (pipe0 pipe1 : BitVec (w + 1)) : Stage (State w depth) (BitVec (w + 1)) (BitVec (w + 1)) :=
  { stage w depth with init := ⟨0, 0, 0, 0, 0, mem, false, pipe0, false, pipe1, false⟩ }

end StreamLib.AxisFifo
