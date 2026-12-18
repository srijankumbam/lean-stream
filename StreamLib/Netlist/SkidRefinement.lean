import StreamLib.Blocks.AxisRegister
import StreamLib.Netlist.Skid

namespace StreamLib.Netlist.SkidRefinement

open StreamLib.AxisRegister

/-- State relation: all 21 netlist flip-flop bits are accounted for,
    including payloads during invalid cycles. -/
def encode (s : State 8) : List Bool :=
  [s.ready, s.data.getLsbD 1, s.data.getLsbD 2, s.data.getLsbD 3,
   s.data.getLsbD 4, s.data.getLsbD 5, s.data.getLsbD 6,
   s.data.getLsbD 7, s.data.getLsbD 8, s.valid, s.data.getLsbD 0,
   s.tempData.getLsbD 1, s.tempData.getLsbD 2, s.tempData.getLsbD 3,
   s.tempData.getLsbD 4, s.tempData.getLsbD 5, s.tempData.getLsbD 6,
   s.tempData.getLsbD 7, s.tempData.getLsbD 8, s.tempValid, s.tempData.getLsbD 0]

/-- Disabled input sidebands may take arbitrary values. Reset is deasserted. -/
def inputBits (v : Bool) (d : BitVec 9) (r : Bool) (side : Nat → Bool) : Nat → Bool
  | 0 => false
  | 1 => d.getLsbD 1
  | 2 => d.getLsbD 2
  | 3 => d.getLsbD 3
  | 4 => d.getLsbD 4
  | 5 => d.getLsbD 5
  | 6 => d.getLsbD 6
  | 7 => d.getLsbD 7
  | 8 => d.getLsbD 8
  | 10 => v
  | 11 => d.getLsbD 0
  | 29 => r
  | n => side n

/-- Encode every output port, including the constant disabled sidebands. -/
def outputBits (ready valid : Bool) (data : BitVec 9) : List Bool :=
  [ready, data.getLsbD 1, data.getLsbD 2, data.getLsbD 3, data.getLsbD 4,
   data.getLsbD 5, data.getLsbD 6, data.getLsbD 7, data.getLsbD 8,
   true, valid, data.getLsbD 0] ++ List.replicate 17 false

def Related (q : List Bool) (s : State 8) : Prop := q = encode s

theorem initialRelated : Related skid.initial (stage 8).init := by rfl

theorem observeRelated (q : List Bool) (s : State 8) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : Nat → Bool) (h : Related q s) :
    skid.observe (inputBits v d r side) (bits q) =
      outputBits ((stage 8).bwd s v d r) ((stage 8).fwd s v d).1
        ((stage 8).fwd s v d).2 := by
  subst q
  rfl

theorem stepRelated (q : List Bool) (s : State 8) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : Nat → Bool) (h : Related q s) :
    Related (skid.step (inputBits v d r side) (bits q)) ((stage 8).next s v d r) := by
  subst q
  simp only [Related]
  rcases s with ⟨ready, valid, data, tempValid, tempData⟩
  cases ready <;> cases valid <;> cases tempValid <;> cases v <;> cases r <;> rfl

end StreamLib.Netlist.SkidRefinement

#print axioms StreamLib.AxisRegister.transferWitness
#print axioms StreamLib.Netlist.SkidRefinement.initialRelated
#print axioms StreamLib.Netlist.SkidRefinement.observeRelated
#print axioms StreamLib.Netlist.SkidRefinement.stepRelated
