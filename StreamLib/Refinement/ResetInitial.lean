import StreamLib.Refinement.Register1
import StreamLib.Refinement.Register2
import StreamLib.Refinement.SkidComb
import StreamLib.Refinement.SkidReg
import StreamLib.Refinement.SkidLowpower
import StreamLib.Refinement.Pipeline1
import StreamLib.Refinement.Pipeline2
import StreamLib.Refinement.Pipeline4

namespace StreamLib.Refinement
open StreamLib.Netlist

namespace Register1
theorem resetInitialRelated (q : Array Bool) (s : AxisRegister.SimpleState 8)
    (v : Bool) (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Register1.tick (axisInputs true v d r side) q).2
      (AxisRegister.simpleAfterReset 8 (AxisRegister.simpleNext s v d r).data).init :=
  resetRelated q s v d r side h
end Register1

namespace Register2
theorem resetInitialRelated (q : Array Bool) (s : AxisRegister.State 8)
    (v : Bool) (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Register2.tick (axisInputs true v d r side) q).2
      (AxisRegister.afterReset 8 (AxisRegister.nextState s v d r).data
        (AxisRegister.nextState s v d r).tempData).init :=
  resetRelated q s v d r side h
end Register2

namespace SkidComb
theorem resetInitialRelated (q : Array Bool) (s : SkidBuffer.CombState 8)
    (v : Bool) (d : BitVec 8) (r : Bool) (h : Related q s) :
    Related (Gen.SkidComb.tick (skidInputs true v d r) q).2
      (SkidBuffer.combAfterReset 8 false (SkidBuffer.combNext false s v d r).heldData).init :=
  resetRelated q s v d r h
end SkidComb

namespace SkidReg
theorem resetInitialRelated (q : Array Bool) (s : SkidBuffer.RegState 8)
    (v : Bool) (d : BitVec 8) (r : Bool) (h : Related q s) :
    Related (Gen.SkidReg.tick (skidInputs true v d r) q).2
      (SkidBuffer.regAfterReset 8 false (SkidBuffer.regNext false s v d r).heldData
        (SkidBuffer.regNext false s v d r).data).init :=
  resetRelated q s v d r h
end SkidReg

namespace SkidLowpower
theorem resetInitialRelated (q : Array Bool) (s : SkidBuffer.RegState 8)
    (v : Bool) (d : BitVec 8) (r : Bool) (h : Related q s) :
    Related (Gen.SkidLowpower.tick (skidInputs true v d r) q).2
      (SkidBuffer.regAfterReset 8 true 0 0).init :=
  resetRelated q s v d r h
end SkidLowpower

namespace Pipeline1
theorem resetInitialRelated (q : Array Bool) (s : ModelState)
    (v : Bool) (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Pipeline1.tick (axisInputs true v d r side) q).2
      (AxisPipelineRegister.afterReset 8 1 ((AxisPipelineRegister.stage 8 1).next s v d r)).init :=
  resetRelated q s v d r side h
end Pipeline1

namespace Pipeline2
theorem resetInitialRelated (q : Array Bool) (s : ModelState)
    (v : Bool) (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Pipeline2.tick (axisInputs true v d r side) q).2
      (AxisPipelineRegister.afterReset 8 2 ((AxisPipelineRegister.stage 8 2).next s v d r)).init :=
  resetRelated q s v d r side h
end Pipeline2

namespace Pipeline4
theorem resetInitialRelated (q : Array Bool) (s : ModelState)
    (v : Bool) (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Pipeline4.tick (axisInputs true v d r side) q).2
      (AxisPipelineRegister.afterReset 8 4 ((AxisPipelineRegister.stage 8 4).next s v d r)).init :=
  resetRelated q s v d r side h
end Pipeline4

end StreamLib.Refinement