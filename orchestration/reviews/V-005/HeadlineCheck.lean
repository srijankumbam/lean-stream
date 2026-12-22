import StreamLib.Proofs.Compose.Stall
import StreamLib.Proofs.ComposeGeneral.Basic
import StreamLib.Proofs.Blocks.AxisRegister
import StreamLib.Proofs.Blocks.SkidBuffer
/-! V-005: the headline theorems prove exactly the locked statements, and they apply to proved blocks. -/
open StreamLib

#check @SeqLatencyStallStatement
#check (seqLatencyStall : SeqLatencyStallStatement)
#check (seqContract : SeqContractStatement)
#check (seqLatencyGeneral : SeqLatencyGeneralStatement)
-- definitional unfolding of the locked statement, printed for comparison with Spec/Contracts.lean
#print SeqLatencyStallStatement
#print SeqContractStatement
#print SeqLatencyGeneralStatement
#print axioms seqLatencyStall
#print axioms seqContract
#print axioms seqLatencyGeneral
#print axioms seqLatencyGeneral_nonVacuous

/-- Use on real blocks: skid register (2,1,1,1) followed by a registered skid buffer (2,1,1,1). -/
example (w : Nat) (lp : Bool) :
    StreamContract ((AxisRegister.stage w).seq (SkidBuffer.reg (w + 1) lp)) (id ∘ id) 4 3 2 2 :=
  seqContract _ _ _ _ _ _ _ id id 2 1 1 1 2 1 1 1 ⟨0⟩ (fun _ _ h => h)
    (AxisRegister.stage_contract w) (SkidBuffer.reg_contract (w + 1) lp)

/-- Three-stage chain: latency grows linearly (1+1+1, then +1+1). -/
example (w : Nat) :
    StreamContract (((AxisRegister.stage w).seq (AxisRegister.stage w)).seq (AxisRegister.stage w))
      ((id ∘ id) ∘ id) 6 5 3 3 :=
  seqContract _ _ _ _ _ _ _ (id ∘ id) id 4 3 2 2 2 1 1 1 ⟨0⟩ (fun _ _ h => h)
    (seqContract _ _ _ _ _ _ _ id id 2 1 1 1 2 1 1 1 ⟨0⟩ (fun _ _ h => h)
      (AxisRegister.stage_contract w) (AxisRegister.stage_contract w))
    (AxisRegister.stage_contract w)
