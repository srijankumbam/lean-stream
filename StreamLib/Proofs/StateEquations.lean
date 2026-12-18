import StreamLib.Spec.Stage

namespace StreamLib.Stage

variable {σ α β : Type} (s : Stage σ α β) (e : Env α) (t : Nat)

/-! Specialize these definitions to a concrete block and prove its cycle-local
equations by `rfl`. Keep the signal/state atoms exposed, then use `bool_cases`
to reason about the Boolean control logic without unfolding the run recursively. -/

theorem inFire_eq : (s.inChan e).fire t =
    (e.inValid t && s.bwd (s.state e t) (e.inValid t) (e.inData t) (e.outReady t)) := rfl

theorem inStall_eq : (s.inChan e).stall t =
    (e.inValid t && !s.bwd (s.state e t) (e.inValid t) (e.inData t) (e.outReady t)) := rfl

theorem outFire_eq : (s.outChan e).fire t =
    ((s.fwd (s.state e t) (e.inValid t) (e.inData t)).1 && e.outReady t) := rfl

theorem outStall_eq : (s.outChan e).stall t =
    ((s.fwd (s.state e t) (e.inValid t) (e.inData t)).1 && !e.outReady t) := rfl

theorem state_succ : s.state e (t + 1) =
    s.next (s.state e t) (e.inValid t) (e.inData t) (e.outReady t) := rfl

end StreamLib.Stage
