import StreamLib.Tactics.ChanSimps
import StreamLib.Spec.Chan

attribute [chan_simps] StreamLib.Chan.count StreamLib.Chan.stallCount
  StreamLib.Chan.stalls StreamLib.Chan.fire StreamLib.Chan.stall

/-- Unfold the channel arithmetic in the goal and hypotheses, then solve the
    resulting natural-number arithmetic. -/
macro "stall_arith" : tactic =>
  `(tactic| (simp only [chan_simps] at *; omega))
