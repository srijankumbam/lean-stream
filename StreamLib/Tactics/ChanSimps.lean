import Lean

/-- Opt-in unfolding rules for channel arithmetic. Use `simp [chan_simps]` to
    simplify known cycles while keeping counts at symbolic cycles intact. -/
register_simp_attr chan_simps

