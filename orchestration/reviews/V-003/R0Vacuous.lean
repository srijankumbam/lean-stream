import StreamLib.Spec.Contracts
/-! V-003: `NoLongStall 0` is unsatisfiable, so `FairLatencyBound 0 G` holds for every stage and every `G`.
The `0 < r` hypothesis of `Stage.latency_to_fair` / `accept_to_fair` is therefore harmless. -/
namespace StreamLib.V003Check
theorem noLongStall_zero {α : Type} (c : Chan α) : ¬ c.NoLongStall 0 := by
  intro h
  obtain ⟨s, h1, h2, _⟩ := h 0
  omega
theorem fairLatency_zero {σ α β : Type} (s : Stage σ α β) (G : Nat) : s.FairLatencyBound 0 G :=
  fun _ _ hf => absurd hf (noLongStall_zero _)
end StreamLib.V003Check
#print axioms StreamLib.V003Check.fairLatency_zero
