/-
R-003: proposed spec-v3 additions to `StreamLib/Spec/Contracts.lean`, written as a separate scratch file so the
proposal is known to typecheck against spec v2. Nothing here edits the spec. If the student approves, these
definitions move into `Contracts.lean` (with `SeqLatencyGeneralStatement` replaced) through an ADR.
Run: `lake env lean orchestration/reviews/R-003/ProposedV3.lean`.
-/
import StreamLib.Spec.Contracts

open StreamLib

namespace R003.V3

variable {σ α β : Type}

/-- No spurious output: the stage never delivers more items than it has accepted. Implied by `Refines F` whenever
`F` never lengthens its input, in particular `F = id` and `F = List.map f` (statement `RefinesNoSpuriousStatement`).
R-002 and R-003: without it, `SeqLatencyGeneralStatement` is false. -/
def NoSpurious (s : Stage σ α β) : Prop :=
  ∀ e, s.Admissible e → ∀ t, (s.outChan e).count t ≤ (s.inChan e).count t

/-- Replaces `SeqLatencyGeneralStatement`: the same conclusion, with `a.NoSpurious` added. -/
def SeqLatencyGeneralStatement : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ) (Ca La Aa Lb Ab : Nat),
    NoSpurious a → a.Capacity Ca → a.OutStable → a.LatencyBound La → a.AcceptBound Aa →
    b.LatencyBound Lb → b.AcceptBound Ab →
    (a.seq b).LatencyBound (La + Lb + Ca * Ab) ∧ (a.seq b).AcceptBound (Aa + (Ca + 1) * Ab)

/-- A refinement whose specification never lengthens its input gives `NoSpurious`. -/
def RefinesNoSpuriousStatement : Prop :=
  ∀ (σ α β : Type) (s : Stage σ α β) (F : List α → List β),
    (∀ l, (F l).length ≤ l.length) → s.Refines F → NoSpurious s

/-- Capacity composes by addition. -/
def SeqCapacityStatement : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ) (Ca Cb : Nat),
    a.OutStable → a.Capacity Ca → b.Capacity Cb → (a.seq b).Capacity (Ca + Cb)

/-- The AXI source rule is preserved by composition. -/
def SeqOutStableStatement : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ),
    a.OutStable → b.OutStable → (a.seq b).OutStable

/-- `NonVacuous` follows from the two progress contracts whenever there is some data value to send: offer it every
cycle to an always-ready sink. So `StreamContract` is closed under composition without a separate non-vacuity
argument. -/
def NonVacuousOfBoundsStatement : Prop :=
  ∀ (σ α β : Type) (s : Stage σ α β) (L A : Nat), Nonempty α → s.LatencyBound L → s.AcceptBound A → s.NonVacuous

/-- The full bundle composes, using the linear stall-based latency composition. -/
def SeqContractStatement : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ) (F : List α → List β) (G : List β → List γ)
    (Ca La Aa Ba Cb Lb Ab Bb : Nat),
    Nonempty α → PrefixMono G → StreamContract a F Ca La Aa Ba → StreamContract b G Cb Lb Ab Bb →
    StreamContract (a.seq b) (G ∘ F) (Ca + Cb) (La + Lb + Bb) (Aa + Bb) (Ba + Bb)

/-! ### Sanity proof of the easiest new statement -/

theorem transfers_length (c : Chan α) : ∀ t, (c.transfers t).length = c.count t
  | 0 => rfl
  | t + 1 => by
    simp only [Chan.transfers, Chan.count, List.length_append, transfers_length c t]
    split <;> simp

theorem refinesNoSpurious : RefinesNoSpuriousStatement := by
  intro σ α β s F hF hR e he t
  have hp := (hR e he t).length_le
  rw [transfers_length] at hp
  have := hF ((s.inChan e).transfers t)
  rw [transfers_length] at this
  omega

#print axioms refinesNoSpurious

end R003.V3
