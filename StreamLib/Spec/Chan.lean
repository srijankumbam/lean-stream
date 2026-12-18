/-
Spec v3, signed off at gate G2 on 2026-12-18 (orchestration/DECISIONS/ADR-002-G2-spec-signoff.md). Locked by
`spec.lock`: statements change only through an ADR the student approves.

Valid/ready channels observed over discrete clock cycles.
-/

namespace StreamLib

/-- A valid/ready channel observed over discrete clock cycles `0, 1, 2, ...`.
`data t` is meaningful only when `valid t = true`. -/
structure Chan (α : Type) where
  valid : Nat → Bool
  ready : Nat → Bool
  data  : Nat → α

namespace Chan

variable {α : Type}

/-- A transfer (handshake) happens at cycle `t`. -/
def fire (c : Chan α) (t : Nat) : Bool := c.valid t && c.ready t

/-- The channel offers data at cycle `t` that is not accepted: a backpressure stall. -/
def stall (c : Chan α) (t : Nat) : Bool := c.valid t && !c.ready t

/-- Number of transfers strictly before cycle `t`. The transfer at cycle `t` (if any) has index `count t`. -/
def count (c : Chan α) : Nat → Nat
  | 0 => 0
  | t + 1 => c.count t + (if c.fire t then 1 else 0)

/-- The data transferred strictly before cycle `t`, oldest first. -/
def transfers (c : Chan α) : Nat → List α
  | 0 => []
  | t + 1 => c.transfers t ++ (if c.fire t then [c.data t] else [])

/-- Number of stall cycles strictly before cycle `t`. -/
def stallCount (c : Chan α) : Nat → Nat
  | 0 => 0
  | t + 1 => c.stallCount t + (if c.stall t then 1 else 0)

/-- Number of stall cycles in the window `[a, b)` (zero if `b ≤ a`). -/
def stalls (c : Chan α) (a b : Nat) : Nat := c.stallCount b - c.stallCount a

/-- Transfer number `k` happens at cycle `t`. -/
def TransferAt (c : Chan α) (k t : Nat) : Prop := c.fire t = true ∧ c.count t = k

/-- AXI-Stream source rule: once `valid` is raised it stays raised, with stable data, until the transfer happens. -/
def SourceStable (c : Chan α) : Prop :=
  ∀ t, c.stall t = true → c.valid (t + 1) = true ∧ c.data (t + 1) = c.data t

/-- Bounded backpressure: in every window of `r` consecutive cycles there is at least one cycle without a stall.
`NoLongStall c 1` means the channel never stalls. (Review R-001 F-3: an earlier `ReadyWithin` form rejected the
legal AXI-Stream sink `ready := valid`, was uninhabited at `r = 0`, and did not compose through stages.) -/
def NoLongStall (c : Chan α) (r : Nat) : Prop :=
  ∀ t, ∃ s, t ≤ s ∧ s < t + r ∧ c.stall s = false

end Chan

end StreamLib
