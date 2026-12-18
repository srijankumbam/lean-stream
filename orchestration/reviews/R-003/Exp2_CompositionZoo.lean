/-
R-003 Experiment 2: bounded sweeps of the composition statements over every ordered pair from a zoo of small stages.
Appended to `orchestration/reviews/W-001/Sim.lean` (shared simulator) by `run.sh` in this folder. Scratch only.

For each stage the smallest constants are measured on all valid/ready masks up to horizon H: L (`LatencyBound`),
A (`AcceptBound`), B (`StallBound`, reported as unbounded if it grows between H = 6 and H = 8), C (`Capacity`), plus
whether out-count ever exceeds in-count ("spurious"), whether the output obeys the AXI rule (`OutStable`), and whether
output data is a prefix of input data (`Refines id`). Then for each pair (a, b) the composite `a ⨾ b` is measured and
compared with what each candidate statement claims. A reported violation means the statement's conclusion is
smaller than a constant actually needed on some bounded run, given the components' measured constants. (Component
constants are measured within the horizon, so they could be underestimates; a violation is a lead, and the Lean
counterexample in Exp1 is the proof.)
-/

open StreamLib

namespace R003.Exp2

/-! ### The zoo (R-001 models, plus spoofer and bubbler from Exp1 with `Nat` data) -/

def wire : Stage Unit Nat Nat where
  init := ()
  fwd _ v d := (v, d)
  bwd _ _ _ r := r
  next _ _ _ _ := ()

def readyOnValid : Stage Unit Nat Nat where
  init := ()
  fwd _ v d := (v, d)
  bwd _ v _ r := v && r
  next _ _ _ _ := ()

def simpleReg : Stage (Bool × Bool × Nat) Nat Nat where
  init := (false, false, 0)
  fwd st _ _ := (st.2.1, st.2.2)
  bwd st _ _ _ := st.1
  next st inV inD outR :=
    let outVNext := if st.1 then inV else if outR then false else st.2.1
    let outDNext := if st.1 then inD else st.2.2
    (!outVNext, outVNext, outDNext)

def skidReg : Stage (Bool × Nat × Bool × Nat) Nat Nat where
  init := (false, 0, false, 0)
  fwd st _ _ := (st.2.2.1, st.2.2.2)
  bwd st _ _ _ := !st.1
  next st inV inD outR :=
    let rV := st.1; let rD := st.2.1; let oV := st.2.2.1; let oD := st.2.2.2
    let oReady := !rV
    let rVNext := if (inV && oReady) && (oV && !outR) then true else if outR then false else rV
    let rDNext := if oReady then inD else rD
    let oVNext := if !oV || outR then (inV || rV) else oV
    let oDNext := if !oV || outR then (if rV then rD else inD) else oD
    (rVNext, rDNext, oVNext, oDNext)

def skidComb : Stage (Bool × Nat) Nat Nat where
  init := (false, 0)
  fwd st inV inD := (inV || st.1, if st.1 then st.2 else inD)
  bwd st _ _ _ := !st.1
  next st inV inD outR :=
    let rV := st.1; let rD := st.2
    let oReady := !rV; let oV := inV || rV
    let rVNext := if (inV && oReady) && (oV && !outR) then true else if outR then false else rV
    let rDNext := if oReady then inD else rD
    (rVNext, rDNext)

def srlFifo (depth : Nat) : Stage (List Nat) Nat Nat where
  init := []
  fwd q _ d0 := match q with | [] => (false, d0) | x :: _ => (true, x)
  bwd q _ _ _ := q.length < depth
  next q inV inD outR :=
    let inR := q.length < depth
    let outV := !q.isEmpty
    let popped := if outR && outV then q.tail else q
    if inV && inR then popped ++ [inD] else popped

def spoofer : Stage Bool Nat Nat where
  init := false
  fwd _ _ _ := (true, 0)
  bwd sk v _ r := v && sk && r
  next sk v _ r := v && ((!sk && r) || (sk && !r))

def bubbler : Stage Bool Nat Nat where
  init := false
  fwd busy v d := (v && !busy, d)
  bwd busy _ _ r := !busy && r
  next busy v _ r := v && !busy && r

/-- A stage packed with its name, so pairs of different state types can be listed. -/
structure Packed where
  name : String
  σ : Type
  s : Stage σ Nat Nat

def zoo : List Packed :=
  [⟨"wire", _, wire⟩, ⟨"readyOnValid", _, readyOnValid⟩, ⟨"skidComb", _, skidComb⟩, ⟨"skidReg", _, skidReg⟩,
   ⟨"simpleReg", _, simpleReg⟩, ⟨"srlFifo2", _, srlFifo 2⟩, ⟨"srlFifo3", _, srlFifo 3⟩,
   ⟨"spoofer", _, spoofer⟩, ⟨"bubbler", _, bubbler⟩]

/-! ### Measurements -/

structure M where
  L : Nat := 0
  A : Nat := 0
  B : Nat := 0
  C : Nat := 0
  spurious : Bool := false
  outStable : Bool := true
  refines : Bool := true
deriving Repr

def measureRun (r : W001.Sim.Run Nat) : M := Id.run do
  let c := W001.Sim.counts r
  let H := r.inV.size
  let mut spur := false
  let mut cap := 0
  for t in [0:H + 1] do
    if c.oc[t]! > c.ic[t]! then spur := true
    cap := max cap (c.ic[t]! - c.oc[t]!)
  let mut os := true
  for t in [0:H - 1] do
    if r.outV[t]! && !r.outR[t]! then
      if !(r.outV[t + 1]! && r.outD[t + 1]! == r.outD[t]!) then os := false
  let outs := (List.range H).filterMap fun t => if r.outV[t]! && r.outR[t]! then some r.outD[t]! else none
  { L := W001.Sim.minLat c, A := W001.Sim.minAccept c, B := W001.Sim.minStall c, C := cap, spurious := spur,
    outStable := os, refines := outs == List.range outs.length }

def M.join (x y : M) : M :=
  { L := max x.L y.L, A := max x.A y.A, B := max x.B y.B, C := max x.C y.C, spurious := x.spurious || y.spurious,
    outStable := x.outStable && y.outStable, refines := x.refines && y.refines }

def measure {σ : Type} (s : Stage σ Nat Nat) (H : Nat) : M :=
  (List.range (1 <<< H)).foldl (fun acc v =>
    (List.range (1 <<< H)).foldl (fun acc r => acc.join (measureRun (W001.Sim.simulate s v r H))) acc) {}

/-- Component constants; `none` for B means it grew between horizons 6 and 8 (no constant stall bound). -/
structure Comp where
  m : M
  Bfin : Option Nat

def comp {σ : Type} (s : Stage σ Nat Nat) : Comp :=
  let m8 := measure s 8
  let m6 := measure s 6
  { m := m8, Bfin := if m6.B == m8.B then some m8.B else none }

def showComp (p : Packed) (c : Comp) : String :=
  s!"{p.name}: L={c.m.L} A={c.m.A} B={match c.Bfin with | some b => toString b | none => "unbounded"} C={c.m.C} spurious={c.m.spurious} outStable={c.m.outStable} refinesId={c.m.refines}"

#eval zoo.map fun p => showComp p (comp p.s)

/-! ### Pairwise check of the candidate statements -/

def checkPair (pa pb : Packed) (ca cb : Comp) (H : Nat) : List String := Id.run do
  let m := measure (pa.s.seq pb.s) H
  let a := ca.m
  let b := cb.m
  let nm := s!"{pa.name} ⨾ {pb.name}"
  let mut out := []
  -- v2 SeqLatencyGeneral: hypotheses Capacity a, OutStable a, L/A of a and b
  if a.outStable then
    let gL := a.L + b.L + a.C * b.A
    let gA := a.A + (a.C + 1) * b.A
    let v3 := !a.spurious
    if m.L > gL then out := out ++ [s!"General-L {nm}: needs {m.L} > claimed {gL} (a spurious={a.spurious}; v3 applies={v3})"]
    if m.A > gA then out := out ++ [s!"General-A {nm}: needs {m.A} > claimed {gA} (a spurious={a.spurious}; v3 applies={v3})"]
  -- SeqLatencyStall: OutStable a, L/A of a, L of b, StallBound b
  if a.outStable then
    match cb.Bfin with
    | some bb =>
      if m.L > a.L + b.L + bb then out := out ++ [s!"Stall-L {nm}: needs {m.L} > claimed {a.L + b.L + bb}"]
      if m.A > a.A + bb then out := out ++ [s!"Stall-A {nm}: needs {m.A} > claimed {a.A + bb}"]
      match ca.Bfin with
      | some ba => if m.B > ba + bb then out := out ++ [s!"Stall-B {nm}: needs {m.B} > claimed {ba + bb}"]
      | none => pure ()
    | none => pure ()
    -- proposed v3 closure statements
    if m.C > a.C + b.C then out := out ++ [s!"Capacity {nm}: needs {m.C} > claimed {a.C + b.C}"]
    if b.outStable && !m.outStable then out := out ++ [s!"OutStable {nm}: composite output breaks the AXI rule"]
    if a.refines && b.refines && !m.refines then out := out ++ [s!"Refines {nm}: composite does not refine id"]
  return out

def runZoo (H : Nat) : List String := Id.run do
  let comps := zoo.map fun p => (p, comp p.s)
  let mut all := []
  let mut pairs := 0
  for (pa, ca) in comps do
    for (pb, cb) in comps do
      pairs := pairs + 1
      all := all ++ checkPair pa pb ca cb H
  return s!"{pairs} pairs checked at H={H}, {all.length} violations" :: all

#eval runZoo 7

end R003.Exp2
