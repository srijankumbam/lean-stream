import Lean

/-- Split explicitly supplied Boolean state and signal atoms, simplifying each
    resulting branch. Arithmetic branches can be finished with `omega`. -/
syntax "bool_cases " Lean.Parser.Tactic.elimTarget,+ : tactic

macro_rules
  | `(tactic| bool_cases $atom:elimTarget) =>
    `(tactic| cases $atom <;> (simp_all <;> try decide))
  | `(tactic| bool_cases $atom:elimTarget, $rest:elimTarget,*) =>
    `(tactic| cases $atom <;> bool_cases $rest,*)
