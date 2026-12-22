import StreamLib.Netlist.Gen.Credit2D2
import StreamLib.Netlist.Gen.Credit4D2
import StreamLib.Netlist.Gen.Credit8D2

open StreamLib.Netlist

def lookup : String → Option Graph
  | "Credit2D2" => some Gen.Credit2D2
  | "Credit4D2" => some Gen.Credit4D2
  | "Credit8D2" => some Gen.Credit8D2
  | _ => none

def unpackInputs (ports : List Port) (values : List Nat) : Array Bool :=
  (ports.zip values).foldl (fun acc (p, v) => appendWord acc v p.width) #[]

def packOutputs (ports : List Port) (values : Array Bool) : List Nat := Id.run do
  let mut offset := 0
  let mut result := []
  for p in ports do
    let mut n := 0
    for k in [:p.width] do
      if values[offset + k]! then n := n ||| (1 <<< k)
    result := n :: result
    offset := offset + p.width
  return result.reverse

def simulateGraph (g : Graph) (path : String) : IO Unit := do
  let mut q := g.initial
  let out ← IO.getStdout
  for line in ← IO.FS.lines path do
    let values ← (line.splitOn " ").mapM fun s =>
      match s.toNat? with
      | some n => pure n
      | none => throw (IO.userError s!"bad stimulus: {s}")
    if values.length != g.inputs.length then
      throw (IO.userError "wrong number of input ports")
    for (port, value) in g.inputs.zip values do
      if value >= 2^port.width then
        throw (IO.userError s!"out-of-range input: {port.name}")
    let (data, next) := g.tick (unpackInputs g.inputs values) q
    out.putStrLn (String.intercalate " " ((packOutputs g.outputs data).map toString))
    q := next

def main (args : List String) : IO Unit := do
  match args with
  | [name, path] =>
    match lookup name with
    | some g => simulateGraph g path
    | none => throw (IO.userError s!"unknown graph: {name}")
  | _ => throw (IO.userError "usage: netlistSim INSTANCE STIMULUS")
