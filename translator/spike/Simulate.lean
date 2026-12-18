import StreamLib.Netlist.Skid
import StreamLib.Netlist.Simple
import StreamLib.Netlist.Fifo4
import StreamLib.Netlist.Fifo8

open StreamLib.Netlist

def unpack (ports : List Port) (values : List Nat) : List Bool :=
  (ports.zip values).flatMap fun (port, value) =>
    (List.range port.width).map value.testBit

def pack (ports : List Port) (values : List Bool) : List Nat :=
  match ports with
  | [] => []
  | p :: ps =>
    let word := (values.take p.width).zipIdx.foldl
      (fun n (b, k) => if b then n + 2^k else n) 0
    word :: pack ps (values.drop p.width)

def simulate (c : Circuit) (path : String) : IO Unit := do
  let mut q := c.initial
  for line in ← IO.FS.lines path do
    let values ← (line.splitOn " ").mapM fun s =>
      match s.toNat? with
      | some n => pure n
      | none => throw (IO.userError s!"bad stimulus: {s}")
    if values.length != c.inputs.length then
      throw (IO.userError "wrong stimulus width")
    let i := bits (unpack c.inputs values)
    let old := bits q
    IO.println (String.intercalate " " ((pack c.outputs (c.observe i old)).map toString))
    q := c.step i old

def main (args : List String) : IO Unit := do
  match args with
  | [name, path] =>
    let c ← match name with
      | "skid" => pure skid
      | "simple" => pure simple
      | "fifo4" => pure fifo4
      | "fifo8" => pure fifo8
      | _ => throw (IO.userError "unknown circuit")
    simulate c path
  | _ => throw (IO.userError "usage: Simulate.lean CIRCUIT STIMULUS")
