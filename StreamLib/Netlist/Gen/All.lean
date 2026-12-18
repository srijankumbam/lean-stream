import StreamLib.Netlist.Gen.SkidComb
import StreamLib.Netlist.Gen.SkidReg
import StreamLib.Netlist.Gen.SkidLowpower
import StreamLib.Netlist.Gen.Register0
import StreamLib.Netlist.Gen.Register1
import StreamLib.Netlist.Gen.Register2
import StreamLib.Netlist.Gen.Pipeline1
import StreamLib.Netlist.Gen.Pipeline2
import StreamLib.Netlist.Gen.Pipeline4
import StreamLib.Netlist.Gen.Srl2
import StreamLib.Netlist.Gen.Srl4
import StreamLib.Netlist.Gen.Srl16
import StreamLib.Netlist.Gen.Fifo4
import StreamLib.Netlist.Gen.Fifo16
import StreamLib.Netlist.Gen.Fifo64
import StreamLib.Netlist.Gen.Arb2
import StreamLib.Netlist.Gen.Arb4
import StreamLib.Netlist.Gen.Arb8
import StreamLib.Netlist.Gen.AdapterUp
import StreamLib.Netlist.Gen.AdapterDown
import StreamLib.Netlist.Gen.AdapterBypass
import StreamLib.Netlist.Gen.Credit2
import StreamLib.Netlist.Gen.Credit4
import StreamLib.Netlist.Gen.Credit8
import StreamLib.Netlist.Gen.Parser

namespace StreamLib.Netlist.Gen

def lookup : String → Option Graph
  | "SkidComb" => some SkidComb
  | "SkidReg" => some SkidReg
  | "SkidLowpower" => some SkidLowpower
  | "Register0" => some Register0
  | "Register1" => some Register1
  | "Register2" => some Register2
  | "Pipeline1" => some Pipeline1
  | "Pipeline2" => some Pipeline2
  | "Pipeline4" => some Pipeline4
  | "Srl2" => some Srl2
  | "Srl4" => some Srl4
  | "Srl16" => some Srl16
  | "Fifo4" => some Fifo4
  | "Fifo16" => some Fifo16
  | "Fifo64" => some Fifo64
  | "Arb2" => some Arb2
  | "Arb4" => some Arb4
  | "Arb8" => some Arb8
  | "AdapterUp" => some AdapterUp
  | "AdapterDown" => some AdapterDown
  | "AdapterBypass" => some AdapterBypass
  | "Credit2" => some Credit2
  | "Credit4" => some Credit4
  | "Credit8" => some Credit8
  | "Parser" => some Parser
  | _ => none

end StreamLib.Netlist.Gen
