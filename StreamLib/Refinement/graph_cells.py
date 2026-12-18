"""Print the checked cell-list expansion for a generated Graph.

Run from the repository root:
    python StreamLib/Refinement/graph_cells.py Register2

The emitted Lean theorem expands the generated graph's private cell arrays
by definitional equality. The refinement proof still checks the original Graph.
"""
import argparse
from pathlib import Path
import re


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", help="generated Lean module name")
    args = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", args.instance):
        parser.error("expected a Lean module name")
    path = Path("StreamLib/Netlist/Gen") / f"{args.instance}.lean"
    source = path.read_text(encoding="utf-8")
    chunks = re.findall(r"private def \w+ : Array Cell := (#\[[\s\S]*?\n\])", source)
    cells = " ++ ".join(chunks) or "#[]"
    print(f"private theorem graphCells : Gen.{args.instance}.cells = {cells} := rfl")


if __name__ == "__main__":
    main()