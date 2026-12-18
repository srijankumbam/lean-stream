#!/usr/bin/env python3
"""Freeze elaborated Lean declarations in StreamLib/Spec/*.lean.

Build those modules explicitly (including files absent from the umbrella import).
SpecLock.lean serializes kernel Expr trees with metadata removed, retaining the
declaration kind, universe parameters, full type and definition/abbrev/opaque
body. Theorem proof terms and docstrings are excluded. SHA-256 hashes the
canonical JSON representation, so source formatting and comments are immaterial
when they leave the elaboration unchanged. The pinned Lean toolchain controls
the Expr representation. All declarations owned by these modules are included,
including generated structure fields, constructors, recursors and equation lemmas.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "spec.lock"
HEADER = "# ADR-002 (spec v3), 2026-12-18\n# SHA-256 of elaborated Lean declarations\n"


def current_hashes():
    modules = [
        f"StreamLib.Spec.{path.stem}"
        for path in sorted((ROOT / "StreamLib" / "Spec").glob("*.lean"))
    ]
    if not modules:
        raise ValueError("No specification modules found")

    subprocess.run(
        ["lake", "build", "--wfail", *(f"+{module}" for module in modules)],
        cwd=ROOT,
        check=True,
    )
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run",
         "scripts/SpecLock.lean", *modules],
        cwd=ROOT,
        check=True,
        stdout=subprocess.PIPE,
        encoding="utf-8",
    )
    hashes = {}
    for line in result.stdout.splitlines():
        record = json.loads(line)
        name = record.pop("name")
        if name in hashes:
            raise ValueError(f"Duplicate declaration: {name}")
        payload = json.dumps(record, ensure_ascii=False, sort_keys=True,
                             separators=(",", ":"))
        hashes[name] = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    if not hashes:
        raise ValueError("No specification declarations found")
    return hashes


def read_lock():
    contents = LOCK.read_text(encoding="utf-8")
    if not contents.startswith(HEADER):
        raise ValueError("Invalid spec.lock header")
    hashes = {}
    for line in contents[len(HEADER):].splitlines():
        name, digest = line.split("\t")
        if not name or name in hashes or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid spec.lock entry: {line}")
        hashes[name] = digest
    if list(hashes) != sorted(hashes):
        raise ValueError("spec.lock entries are not sorted")
    return hashes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="regenerate after an approved ADR")
    mode.add_argument("--check", action="store_true", help="verify signed-off declarations")
    args = parser.parse_args()

    try:
        current = current_hashes()
        if args.write:
            entries = "".join(f"{name}\t{current[name]}\n" for name in sorted(current))
            LOCK.write_text(HEADER + entries, encoding="utf-8", newline="\n")
            print(f"Wrote spec.lock ({len(current)} declarations).")
            return 0

        locked = read_lock()
        added = current.keys() - locked.keys()
        removed = locked.keys() - current.keys()
        changed = {name for name in current.keys() & locked.keys()
                   if current[name] != locked[name]}
        for label, names in (("Added", added), ("Removed", removed), ("Changed", changed)):
            for name in sorted(names):
                print(f"{label}: {name}")
        if added or removed or changed:
            print("Specification lock check failed. A statement change requires an approved ADR.")
            return 1
        print(f"Specification lock check passed ({len(current)} declarations).")
        return 0
    except subprocess.CalledProcessError as error:
        if error.stdout:
            print(error.stdout, end="", file=sys.stderr)
        print(f"Specification lock check could not elaborate declarations (exit {error.returncode}).",
              file=sys.stderr)
        return 1
    except (OSError, ValueError) as error:
        print(f"Specification lock error: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
