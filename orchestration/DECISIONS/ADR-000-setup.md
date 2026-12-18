# ADR-000: Workstation and repository setup (decision D0)

Date: 2026-12-17. Status: accepted (student said "start phase 0" with the recommended setup).

- Repository at `C:\dev\lean-stream`, outside OneDrive (OneDrive sync handles `.lake` badly).
- Lean v4.37.0 via elan on Windows, Mathlib v4.37.0, so Codex and Antigravity can run `lake build` natively.
- EDA tools (Yosys 0.72, Verilator 5.055, SymbiYosys, rIC3, bitwuzla, boolector, z3, yosys-abc) from OSS CAD Suite
  2026-12-17 inside WSL Ubuntu at `~/tools/oss-cad-suite`.
- Spec statements live in `StreamLib/Spec/` (the plan's `spec/`), so they build as part of the `StreamLib` library.
- GitHub repository: public (student, December 17: "github repo should be public"). Private notes (outreach,
  personal context) stay gitignored under `research/notes/` and `research/Lean verification audit.md`.
