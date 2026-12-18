# T-003: Translator Options B and C (Gate G1 Spike)

Date: 2026-12-17  
Author: Antigravity (`gemini-4-hydrogen-high`)  
Related plan: [RESEARCH_PLAN.md](file:///C:/dev/lean-stream/research/RESEARCH_PLAN.md#L119-L132)  
Read-only RTL inspected: [axis_register.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_register.v), [axis_fifo.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v)

## Executive Summary

**Recommendation for Gate G1: Choose Option A** (hand-written parametric Lean models in `StreamLib/Blocks/`, paired with a Yosys JSON $\to$ Lean netlist translator and automated per-instance refinement proofs plus Verilator differential testing at sampled parameter points).

Neither Option B (CIRCT / `circt-verilog` / `slang` / InfiniVerif / `LeanHardware`) nor Option C (Sparkle `Tools/SVParser`), nor Yosys (`read_verilog -defer` / `$paramod`), carries third-party Verilog module `parameter`s symbolically into Lean 4 across parameterized bitwidths, `generate` conditionals, and memory/array dimensions:

| Option / Tool | Keeps Verilog `parameter`s symbolic? | Primary mechanism | Readiness / License | Risk for `lean-stream` |
|---|---|---|---|---|
| **Sparkle (`Tools/SVParser`)** (Option C) | **No** (for imported Verilog; *partly* inside Sparkle's own Lean DSL) | `Tools/SVParser` lowers SV AST into Sparkle IR using evaluated parameter defaults; Sparkle's own Lean DSL/IR has symbolic widths/retained params | Apache-2.0; active through 2026 (`v0.2.2`) | Subset limits on `generate`/memories; FIFO/arbiter/AXI proofs are open contributor items |
| **CIRCT (`circt-verilog` / Moore)** (Option B) | **No** | Slang elaborates each parameter tuple into a distinct `slang::ast::InstanceBodySymbol`; `ImportVerilog` emits one specialized `moore.module` per specialization | Apache-2.0 (LLVM); active | No symbolic parameter survival; high emitter complexity across `moore`/`llhd`/`hw`/`comb`/`seq` |
| **slang directly** (Option B variant) | **Partly** (CST only; **No** for elaborated AST) | `UninstantiatedDefSymbol` skips body elaboration; `CheckUninstantiated` evaluates defaults; raw expressions survive only in `SyntaxTree` (CST) | MIT; active | Using CST requires re-implementing SV elaboration (`generate`, `$clog2`, type/width rules) |
| **InfiniVerif (HKUST)** | **No** (and unreleased) | Built on CIRCT; translates per-design into Lean 4 with LLM invariant synthesis | **No public repo** (NeurIPS 2026 workshop) | Unavailable; per-design rather than symbolic over RTL parameters |
| **LeanHardware (`v2lean`)** | **No** | Parses **Yosys RTLIL** (`method/stage2/v2lean/`); `symbolic.py` models symbolic inputs/initial state on an already-elaborated netlist | Public (`hkust-zhiyao/LeanHardware`, Dec 2026) | Yosys elaborates all parameters away before `v2lean` runs |
| **Yosys (`-defer` / `paramod`)** | **No** | `-defer` delays AST$\to$RTLIL to `hierarchy`; `Module::derive` requires concrete `RTLIL::Const` dicts and creates `$paramod` specializations | ISC; installed (0.72) | RTLIL wire widths (`Wire::width`) are fixed integers; no symbolic `generate` |

---

## 1. Option C: Sparkle (`github.com/Verilean/sparkle`)

- **Verdict (keeps Verilog parameters symbolic):** **No** (for `Tools/SVParser` importing external Verilog; **Partly** only for circuits authored natively in Sparkle's own Lean DSL/IR).
- **Evidence & URLs:**
  - Repository: `https://github.com/Verilean/sparkle`
  - License: **Apache-2.0** (`https://github.com/Verilean/sparkle/blob/main/LICENSE`).
  - Activity & versioning: Active into 2026; `lakefile.lean` targets version `0.2.2` (with migration notes in `docs/releases/0.2.2.md` following `v0.2.0` and `v0.2.1`, tracked in `docs/CHANGELOG.md`, `docs/architecture/STATUS.md`, `docs/known-issues/KnownIssues.md`, and `docs/VED.md`). `SparkleProof` (the proof facade for single-circuit translation theorems) was absent in `v0.2.0` and introduced by `v0.2.2`.
  - **SystemVerilog parser:** Located at `Tools/SVParser/` (`Parser.lean`, `AST.lean`, `Lower.lean`, `SVParser.lean`, exposing `Tools.SVParser.AST.Design`, `Tools.SVParser.parseAndLower`, and `verilog!` / `sim!` macros).
  - **Supported subset & limits:** Targets a synthesizable RTL subset (`module`, `input`/`output`/`inout`, `logic` bitvectors, `assign`, `always_comb`, `always_ff @(posedge clk)`, ternary `? :`, `if-else`, `case`/`casez`, module instantiations), demonstrated by parsing PicoRV32 (including M-extension) for Sparkle's JIT simulator. It is not a full IEEE 1800 parser: Sparkle's IR enforces a strict combinational DAG (`docs/VED.md`), and complex multi-dimensional arrays, RAM/ROM reset/indexing shapes, or unsupported imperative constructs inside conditionals are rejected or fall outside verified shapes ("refused circuits with no formal guarantee").
  - **Parameter handling:** Sparkle's native Lean DSL/IR recently added "native symbolic widths for combinational RTL and retained parameters across all backends" for circuits authored in Lean (`Signal dom (BitVec n)`). However, `Tools/SVParser` lowers external SystemVerilog into Sparkle IR / static `BitVec` widths by resolving `parameter` defaults and `localparam`s during lowering—confirmed by transpiler bug fixes `#41`–`#45` (credited to `thomasnormal` in Sparkle docs/release notes) which specifically fixed **"parameter default widths"**, reduction-AND widths, operand signedness, dropped chained instances, and `casez` wildcards. It does not translate third-party `generate if (REG_TYPE > 1)` / `2**ADDR_WIDTH` memory Verilog into universally quantified Lean definitions.
  - **Roadmap quote on parameterized FIFO, arbiter, AXI proofs:** In `README.md` (active repository as of 2026; listed under *Contributing* — "good first areas", i.e., **not** yet implemented):
    > *"Standard IP (parameterised FIFO, N-way arbiter, TileLink / AXI4 interconnect) with a spec, a co-simulation test and, where you can, proofs."*
- **Estimated effort (if adopted):** High, and does not actually solve symbolic Verilog import. We would still need to fix or work around `SVParser` gaps on `verilog-axis` (`generate` blocks, `mem` RAM arrays, `$clog2`, `for` loops) and would end up maintaining a third-party DSL/IR dependency that moves fast (`v0.2.0` $\to$ `v0.2.2`) without solving parametric Verilog import.
- **Risks:**
  1. `SVParser` resolves parameter defaults to concrete widths rather than symbolic `Nat` parameters, failing the core goal of beating Option A.
  2. Coupling `StreamLib` to Sparkle's internal IR (`SparkleProof` / `Sparkle.IR.RTL`) adds a large upstream dependency when `StreamLib` already has a clean, self-contained `Chan` / `Stage` semantics ([Contracts.lean](file:///C:/dev/lean-stream/StreamLib/Spec/Contracts.lean)).
  3. **Watch-list note for WP1/G4:** Sparkle's `README.md` explicitly lists parameterised FIFO, N-way arbiter, and AXI4 interconnect as open contributor targets, making it a watch-list item alongside HKUST and Huawei.

---

## 2. Option B (Primary): CIRCT (`circt-verilog` + Moore Dialect)

- **Verdict (keeps Verilog parameters symbolic):** **No** (modules are specialized per instantiated parameter set by Slang before `ImportVerilog` constructs Moore IR).
- **Evidence & URLs:**
  - Repository & docs: `https://github.com/llvm/circt`, `https://circt.llvm.org/`
  - `circt-verilog` enables the Slang frontend (`-DCIRCT_SLANG_FRONTEND_ENABLED=ON`) and invokes `ImportVerilog` (`circt/Conversion/ImportVerilog/ImportVerilog.h`, `lib/Conversion/ImportVerilog/Structure.cpp`, `populateVerilogToMoorePipeline`, `populateMooreToCorePipeline`).
  - **Parameter specialization evidence:** In `ImportVerilog`, `circt::ImportVerilog::Context` defines:
    - `LogicalResult convertModuleHeader(const slang::ast::InstanceBodySymbol *module);`
    - `LogicalResult convertModuleBody(const slang::ast::InstanceBodySymbol *module);`
    - And tracks lowered modules via `DenseMap<const slang::ast::InstanceBodySymbol *, std::unique_ptr<ModuleLowering>>`.
    Because Slang produces a separate `InstanceBodySymbol` for every distinct parameter assignment in the elaborated hierarchy, `ImportVerilog` creates one specialized `moore.module` per concrete parameter binding.
  - **Moore dialect (`MooreOps.td`):** `SVModuleOp` (`moore.module`) has `sym_name`, `sym_visibility`, `module_type`, port attributes, and a single `GraphRegion` ending in `moore.output` (example: `moore.module @top() { ... moore.output }`). It has **no** module parameter declarations. (While CIRCT's structural `hw.module` supports a `parameters` attribute such as `hw.param.decl`, that exists for FIRRTL/manual IR and is not populated with symbolic SystemVerilog parameters by `circt-verilog`.)
- **What a CIRCT $\to$ Lean emitter would need to handle for `verilog-axis`:**
  Direct inspection of [axis_register.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_register.v) (280 lines) and [axis_fifo.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v) (566 lines) shows the emitter would need to support:
  1. **Synchronous sequential logic with synchronous reset overrides:** `always @(posedge clk)` blocks with nonblocking `<=`, conditional assigns, and trailing `if (rst)` reset overrides ([axis_register.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_register.v#L159-L195), [axis_fifo.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v#L261-L405)), plus register initializers (`reg ... = 1'b0;` / `{DATA_WIDTH{1'b0}}`). In CIRCT this spans `moore.procedure always` / `moore.wait_event` / `moore.nonblocking_assign` $\to$ `llhd.process` $\to$ `seq.compreg` / `seq.firreg` (and `llhd` processes/signals when deselection/reg inference does not eliminate `llhd`).
  2. **Combinational `always @*` blocks:** Blocking assignments with default values and nested `if`/`else if` ([axis_register.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_register.v#L131-L157), [axis_register.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_register.v#L227-L239)) $\to$ `moore.procedure always_comb` / `moore.blocking_assign` $\to$ `comb.*` (`comb.mux`, `comb.icmp`, `comb.and`, `comb.or`, `comb.xor`, `comb.concat`, `comb.extract`).
  3. **Unpacked arrays & memories:**
     - Main RAM `reg [WIDTH-1:0] mem[(2**ADDR_WIDTH)-1:0];` ([axis_fifo.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v#L192)) and 6 `out_fifo_*` arrays ([axis_fifo.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v#L442-L452)) $\to$ `!moore.uarray` $\to$ `hw.array_get`/`hw.array_inject`, `llhd` signal arrays, or `seq.hlmem`/`seq.firmem`.
     - Pipeline shift-register array `reg [WIDTH-1:0] m_axis_pipe_reg[RAM_PIPELINE+1-1:0];` updated in a `for (j = RAM_PIPELINE+1-1; j > 0; j = j - 1)` loop with dynamic shift `(~m_axis_tvalid_pipe_reg) >> j` ([axis_fifo.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v#L196), [axis_fifo.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v#L381-L388)).
  4. **Elaboration-time `initial` checks:** `initial begin if (...) $error(...); $finish; end` ([axis_fifo.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v#L143-L178)) $\to$ `moore.procedure initial` / `sim` ops (or pruned if folded false by Slang).
  5. **4-state vs 2-state logic & casts:** If emitting from `moore`, `!moore.l<N>` (4-state), `!moore.i<N>`, `!moore.ref<...>` variables; if emitting after `MooreToCore`, handling `llhd` fallbacks if any procedural array/memory does not lower purely to `hw`/`comb`/`seq`.
- **Estimated effort:** High (multi-month C++/MLIR pass or MLIR-to-Lean parser + `llhd`/`seq`/`comb`/`moore` semantics), and **still** only yields monomorphic per-parameter-set modules—offering no parameter-generality advantage over Option A's much simpler Yosys JSON $\to$ Lean importer.
- **Risks:**
  1. Zero symbolic parameter survival out of `circt-verilog`.
  2. Large CIRCT/LLVM build footprint and unstable `MooreToCore` / `llhd` lowering shapes for `reg mem[...]` and procedural `for` loops.

---

## 3. Option B (Variant): `slang` Directly (`github.com/MikePopoloski/slang`)

- **Verdict (keeps Verilog parameters symbolic):** **Partly** (Concrete Syntax Tree only; **No** for the semantic/elaborated AST).
- **Evidence & URLs:**
  - Repository & docs: `https://github.com/MikePopoloski/slang`, `https://sv-lang.com/`
  - AST header: `include/slang/ast/symbols/InstanceSymbols.h`
  - Uninstantiated modules are represented by `slang::ast::UninstantiatedDefSymbol` (`SymbolKind::UninstantiatedDef`), not `InstanceSymbol` / `InstanceBodySymbol`.
  - Under default compilation (`CompilationFlags::IgnoreUninstantiatedModules`), Slang skips elaborating uninstantiated module bodies and untaken `generate` branches (`Scope::isUninstantiated()`).
  - Enabling `CompilationFlags::CheckUninstantiated` (`1 << 21`) and `CompilationFlags::AllowInvalidTop` (`1 << 20`) forces Slang to check uninstantiated scopes and top modules without parameter defaults, **but** Slang's semantic AST still depends on evaluating `ParameterSymbol::getValue()` to `ConstantValue` (using defaults or falling back to self-determined contexts when defaults are absent). Slang's AST does **not** produce symbolic `Nat`-parameterized `InstanceBodySymbol` bodies with unevaluated `generate` branches (`if (REG_TYPE > 1)` in [axis_register.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_register.v#L91), `if (FRAME_FIFO)` in [axis_fifo.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v#L271)) or symbolic bit-slice offsets ([axis_fifo.v](file:///C:/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v#L180-L185)).
  - Raw parameter expressions exist only in Slang's Concrete Syntax Tree (`SyntaxTree` / `SyntaxNode`), prior to semantic binding and elaboration.
- **Estimated effort:** Very High. Building a translator off Slang's CST (`SyntaxTree`) means writing a custom symbolic SystemVerilog elaborator (parameter scoping, `$clog2`, `localparam` dependency resolution, `generate` conditionals/loops, bitwidth sizing, signedness, blocking/nonblocking semantics) from scratch.
- **Risks:**
  1. Re-implementing SV elaboration semantics introduces severe TCB risk (subtle width/signedness bugs vs real simulators).
  2. High engineering cost delays WP3/WP4 proofs indefinitely.

---

## 4. InfiniVerif and `hkust-zhiyao/LeanHardware`

- **Verdict (keeps Verilog parameters symbolic):** **No** for both.
- **InfiniVerif (HKUST):**
  - Paper: *"InfiniVerif: Closing the Trust Gap in Agentic Hardware Design via Fully Automated Formal Verification"* (Yiran Xia, Qi Liu, Bangyan Wang, Yuan Xie; NeurIPS 2026 *AI for Chip Design* workshop, OpenReview).
  - Architecture: Built on **CIRCT** to translate unmodified Verilog and target properties into Lean 4 state structures and temporal constraints, using LLMs for invariant/proof synthesis.
  - **Release status:** Not publicly released as of 2026-12-17 (no public GitHub repository or artifact link indexed on OpenReview, NeurIPS, or GitHub). Moreover, because it uses CIRCT, its translation is per-design / elaborated rather than symbolic over Verilog parameters.
- **`hkust-zhiyao/LeanHardware` (released Dec 2026):**
  - Repository & paper: `https://github.com/hkust-zhiyao/LeanHardware` (*"LeanHardware: Bringing Formal Assurance to Vibe Hardware Development from Intent to RTL via Lean 4"*, HKUST(GZ) & Microsoft Research, arXiv Dec 2026).
  - **Key finding:** Its Stage 2 Verilog-to-Lean frontend (`method/stage2/v2lean/`, including `import_refinement.py`, `importer.py`, `symbolic.py`, `native_memory.py`) does **not** use CIRCT and does **not** keep Verilog `parameter`s symbolic. Instead, `v2lean` parses **Yosys RTLIL** (preserving Yosys `$mem_v2` nodes via `native_memory.py`). Its `symbolic.py` models symbolic inputs/initial states in Lean 4 (`LeanRTL`) for an already-elaborated netlist—not symbolic module `parameter`s (`DEPTH`, `DATA_WIDTH`).
- **Estimated effort & relevance:** We cannot use InfiniVerif's unreleased translator; `LeanHardware`'s `v2lean` confirms that **Yosys RTLIL $\to$ Lean** (including `$mem_v2` handling for memories like `axis_fifo.v`) is practical and matches our Option A path (though we still write our own clean Yosys JSON $\to$ Lean translator tailored to `StreamLib`).

---

## 5. Yosys (`read_verilog -defer`, `hierarchy`, `paramod`)

- **Verdict (keeps Verilog parameters symbolic):** **No**.
- **Evidence & URLs:**
  - Yosys docs (`https://yosyshq.readthedocs.io/`) and source (`passes/hierarchy/hierarchy.cc`, `kernel/rtlil.h`).
  - `read_verilog` + `hierarchy` elaborates all parameters: `hierarchy.cc` walks instantiated cells and calls `RTLIL::Module::derive(RTLIL::Design *design, const dict<RTLIL::IdString, RTLIL::Const> &parameters, ...)`, creating specialized `$paramod\<module>\<params>` (or hashed `$paramod$...`) `RTLIL::Module` instances for each concrete parameter assignment.
  - `read_verilog -defer` only defers AST-to-RTLIL compilation from `read_verilog` until `hierarchy` (preventing errors when a module's default parameters are invalid before `chparam` or parent overrides). It does **not** avoid elaboration: `Module::derive` still requires a concrete `dict<RTLIL::IdString, RTLIL::Const>`, because `RTLIL::Wire::width` is a fixed `int` and `RTLIL` has no symbolic `generate` constructs.
- **Estimated effort & risks:** Zero relevance for symbolic parameters; however, Yosys `read_verilog -defer` + `chparam` + `hierarchy` + `write_json` is ideal for **Option A**'s concrete per-instance netlist extraction (`WP2`).

---

## 6. Final Recommendation for Gate G1

**Adopt Option A (default)** and close the Option B/C spike:

1. **No existing frontend preserves Verilog parameters symbolically in Lean:** CIRCT (`ImportVerilog` / `moore.module`), Yosys (`hierarchy` / `$paramod`), `LeanHardware` (`v2lean` via Yosys RTLIL), and Sparkle (`Tools/SVParser`) all resolve/specialize module parameters to concrete values before or during lowering. The only tool exposing unevaluated parameter expressions is `slang`'s raw CST (`SyntaxTree`), which would force us to build a custom symbolic SystemVerilog elaborator—an unjustifiable engineering detour and TCB risk.
2. **Option A keeps the TCB honest and engineering cost bounded:** Each benchmark block in `StreamLib/Blocks/` is written once in Lean with symbolic parameters (mirroring the Verilog's `generate` structure), proved once for all parameter values against `StreamLib/Spec/`, and validated at sampled concrete parameter points in two independent ways: (i) automated Yosys JSON $\to$ Lean netlist translation (`translator/`) proved to refine the parametric Lean model, and (ii) Verilator cycle-accurate differential trace checks.
3. **Actionable takeaway from `LeanHardware` and `verilog-axis`:** For WP2 (`translator/`), inspect how `axis_fifo.v` represents memories (`reg [WIDTH-1:0] mem[(2**ADDR_WIDTH)-1:0]`, `out_fifo_*` arrays) in Yosys JSON (`$mem_v2` / `$memrd` / `$memwr` after `proc` + `memory_collect` or `memory_dff`), and keep Sparkle's open roadmap item (*parameterised FIFO, N-way arbiter, AXI4 interconnect*) on the WP1/G4 watch list.
