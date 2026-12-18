# T-007: Full-Text Prior-Art Verification, VerilLean (Option D), and Updated Novelty Table

**Date:** 2026-12-17  
**Owner:** Antigravity (`WP1`, `WP2`)  
**Related Plan:** [RESEARCH_PLAN.md](file:///C:/dev/lean-stream/research/RESEARCH_PLAN.md)  
**Scratch Downloads (outside repo):** `C:\dev\scratch\papers\` (PDFs + `pdftotext` extracts), `C:\dev\scratch\tools\VerilLean\`, `C:\dev\scratch\tools\VerilRocq\`

---

## Executive Bottom Line

1. **Does anything close the gap?** **No.** Full-text reads confirm that **none** of the surveyed works combines all four parts of our claim ([RESEARCH_PLAN.md](file:///C:/dev/lean-stream/research/RESEARCH_PLAN.md#L30-L43)):
   - (i) machine-checked in Lean 4 with cycle-bounded latency / bounded-wait theorems;
   - (ii) holding under *arbitrary* downstream `valid`/`ready` backpressure (stall-relative and fairness-conditioned bounds);
   - (iii) stated once symbolically over *every* FIFO depth and stage count, with a machine-checked latency-insensitive composition theorem and reusable library;
   - (iv) applied to *existing third-party Verilog* (paired with a model-checking scaling baseline).
2. **Sharpest full-text findings changing the novelty table:**
   - **OptiLean** (`arXiv:2612.16515`) proves worst-case completion (`Bc`) and router service (`Bs`) bounds in Lean 4, **but** (a) takes its own Python HDL (`Spire`), not existing Verilog; (b) assumes `BoundedFair 20` and a 2-credit limit (`CreditLimit 2`) rather than arbitrary downstream backpressure; (c) has no FIFO-depth parameterization; and (d) Appendix F (pp. 10–11) proves router bounds and array composition per *concrete* array size (`n = 2..10`, regenerating constants and using `bv_decide`), not universally quantified over `n`.
   - **NoC-Out** (`arXiv:2608.24478`) proves parameterized $k$-dimensional torus NoC liveness in Rocq (`Kôika`), **but** (a) assumes immediate sink consumption via `Axiom 5 (Output liveness)` (Sec. 5.2, p. 23)—no output backpressure; (b) proves eventual delivery (`eventually`), not a cycle bound; (c) fixes all channels to 1-flit registers (Sec. 3.1, p. 7; Sec. 7, p. 28); and (d) uses its own Kôika HDL.
   - **CircuitProver** (`arXiv:2607.27259`) proves parameterized Chisel designs in Lean 4, **but** its reusable theorem library covers bit-width/modulo and datapath arithmetic (e.g., radix-$2^b$ carry-skip closure, reverse-Horner packing) plus single-module functional invariants—**zero** theorems on timing, `valid`/`ready` handshakes, FIFOs, or arbiters.
   - **Vigil** (`arXiv:2612.16181`) verifies *existing third-party SystemVerilog* (including OpenTitan, CVA6, PULP, and `verilog-axis` FIFOs) for liveness under fairness, **but** uses Slang + nuXmv + SMT (no proof assistant), proves unbounded `GF`/`s_eventually` liveness rather than cycle bounds, elaborates concrete parameter instances, and builds no reusable compositional theory.
3. **VerilLean / VerilRocq as Translator Option D:** **Not viable.** Neither repository has a Verilog file parser (only a Lean/Rocq-embedded AST and macro syntax `v![ ... ]` requiring `#`, `<==`, `u|`), `VerilLean` has no `LICENSE` file, `computeConsts` evaluates parameters and `generate if` branches via `evalConst` into concrete `SZ` (`BitVec`) values stored in string-keyed `HMap` lists, module instantiations lack parameter overrides (`param_value_assigns := nil`), `generate for` is absent, and combinational convergence is bounded to 5 passes. **Option A remains the right choice for Gate G1.**

---

## 1. Access Status Summary

| Source | Status | Source Path / Access Notes |
|---|---|---|
| **OptiLean** (`arXiv:2612.16515`) | **Full text read** (11 pp.) | [OptiLean_2612.16515.pdf](file:///C:/dev/scratch/papers/OptiLean_2612.16515.pdf) (`arxiv.org/pdf/2612.16515`) |
| **NoC-Out** (`arXiv:2608.24478`) | **Full text read** (32 pp.) | [NoC-Out_2608.24478.pdf](file:///C:/dev/scratch/papers/NoC-Out_2608.24478.pdf) (`arxiv.org/pdf/2608.24478`) |
| **Fjfj** (PLDI 2025, `10.1145/3729331`) | **Full text read** (25 pp.) | [Fjfj_PLDI2025.pdf](file:///C:/dev/scratch/papers/Fjfj_PLDI2025.pdf) (`adam.chlipala.net/papers/FjfjPLDI25/FjfjPLDI25.pdf`). ACM DL (`dl.acm.org`) and DSpace@MIT (`dspace.mit.edu`) presented Cloudflare/AWS WAF CAPTCHA gates and were not bypassed. |
| **CircuitProver** (`arXiv:2607.27259`) | **Full text read** (8 pp.) | [CircuitProver_2607.27259.pdf](file:///C:/dev/scratch/papers/CircuitProver_2607.27259.pdf) (`arxiv.org/pdf/2607.27259`) |
| **Vigil** (`arXiv:2612.16181`) | **Full text read** (32 pp.) | [Vigil_2612.16181.pdf](file:///C:/dev/scratch/papers/Vigil_2612.16181.pdf) (`arxiv.org/pdf/2612.16181`) |
| **CktFormalizer** (`arXiv:2605.07782`) | **Full text read** (29 pp.) | [CktFormalizer_2605.07782.pdf](file:///C:/dev/scratch/papers/CktFormalizer_2605.07782.pdf) (`arxiv.org/pdf/2605.07782`) |
| **Krstić et al., "Synchronous Elastic Networks"** (FMCAD 2006) | **Full text read** (19 pp. extended TR) | [Krstic_SEN_FMCAD2006.pdf](file:///C:/dev/scratch/papers/Krstic_SEN_FMCAD2006.pdf) (`cs.upc.edu/~jordicf/gavina/BIB/reports/fmcad06_ext.pdf` linked from co-author Jordi Cortadella's publication page). |
| **Verbeek & Schmaltz, GeNoC** (ACM TODAES 2012, `10.1145/2071356.2071357`) | **Journal PDF not accessible; thesis equivalent full text read** (Ch. 3–5, 42 pp. of 215-pp. thesis) | Tried ACM DL (`dl.acm.org`, Cloudflare gate) and Radboud Repository (`hdl.handle.net/2066/98751` / `repository.ubn.ru.nl`, metadata only, no bitstream). Downloaded Freek Verbeek's 2013 PhD thesis [Verbeek_Thesis2013.pdf](file:///C:/dev/scratch/papers/Verbeek_Thesis2013.pdf) (`cs.ru.nl/~freekver/thesis.pdf`), whose Publications list (p. xii) and Ch. 2 (p. 27) state Part II (Ch. 3–5, pp. 29–68) presents the TODAES 2012 GeNoC productivity framework. |
| **Carloni et al., "Theory of Latency-Insensitive Design"** (IEEE TCAD 2001) | **Full text read** (18 pp., pp. 1059–1076) | [Carloni_TCAD2001.pdf](file:///C:/dev/scratch/papers/Carloni_TCAD2001.pdf) (`cs.columbia.edu/~luca/research/lipTransactions.pdf` from Luca Carloni's homepage). |
| **Lu & Zhao, xMAS + Network Calculus** (IEEE TCAD 2018 / ACM TOMACS 2017) | **Not accessible** | Tried IEEE Xplore (`10.1109/TCAD.2017.2706561`, paywalled), ACM DL (`10.1145/3005446`, Cloudflare gate), KTH DiVA (`diva2:1150243`, `diva2:663509`, and Zhao's 2015 KTH thesis `urn:nbn:se:kth:diva-166412`—all report no full text in DiVA), and web search for open-access copies. |

---

## 2. Detailed Full-Text Analysis of Each Work

### 2.1 OptiLean (`arXiv:2612.16515`, Huawei Switzerland, Dec 2026) — **Full text read**
- **Citation:** F. Arnold, G. Girelli, R. Amaudruz, R. Andri, L. Cavigelli, "OptiLean: Trusted and Scalable Agentic Hardware Optimization under Formal Specifications," `arXiv:2612.16515v1`, Dec. 2026 (11 pp.).
- **What is proved:**
  1. Combinational equivalence of $2\times 4\times 2$ / $2\times k\times 2$ signed MAC trees, Wallace-tree / Karatsuba multipliers, and Kogge-Stone adders against reference specs (Sec. V, pp. 3–4; App. A & E, pp. 8, 10).
  2. Sequential matrix-multiply core task-level contracts `C1` (correct `Y = X·W` when `done` rises, `done` within `Bc` cycles, `CreditLimit 2` pending reads) and `C2` (single register-bit upset tolerance: correct or `err` within `Bc` cycles) (Sec. VI, pp. 4–5; App. D, Fig. 9, p. 9).
  3. Router network contract `C3`: correct delivery and service of every core channel within `Bs <= B_bar_s` cycles (Sec. VII, p. 5).
  4. Three assume-guarantee array composition theorems for a $4\times 4$ tile array (one-frame, multi-frame streaming with arbitrary per-tile phase offsets, and upset recovery with `2*Bc + 2*Bs + 2` bound) (Sec. VIII, Table V, pp. 5–6).
- **Tool:** **Lean 4** (trusted verification gate rebuilding Spire source + comparator replay + re-checking `bv_decide` SAT certificates; Sec. IV-A, App. D, pp. 3, 9–10).
- **Parameterized over:** Combinational structural proofs quantify over arithmetic schedule lists or use width-specific forms (App. A, p. 8). Sequential cores and routers are **concrete fixed instances** per candidate (no FIFO-depth or width parameterization). Crucially, App. F (Table IX & X, pp. 10–11) confirms array size $n\times n$ is **not** universally quantified: C3 and the composition theorem are regenerated per concrete $n \in \{4, 8, 16, 64\}$ by editing constants, and router bound `Bs` is re-proved per concrete $n \in \{2..10\}$ using `bv_decide` (timing out/not proved for $n=12$).
- **Latency type:** **Cycle-bounded** worst-case completion time (`Bc`, e.g. `888` or `494` cycles) and router service bound (`Bs`, e.g. `10` cycles for $n=4$), conditioned on bounded fairness (`BoundedFair 20`, App. D, p. 9).
- **Downstream backpressure:** **Restricted**, not arbitrary. Each core interface enforces a credit limit of 2 outstanding reads and assumes `BoundedFair d env`—meaning the serving side/downstream grants each channel at least once every `B_bar_s` (initially 20, later 10) cycles (Sec. VI, App. D, pp. 4, 9). Does not state stall-relative bounds for environments that may stall indefinitely.
- **RTL vs. own model:** **Own Python HDL (`Spire`)**, translated by OptiLean's trusted gate to both Verilog and Lean (preserving `map`, `fold`, `scan`, `reduce` combinators; Sec. IV-B, p. 3). Array theorems also rely on handwritten Lean models of sequencer/supervisor harness logic (App. D, p. 10).
- **Reusable library:** **Yes, per-project admitted library** (`Spec.lean` + admitted `design.py` + `Proof.lean` + approved arithmetic/contract lemmas within an optimization run; Sec. III, Fig. 3, p. 2), plus specific C1/C2/C3 composition theorems. It does **not** provide a generic valid/ready streaming library (skid buffers, parametric FIFOs, arbiters, or stall-relative composition).

### 2.2 NoC-Out (`arXiv:2608.24478`, Barkhausen Institut, Aug 2026) — **Full text read**
- **Citation:** M. Kurze, F. Farka, S. Ertel, "NoC-Out: A Formally-verified Network-on-Chip Library for Rule-based Hardware Designs," `arXiv:2608.24478v1`, Aug. 2026 (32 pp.).
- **What is proved:**
  1. Soundness (Read-After-Write semantics preserving data-race freedom and compiler correctness, Sec. 4.1, pp. 12–14) and adequacy of a Hoare program logic (`WPa`/`WPs`) for Kôika (Sec. 4.2, Theorems 3–4, pp. 17–18).
  2. Routing progress (`Lemma 1`, Manhattan distance decreases, p. 21), round-robin arbiter progress (`Lemma 2`, p. 22), deadlock freedom (`Theorem 6`, every port eventually available, p. 23), and NoC liveness (`Theorem 7`, every injected message eventually delivered to destination `m.dst`, pp. 23–24).
  3. One-cycle refinement (`Theorem 8`, total Hoare triple showing `noc_schedule` refines `ns_step 1`, Sec. 5.4, p. 25).
- **Tool:** **Rocq** (Coq) with extended **Kôika** (rule-based HDL compiled to Verilog). Note: disabling runtime transaction-check hardware in Sec. 6 (p. 27) bypasses Kôika's existing compiler-correctness theorem (deferred to future work).
- **Parameterized over:** Payload type `data_t`, number of dimensions `|dims|`, and per-dimension lengths `dims : list nat` for $k$-dimensional torus NoCs (Sec. 5.1, p. 19). **Not** parameterized over channel/FIFO depth: channels are explicitly restricted to 1-message registers (Sec. 3.1, p. 7; Sec. 7, p. 28 leaves multi-flit channels as future work).
- **Latency type:** **Eventual** (`eventually P := forall s, exists n, P (ns_step n s)`, Sec. 5.2, p. 23). No finite cycle-count latency or bounded-wait formula is proved.
- **Downstream backpressure:** **Absent at outputs.** `Axiom 5 (Output liveness)` (Sec. 5.2, p. 23) explicitly assumes every attached core handles arriving packets immediately so cores cannot block the network. Internally, 1-flit registers stall upstream hops via virtual-channel availability.
- **RTL vs. own model:** **Own embedded HDL (`Kôika`)**, extracted and compiled via `cuttlec` to Verilog (Fig. 1, p. 3).
- **Reusable library:** **Yes**, a reusable Kôika Hoare-logic framework + a single parametric $k$-D torus NoC generator (`NoC-Out`, Sec. 5, pp. 18–25) supporting dimension-order routing and round-robin arbitration. Does not cover general `valid`/`ready` blocks (FIFOs, skid buffers, credit links, adapters) or cycle bounds.

### 2.3 Fjfj (PLDI 2025, MIT/EPFL) — **Full text read**
- **Citation:** T. Bourgeat, J. Liu, A. Chlipala, Arvind, "Making Concurrent Hardware Verification Sequential," *PACMPL* 9 (PLDI), Art. 228, June 2025 (25 pp.).
- **What is proved:**
  1. Modular simulation-based refinement theorem (`Sec. 6.2`, p. 15) and trace inclusion (`Theorem 6.2`, p. 15) for rule-based modules restricted to at most one action-method call per submodule per logical cycle, allowing sequential one-method-at-a-time reasoning.
  2. Functional trace-inclusion refinement for a 1-element FIFO against an unbounded queue spec (`Theorem 6.1`, p. 14), a parameterized butterfly crossbar (Sec. 7–8, pp. 16–17, 21), a pipelined processor with unbounded in-flight instructions via generalized nondeterministic load-buffer specs (Sec. 8.1, pp. 17–20), and `VeriSwitch` (Tofino PISA switch across 20 modules, Sec. 8.2, p. 21).
- **Tool:** **Coq / Rocq**.
- **Parameterized over:** Crossbar port count (via `Vector` primitive module, Sec. 7, pp. 16–17), unbounded in-flight instructions (Sec. 8.1, p. 17), and combinational ALU/ISA details. **Not** parameterized over FIFO depth or pipeline stage count for timing bounds.
- **Latency type:** **None** (functional trace inclusion `behavior M ... -> behavior Spec ...`, Sec. 6.3, p. 15; rules fire nondeterministically without cycle-count bounds).
- **Downstream backpressure:** **Implicitly modeled via guarded-action `abort`s** (`deq`/`enq` guards, Sec. 3, pp. 6–7), with **no** latency or bounded-wait contract under stalls.
- **RTL vs. own model:** **Own Coq-embedded DSL (`Fjfj`)**, manually translated from Bluespec source code (Sec. 8, p. 17); Fjfj itself is unsynthesizable (`N`-typed values) and has no verified compiler to Verilog (Sec. 3, p. 8).
- **Reusable library:** **Core refinement & `Vector` combinator library** (`Sec. 6–7`, pp. 13–17), plus primitive specs (registers, unbounded queues). No timing, latency, or `valid`/`ready` contract library.

### 2.4 CircuitProver (`arXiv:2607.27259`, HKUST-GZ / HKUST, Jul 2026) — **Full text read**
- **Citation:** Z. Yang, W. Fang, C. Chen, Z. Xie, H. Zhang, "CircuitProver: Agentic Lean 4 Theorem Proving with Reusable Circuit Proof Library for Hardware Verification," `arXiv:2607.27259v1`, Jul. 2026 (8 pp.).
- **What is proved:** Functional compliance (`Lean |= (L_D, L_S)`, Eq. 1, p. 3) between translated parameterized hardware implementations and agent-formalized Lean specifications across 63 Chisel tasks (34 arithmetic, 9 control, 9 memory, 11 misc) plus 4 XiangShan/Rocket multipliers and dividers (Sec. "A Benchmark Suite...", p. 3; Table 1, p. 7).
- **Tool:** **Lean 4** (`v4.29.0`, p. 6) with an LLM proving agent (Claude CLI, p. 6) and small-width co-simulation validation of translated models (p. 4).
- **Parameterized over:** **Symbolic design parameters** `P` preserved by the Chisel-to-Lean translator (e.g., bitwidth `n > 0` in a counter, `w`-bit / `b`-bit blocks in carry-skip adder; pp. 3–5). Does not prove parametric FIFO-depth or multi-stage pipeline latency theorems.
- **Latency type:** **None** (input-output equivalence for combinational modules; cycle-by-cycle state-transition equivalence `run n t` = `spec n t` for sequential modules, p. 3).
- **Downstream backpressure:** **Absent** (no `valid`/`ready` backpressure model or stall-relative contract appears in the paper).
- **RTL vs. own model:** **Chisel** designs translated deterministically to Lean 4 (`T_impl`, Eq. 3, p. 4, adapted from Chicala); **not** existing Verilog.
- **Specific check — What is in CircuitProver's "reusable library", and does any of it address timing, handshakes, FIFOs or arbiters?**
  - **Contents (Phase II Fig. 2, p. 3; Phase III & Fig. 3, p. 5; Carry-Skip Adder case study, pp. 5–6):** Two complementary stores distilled from prior proving trajectories:
    1. *Proof Guidance Library* (natural-language recipes): modular proof routes (e.g., identifying `List.foldl` carry-chain generators and recovering carries) and representation-level debug/repair rules (e.g., `dsimp only []` to expose `getD`/`toNat` before rewriting).
    2. *Lean-Checked Theorem Library* (module-independent Lean lemmas, Fig. 2 p. 3 & pp. 5–6): bit-width operations and modulo arithmetic, datapath arithmetic (such as the radix-$2^b$ block sum-and-carry closure theorem, fold read-back lemma, and reverse-Horner packing lemma), and general state-transition / invariant / composition helpers.
  - **Does any of it address timing, handshakes, FIFOs, or arbiters?** **No.** In the full text (pp. 1–8), neither library contains any definition or theorem for cycle-bounded latency, `valid`/`ready` handshakes, backpressure, FIFOs, or arbiters (the 9 "Memory" and 9 "Control" tasks in Table 1 test functional state-transition equivalence, not streaming latency/wait under backpressure).

### 2.5 Vigil (`arXiv:2612.16181`, SJTU, Dec 2026) — **Full text read**
- **Citation:** J. Ke, B. Liang, J. Li, G. Li, "Vigil: Scalable Deductive Liveness Verification for RTL," `arXiv:2612.16181v1`, Dec. 2026 (32 pp.).
- **What is proved:** Arbitrary **unbounded LTL** liveness and safety properties (`M |=_F phi`)—or certified `(Lasso)` / `(Trap)` refutations—across 340 SystemVerilog benchmarks (322 proved, 16 refuted, 2 timed out at 1800 s), including OpenTitan, CVA6/AutoSVA (4-slot circular FIFO in Fig. 1, p. 4; App. D, pp. 31–32), PULP, Caliptra ECC, ZipCPU divider, and a `verilog-axis` pipelined AXI-Stream FIFO (Sec. 6.1 & App. C Table 4, pp. 13, 30).
- **Tool:** Custom Rust verifier using **Slang** (SV elaboration), **nuXmv** (Stage-1 LTL reactivity-reduction equivalence checking over formula alphabet), **Bitwuzla / cvc5 / Z3** SMT portfolio (Stage-2 single-step inductive graph & rank checks), and an LLM proposer (`Codex CLI`) (Sec. 5 & 6.1, pp. 11–13). **Not** in a proof assistant (Lean/Rocq).
- **Parameterized over:** **None (concrete elaborated instances).** Slang elaborates fixed configurations (e.g., 4-slot FIFO with 2-bit pointers in Sec. 3, p. 4); every parameter point requires a new certificate.
- **Latency type:** **Eventual / unbounded liveness** (`G ... -> F ...` / `s_eventually`), explicitly contrasted with fixed-window bounded-response checks on p. 1. No finite cycle-count latency formulas.
- **Downstream backpressure:** **Fairness-restricted** in liveness proofs (e.g., AutoSVA FIFO assumes `F_out = G(|v| -> F (!rst_n | out_rdy))`, Eq. 1, p. 4). Does not prove stall-relative bounds under arbitrary non-fair stalls.
- **RTL vs. own model:** **Existing third-party SystemVerilog** (with SVA assertions and annotated SV proof certificates, Sec. 6, App. D).
- **Reusable library:** **No.** Generates per-benchmark LLM certificates (history bits, 5-node region graphs, selective state lemmas, activated bit-vector ranks) without a reusable parameterized library or composition theorem.

### 2.6 CktFormalizer (`arXiv:2605.07782`, HKU, May/Oct 2026) — **Full text read**
- **Citation:** J. Xiong, Q. Han, C. Ding, H. Xiao, Z. Su, C. Tao, X. Feng, N. Wong, "CktFormalizer: Autoformalization of Natural Language into Circuit Representations," `arXiv:2605.07782v4`, Oct. 2026 (29 pp.).
- **What is proved:** Structural well-typedness (`BitVec` widths, exhaustive `Signal.match`) via Lean type-checking, and source-level behavioral equivalence (`forall x t, orig(x, t) = revised(x, t)`) or simple safety invariants on 30 VerilogEval pilot tasks (63.3% / 19 of 30 proved with REPL feedback, Sec. 5.3, p. 8) plus illustrative Sparkle counter examples (App. A & E, pp. 13–14, 24).
- **Tool:** **Lean 4** (`CktLean`, extending Sparkle v0.1.0 + persistent Lean REPL + OpenROAD/Yosys/Icarus; Sec. 4–5, pp. 4–7).
- **Parameterized over:** Symbolic bit-widths/dimensions in `CktLean` IR and lowering (Sec. 3, App. D, pp. 4, 22; 12 native-parameter CVDP tasks evaluated via SV simulation, App. B.1, p. 15). No parameterized streaming/FIFO latency proofs.
- **Latency type:** **None** (WNS is physical static timing analysis slack in OpenROAD, not a formal cycle bound; Sec. 4.2, p. 5).
- **Downstream backpressure:** **Absent** in formal proofs (App. B.8, p. 20 discusses AXI4-Lite generation + P&R layout only, relying on width/case-coverage type checking and simulation).
- **RTL vs. own model:** **Own Lean-embedded HDL (`CktLean`)**, extracting SystemVerilog. App. E (p. 25) explicitly notes the pipeline provides no compiler-correctness proof from Lean source to emitted SystemVerilog.
- **Reusable library:** **No proof library for streaming/timing**; includes 13 small idiom reference files (`RTLIdioms.lean`, App. G, pp. 26–29).

### 2.7 Krstić et al., "Synchronous Elastic Networks" (FMCAD 2006) — **Full text read**
- **Citation:** S. Krstić, J. Cortadella, M. Kishinevsky, J. O'Leary, "Synchronous Elastic Networks," *FMCAD 2006* (read extended TR `fmcad06_ext.pdf`, 19 pp.).
- **What is proved:**
  1. Combinational Loop Theorem (`Theorem 1`, p. 4): acyclicity of sequentiality dependency graph $\Gamma(N)$ makes a machine network a well-defined causal stream transformer.
  2. Transfer-machine causality (`Theorem 2`, p. 6), elastic feedback preservation (`Theorem 3`, p. 6), main elastic network compositionality theorem (`Theorem 4`, p. 7: acyclic $\Gamma(N)$ and $\Gamma_e(N)$ yield an elastic machine whose transfer behavior equals the non-elastic reference $\bar{N}$), and empty elastic buffer insertion equivalence (`Theorem 5`, p. 7).
  3. Comparison showing Carloni's patient processes and SELF elastic machines are formally incomparable in general (`Sec. V-B`, p. 7).
- **Tool:** **Paper proofs** (no proof assistant; Sec. VI, p. 8 flags mechanical verification of elasticity as an open problem).
- **Parameterized over:** Arbitrary finite sets of elastic machines, channels, sequentiality interfaces $\Sigma$, and arbitrary empty elastic buffers.
- **Latency type:** **Eventual liveness** (`G(... -> F valid_Y)` and `F !stop_X`, Def. 7, p. 6) and cycle-agnostic transfer-stream equivalence (`N~ = N_bar`). **No** cycle-bounded latency or bounded-wait theorems.
- **Downstream backpressure:** **Fairness-restricted for liveness**, not arbitrary infinite stalls (`C_Z |= GF !stop_Z`, Eq. 4, p. 6, ensures infinitely many non-stalled cycles for transfer stream equivalence).
- **RTL vs. own model:** **Own mathematical stream-transformer model** (`(I, O)`-systems with `valid`/`stop` wires).
- **Reusable library:** Mathematical theory only (no mechanized library).

### 2.8 Verbeek & Schmaltz, GeNoC (ACM TODAES 2012 / Verbeek PhD Thesis 2013) — **TODAES 2012 PDF not accessible; Thesis Part II (Ch. 3–5) full text read**
- **Citation:** F. Verbeek, J. Schmaltz, "Easy Formal Specification and Validation of Unbounded Networks-on-Chips Architectures," *ACM TODAES* 17(1), Art. 1, Jan. 2012 (not directly accessible behind ACM Cloudflare & metadata-only Radboud handle `2066/98751`). Read in full: F. Verbeek, *Formal Verification of On-Chip Communication Fabrics*, PhD thesis, Radboud University, Mar. 2013, **Part II (Ch. 3–5, thesis pp. 29–68 / PDF pp. 39–78)**, which incorporates the TODAES 2012 GeNoC productivity development (Publications list, p. xii; Sec. 2.3.2, p. 27).
- **What is proved:**
  1. Generic network theorems decomposing **productivity** (`PROD`: all finite message lists eventually injected, bounded in-network wait independent of pending messages, and delivered unmodified to destination; Ch. 3, pp. 31–51) into 16 proof obligations across Functional Correctness (`Theorem 3.1`, p. 42), Evacuation (`Theorem 3.2`, p. 45), and Local Liveness (`Theorem 3.3`, p. 48).
  2. Instantiation for a 2D mesh HERMES-style NoC with adaptive west-first routing, wormhole switching, and FIFO arbitration (Ch. 4, pp. 53–62, noting 86% proof reuse via switching-policy lemmas, p. 68).
- **Tool:** **ACL2** (theorem prover).
- **Parameterized over:** Unbounded topology dimensions (2D mesh dimensions), unbounded number/contents of messages `U`, and channel capacities `|r|`.
- **Latency type:** **Existence of finite wait/termination measures** (`µ_wait`, `µ_deadlock`, `µ_O`, Sec. 3.5, pp. 46–48; Ch. 5.1, p. 63 proves finite bound exists independent of future injections, establishing eventual delivery/starvation freedom), **not** concrete quantitative cycle-count bounds in terms of FIFO depth/stage count over RTL `valid`/`ready` signals.
- **Downstream backpressure:** **Absent at destinations** (sink consumption assumption). Sec. 5.3 ("Restrictions of GeNoC", p. 67) explicitly states that arriving messages are assumed to be eventually consumed, noting GeNoC cannot model downstream non-consumption dependencies.
- **RTL vs. own model:** **Own high-level ACL2 functional specification** (`Nbeh`), not Verilog RTL (as `NoC-Out` p. 2 also observes).
- **Reusable library:** **Yes (ACL2 GeNoC framework)** covering generic network decomposition (`PO1–PO16`) plus reusable packet-switching and wormhole-switching policy proofs (Sec. 5.3, p. 68).

### 2.9 Carloni, McMillan, Sangiovanni-Vincentelli (IEEE TCAD 2001) — **Full text read**
- **Citation:** L. P. Carloni, K. L. McMillan, A. L. Sangiovanni-Vincentelli, "Theory of Latency-Insensitive Design," *IEEE TCAD* 20(9), pp. 1059–1076, Sep. 2001 (18 pp.).
- **What is proved:**
  1. Compositionality of patient processes and latency equivalence under arbitrary insertion of stall moves (`Lemma III.1`, `Theorems III.1–III.3`, pp. 1064–1065): replacing all strict modules in a system with latency-equivalent patient modules yields a patient system latency-equivalent to the strict reference.
  2. Channel buffer patience characterization (`Theorem IV.1`, p. 1066: $B_{c,l_f,l_b}$ is patient iff $c \ge l_f + l_b$) and minimum full-throughput relay station ($B_{2,1,1}$, `Lemma IV.3`, Def. IV.3, pp. 1068–1069).
  3. Wrapper theorem (`Theorem V.1`, p. 1070): composing any strictly causal *stallable* module with an equalizer, stalling-signal generator, and extended relay stations produces a patient process latency-equivalent to the module.
- **Tool:** **Paper proofs** in the Lee–Sangiovanni-Vincentelli tagged-signal model (evaluated by BONeS simulation on PDLX microprocessor in Sec. VI, pp. 1072–1074).
- **Parameterized over:** Arbitrary finite signal sets, channel capacities/latencies (relay station insertion), and topology.
- **Latency type:** **Functional latency equivalence** over finite-informative-event horizons (`tau(s)` equality, Sec. III-B–C, pp. 1062–1063); no cycle-bounded latency or bounded-wait formulas.
- **Downstream backpressure:** **Yes** (relay stations and stallable wrappers propagate stalls upstream, Sec. IV–V), though behaviors assume finite informative-event horizons (Footnote 11, p. 1065).
- **RTL vs. own model:** **Own formal tagged-signal model** (and BONeS simulation model for PDLX).
- **Reusable library:** Mathematical theory only (no mechanized library).

### 2.10 Lu & Zhao, xMAS + Network Calculus (IEEE TCAD 2018 / ACM TOMACS 2017) — **Not accessible**
- **Citations:** Z. Lu, X. Zhao, "xMAS-Based QoS Analysis Methodology," *IEEE TCAD* 37(2), pp. 364–377, Feb. 2018 (DOI `10.1109/TCAD.2017.2706561`); X. Zhao, Z. Lu, "A Tool for xMAS-Based Modeling and Analysis of Communication Fabrics in Simulink," *ACM TOMACS* 27(3), Art. 16, Aug. 2017 (DOI `10.1145/3005446`).
- **Access status:** **Not accessible** in full text. Tried IEEE Xplore (paywalled), ACM Digital Library (Cloudflare anti-bot gate), KTH DiVA (`diva2:1150243`, `diva2:663509`, and Zhao's 2015 KTH PhD thesis `urn:nbn:se:kth:diva-166412`—all list metadata only with "No full text in DiVA"), and web search for open-access author/repository PDFs.
- **Known scope from bibliographic metadata & T-004 (kept strictly as unverified beyond abstracts/metadata):** Analytical mapping from xMAS communication-fabric models to Network Calculus Graphs in Simulink to compute per-flow worst-case delay bounds—not mechanized in Lean/Rocq/ACL2 and not applied to third-party Verilog.

---

## 3. VerilLean and VerilRocq Inspection (Option D Assessment)

- **Repositories cloned (read-only, not built or executed):**
  - `C:\dev\scratch\tools\VerilLean` (`https://github.com/verilog-proof/VerilLean`, Lean `v4.28.0`)
  - `C:\dev\scratch\tools\VerilRocq` (`https://github.com/verilog-proof/VerilRocq`, Rocq/Coq OOPSLA 2025 artifact)

### Findings from Source Inspection
1. **No external Verilog front end / parser:** `VerilLean` contains only `VerilLean/Lib/*` (`SZ.lean`, `HMap.lean`, `HMapLemmas.lean`, `Common.lean`) and `VerilLean/Lang/*` (`Syntax.lean`, `Notation.lean`, `Semantics.lean`, `Analysis.lean`, `ModuleTrs.lean`, `Tester.lean`). `Main.lean` is a `"Hello!"` stub. There is **no** `.v`/`.sv` parser or Yosys/Slang/CIRCT importer—modules are written directly in Lean using the AST or the `v![ module ... endmodule ]` macro EDSL (`Notation.lean`), which requires non-Verilog tokens (`#` instead of `'`, `<==` instead of `<=`, `u|`/`u&` instead of `|`/`&`, `dec!` instead of `--`; `Tester.lean`, lines 1–2). `VerilRocq` similarly embeds syntax/semantics in Coq (`src/Lang/Syntax.v`, `src/Lang/Semantics.v`).
2. **Does it keep module `parameter`s symbolic or elaborate them?**
   - **It evaluates parameters into concrete bitvector constants during transition construction.** In `VerilLean/Lang/Semantics.lean`:
     - `computeConsts` (lines 622–625) invokes `collectParamPortValues` and `collectParamValues`, which call `paramValue` → `evalConst` (lines 547–566) to evaluate every `parameter` and `localparam` default into a concrete `HMap.bits (SZ)` entry in `Consts`.
     - `collectParamsGenerateModuleItem` (lines 588–598) and `trsVGenerateModuleItem` (lines 1434–1442) branch on `evalConst ... csz.isZero` for `generate if (...)`.
     - `wrapUnpacked` (lines 535–543) evaluates unpacked array bounds into `List.replicate n elem` (`HMap.arr (List (Int × HMap))`).
     - Crucially, `param_value_assigns` in `Syntax.lean` (lines 911–913) has only constructor `| nil`—module instantiations **cannot pass parameter overrides** `#(.P(v))`.
   - Even if one bypassed `v![ ... ]` by building a Lean function `(depth width : Nat) → module_decl` directly at the AST level, proving properties across symbolic parameters through `VerilLean`'s semantics would require reasoning symbolically through: string-keyed `List (VId × Value)` lookups (`State`), dynamically-typed `HMap` (`bits`/`arr`/`str`), a 5-pass fixed-point loop (`trsM_iff_fix ... 5`, line 1512), and `List.replicate` unpacked memories. That is strictly harder and higher-friction than Option A's clean typed Lean block models + Yosys JSON refinement checks.
3. **Verilog subset covered:**
   - **Supported in `Syntax.lean` / `Semantics.lean`:** ANSI-style `module_decl`, `parameter`/`localparam` defaults, `$clog2`/`$signed`/`$unsigned`, `wire`/`reg`/`logic`/`bit`/`int`/`integer`/`typedef enum`, 1D/multi-packed dims and unpacked arrays, `assign`, `always_comb`, `always_ff` (edge-triggered), single-`posedge` `always`, blocking `=` and nonblocking `<=`, `if`/`else`, `case`/`casez`/`casex`, `for` loops (bounded `fuel = 32`, line 1100), functions (inputs only, no recursion), `generate if` conditionals, named/wildcard module instantiation (without parameter overrides).
   - **Unsupported / errors (`.error .notSupported`):** `generate for` loops (absent from `Syntax.lean` AST), module instantiation parameter overrides (`param_value_assigns := nil`), `initial` blocks and `assert`/`assume`/`cover` properties (lines 1300–1301), `always_latch` (line 1201), `forever`/`repeat`/`while`/`do_while` (lines 1050–1053), multi-clock `always` (lines 1261–1285), and `struct`/`union`/interfaces. (Note `verilog-axis`'s `axis_fifo.v` relies on module parameter overrides, `initial` elaboration assertions, and loop-shifted arrays.)
4. **License & toolchain:**
   - `VerilRocq` carries an **MIT License** (`VerilRocq/LICENSE`, copyright 2026).
   - `VerilLean` has **no `LICENSE` file** in the repository (all rights reserved by default unless upstream adds one) and targets Lean `v4.28.0` (`lean-toolchain`), whereas `lean-stream` uses Lean `v4.37.0`.
5. **Verdict for Option D:** **Not viable.** Lacks an external Verilog parser, lacks a license file, lacks parameter overrides and `generate for`, evaluates parameters via `evalConst` over untyped `HMap` association lists with a 5-pass fuel limit, and offers no advantage over **Option A** (which remains recommended for Gate G1).

---

## 4. Updated Novelty Table (Relative to `RESEARCH_PLAN.md` Section 1)

Our four-part claim ([RESEARCH_PLAN.md](file:///C:/dev/lean-stream/research/RESEARCH_PLAN.md#L30-L34)):
**(1)** Machine-checked in Lean 4 with *cycle-bounded* latency and wait theorems;  
**(2)** Holds under *arbitrary downstream `valid`/`ready` backpressure* (stall-relative and fairness-conditioned bounds);  
**(3)** Stated once symbolically for *every FIFO depth and stage count*, with a machine-checked LID composition theorem and reusable library;  
**(4)** Applied to *existing third-party Verilog* (with a model-checking scaling baseline).

| Neighbor | Read Level | What It Has | Missing from Our Four-Part Claim |
|---|---|---|---|
| **Lilac** (*ASPLOS 2026*) | Abstract / summary (T-004/T-005) | Parameterized static latency-sensitive schedule checking | Machine-checked ITP proofs (uses type system + SMT), downstream backpressure (eliminates runtime backpressure), dynamic latency bounds (static schedule alignment only), existing Verilog (own Lilac HDL) |
| **OptiLean** (`arXiv:2612.16515`, Dec 2026) | **Full text read** (11 pp.) | Lean 4 worst-case completion (`Bc`) & service (`Bs`) bounds + array composition | Existing third-party Verilog (uses own Python RTL `Spire`), arbitrary downstream backpressure (assumes `BoundedFair 20` & `CreditLimit 2`), FIFO-depth / symbolic array-size parameterization (App. F proves per concrete `n = 2..10`), reusable valid/ready streaming library |
| **NoC-Out** (`arXiv:2608.24478`, Aug 2026) | **Full text read** (32 pp.) | Rocq (`Kôika`) $k$-D torus NoC liveness parameterized over `dims` | Output backpressure (`Axiom 5` assumes cores consume immediately), cycle-bounded latency (`Theorem 7` proves `eventually`), FIFO/channel-depth parameterization (fixed 1-flit registers), existing third-party Verilog (own Kôika HDL) |
| **InfiniVerif** (HKUST, NeurIPS 2026 wksp) | Abstract / summary (T-003/T-004/T-005) | Existing SystemVerilog $\to$ Lean 4 (`CIRCT`) liveness / deadlock freedom | Cycle-bounded latency/wait theorems (eventual liveness only), symbolic parameter coverage (elaborated via CIRCT), reusable parameterized theory/library (per-design LLM proof output) |
| **CircuitProver** (`arXiv:2607.27259`, Jul 2026) | **Full text read** (8 pp.) | Lean 4 proofs over parameterized Chisel + reusable arithmetic/invariant library | Existing third-party Verilog (Chisel frontend), cycle-bounded latency / bounded-wait theorems, downstream `valid`/`ready` backpressure, LID composition theorem, and any handshake/FIFO/arbiter lemmas in its reusable library |
| **Vigil** (`arXiv:2612.16181`, Dec 2026) | **Full text read** (32 pp.) | Automated unbounded LTL verification on existing third-party SV (`OpenTitan`, `verilog-axis`) | Machine-checked proof-assistant artifact (uses Rust + Slang + nuXmv + SMT), cycle-bounded latency (unbounded liveness under fairness), symbolic parameter coverage (elaborated concrete RTL), reusable compositional library |
| **GeNoC** (*TODAES 2012* / *Thesis 2013*) | **Thesis Ch. 3–5 full text read** (42 pp.) | ACL2 parametric NoC functional correctness, evacuation, and local liveness | Explicit cycle-count latency formulas on `valid`/`ready` RTL (proves existence of finite wait measures), arbitrary sink backpressure (requires consumption assumption, Sec. 5.3), existing third-party Verilog (high-level ACL2 network model) |
| **Fjfj** (*PLDI 2025*) | **Full text read** (25 pp.) | Coq modular sequential refinement for parameterized crossbars/CPUs/switches | Cycle-bounded latency/wait theorems, `valid`/`ready` backpressure contracts, existing third-party Verilog (manual translation from Bluespec) |
| **CktFormalizer** (`arXiv:2605.07782`, Oct 2026) | **Full text read** (29 pp.) | Lean 4 (`CktLean`) hardware generation + REPL equivalence proofs | Cycle-bounded latency/wait theorems, backpressure contracts, LID composition, existing third-party Verilog (own Lean HDL; unverified SV emission) |

---

## 5. One-Line Short Quotes Check

Every short verbatim phrase cited below is under 15 words (at most one per source):
- **OptiLean** (Abstract, p. 1): *"formally verifying functionality and a bound on the worst-case completion time."* (11 words)
- **NoC-Out** (Sec. 5.2, Axiom 5, p. 23): *"Every core connected to the NoC must handle arriving packets immediately."* (11 words)
- **CircuitProver** (Sec. "Experiment Setup", p. 6): *"Our translator currently supports a subset of Chisel that covers the common language constructs."* (14 words)
- **Vigil** (Sec. 1, p. 1): *"Ruling out such hangs requires verifying unbounded liveness"* (8 words)
- **CktFormalizer** (App. E, p. 25): *"does not provide an end-to-end proof of compiler correctness."* (10 words)
- **Fjfj** (Sec. 8, p. 17): *"we then hand-translated the Bluespec files to Fjfj designs"* (9 words)
- **Krstić et al. (SEN)** (Sec. VI, p. 8): *"the mechanical checking of either of the definitions is an open problem"* (12 words)
- **Verbeek Thesis (GeNoC)** (Sec. 5.3, p. 67): *"First, the consumption assumption is required."* (6 words)
- **Carloni et al. (TCAD 2001)** (Sec. III-B, p. 1062, fn. 11): *"the number of informative events for every behavior considered in latency-insensitive designs is finite."* (14 words)
- **VerilLean** (`README.md`, line 1): *"VerilLean: A Lean-embedded framework to verify Verilog modules"* (8 words)

---

## 6. Suspicious / Prompt-Injection Check

Inspection of all 9 downloaded PDF/text documents and both cloned repositories (`VerilLean`, `VerilRocq`) found **no** instructions, directives, or prompt-injection attempts directed at agents inside third-party files.
