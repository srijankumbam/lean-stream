# T-004: Prior Art on Latency-Insensitive and Elastic Design Theory (WP1)

**Date:** 2026-12-17  
**Owner:** antigravity  
**Scope:** Survey of latency-insensitive design (LID), synchronous elastic systems, xMAS, GeNoC, Coq network calculus, Fjfj (PLDI 2025), and 2024–2026 mechanized hardware/latency work relative to the four-part claim in [RESEARCH_PLAN.md](file:///C:/dev/lean-stream/research/RESEARCH_PLAN.md#L29-L45).

> **Access & Read-Level Note:** Shell/terminal commands and raw file fetching were prohibited in this run; only `search_web` was available. Accordingly, every source below was read via abstracts, bibliographic records, and search-indexed summaries (`abstract only`), not full-text PDF bodies. Full-text verification items are explicitly flagged for the WP1 literature lock.

---

## Summary Matrix

The four-part claim in [RESEARCH_PLAN.md](file:///C:/dev/lean-stream/research/RESEARCH_PLAN.md#L31-L34) comprises:
1. **Cycle-bounded latency / wait theorems** (including stall-relative or fairness-conditioned bounds);
2. **Downstream valid/ready backpressure**;
3. **Full parameterization** (every FIFO depth and stage count) **+ machine-checked LID composition theorem**;
4. **Machine-checked in a proof assistant (Lean 4) and applied to existing third-party Verilog**.

| # | Work | Machine-Checked? | Parameterized Over | Latency Bounds | Backpressure | RTL vs Own Model | Overlap |
|---|---|---|---|---|---|---|---|
| 1a | Carloni, McMillan, Sangiovanni-Vincentelli (IEEE TCAD 2001) | Paper proof | Arbitrary channel delays / topology | Eventual / latency equivalence | Yes (shell + relay station stalls) | Own formal model (tagged-signal) | Partial |
| 1b | Carloni & Sangiovanni-Vincentelli (DAC 2000) | Paper proof | Channel latencies / buffer sizing | Asymptotic throughput (no cycle-window bound) | Yes (relay stations) | Own formal model (marked graphs) | Partial |
| 1c | Boucaron, Millot, de Simone (MEMOCODE 2006 / EURASIP 2007) | Paper proof | Wire latencies / periodic schedules | Asymptotic $k$-periodic throughput | Yes (shell wrappers) | Own formal model (event graphs) | Partial |
| 1d | Carloni (Proc. IEEE 2015) | Survey / paper | N/A (retrospective) | Survey of LID | Yes (protocols & shells) | Survey | Partial |
| 2a | Cortadella, Kishinevsky, Grundmann (SELF, DAC 2006) | Paper / EDA synthesis | Elastic control topologies | Eventual / cycle-stretching equivalence | Yes (`Valid`/`Stop`) | Own RTL synthesis flow | Partial |
| 2b | Krstić, Cortadella, Kishinevsky, O'Leary (SEN, FMCAD 2006) | Paper proof | Arbitrary elastic networks / delays | Eventual liveness & latency equivalence | Yes (`Valid`/`Stop`) | Own stream-transformer model | Partial |
| 2c | Carmona, Cortadella, Kishinevsky, Taubin (IEEE TCAD 2009) | Paper / EDA | Elastic circuits | Eventual / throughput | Yes (`Valid`/`Stop`) | Own RTL synthesis | Partial |
| 2d | Srinivasan, Sarker, Katti (JECE 2009) | Automated SMT/ACL2-UCLID lineage | Elastic processor pipeline | Functional ISA refinement only (none) | Yes (elastic tokens) | Own pipeline model | Partial |
| 3a | Chatterjee, Kishinevsky, Ogras (IEEE D&T 2012; FMSD 2012) | Automated invariant gen / model checking | Fabric instance | Safety invariants / deadlock-freedom | Yes (xMAS target/irdy/trdy) | Own xMAS models | Partial |
| 3b | Gotmanov, Chatterjee, Kishinevsky (VMCAI 2011) | Automated inductive invariants | Queue sizes (finds bounds for deadlock-freedom) | Deadlock-freedom only (none) | Yes (credit / backpressure) | Own xMAS models | Partial |
| 3c | Lu & Zhao (IEEE TCAD 2018; TOMACS 2017) | Analytical paper + Simulink (not ITP) | Flow/router parameters (per-model) | Deterministic worst-case delay bounds (NC) | Yes (credit-based backpressure) | Own xMAS/Simulink models | Partial |
| 3d | van Gastel & Schmaltz (ACL2 2013); Verbeek & Schmaltz (FMCAD 2011) | Machine-checked in ACL2 (2013); SAT/SMT (2011) | Arbitrary xMAS graph (subset: queues, fns, switches) | Termination / progress conditions (none) | Yes (xMAS channels) | Own xMAS semantics | Partial |
| 4a | Schmaltz & Borrione (GeNoC, FAC 2008) | Machine-checked in ACL2 | Arbitrary NoC topology & routing | Functional correctness only (none) | Abstract routing/switching | Own ACL2 metamodel | Partial |
| 4b | Verbeek & Schmaltz (DATE 2010; ACM TODAES 2012) | Machine-checked in ACL2 | Unbounded NoC dimensions, buffers, messages | Eventual evacuation & starvation-freedom | Yes (wormhole backpressure) | Own ACL2 GeNoC model | Partial |
| 4c | Boyer, Roux, Daigmorte et al. (`NCCoq`, NFM 2021 / ECRTS 2022 / 2024) | Machine-checked in Coq | General arrival/service curves | Deterministic delay bounds (continuous/real NC) | No (real-time packet networks, not RTL) | Abstract NC curves (AFDX/TSN) | Partial |
| 5 | Bourgeat, Liu, Chlipala, Arvind (`Fjfj`, PLDI 2025) | Machine-checked in Coq | Parameterized crossbar (ports) & switch | Functional refinement (latency unverified per abstract) | Guarded methods (Bluespec-style) | Own Fjfj models | Partial |
| 6a | Nigam et al. (`Lilac`, ASPLOS 2026) | Type system + SMT (not ITP) | Module timing output parameters | Static fixed-latency elaboration (LS) | Eliminates runtime backpressure | Own Lilac HDL | Partial |
| 6b | Herklotz et al. (`Graphiti`, ASPLOS 2026) | Machine-checked in Lean 4 | Arbitrary dataflow graph rewrites | Functional/graph refinement only (none) | Yes (valid/ready dataflow) | Own HLS dataflow IR | Partial |
| 6c | Yang et al. (`CircuitProver`, Jul 2026) | Machine-checked in Lean 4 (agentic) | Parameterized hardware designs | Functional spec compliance (latency unstated) | Domain-general | Translated parameterized HDL | Partial |
| 6d | Kurze, Farka, Ertel (`NoC-Out`, Aug 2026) | Machine-checked in Rocq (Kôika) | $k$-dimensional torus NoCs | "Strong liveness guarantee" (unconfirmed if cycle-bounded) | Unconfirmed from abstract | Own Kôika HDL -> Verilog | Partial |
| 6e | Xia et al. (`InfiniVerif`, NeurIPS 2026 workshop) | Machine-checked in Lean 4 (per-design LLM) | Concrete RTL configurations | ISA equivalence / deadlock-freedom (none) | Design-specific | Existing Verilog -> Lean 4 | Partial |
| 6f | HKUST / MSR (`LeanHardware`, Dec 2026) | Machine-checked in Lean 4 | Fixed RTL benchmarks | Unbounded functional refinement (none) | Design-specific | LLM-generated Verilog -> LeanRTL | Partial |
| 6g | Arnold et al. (`OptiLean`, Huawei CSL, Dec 2026) | Machine-checked in Lean (agentic) | Compute array / hierarchical contracts | **Worst-case completion time bound** (verified) | Unconfirmed from abstract | Own Python RTL (`Spire`) | Partial |

---

## Detailed Reviews by Lineage

### 1. Carloni, McMillan, Sangiovanni-Vincentelli: Theory of Latency-Insensitive Design & Mechanizations

#### 1a. Theory of Latency-Insensitive Design (IEEE TCAD 2001)
- **Full citation:** Luca P. Carloni, Kenneth L. McMillan, and Alberto L. Sangiovanni-Vincentelli, "Theory of Latency-Insensitive Design," *IEEE Transactions on Computer-Aided Design of Integrated Circuits and Systems*, Vol. 20, No. 9, pp. 1059–1076, September 2001. DOI: https://doi.org/10.1109/43.945302
- **Read level:** `abstract only` (bibliographic record and search summaries; full PDF not fetched).
- **What it proves:** Defines *latency equivalence* and *patient processes* within the Lee–Sangiovanni-Vincentelli tagged-signal model; proves that wrapping strict synchronous modules ("pearls") in shells and inserting *relay stations* on wires yields a patient system that is latency-equivalent to the ideal zero-delay synchronous system.
- **Proof method:** Paper proof (tagged-signal model / trace equivalence).
- **Parameterized over:** Arbitrary unknown integer wire/channel latencies and system topologies.
- **Latency bounds:** Eventual / functional trace equivalence (stall-filtering) rather than finite-window cycle-bounded latency theorems under arbitrary downstream backpressure.
- **Backpressure:** Yes — relay stations and shell wrappers propagate stall/void tokens upstream.
- **Applied to:** Own formal mathematical model (shells + relay stations).
- **Overlap with four-part claim:** **Partial** — establishes the foundational latency-insensitive composition concept, but lacks machine-checked Lean 4 proofs, cycle-bounded latency/wait theorems, and application to existing third-party Verilog.

#### 1b. Performance Analysis and Optimization of Latency Insensitive Systems (DAC 2000)
- **Full citation:** Luca P. Carloni and Alberto L. Sangiovanni-Vincentelli, "Performance Analysis and Optimization of Latency Insensitive Systems," *Proceedings of the 37th Annual Design Automation Conference (DAC)*, pp. 361–367, 2000. DOI: https://doi.org/10.1145/337292.337441
- **Read level:** `abstract only`.
- **What it proves:** Analyzes steady-state throughput of latency-insensitive systems modeled via marked/event graphs and relay-station placement.
- **Proof method:** Paper proof.
- **Parameterized over:** Relay station counts / cycle latencies.
- **Latency bounds:** Asymptotic cycle-mean throughput, not finite-window cycle-bounded latency under arbitrary downstream stalls.
- **Backpressure:** Yes (relay-station backpressure).
- **Applied to:** Own graph/system model.
- **Overlap with four-part claim:** **Partial**.

#### 1c. Latency-Insensitive Design and Central Repetitive Scheduling (MEMOCODE 2006 / EURASIP 2007)
- **Full citation:** Julien Boucaron, Jean-Vivien Millo, and Robert de Simone, "Latency-Insensitive Design and Central Repetitive Scheduling," *MEMOCODE '06*, 2006, DOI: https://doi.org/10.1109/MEMCOD.2006.1695923 (also *EURASIP Journal on Embedded Systems*, 2007, DOI: https://doi.org/10.1155/2007/39161).
- **Read level:** `abstract only`.
- **What it proves:** Maps LID networks with shell wrappers and relay stations to weighted event graphs / $N$-synchronous schedules, proving optimal $k$-periodic schedules and steady-state throughput $\min_C (\text{tokens}(C)/\text{latency}(C))$.
- **Proof method:** Paper proof.
- **Parameterized over:** Wire latencies and elementary cycle token counts.
- **Latency bounds:** Asymptotic periodic throughput and minimal shell buffer sizing; not cycle-bounded latency under arbitrary downstream valid/ready stalls.
- **Backpressure:** Yes (backpressure congestion control in shells/relay stations).
- **Applied to:** Own event-graph scheduling model.
- **Overlap with four-part claim:** **Partial**.

#### 1d. Retrospective: From Latency-Insensitive Design to Communication-Based System-Level Design (Proc. IEEE 2015)
- **Full citation:** Luca P. Carloni, "From Latency-Insensitive Design to Communication-Based System-Level Design," *Proceedings of the IEEE*, Vol. 103, No. 11, pp. 2133–2151, November 2015. DOI: https://doi.org/10.1109/JPROC.2015.2480849
- **Read level:** `abstract only`.
- **What it proves:** Survey of the "protocols and shells paradigm" bridging LID, HLS, and system-level design.
- **Proof method:** Survey / paper.
- **Parameterized over / Latency bounds / Backpressure / Applied to:** Summarizes LID backpressure and latency equivalence; no new machine-checked cycle-bounded theorems.
- **Overlap with four-part claim:** **Partial**.

#### 1e. Search for Mechanizations of Carloni LID Theory
Targeted searches across the Archive of Formal Proofs (`site:isa-afp.org`), Coq/Rocq, Lean, HOL4, and ACL2 found **no direct mechanization** of Carloni et al.'s patient-process / relay-station / shell / latency-equivalence composition theorems. Closest mechanized relatives are Lean 4 dataflow graph refinement (*Graphiti*, ASPLOS 2026) and elastic processor ISA refinement (Srinivasan et al., 2009).

---

### 2. Synchronous Elastic Systems (SELF / SEN) & Machine-Checked Versions

#### 2a. Synthesis of Synchronous Elastic Architectures (SELF, DAC 2006)
- **Full citation:** Jordi Cortadella, Michael Kishinevsky, and Bill Grundmann, "Synthesis of Synchronous Elastic Architectures," *Proceedings of the 43rd ACM/IEEE Design Automation Conference (DAC)*, pp. 657–662, July 2006. DOI: https://doi.org/10.1145/1146909.1147078
- **Read level:** `abstract only`.
- **What it proves:** Introduces the SELF (`Valid`/`Stop`) protocol and a correct-by-construction synthesis transformation ("elasticization") that converts synchronous circuits into elastic architectures invariant to communication/computation delays.
- **Proof method:** Paper proof / synthesis construction.
- **Parameterized over:** Elastic buffer insertion and pipeline stage topologies.
- **Latency bounds:** Cycle-stretching / functional equivalence rather than finite cycle-bounded latency under arbitrary downstream backpressure.
- **Backpressure:** Yes (`Valid`/`Stop` handshake).
- **Applied to:** Own RTL elasticization synthesis flow.
- **Overlap with four-part claim:** **Partial**.

#### 2b. Synchronous Elastic Networks (SEN, FMCAD 2006)
- **Full citation:** Sava Krstić, Jordi Cortadella, Michael Kishinevsky, and John O'Leary, "Synchronous Elastic Networks," *Formal Methods in Computer-Aided Design (FMCAD)*, pp. 19–30, 2006. DOI: https://doi.org/10.1109/fmcad.2006.32
- **Read level:** `abstract only`.
- **What it proves:** Formalizes synchronous elastic networks at the stream-transformer level over `(Data, Valid, Stop)` triples; proves compositionality, combinational-loop well-formedness, buffer-insertion equivalence, and persistence/liveness conditions (e.g., *Liveness Lemma* guaranteeing non-terminating token transfer under valid environments).
- **Proof method:** Paper proof.
- **Parameterized over:** Arbitrary elastic network graphs and elastic buffers.
- **Latency bounds:** Eventual liveness and stuttering/bubble equivalence; does not establish parametric finite-cycle latency or bounded-wait formulas under downstream stalls.
- **Backpressure:** Yes (`Valid`/`Stop`).
- **Applied to:** Own mathematical stream-transformer model.
- **Overlap with four-part claim:** **Partial** — closest paper-proof ancestor to our semantics and composition theorem, but not machine-checked and no cycle-bounded latency/wait contracts.

#### 2c. Elastic Circuits (IEEE TCAD 2009)
- **Full citation:** Josep Carmona, Jordi Cortadella, Mike Kishinevsky, and Alexander Taubin, "Elastic Circuits," *IEEE Transactions on Computer-Aided Design of Integrated Circuits and Systems*, Vol. 28, No. 10, October 2009. DOI: https://doi.org/10.1109/TCAD.2009.2030436
- **Read level:** `abstract only` (bibliographic record only; full text not fetched).
- **What it proves:** Journal consolidation of SELF/elastic circuit synthesis, buffers, forks/joins, and verification/performance concepts.
- **Proof method:** Paper proof / synthesis framework.
- **Parameterized over / Latency bounds / Backpressure:** Same SELF (`Valid`/`Stop`) lineage; not machine-checked.
- **Overlap with four-part claim:** **Partial**.

#### 2d. Token-Aware Completion Functions for Elastic Processor Verification (2009) & Machine-Checked SEN Versions
- **Full citation:** Sudarshan K. Srinivasan, Koushik Sarker, and Rajendra S. Katti, "Token-Aware Completion Functions for Elastic Processor Verification," *Journal of Electrical and Computer Engineering*, Vol. 2009, Article ID 480740, 2009. DOI: https://doi.org/10.1155/2009/480740 (building on Manolios & Srinivasan ACL2/UCLID refinement verification).
- **Read level:** `abstract only`.
- **What it proves:** Extends completion-function refinement mapping to verify that elastic/latency-insensitive processor pipelines (e.g., elastic DLX) refine their ISA specifications.
- **Proof method:** Automated decision procedure / SMT-ACL2 refinement style (not a general Coq/Isabelle/Lean mechanization of SEN).
- **Parameterized over:** Pipeline/token states for specific processor models.
- **Latency bounds:** None — functional ISA refinement only.
- **Backpressure:** Yes (elastic pipeline tokens/stalls).
- **Applied to:** Own processor pipeline models.
- **Overlap with four-part claim:** **Partial** — search found no full Coq, Isabelle/HOL, ACL2, or Lean mechanization of Krstić et al.'s SEN composition/liveness theory.

---

### 3. xMAS (Intel): Communication Fabrics, Deadlock, Network Calculus, and ACL2

#### 3a. xMAS Modeling & Inductive Invariants (FMCAD 2010 / FMSD 2012 / IEEE D&T 2012)
- **Full citations:**
  - Satrajit Chatterjee, Michael Kishinevsky, and Ümit Y. Ogras, "xMAS: Quick Formal Modeling of Communication Fabrics to Enable Verification," *IEEE Design & Test of Computers*, Vol. 29, No. 3, pp. 80–88, June 2012. DOI: https://doi.org/10.1109/MDT.2012.2205998
  - Satrajit Chatterjee and Michael Kishinevsky, "Automatic Generation of Inductive Invariants from High-Level Microarchitectural Models of Communication Fabrics," *Formal Methods in System Design*, Vol. 40, No. 2, pp. 147–169, April 2012. DOI: https://doi.org/10.1007/s10703-011-0134-0
- **Read level:** `abstract only`.
- **What it proves:** Defines xMAS primitives (queues, functions, forks, joins, switches, sources, sinks) with valid/ready-style handshakes (`irdy`/`trdy`) and automatically synthesizes inductive invariants for safety and fabric correctness.
- **Proof method:** Automated invariant generation + SMT/model checking (not interactive theorem proving).
- **Parameterized over:** Fixed instantiated xMAS fabric networks per run.
- **Latency bounds:** None (safety invariants / deadlock checks).
- **Backpressure:** Yes (xMAS channel ready/valid handshakes).
- **Applied to:** Own high-level xMAS models (manually constructed).
- **Overlap with four-part claim:** **Partial**.

#### 3b. Verifying Deadlock-Freedom of Communication Fabrics (VMCAI 2011)
- **Full citation:** Alexander Gotmanov, Satrajit Chatterjee, and Michael Kishinevsky, "Verifying Deadlock-Freedom of Communication Fabrics," *VMCAI 2011*, LNCS Vol. 6538, pp. 214–231, 2011. DOI: https://doi.org/10.1007/978-3-642-18275-4_16
- **Read level:** `abstract only`.
- **What it proves:** Automated inductive-invariant and waiting-graph methods for proving deadlock-freedom in communication fabrics with routing, arbitration, and credit flow control, including finding minimal deadlock-free queue bounds.
- **Proof method:** Automated model checking / SAT-SMT encodings (not ITP).
- **Parameterized over:** Fixed fabric graphs per verification instance (reasons about queue sizes).
- **Latency bounds:** Eventual progress / deadlock-freedom only (no cycle-bounded packet latency).
- **Backpressure:** Yes (queue/credit backpressure).
- **Applied to:** Own xMAS models.
- **Overlap with four-part claim:** **Partial**.

#### 3c. xMAS + Network Calculus (ACM TOMACS 2017 / IEEE TCAD 2018)
- **Full citations:**
  - Zhonghai Lu and Xueqian Zhao, "xMAS-Based QoS Analysis Methodology," *IEEE Transactions on Computer-Aided Design of Integrated Circuits and Systems*, Vol. 37, No. 2, pp. 364–377, February 2018. DOI: https://doi.org/10.1109/TCAD.2017.2706561
  - Xueqian Zhao and Zhonghai Lu, "A Tool for xMAS-Based Modeling and Analysis of Communication Fabrics in Simulink," *ACM Transactions on Modeling and Computer Simulation*, Vol. 27, No. 3, Article 16, August 2017. DOI: https://doi.org/10.1145/3005446
- **Read level:** `abstract only`.
- **What it proves:** Maps xMAS primitives (queues, regulators, arbiters, credit loops) into deterministic Network Calculus arrival/service curves to compute worst-case per-flow delay bounds and buffer bounds.
- **Proof method:** Analytical paper derivations + Simulink tool simulation (**not** machine-checked in Coq, Lean, or ACL2).
- **Parameterized over:** Analytical formulas parameterized by flow arrival curves and router parameters.
- **Latency bounds:** Deterministic worst-case delay bounds (analytical NC, assuming arrival/service-curve hypotheses).
- **Backpressure:** Yes (models credit-based backpressure loops).
- **Applied to:** Own xMAS/Simulink models (not third-party Verilog).
- **Overlap with four-part claim:** **Partial** — computes worst-case latency under backpressure, but via unmechanized analytical network calculus on xMAS models rather than machine-checked proofs on RTL.

#### 3d. ACL2 Formalization & Deadlock Analysis of xMAS (2011–2013)
- **Full citations:**
  - Bernard van Gastel and Julien Schmaltz, "A formalisation of XMAS," *Proceedings of ACL2 Workshop 2013*, EPTCS Vol. 114, pp. 111–126, 2013. arXiv: https://arxiv.org/abs/1304.7862, DOI: https://doi.org/10.4204/EPTCS.114.9
  - Freek Verbeek and Julien Schmaltz, "Hunting deadlocks efficiently in microarchitectural models of communication fabrics," *FMCAD 2011*, pp. 223–231, 2011. (URL via TU/e/UTexas; related: S.J.C. Joosten, F. Verbeek, J. Schmaltz, *WickedXmas*, DIFTS).
- **Read level:** `abstract only`.
- **What it proves:** Van Gastel & Schmaltz (2013) formalize execution semantics of a core xMAS subset (queues, functions, switches) in **ACL2**, proving wire-evaluation termination, non-emptiness of routing, and correctness of message progress conditions. Verbeek & Schmaltz (2011) introduce labelled waiting graphs and closed subgraphs for automated deadlock detection.
- **Proof method:** Machine-checked in **ACL2** (van Gastel & Schmaltz 2013); automated decision/graph procedures (Verbeek & Schmaltz 2011).
- **Parameterized over:** Arbitrary xMAS network topologies in the modeled subset (2013).
- **Latency bounds:** None — proves termination of single-cycle wire evaluation and single-step progress conditions, not multi-cycle latency bounds.
- **Backpressure:** Yes (xMAS channel progress semantics).
- **Applied to:** Own xMAS semantic models.
- **Overlap with four-part claim:** **Partial**.

---

### 4. GeNoC (ACL2) and Coq Network Calculus

#### 4a. GeNoC Foundational Formalization (FAC 2008)
- **Full citation:** Julien Schmaltz and Dominique Borrione, "A functional formalization of on-chip communications," *Formal Aspects of Computing*, Vol. 20, No. 3, pp. 241–258, 2008. DOI: https://doi.org/10.1007/s00165-007-0049-0
- **Read level:** `abstract only`.
- **What it proves:** Defines GeNoC, a generic functional metamodel of Networks-on-Chip in **ACL2**, proving functional correctness (every packet delivered matches source/routing semantics) for generic routing and switching schemes.
- **Proof method:** Machine-checked in **ACL2**.
- **Parameterized over:** NoC topology, routing algorithm, and switching parameters.
- **Latency bounds:** None in the core 2008 model (abstracts away cycle-accurate RTL timing).
- **Backpressure:** Abstracted into scheduling/routing conflict resolution.
- **Applied to:** Own functional ACL2 metamodel.
- **Overlap with four-part claim:** **Partial**.

#### 4b. GeNoC Evacuation & Unbounded NoC Liveness Extensions (DATE 2010 / ACM TODAES 2012)
- **Full citations:**
  - Freek Verbeek and Julien Schmaltz, "Formal specification of networks-on-chips: deadlock and evacuation," *DATE 2010*, DOI: https://doi.org/10.1109/DATE.2010.5457089
  - Freek Verbeek and Julien Schmaltz, "Easy Formal Specification and Validation of Unbounded Networks-on-Chips Architectures," *ACM Transactions on Design Automation of Electronic Systems (TODAES)*, Vol. 17, No. 1, Article 1, January 2012. DOI: https://doi.org/10.1145/2071356.2071357
- **Read level:** `abstract only` (full abstract retrieved via `search_web` for TODAES 2012).
- **What it proves:** Extends GeNoC in **ACL2** with two generic liveness theorems—*evacuation* and *starvation freedom*—instantiated on a HERMES wormhole-switched NoC with adaptive west-first routing. Quote (10 words, TODAES 2012 abstract): `"all messages eventually leave the network at their correct destination"`.
- **Proof method:** Machine-checked in **ACL2** (86% automatically derived from GeNoC).
- **Parameterized over:** Unbounded NoC dimensions, buffer sizes, and message counts.
- **Latency bounds:** Eventual evacuation (`eventually leave`); ACL2 termination measures bound abstract travel steps for closed/finite-injection evacuation, **not** cycle-accurate valid/ready latency under arbitrary external downstream backpressure.
- **Backpressure:** Wormhole channel backpressure modeled at the GeNoC transaction/travel abstraction level.
- **Applied to:** Own high-level GeNoC specifications (not existing Verilog).
- **Overlap with four-part claim:** **Partial** — notable early ITP precedent for *parameterized, unbounded* network liveness in ACL2, but lacks cycle-accurate valid/ready bounds under external downstream backpressure, LID composition for arbitrary streaming blocks, and Verilog application.

#### 4c. Coq Network Calculus (Boyer, Roux, et al. / `NCCoq`)
- **Full citations:**
  - Lucien Rakotomalala, Pierre Roux, and Marc Boyer, "Verifying Min-Plus Computations with Coq," *NFM 2021* (HAL).
  - Marc Boyer, Pierre Roux, and Hugo Daigmorte, "Checking validity of the min-plus operations involved in the analysis of a real-time embedded network," *ERTS 2022*, Coq archive DOI: https://doi.org/10.5281/zenodo.5849594
  - Pierre Roux, Sophie Quinton, and Marc Boyer, "A Formal Link Between Response Time Analysis and Network Calculus," *ECRTS 2022*, LIPIcs, DOI: https://doi.org/10.4230/LIPIcs.ECRTS.2022.5 (Coq artifact DOI: https://doi.org/10.4230/DARTS.8.1.3).
  - Marc Boyer, Pierre Roux, Hugo Daigmorte, and David Puechmaille, "A residual service curve computable in quadratic time for network calculus," 2024, Coq archive DOI: https://doi.org/10.5281/zenodo.3881823
- **Read level:** `abstract only`.
- **What it proves:** Mechanizes deterministic Network Calculus (`NCCoq`) in **Coq**: min-plus convolution/deconvolution, arrival and residual service curves, and links to Response Time Analysis (RTA), verifying worst-case delay/backlog bounds for real-time embedded networks (e.g., AFDX, TSN).
- **Proof method:** Machine-checked in **Coq** (building on MathComp/Prosa).
- **Parameterized over:** General real-time arrival/service curves and network flows.
- **Latency bounds:** Deterministic worst-case delay bounds at the curve/calculus level.
- **Backpressure:** No — standard min-plus network calculus assumes non-blocking / lossless service curves rather than cycle-level valid/ready hardware backpressure.
- **Applied to:** Embedded packet networks (AFDX/TSN); **no application found** to valid/ready RTL hardware, Verilog, or synchronous elastic circuits.
- **Overlap with four-part claim:** **Partial** — establishes mechanized Coq delay bounds via network calculus, but completely outside cycle-accurate valid/ready RTL hardware and downstream backpressure.

---

### 5. Fjfj (PLDI 2025, Chlipala Group)

- **Full citation:** Thomas Bourgeat, Jiazheng Liu, Adam Chlipala, and Arvind, "Making Concurrent Hardware Verification Sequential," *Proceedings of the ACM on Programming Languages (PACMPL)*, Vol. 9, PLDI, June 2025. DOI: https://doi.org/10.1145/3729331 (Institutional repository: https://dspace.mit.edu/handle/1721.1/159495).
- **Read level:** `abstract only` (abstract and Chlipala/MIT summaries; full PDF not fetched).
- **What it proves:** Introduces **Fjfj**, a Bluespec-inspired rule-based hardware language mechanized in **Coq**, with a core refinement theorem permitting modules to be verified sequentially (one method at a time) while preserving concurrent hardware semantics. Evaluated on three case studies: (1) a pipelined processor, (2) a **parameterized crossbar**, and (3) a **network switch**.
- **Proof method:** Machine-checked in **Coq**.
- **Parameterized over:** From accessed summaries, the crossbar is parameterized over port counts/configurations; whether internal queue depths are also parameterized could not be confirmed without full text.
- **Latency bounds:** Abstract and MIT summaries emphasize sequential characterization and state-transition refinement (functional correctness / invariants); **no cycle-bounded latency or bounded-wait theorems under downstream backpressure** are reported in the accessed summaries (must verify in full PDF that none appear in the switch evaluation).
- **Backpressure:** Bluespec-style guarded methods (implicit rule readiness), not explicit AXI-Stream valid/ready Verilog backpressure contracts.
- **Applied to:** Own Fjfj hardware descriptions in Coq (not existing third-party Verilog).
- **Overlap with four-part claim:** **Partial** — strong Coq precedent for parameterized interconnect functional refinement, but does not target cycle-bounded latency under valid/ready backpressure or existing Verilog.

---

### 6. Newer Mechanized Hardware & Bounded-Latency Work (2024–2026)

#### 6a. Lilac (ASPLOS 2026)
- **Full citation:** Rachit Nigam, Ethan Gabizon, Edmund Lam, Carolyn Zech, Jonathan Balkind, and Adrian Sampson, "Parameterized Hardware Design with Latency-Abstract Interfaces," *ASPLOS 2026*, 2026. (Accessed via arXiv/author summary).
- **Read level:** `abstract only`.
- **What it proves:** Extends timeline types with output parameters and an SMT solver check to guarantee that every parameter instantiation of a latency-abstract interface compiles to a hazard-free static latency-sensitive (LS) circuit.
- **Proof method:** Type system + SMT (not an interactive theorem prover).
- **Parameterized over:** Compile-time structural and timing parameters.
- **Latency bounds:** Fixed static cycle latency after elaboration (requires input-independent timing).
- **Backpressure:** **None** in compiled circuits — explicitly eliminates valid/ready backpressure.
- **Applied to:** Own Lilac HDL.
- **Overlap with four-part claim:** **Partial**.

#### 6b. Graphiti (ASPLOS 2026)
- **Full citation:** Yann Herklotz, Ayatallah Elakhras, Martina Camaioni, Paolo Ienne, Lana Josipović, and Thomas Bourgeat, "Graphiti: Formally Verified Out-of-Order Execution in Dataflow Circuits," *ASPLOS '26*, 2026. DOI: https://doi.org/10.1145/3779212.3790166
- **Read level:** `abstract only` (full abstract retrieved via `yannherklotz.com`).
- **What it proves:** Formalizes a Lean 4 metatheory of graph refinement/simulation for dataflow (valid/ready) HLS circuits and verifies a general-purpose loop rewrite introducing out-of-order execution. Quote (13 words, abstract): `"develop a metatheory of graph refinement that allows us to verify a"` rewrite.
- **Proof method:** Machine-checked in **Lean 4**.
- **Parameterized over:** Arbitrary dataflow circuit graphs matching the rewrite pattern.
- **Latency bounds:** None — proves functional/graph refinement equivalence (performance is evaluated empirically: 2.1x speedup), not cycle-bounded latency or bounded wait.
- **Backpressure:** Yes — dataflow valid/ready handshake circuits.
- **Applied to:** Own HLS dataflow circuit IR (not existing third-party Verilog).
- **Overlap with four-part claim:** **Partial** — closest Lean 4 work on valid/ready dataflow circuits, but proves functional refinement rather than cycle-bounded latency/wait or LID composition.

#### 6c. CircuitProver (July 2026, HKUST)
- **Full citation:** Ziyi Yang, Wenji Fang, Chen Chen, Zhiyao Xie, and Hongce Zhang, "CircuitProver: Agentic Lean 4 Theorem Proving with Reusable Circuit Proof Library for Hardware Verification," July 2026. arXiv: https://arxiv.org/abs/2607.27259
- **Read level:** `abstract only` (full abstract retrieved).
- **What it proves:** Translates parameterized hardware designs and natural-language specifications into executable Lean 4 models, uses agentic proving to check specification compliance, and distills verified theorems/strategies into reusable circuit proof libraries (63 benchmark tasks). Quote (12 words, abstract): `"an agentic Lean 4-based verification framework supporting proof-accumulation and parameterized verification"`.
- **Proof method:** Machine-checked in **Lean 4**.
- **Parameterized over:** Parameterized hardware designs (exact benchmark parameters unconfirmed without full text).
- **Latency bounds:** Abstract describes functional specification compliance; does not claim cycle-bounded latency under arbitrary backpressure or LID composition.
- **Backpressure:** Domain-general across the 63 benchmarks (details require full text).
- **Applied to:** Own translated models from hardware designs + NL specs.
- **Overlap with four-part claim:** **Partial** — directly overlaps on **Lean 4 + parameterized verification + reusable proof library**, making it a critical missing neighbor for the related-work table!

#### 6d. NoC-Out (August 2026, Rocq)
- **Full citation:** Max Kurze, František Farka, and Sebastian Ertel, "NoC-Out: A Formally-verified Network-on-Chip Library for Rule-based Hardware Designs," August 2026. arXiv: https://arxiv.org/abs/2608.24478
- **Read level:** `abstract only` (full abstract retrieved).
- **What it proves:** Extends Kôika in **Rocq** with concurrent NoC support and modular program logic; generates $k$-dimensional torus NoCs compiling to Verilog with machine-checked refinement proofs against a formal NoC spec containing a `"strong liveness guarantee"` (4 words, abstract).
- **Proof method:** Machine-checked in **Rocq** (formerly Coq).
- **Parameterized over:** $k$-dimensional torus NoC configurations.
- **Latency bounds:** Abstract states `"strong liveness guarantee"` without specifying cycle-bounded latency vs eventual liveness; full text is required to verify whether cycle bounds, output backpressure, and channel-size parameterization are truly absent as [RESEARCH_PLAN.md](file:///C:/dev/lean-stream/research/RESEARCH_PLAN.md#L43) states.
- **Backpressure:** Unconfirmed from abstract alone.
- **Applied to:** Own Kôika-generated Verilog (not existing third-party Verilog).
- **Overlap with four-part claim:** **Partial** (pending full-text check of `arXiv:2608.24478` on liveness type and backpressure).

#### 6e. InfiniVerif (NeurIPS 2026 Workshop, HKUST)
- **Full citation:** Yiran Xia, Qi Liu, Bangyan Wang, and Yuan Xie, "InfiniVerif: Closing the Trust Gap in Agentic Hardware Design via Fully Automated Formal Verification," NeurIPS 2026 (AI for Chip Design Workshop / OpenReview).
- **Read level:** `abstract only` (full abstract retrieved via OpenReview).
- **What it proves:** Translates unmodified Verilog to Lean 4 (with data-plane semantic lifting and cyclic collapse) and uses LLMs to discharge arbitrary-length ISA equivalence, cache transparency, and deadlock-freedom on fixed benchmarks (5-stage MIPS, Ibex I-cache, Spatz vector processor). Quote (12 words, abstract): `"proves arbitrary-length ISA equivalence, cache transparency and deadlock freedom"`.
- **Proof method:** Machine-checked in **Lean 4** (per-design LLM proof synthesis).
- **Parameterized over:** Evaluated fixed configurations (not symbolically parameterized).
- **Latency bounds:** Deadlock-freedom / ISA equivalence only; no cycle-bounded latency under backpressure.
- **Backpressure:** Design-specific (not a general valid/ready backpressure contract library).
- **Applied to:** Existing Verilog -> Lean 4.
- **Overlap with four-part claim:** **Partial**.

#### 6f. LeanHardware (December 2026, HKUST / MSR)
- **Full citation:** HKUST, HKUST(GZ), and Microsoft Research, "LeanHardware: Bringing Formal Assurance to Vibe Hardware Development from Intent to RTL via Lean 4," December 2026. arXiv: https://arxiv.org/abs/2612.05355
- **Read level:** `abstract only` (full abstract retrieved).
- **What it proves:** Two-stage LLM-assisted flow from intent (`LeanSpec`) to generated Verilog parsed into `LeanRTL`, establishing unbounded functional refinement proofs for 79.0% (cycle-level) and 92.1% (transaction-level) of 329 benchmark designs. Quote (12 words, abstract): `"establishes unbounded refinement proofs for 79.0% and 92.1% of designs"`.
- **Proof method:** Machine-checked in **Lean 4**.
- **Parameterized over:** Fixed benchmark tasks from VerilogEval, RTLLM, CVDP, ChipBench.
- **Latency bounds:** None — functional refinement only.
- **Backpressure:** Design-specific.
- **Applied to:** LLM-generated Verilog -> `LeanRTL`.
- **Overlap with four-part claim:** **Partial**.

#### 6g. OptiLean (December 2026, Huawei CSL)
- **Full citation:** Felix Arnold, Giulio Girelli, Ryan Amaudruz, Renzo Andri, and Lukas Cavigelli, "OptiLean: Trusted and Scalable Agentic Hardware Optimization under Formal Specifications," December 2026. arXiv: https://arxiv.org/abs/2612.16515 (Code: https://github.com/huawei-csl/optilean).
- **Read level:** `abstract only` (full abstract retrieved).
- **What it proves:** Agentic optimization loop with a Lean verification gate over a Python-based RTL language (`Spire` / functional combinators) and hierarchical contract composition. On a compute-array case study (core + network levels), proves functional correctness and `"a bound on the worst-case completion time"` (8 words, abstract).
- **Proof method:** Machine-checked in **Lean** (Lean 4).
- **Parameterized over:** Hierarchical contracts across core and network levels; whether FIFO depths are symbolically parameterized is unconfirmed without full text.
- **Latency bounds:** **Cycle-bounded worst-case completion time** (verified in Lean). Whether this holds under arbitrary external valid/ready downstream backpressure or only fixed/bounded array schedules is unconfirmed without full text.
- **Backpressure:** Unconfirmed from abstract alone (repo summaries note task-level / valid-ready style interface equivalence tracks, requiring full-text check).
- **Applied to:** Own Python-based RTL (`Spire`), not existing third-party Verilog.
- **Overlap with four-part claim:** **Partial** — highest-risk neighbor alongside CircuitProver because it already demonstrates Lean-verified worst-case completion time bounds with hierarchical contract composition.

---

## Bottom Line: Does Anything Close the Gap, and What Must Change in the Novelty Statement?

### 1. Does anything close our four-part gap?
**No — based on the abstracts and metadata accessed, no prior or 2024–2026 work combines all four elements of our thesis:**
- Classical LID and synchronous elastic theory (Carloni 2001; Boucaron 2006; SELF/SEN 2006) use **paper proofs** and prove **latency equivalence / eventual liveness / asymptotic throughput**, not finite-window cycle-bounded latency under arbitrary downstream backpressure, and were never mechanized in Lean/Coq/Isabelle.
- Classical ITP hardware/fabric work (**xMAS in ACL2**, **GeNoC in ACL2**, **Fjfj in Coq**) proves wire evaluation termination, eventual message evacuation (`TODAES 2012`), or sequential functional refinement (`PLDI 2025`), not cycle-bounded latency under valid/ready backpressure; conversely, **xMAS + Network Calculus** (Lu & Zhao 2018) gives analytical delay bounds without machine-checked proofs, and **Coq Network Calculus** (`NCCoq`, Boyer/Roux) targets AFDX/TSN real-time packet networks rather than cycle-accurate valid/ready RTL.
- Recent 2026 Lean 4 / Rocq systems split across the pieces: **Graphiti** verifies valid/ready dataflow rewrites in Lean 4 (functional refinement only); **CircuitProver** builds reusable Lean 4 libraries for parameterized hardware (functional compliance); **OptiLean** verifies worst-case completion time bounds in Lean 4 (on Python `Spire` RTL, not third-party Verilog, and without an established Carloni-style LID composition theory for arbitrary valid/ready backpressure); **NoC-Out** proves liveness for parameterized torus NoCs in Rocq/Kôika (not Lean 4 or third-party Verilog); **InfiniVerif** and **LeanHardware** check Verilog-translated RTL in Lean 4 for functional/ISA equivalence and deadlock freedom, not cycle-bounded latency.

### 2. Which sentences of the novelty statement must change?
In [RESEARCH_PLAN.md](file:///C:/dev/lean-stream/research/RESEARCH_PLAN.md#L36-L45), the current novelty statement reads:
> **Novelty statement**, to be kept word for word in sync with the related-work section. None of the four nearest neighbors combines all four properties:
> [Table: Lilac, OptiLean, NoC-Out, InfiniVerif]

The following specific sentences/claims must be updated (and full-text verified in WP1):

1. **"None of the four nearest neighbors combines all four properties"** -> **Must expand beyond four neighbors.** Three additional 2026 Lean 4 works—**Graphiti** (ASPLOS 2026, Lean 4 valid/ready dataflow refinement), **CircuitProver** (`arXiv:2607.27259`, Lean 4 reusable library for parameterized hardware), and **LeanHardware** (`arXiv:2612.05355`, Verilog-to-LeanRTL refinement)—plus **Fjfj** (PLDI 2025, Coq parameterized crossbar/switch) and **GeNoC** (ACL2 unbounded NoC evacuation) sit directly alongside the four listed neighbors. Leaving them out of the headline comparison creates an easy reviewer attack.
2. **InfiniVerif row (`"cycle bounds, parameterized configurations, a reusable theory (its proofs are per-design LLM output)"`)** -> **Must be paired with or qualified against CircuitProver (`arXiv:2607.27259`)** from the same HKUST group, which *does* target parameterized configurations and a reusable Lean 4 proof library (though for functional compliance, not cycle-bounded latency under backpressure or LID composition).
3. **OptiLean row (`"Verilog input, FIFO-depth parameterization, a reusable valid/ready library"`)** -> **Needs refinement and full-text verification.** The novelty statement should explicitly credit OptiLean for verifying worst-case completion time bounds in Lean 4 via hierarchical contracts, and WP1 must read `arXiv:2612.16515` in full to verify whether OptiLean lacks backpressure-conditioned latency bounds, FIFO-depth parameterization, and third-party Verilog input.
4. **NoC-Out row (`"output backpressure, cycle bounds, channel-size parameterization"`)** -> **Needs full-text verification before asserting those three exact gaps.** The `arXiv:2608.24478` abstract only states `"a strong liveness guarantee"` and $k$-dimensional torus parameterization; WP1 must read the full text to confirm that its liveness theorem is eventual rather than cycle-bounded and that output backpressure / channel-size parameterization are indeed absent.
5. **Thesis sentence (`"comes with a machine-checked latency-insensitive composition theorem"`)** -> **Keep and sharpen.** None of the surveyed works (neither Carloni/SEN on paper, nor Graphiti/CircuitProver/OptiLean/NoC-Out/Fjfj in ITPs) combines machine-checked stall-relative cycle-bounded latency contracts with a Carloni-style latency-insensitive composition theorem.
