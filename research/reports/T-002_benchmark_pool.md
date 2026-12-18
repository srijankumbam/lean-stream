# T-002: Benchmark Candidate Pool for Valid/Ready Streaming Hardware

Prepared by: Antigravity (`gemini-4-hydrogen-high`)  
Date: 2026-12-17  
Task: `orchestration/tasks/T-002.md` (Phase 0 / WP benchmarks, supporting Section 3.3 of `research/RESEARCH_PLAN.md`)  
Target: A vetted pool of 16 third-party valid/ready (and credit-flow) RTL blocks, from which 6–10 will be frozen in `bench/PREREGISTRATION.md`.

---

## 1. Methodology and Verification Legend

Per task rules, **no shell commands or third-party build scripts were executed**. Evidence comes from two sources:

1. **Directly Verified (Local Source):** Full line-by-line reading of the local read-only clone at `C:\dev\scratch\rtl\verilog-axis\` (`README.md`, `COPYING`, `.git/logs/HEAD`, and RTL files `axis_register.v`, `axis_pipeline_register.v`, `axis_srl_fifo.v`, `axis_fifo.v`, `axis_arb_mux.v`, `axis_adapter.v`, `arbiter.v`, `priority_encoder.v`), plus `StreamLib/Spec/Chan.lean` for interface alignment.
2. **Web-Verified (Search Summary):** Live `search_web` queries against GitHub and technical documentation on 2026-12-17. Because no direct HTTP-body fetch or local clone exists for the non-`verilog-axis` repositories, fields not explicitly returned in search summaries (such as exact line counts for remote `.sv` files or exact latest commit dates on remote repositories) are explicitly marked **`unknown`** or **`inferred`** rather than guessed.

Tags used in tables below:
- **DV-Local**: Directly verified in `C:\dev\scratch\rtl\verilog-axis\`.
- **WV-Search**: Directly reported in `search_web` summaries from GitHub/docs.
- **Inferred / Unverified**: Inferred from repository conventions or not yet inspected at source line level; requires local clone verification before freezing `bench/PREREGISTRATION.md`.

---

## 2. Repository-Level Findings

### 2.1 `alexforencich/verilog-axis` vs. `fpganinja/taxi`

- **Deprecation and Successor Status (DV-Local & WV-Search):**
  - `C:\dev\scratch\rtl\verilog-axis\README.md` (lines 9–11) contains an explicit deprecation notice: *"This repository is superseded by https://github.com/fpganinja/taxi. All new features and bug fixes will be applied there, and commercial support is also available. As a result, this repo is deprecated and will not receive any future maintenance or support."*
  - Web search confirms Alex Forencich pushed this deprecation notice to `alexforencich/verilog-axis` on **2025-02-27** (matching the local clone's `2025-02-27` last commit noted in `T-002.md`). Whether the GitHub repository settings also mark it as a "Public archive" is `unknown`, though maintenance is formally ended.
- **Old Home (`alexforencich/verilog-axis`):**
  - **URL:** `https://github.com/alexforencich/verilog-axis`
  - **License:** **MIT** (DV-Local: `C:\dev\scratch\rtl\verilog-axis\COPYING`, copyright 2014–2018; individual `.v` files span 2013–2023).
  - **Last commit:** `2025-02-27` (WV-Search + T-002 input; local clone commit `48ff7a7e2ef782cf778d47910cf85835c64b1bce`).
  - **Popularity (WV-Search):** ~933 stars, ~280 forks. Known downstream users include Alex Forencich's `corundum` (100G FPGA NIC), `verilog-ethernet`, `verilog-axi`, and AMD/Xilinx OpenNIC/LiteX integrations.
  - **Current home of original `axis_*` names:** `rtl/axis_register.v`, `rtl/axis_fifo.v`, `rtl/axis_srl_fifo.v`, `rtl/axis_arb_mux.v`, `rtl/axis_adapter.v`, `rtl/axis_pipeline_register.v` remain in `alexforencich/verilog-axis` in pure **Verilog-2001**.
- **Maintained Successor (`fpganinja/taxi`):**
  - **URL:** `https://github.com/fpganinja/taxi`
  - **License (WV-Search):** Dual-licensed under **CERN Open Hardware Licence Version 2 – Strongly Reciprocal (CERN-OHL-S 2.0)** or a paid commercial license via FPGA Ninja, LLC.
  - **Last commit:** `unknown` exact date (WV-Search shows 1,000+ commits with active CI/testbench maintenance).
  - **Popularity (WV-Search):** ~1.0k–1.1k stars, ~173–174 forks.
  - **Modules & Dialect (WV-Search):** Rewritten in **SystemVerilog** under `src/axis/rtl/` using `taxi_` module prefixes and SV interfaces (`taxi_axis_if.sv`). Search confirmed `taxi_axis_fifo.sv`, `taxi_axis_async_fifo.sv`, `taxi_axis_adapter.sv`, `taxi_axis_arb_mux.sv`, and `taxi_axis_register.sv` (note: `taxi_axis_register.sv` appeared via a third-party reference while `taxi_axis_srl_fifo` and `taxi_axis_pipe_reg` did not return direct GitHub hits; exact current `src/axis/rtl/` filenames should be checked if `taxi` is ever considered).
- **Implication for Benchmark Selection:** **`alexforencich/verilog-axis` (MIT, Verilog-2001)** is strongly preferable to `fpganinja/taxi` for this benchmark suite: (1) MIT avoids CERN-OHL-S 2.0 strong-reciprocity constraints in artifact redistribution, and (2) pure Verilog-2001 avoids SystemVerilog interface (`taxi_axis_if`) lowering hurdles in Yosys.

### 2.2 BaseJump STL (`bespoke-silicon-group/basejump_stl`)

- **URL:** `https://github.com/bespoke-silicon-group/basejump_stl`
- **License (WV-Search):** **BSD-3-Clause** (reported in BSG documentation/search summaries; exact `LICENSE` text not directly read).
- **Last commit:** `unknown` (needs clone check).
- **Popularity (WV-Search):** ~699 stars, ~121–122 forks; flagship users include BlackParrot RISC-V multicore and BSG manycore chips.
- **Handshaking Convention (WV-Search):** BaseJump STL mixes **valid/ready** (`v_i` / `ready_o` or `ready_and_o`), **valid/yumi** (`v_o` / `yumi_i`, where `yumi_i` is consumer-asserted acceptance conditional on `v_o`), and **credit-based** links.
- **Requested Modules:**
  1. **`bsg_two_fifo`**: `bsg_dataflow/bsg_two_fifo.sv` (also referenced as `.v` in older revisions). 2-element FIFO for pipeline buffering (`width_p`, optional `ready_THEN_valid_p` — exact parameter list needs clone check).
  2. **`bsg_fifo_1r1w_small`**: `bsg_dataflow/bsg_fifo_1r1w_small.v` (verified GitHub path). Parameters: `width_p`, `els_p`. Enqueue is `v_i`/`ready_o`, dequeue is show-ahead `v_o`/`yumi_i`.
  3. **`bsg_round_robin_arb`**: Referenced in both `bsg_misc/bsg_round_robin_arb.sv` and `bsg_arbiter/bsg_round_robin_arb.sv` in search results (exact path needs clone verification). Parameters: `inputs_p`, `lg_inputs_p`, `reset_on_sr_p`, `hold_on_sr_p`; ports `reqs_i`, `grants_o`, `yumi_i`/`v_o`.
  4. **Credit-flow modules:**
     - `bsg_misc/bsg_counter_up_down.sv` (verified GitHub path): parameterized up/down counter.
     - `bsg_async/bsg_async_credit_counter.sv` (referenced in `bsg_async/` and HierSVA formal benchmarks): parameters `max_tokens_p`, `lg_credit_to_token_decimation_p`, `count_negedge_p`, `extra_margin_p`, `check_excess_credits_p`, `start_with_credits_p`.
     - `bsg_ready_to_credit_flow_converter` and `bsg_credit_to_ready_flow_converter`: documented in BSG dataflow/NOC descriptions, but `site:github.com/bespoke-silicon-group/basejump_stl` search for those exact filenames returned no indexed match; exact filename/existence must be verified upon cloning.

### 2.3 ZipCPU Skid Buffer (`ZipCPU/wb2axip`)

- **URL:** `https://github.com/ZipCPU/wb2axip`
- **File:** `rtl/skidbuffer.v` (`https://github.com/ZipCPU/wb2axip/blob/master/rtl/skidbuffer.v`)
- **License (WV-Search):** **Apache-2.0**.
- **Last commit:** `unknown` exact date (~503 commits on `master`).
- **Popularity (WV-Search):** ~723 stars, 128 forks; widely cited AXI/formal reference implementation by Dan Gisselquist.
- **Size & Parameters (WV-Search):** ~501 lines (~460 LOC). Parameters: `DW` (width), `OPT_LOWPOWER`, `OPT_OUTREG`, `OPT_PASSTHROUGH`, `OPT_INITIAL`.
- **Formal Properties (WV-Search):** **Yes** — ships SymbiYosys script `bench/formal/skidbuffer.sby` (tasks `prfc`, `prfo`, `lpc`, `lpo`, `cvr` using `smtbmc`) and embedded `` `ifdef FORMAL `` assertions in `rtl/skidbuffer.v`. Makes an ideal head-to-head SymbiYosys baseline.

### 2.4 OpenTitan Primitives (`lowRISC/opentitan`)

- **URL:** `https://github.com/lowRISC/opentitan`
- **License (WV-Search):** **Apache-2.0** (`SPDX-License-Identifier: Apache-2.0`).
- **Last commit:** `unknown` (active flagship repository).
- **Popularity (WV-Search):** ~3.9k stars, ~1.2k forks; industry-backed silicon Root of Trust.
- **Candidate Modules:**
  1. **`prim_fifo_sync.sv`** (`hw/ip/prim/rtl/prim_fifo_sync.sv`): Valid/ready write (`wvalid_i`/`wready_o`/`wdata_i`) and read (`rvalid_o`/`rready_i`/`rdata_o`) + `clr_i`, `full_o`, `depth_o`, `err_o`. Parameters: `Width`, `Pass`, `Depth`, `OutputZeroIfEmpty`, `NeverClears`, `Secure`. Uses SystemVerilog packages (`prim_util_pkg::vbits`), `prim_assert.sv` / `prim_fifo_assert.svh` SVA assertions, and OpenTitan FPV configs (`top_earlgrey_fpv_prim_cfgs.hjson`).
  2. **`prim_arbiter_tree.sv`** (`hw/ip/prim/rtl/prim_arbiter_tree.sv`): Round-robin binary-tree arbiter (comments note identical behavior to legacy `prim_arbiter_ppc`). Parameters: `N`, `DW`, `EnDataPort`. Ports: `req_chk_i`, `req_i`, `data_i`, `gnt_o`, `idx_o`, `valid_o`, `data_o`, `ready_i`. Embeds `ifdef FPV_ON` formal `ASSUME`/`ASSERT` properties using `prim_assert.sv`.

### 2.5 PULP Platform `common_cells` (`pulp-platform/common_cells`)

- **URL:** `https://github.com/pulp-platform/common_cells`
- **License (WV-Search):** **Solderpad Hardware License v0.51 (`SHL-0.51`)** (Apache-2.0-compatible permissive hardware license).
- **Last commit:** `unknown`.
- **Popularity (WV-Search):** ~822 stars, ~212 forks; standard building-block library across PULP, Ariane/CVA6, and ETH Zurich RISC-V SoCs.
- **Note on Naming Refactor (WV-Search):** Active modules use the `cc_` prefix (`src/cc_spill_register.sv`, `src/cc_stream_fifo.sv`, `src/cc_rr_arb_tree.sv`, `src/cc_stream_register.sv`); older names (`spill_register.sv`, `stream_fifo.sv`, `rr_arb_tree.sv`, `stream_register.sv`) were moved to `src/deprecated/` or wrapped.
- **Candidate Modules:**
  1. **`cc_spill_register.sv`**: Cuts all combinational paths on valid/ready handshake; parameterized by SV `type data_t` (and `Bypass` in variants).
  2. **`cc_stream_fifo.sv`**: Valid/ready FIFO parameterized by `Depth`, `type data_t`, `FallThrough`.
  3. *(Evaluated alternative, not in 16-row cap or listed as backup)* **`cc_rr_arb_tree.sv`**: Round-robin arbiter tree (`NumInp`, `type arb_dat_t`, `ArbType`, `LockIn`), supports both `req/gnt` and `vld/rdy`.
  - Uses `include/common_cells/assertions.svh` (`ASSERT`, `ASSUME` SVA macros).

### 2.6 Open-Source ITCH 5.0 Parsers in Verilog/SystemVerilog

Three GitHub repositories were evaluated for the HFT stretch case study (Section 3.3 / 6.1):

1. **`aayushpaudel1/itch-fpga`** (`https://github.com/aayushpaudel1/itch-fpga`) — **Selected for candidate pool**
   - **License:** **MIT** (WV-Search).
   - **Language:** SystemVerilog. Verified against a C++ golden model over 268.7M messages (zero mismatches).
   - **Caveat:** Exact stars/forks, last commit date, parser filename, internal valid/ready signal names, and line count were not exposed in search snippets (`unknown`; must be inspected upon cloning).
2. **`Essenceia/ITCH`** (`https://github.com/Essenceia/ITCH`) — **Excluded from shortlist**
   - Verilog (86.8%) AXI-Stream ITCH 5.0 decoder (~10 stars, ~8 forks), but licensed under **CC BY-NC 4.0 (NonCommercial)**, which conflicts with unrestricted open-source/artifact redistribution.
3. **`tmarhguy/itch-hw`** (`https://github.com/tmarhguy/itch-hw`) — **Excluded / Backup**
   - SystemVerilog 8-bit streaming ITCH 5.0 FSM + order book, but license (`unknown`), stars/forks (`unknown`), and formal properties are unverified.

---

## 3. Master Candidate Pool (16 Blocks)

| # | Block & Repo (`file`) | Interface | Parameters | Dialect & Key Features | Lines | Popularity | License | Formal Props | Verification |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `axis_register` — `verilog-axis` (`rtl/axis_register.v`) | AXI4-Stream valid/ready (`s_axis_tvalid`/`tready`, `m_axis_tvalid`/`tready`, `tdata`, `tkeep`, `tlast`, `tid`, `tdest`, `tuser`) | `DATA_WIDTH`, `KEEP_ENABLE`, `KEEP_WIDTH`, `LAST_ENABLE`, `ID_ENABLE`, `ID_WIDTH`, `DEST_ENABLE`, `DEST_WIDTH`, `USER_ENABLE`, `USER_WIDTH`, `REG_TYPE` (0=bypass, 1=simple, 2=skid) | Verilog-2001; `generate` (`if/else`); no memories, no `$clog2`, no SV | 280 | ~933★ / ~280 forks; Corundum, `verilog-ethernet` | MIT | None (cocotb only) | DV-Local (source) + WV-Search (stars/users) |
| 2 | `axis_pipeline_register` — `verilog-axis` (`rtl/axis_pipeline_register.v`) | AXI4-Stream valid/ready (`s_axis_*`, `m_axis_*`) | Same AXI-S width/sideband params + `REG_TYPE`, `LENGTH` (stages, default 2) | Verilog-2001; `generate` `for` loop instantiating `LENGTH` × `axis_register`; unpacked wire arrays; no memories, no `$clog2` | 162 (+280 dep) | Same as #1 | MIT | None (cocotb only) | DV-Local (source) |
| 3 | `axis_srl_fifo` — `verilog-axis` (`rtl/axis_srl_fifo.v`) | AXI4-Stream valid/ready + `count` output | Same AXI-S params + `DEPTH` (default 16) | Verilog-2001; `generate`; `$clog2(DEPTH+1)`; shift-register array `data_reg[DEPTH-1:0]` with `for` shift loop; no BRAM | 199 | Same as #1 | MIT | None (cocotb only) | DV-Local (source) |
| 4 | `axis_fifo` — `verilog-axis` (`rtl/axis_fifo.v`) | AXI4-Stream valid/ready + `pause_req`/`pause_ack` + `status_*` | `DEPTH` (pow2, default 4096), AXI-S width/sideband params, `RAM_PIPELINE`, `OUTPUT_FIFO_ENABLE`, `FRAME_FIFO`, `DROP_OVERSIZE_FRAME`, `DROP_BAD_FRAME`, `DROP_WHEN_FULL`, `MARK_WHEN_FULL`, `PAUSE_ENABLE`, `FRAME_PAUSE` | Verilog-2001; `generate`; `$clog2`; unpacked memory `mem[(2**ADDR_WIDTH)-1:0]` (+ optional distributed `out_fifo_*` RAMs); `initial` `$error`/`$finish` param checks | 566 | Same as #1 | MIT | None (cocotb only) | DV-Local (source) |
| 5 | `axis_arb_mux` — `verilog-axis` (`rtl/axis_arb_mux.v`) | `S_COUNT` AXI4-Stream inputs -> 1 AXI4-Stream output (`s_axis_tvalid[S_COUNT-1:0]`, `s_axis_tready[S_COUNT-1:0]`, `m_axis_*`) | `S_COUNT` (ports, default 4), AXI-S params (`S_ID_WIDTH`, `M_ID_WIDTH`), `UPDATE_TID`, `ARB_TYPE_ROUND_ROBIN`, `ARB_LSB_HIGH_PRIORITY` | Verilog-2001; `$clog2`; `for` loops; instantiates `arbiter.v` (159 L) + `priority_encoder.v` (92 L, nested `generate` `for`); skid-buffered output | 310 (+251 deps) | Same as #1 | MIT | None (cocotb only) | DV-Local (source) |
| 6 | `axis_adapter` — `verilog-axis` (`rtl/axis_adapter.v`) | AXI4-Stream valid/ready (`S_DATA_WIDTH` -> `M_DATA_WIDTH`) | `S_DATA_WIDTH`, `S_KEEP_*`, `M_DATA_WIDTH`, `M_KEEP_*`, `ID_*`, `DEST_*`, `USER_*` | Verilog-2001; `generate` (`bypass`, `upsize`, `downsize`); `$clog2(SEG_COUNT)`; bit-slicing `+:` and shifts `>>`; `initial` `$error`/`$finish` | 327 | Same as #1 | MIT | None (cocotb only) | DV-Local (source) |
| 7 | `skidbuffer` — `ZipCPU/wb2axip` (`rtl/skidbuffer.v`) | Valid/ready (`i_valid`/`o_ready`/`i_data`, `o_valid`/`i_ready`/`o_data`) | `DW` (width), `OPT_LOWPOWER`, `OPT_OUTREG`, `OPT_PASSTHROUGH`, `OPT_INITIAL` | Verilog (with `` `ifdef FORMAL `` SVA/immediate assertions); exact `generate`/SV details `unknown` | ~501 (~460 LOC) | ~723★ / 128 forks; widely cited AXI formal ref | Apache-2.0 | **Yes** (`bench/formal/skidbuffer.sby` + `` `ifdef FORMAL ``) | WV-Search |
| 8 | `bsg_two_fifo` — `basejump_stl` (`bsg_dataflow/bsg_two_fifo.sv` or `.v`) | Valid/ready/yumi (`v_i`/`ready_o` or `ready_and_o`, `v_o`/`yumi_i`) | `width_p` (and `ready_THEN_valid_p` inferred/unverified; depth fixed = 2) | SystemVerilog; exact `generate`/dialect details `unknown` | `unknown` | ~699★ / ~121–122 forks; BlackParrot, BSG chips | BSD-3-Clause (WV-Search) | None known | WV-Search + Inferred |
| 9 | `bsg_fifo_1r1w_small` — `basejump_stl` (`bsg_dataflow/bsg_fifo_1r1w_small.v`) | Valid/ready enqueue (`v_i`/`ready_o`) + show-ahead valid/yumi dequeue (`v_o`/`yumi_i`) | `width_p`, `els_p` (depth) | SystemVerilog; instantiates small 1R1W storage (`unhardened`/`hardened` variants); exact dialect details `unknown` | `unknown` | Same as #8 | BSD-3-Clause (WV-Search) | None known | WV-Search |
| 10 | `bsg_round_robin_arb` — `basejump_stl` (`bsg_misc/` or `bsg_arbiter/bsg_round_robin_arb.sv`) | Request/grant + yumi (`reqs_i`, `grants_o`, `v_o`/`yumi_i`) | `inputs_p` (ports), `lg_inputs_p`, `reset_on_sr_p`, `hold_on_sr_p` | SystemVerilog (with `$clog2`/generation scripts noted); exact dialect details `unknown` | `unknown` | Same as #8 | BSD-3-Clause (WV-Search) | None known | WV-Search |
| 11 | `bsg_async_credit_counter` — `basejump_stl` (`bsg_async/bsg_async_credit_counter.sv`) | Credit-token flow counter (CDC / credit return) | `max_tokens_p`, `lg_credit_to_token_decimation_p`, `count_negedge_p`, `extra_margin_p`, `check_excess_credits_p`, `start_with_credits_p` | SystemVerilog (uses package params e.g. `param_pkg::`); dual-clock; exact dialect details `unknown` | `unknown` | Same as #8 | BSD-3-Clause (WV-Search) | Referenced in external HierSVA benchmark; native SVA `unknown` | WV-Search |
| 12 | `prim_fifo_sync` — `lowRISC/opentitan` (`hw/ip/prim/rtl/prim_fifo_sync.sv`) | Valid/ready write (`wvalid_i`/`wready_o`) & read (`rvalid_o`/`rready_i`) + `clr_i` | `Width`, `Pass`, `Depth`, `OutputZeroIfEmpty`, `NeverClears`, `Secure` | SystemVerilog; SV packages (`prim_util_pkg::vbits`), `logic`, `prim_assert.sv` / `prim_fifo_assert.svh`, storage array | `unknown` | ~3.9k★ / ~1.2k forks; OpenTitan RoT | Apache-2.0 | **Yes** (`prim_fifo_assert.svh` + OpenTitan FPV configs) | WV-Search |
| 13 | `prim_arbiter_tree` — `lowRISC/opentitan` (`hw/ip/prim/rtl/prim_arbiter_tree.sv`) | Req/gnt inputs + valid/ready output (`req_i`, `gnt_o`, `valid_o`, `ready_i`) | `N` (ports), `DW` (width), `EnDataPort` | SystemVerilog; `$clog2(N)`, unpacked arrays (`data_i [N]`), binary-tree `generate` (`inferred`), `prim_assert.sv` | `unknown` | Same as #12 | Apache-2.0 | **Yes** (embedded `` `ifdef FPV_ON `` SVA + `prim_assert.sv`) | WV-Search |
| 14 | `cc_spill_register` — `pulp-platform/common_cells` (`src/cc_spill_register.sv`) | Valid/ready (`valid_i`/`ready_o`, `valid_o`/`ready_i`) | SV `type data_t` (and `Bypass` in variants) | SystemVerilog; parameterized SV types (`type data_t`), `assertions.svh`; exact dialect details `unknown` | `unknown` | ~822★ / ~212 forks; PULP, CVA6/Ariane | SHL-0.51 | **Yes** (`assertions.svh` macros in repo; per-file `unknown`) | WV-Search |
| 15 | `cc_stream_fifo` — `pulp-platform/common_cells` (`src/cc_stream_fifo.sv`) | Valid/ready (`valid_i`/`ready_o`, `valid_o`/`ready_i`) | `Depth`, SV `type data_t`, `FallThrough` | SystemVerilog; parameterized SV types (`type data_t`), `assertions.svh`, FIFO storage; exact details `unknown` | `unknown` | Same as #14 | SHL-0.51 | **Yes** (`assertions.svh` macros in repo; per-file `unknown`) | WV-Search |
| 16 | ITCH 5.0 parser — `aayushpaudel1/itch-fpga` (`unknown` exact path) | Streaming market-data input (`valid`/`ready` or AXI-S `inferred`; exact port names `unknown`) | `unknown` | SystemVerilog; FSM + message decoder; exact dialect features `unknown` | `unknown` | `unknown` ★/forks; verified vs C++ over 268.7M msgs | MIT | None known (C++ golden-model diff only) | WV-Search + Inferred |

**Additional closely related modules noted (not counted in the 16-row pool):**
- `bsg_counter_up_down` (`basejump_stl/bsg_misc/bsg_counter_up_down.sv`) and `bsg_ready_to_credit_flow_converter` / `bsg_credit_to_ready_flow_converter` (BSG docs; exact GitHub file presence to be verified on clone).
- `cc_rr_arb_tree` (`pulp-platform/common_cells/src/cc_rr_arb_tree.sv`, `NumInp`, `type arb_dat_t`, `ArbType`, `LockIn`) and `cc_stream_register.sv`.
- `fpganinja/taxi` (`src/axis/rtl/taxi_axis_*.sv`), `Essenceia/ITCH` (CC BY-NC 4.0), `tmarhguy/itch-hw` (license `unknown`).

---

## 4. Translator & Dialect Risk Notes (Input to G1 / WP2)

1. **`verilog-axis` (`#1`–`#6`) and `wb2axip/skidbuffer.v` (`#7`):** Pure Verilog-2001 (plus `` `ifdef FORMAL `` blocks in `skidbuffer.v`). No SystemVerilog packages, `type` parameters, unpacked struct ports, or SV `interface` constructs. Cleanest subset for Yosys (`read_verilog`) and Option A translation.
2. **BaseJump STL (`#8`–`#11`), OpenTitan (`#12`–`#13`), PULP `common_cells` (`#14`–`#15`):** Use SystemVerilog features (`always_ff`, `always_comb`, `type data_t` parameters in `common_cells`, `prim_util_pkg` + assertion header macros in OpenTitan, `param_pkg` in `bsg_async_credit_counter`). Yosys native `read_verilog -sv` often chokes on `type` parameters or SV packages unless preprocessed or lowered via `yosys-slang` / `sv2v` (relevant to T-003 / T-006).
3. **Synchronous vs. Dual-Clock Credit Link:** Note that `bsg_async_credit_counter` is a dual-clock CDC module (`count_negedge_p`, gray/sync margin). Because `StreamLib/Spec/Chan.lean` models single-clock discrete cycles `t : Nat`, a single-clock synchronous credit wrapper (e.g., `bsg_counter_up_down` + credit-link wrapper, or verifying `bsg_ready_to_credit_flow_converter` / `bsg_credit_to_ready_flow_converter` in a single clock domain) aligns much more directly with `Chan` than a dual-clock CDC block.

---

## 5. Recommended Pre-Registration Shortlist (9 Blocks)

The plan targets **6–10** blocks covering every contract family in Sections 3.1 and 6.1 (register/skid buffer, k-stage pipeline, parametric FIFO, round-robin arbiter bounded wait, credit link, width converter, and ITCH-style parser). The recommended 9-block shortlist is:

| Shortlist # | Block | Repo (License) | Contract Family / Role | Why Selected |
|---|---|---|---|---|
| 1 | `skidbuffer` | `ZipCPU/wb2axip` (Apache-2.0) | Safety + 1-cycle stall-relative latency (skid buffer) | Ships SymbiYosys formal proofs (`skidbuffer.sby`), giving a gold-standard baseline for RQ2/RQ5. |
| 2 | `axis_register` | `verilog-axis` (MIT) | Safety + 0/1-cycle latency across `REG_TYPE` 0, 1, 2 | Pure Verilog-2001; tests multi-mode `generate` (bypass, bubble-inserting simple reg, zero-bubble skid). |
| 3 | `axis_pipeline_register` | `verilog-axis` (MIT) | Carloni-style LID composition & `LENGTH`-stage latency | Parametric `LENGTH` loop over `axis_register`; directly drives the `stages = 1..32` RQ2 sweep. |
| 4 | `axis_srl_fifo` | `verilog-axis` (MIT) | Parametric `DEPTH` FIFO safety & latency | Shift-register array (`DEPTH`) without BRAM pipeline complexity; ideal first parametric FIFO theorem. |
| 5 | `axis_fifo` | `verilog-axis` (MIT) | Parametric `DEPTH` BRAM FIFO + `RAM_PIPELINE` | Production circular-buffer FIFO; drives the `depth = 2..1024` RQ2 sweep (start with `FRAME_FIFO=0`, `OUTPUT_FIFO_ENABLE=0`, then generalize). |
| 6 | `axis_arb_mux` | `verilog-axis` (MIT) | `S_COUNT`-port round-robin arbiter bounded wait | Real frame-aware AXI-Stream arbiter (`ARB_TYPE_ROUND_ROBIN=1`) using `arbiter.v` + `priority_encoder.v`. |
| 7 | `axis_adapter` | `verilog-axis` (MIT) | Width converter safety + upsize/downsize latency | Directly satisfies the Section 6.1 width-converter requirement in Verilog-2001. |
| 8 | BaseJump STL credit flow (`bsg_counter_up_down` / `bsg_ready_to_credit_flow_converter` pending clone check) | `basejump_stl` (BSD-3-Clause) | Credit safety (Section 3.1 / 6.1) | Satisfies the credit-link contract family under a permissive BSD-3-Clause license; prefer single-clock module over CDC `bsg_async_credit_counter` unless CDC is abstracted. |
| 9 | ITCH 5.0 parser (exact module TBD on clone) | `aayushpaudel1/itch-fpga` (MIT) | Stretch HFT parser case study (Section 6.1) | Only MIT-licensed SystemVerilog ITCH 5.0 parser found; pending clone verification of `valid`/`ready` interface and Yosys compatibility. |

**Backup / Cross-Ecosystem Replacements (if SV lowering in WP2 is cheap):**
- If `common_cells` or OpenTitan SV modules build cleanly through Yosys/`yosys-slang`, swapping in `prim_fifo_sync` (OpenTitan, Apache-2.0, already has FPV assertions) or `cc_spill_register` (PULP, SHL-0.51) adds high-profile ASIC/RISC-V diversity alongside `verilog-axis`.

---

## 6. Sources and URLs Consulted

All URLs below were returned/consulted via `search_web` during this run (2026-12-17) or verified in local files:

- `https://github.com/alexforencich/verilog-axis`
- `https://github.com/fpganinja/taxi`
- `https://github.com/bespoke-silicon-group/basejump_stl`
- `https://github.com/bespoke-silicon-group/basejump_stl/tree/master/bsg_dataflow`
- `https://github.com/bespoke-silicon-group/basejump_stl/blob/master/bsg_dataflow/bsg_fifo_1r1w_small.v`
- `https://github.com/bespoke-silicon-group/basejump_stl/blob/master/bsg_misc/bsg_counter_up_down.sv`
- `https://github.com/bespoke-silicon-group/basejump_stl/tree/master/bsg_async`
- `https://github.com/ZipCPU/wb2axip`
- `https://github.com/ZipCPU/wb2axip/blob/master/rtl/skidbuffer.v`
- `https://github.com/lowRISC/opentitan`
- `https://github.com/lowRISC/opentitan/blob/master/hw/ip/prim/rtl/prim_fifo_sync.sv`
- `https://github.com/lowRISC/opentitan/blob/master/hw/ip/prim/rtl/prim_arbiter_tree.sv`
- `https://github.com/pulp-platform/common_cells`
- `https://github.com/pulp-platform/common_cells/tree/master/src`
- `https://github.com/pulp-platform/common_cells/blob/master/src/cc_stream_fifo.sv`
- `https://github.com/pulp-platform/common_cells/blob/master/src/cc_spill_register.sv`
- `https://github.com/pulp-platform/common_cells/blob/master/src/cc_rr_arb_tree.sv`
- `https://github.com/pulp-platform/common_cells/blob/master/src/cc_stream_register.sv`
- `https://github.com/aayushpaudel1/itch-fpga`
- `https://github.com/Essenceia/ITCH`
- `https://github.com/tmarhguy/itch-hw`
