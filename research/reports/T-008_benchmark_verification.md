# T-008: Benchmark Shortlist & Pool Source Verification

Prepared by: Antigravity (Gemini 4 Hydrogen)
Date: 2026-12-17
Task: `orchestration/tasks/T-008.md` (Phase 0 / WP benchmarks)
Tool tested: `Yosys 0.72+25 (git sha1 6655329b6, Release, Clang /usr/bin/clang++ 21.1.8)` in WSL Ubuntu (`~/tools/oss-cad-suite/bin/yosys`)

---

## 1. Cloned Repositories, Commit Hashes, and Licenses

All repositories were shallow-cloned (`--depth 1`, and `--filter=blob:none --sparse` for `lowRISC/opentitan` covering `hw/ip/prim/rtl` and `/LICENSE`) into `C:\dev\scratch\rtl\` on 2026-12-17.

| Repo | Local Path | Verified Commit Hash | Commit Date & Subject | License (Verified in Source) | License Text Location |
|---|---|---|---|---|---|
| `alexforencich/verilog-axis` | `C:\dev\scratch\rtl\verilog-axis` | `48ff7a7e2ef782cf778d47910cf85835c64b1bce` | `2025-02-27 15:50:11 -0800` `Add deprecation notice` | **MIT** | `COPYING` (root, 19 lines) + per-file headers |
| `ZipCPU/wb2axip` | `C:\dev\scratch\rtl\wb2axip` | `2e8d3bc2d26ddc33d1881022a2a2b9d3f0c16b9b` | `2026-06-02 15:44:50 -0400` `NEW: Example AI generated AXI-Lite components` | **Apache-2.0** | No root `LICENSE` file; declared in `README.md` (lines 544–547) and inline header of `rtl/skidbuffer.v` (lines 60–76) |
| `bespoke-silicon-group/basejump_stl` | `C:\dev\scratch\rtl\basejump_stl` | `c398e4394d52d8988ea1affd458c552452e78129` | `2026-12-17 16:00:31 -0800` `Merge pull request #784 from bespoke-silicon-group/fix/pg-tree-make-check` | **Solderpad Hardware License v0.51 (`SHL-0.51`)** *(Correction to T-002's web-search claim of BSD-3-Clause)* | `LICENSE` (root, 12 lines) |
| `aayushpaudel1/itch-fpga` | `C:\dev\scratch\rtl\itch-fpga` | `b38c51633eb610492da9109d61fb1a969851baff` | `2026-08-18 02:10:34 -0700` `initial commit` | **MIT** (with Nasdaq data disclaimer in `README.md`) | `LICENSE` (root, 21 lines) + `README.md` (lines 116–118) |
| `lowRISC/opentitan` | `C:\dev\scratch\rtl\opentitan` | `3f96cde9ef13d11a8bb1bd12710461d41b905172` | `2026-12-17 16:20:19 +0000` `[rstmgr,doc] Rework the reset manager documentation for each top` | **Apache-2.0** | `LICENSE` (root, 202 lines) + `SPDX-License-Identifier: Apache-2.0` per file |
| `pulp-platform/common_cells` | `C:\dev\scratch\rtl\common_cells` | `7bc4cf929b4140a340bc485cd39cb821e8fac9ed` | `2026-12-16 17:19:53 +0100` `Bender: Limit the Vivado IPX exclusion to the counting Bloom filter (#389)` | **Solderpad Hardware License v0.51 (`SHL-0.51`)** | `LICENSE` (root, 176 lines) + per-file headers |

> **License correction from T-002:** T-002 reported `bespoke-silicon-group/basejump_stl` as BSD-3-Clause based on web-search summaries. Direct inspection of `C:\dev\scratch\rtl\basejump_stl\LICENSE` confirms it is licensed under **Solderpad Hardware License, Version 0.51 (`SHL-0.51`)**, the same permissive Apache-2.0-based hardware license used by `pulp-platform/common_cells`.

---

## 2. Yosys 0.72 Compatibility Summary

The ticket test command:
```bash
~/tools/oss-cad-suite/bin/yosys -p 'read_verilog -sv <files>; hierarchy -top <top>; proc'
```
at default parameters was run on every shortlisted block and every alternate in the T-002 pool. Where Yosys's native `read_verilog -sv` failed or hung on SystemVerilog constructs or BaseJump's `BSG_INV_PARAM`, we also tested `yosys -m slang` (`read_slang` plugin shipped in OSS CAD Suite 2026-12-17) as a diagnostic check.

| Block | Repo | Native `read_verilog -sv` (Default Params) | Diagnostic Notes / `yosys -m slang` (`read_slang`) |
|---|---|---|---|
| `skidbuffer` | `wb2axip` | **PASS** | Pure Verilog-2001; also ships `bench/formal/skidbuffer.sby` |
| `axis_register` | `verilog-axis` | **PASS** | Pure Verilog-2001 |
| `axis_pipeline_register` | `verilog-axis` | **PASS** | Pure Verilog-2001 |
| `axis_srl_fifo` | `verilog-axis` | **PASS** | Emits harmless warning `Replacing memory \data_reg with list of registers` |
| `axis_fifo` | `verilog-axis` | **PASS** | Emits harmless warning `Replacing memory \m_axis_pipe_reg with list of registers` |
| `axis_arb_mux` | `verilog-axis` | **PASS** | Pure Verilog-2001 |
| `axis_adapter` | `verilog-axis` | **PASS** | Pure Verilog-2001 |
| `bsg_ready_to_credit_flow_converter` | `basejump_stl` | **PASS** (with `-I.../bsg_misc`) | Passes both bare and with `-DYOSYS -DSYNTHESIS` and `-chparam`; `read_slang` **PASS** |
| `bsg_counter_up_down` | `basejump_stl` | **PASS** (with `-I.../bsg_misc`) | Passes both bare and with `-DYOSYS -DSYNTHESIS`; `read_slang` **PASS** (not tested separately in slang, subsumed by `bsg_counter_up_down_variable`) |
| `bsg_credit_to_token` | `basejump_stl` | **PASS** (with `-DYOSYS -DSYNTHESIS -I.../bsg_misc`) | `read_slang` not run separately |
| `bsg_flow_counter` | `basejump_stl` | **PASS** (with `-DYOSYS -DSYNTHESIS -I.../bsg_misc`) | `read_slang` not run separately |
| `bsg_round_robin_arb` | `basejump_stl` | **PASS** (with `-I.../bsg_misc`) | Emits legacy `translate_off` warning; passes both bare and `-chparam inputs_p 4`; `read_slang` **PASS** |
| `bsg_two_fifo` | `basejump_stl` | **FAIL / HANG** | `read_verilog -sv` hangs inside `bsg_mem_1r1w_synth.sv` (`"inv"` = `0x696e76` = 6,909,558 -> `mem[6909557:0]` of 6.9M-bit words). Passes with `read_verilog -sv -defer ...; hierarchy -top bsg_two_fifo -chparam width_p 8; proc` and with `read_slang ... -G width_p=8` (**PASS**) |
| `bsg_fifo_1r1w_small` | `basejump_stl` | **FAIL** | `bsg_circular_ptr.sv:35: ERROR: syntax error, unexpected TOK_ELSE, expecting ';'` (unguarded `initial assert (...) else $error(...)`). Passes with `read_slang ... -G width_p=8 -G els_p=4` (**PASS**) |
| `bsg_fifo_1r1w_small_credit_on_input` | `basejump_stl` | **FAIL** | Same `bsg_circular_ptr.sv:35` `TOK_ELSE` error. Passes with `read_slang ... -G width_p=8 -G els_p=4` (**PASS**) |
| `bsg_arb_round_robin` | `basejump_stl` | **FAIL** | `bsg_scan.sv:69: ERROR: syntax error, unexpected OP_SHL` (streaming `{<< {i}}`). Passes with `read_slang ... -G width_p=4` (**PASS**) |
| `bsg_async_credit_counter` | `basejump_stl` | **FAIL** | `bsg_launch_sync_sync.sv:279: ERROR:loop variable \i exceeds unroll limit 4000` (from `"inv"` width). Passes with `read_slang ... -G max_tokens_p=4 -G lg_credit_to_token_decimation_p=0` (**PASS**) |
| `prim_fifo_sync` | `opentitan` | **FAIL** | `prim_util_pkg.sv:44: ERROR: syntax error, unexpected '?', expecting ';'` (ternary in SV package function). Passes with `read_slang -DYOSYS` (**PASS**) |
| `prim_arbiter_tree` | `opentitan` | **FAIL** | `prim_arbiter_tree.sv:51: ERROR: syntax error, unexpected '[', expecting ')' or ',' or '='` (unpacked array port `data_i [N]`). Passes with `read_slang -DYOSYS` (**PASS**) |
| `cc_spill_register` | `common_cells` | **FAIL** | `cc_spill_register_flushable.sv:20: ERROR: syntax error, unexpected TOK_ID` (`parameter type data_t`). Passes with `read_slang` (**PASS**) |
| `cc_stream_fifo` | `common_cells` | **FAIL** | `cc_pkg.sv:37: ERROR: syntax error, unexpected TOK_ID` (SV package / `type data_t`). Passes with `read_slang` (**PASS**) |
| `cc_rr_arb_tree` | `common_cells` | **FAIL** | `cc_lzc.sv:13: ERROR: syntax error, unexpected TOK_IMPORT` (package import in module header). Passes with `read_slang` (**PASS**) |
| `cc_credit_counter` | `common_cells` | **FAIL** | `cc_credit_counter.sv:17: ERROR: syntax error, unexpected TOK_ID` (`localparam type credit_cnt_t`). Passes with `read_slang` (**PASS**) |
| `parser_top` | `itch-fpga` | **FAIL** | `itch_pkg.sv:27: ERROR: syntax error, unexpected TOK_CONSTVAL` (`"S": return 8'd12;`). Note `moldudp64_rx.sv` alone passes `read_verilog -sv`. Passes with `read_slang` (**PASS**) |
| `itch_parser` | `itch-fpga` | **FAIL** | Same `itch_pkg.sv:27` `TOK_CONSTVAL` error. Passes with `read_slang` (**PASS**) |

---

## 3. Detailed Source Verification of Shortlisted Blocks (9 Blocks)

### 3.1 `skidbuffer` (`ZipCPU/wb2axip`)
- **Files:** `rtl/skidbuffer.v` (501 lines; self-contained, no includes or submodules). Formal config: `bench/formal/skidbuffer.sby` (29 lines).
- **License:** Apache-2.0 (`rtl/skidbuffer.v` lines 60–76; `README.md` lines 544–547).
- **Parameters & Legal Ranges:**
  - `OPT_LOWPOWER = 0` (`[0:0]`, `0` or `1`: zeroes `o_data` / `r_data` when invalid)
  - `OPT_OUTREG = 1` (`[0:0]`, `0` or `1`: `1` registers output, `0` combinational output)
  - `OPT_PASSTHROUGH = 0` (`[0:0]`, `0` or `1`: `1` bypasses all registers)
  - `DW = 8` (integer $\ge 1$, data width in bits)
  - `OPT_INITIAL = 1'b1` (`[0:0]`, `0` or `1`: `initial` register initialization)
- **Exact Ports:**
  - `input wire i_clk`, `input wire i_reset` (active-high synchronous reset)
  - `input wire i_valid`, `output wire o_ready`, `input wire [DW-1:0] i_data`
  - `output wire o_valid`, `input wire i_ready`, `output reg [DW-1:0] o_data`
- **Yosys 0.72 (`read_verilog -sv`):** **PASS**.

### 3.2 `axis_register` (`alexforencich/verilog-axis`)
- **Files:** `rtl/axis_register.v` (280 lines; self-contained, no includes or submodules).
- **License:** MIT (`COPYING`, `rtl/axis_register.v` lines 1–21).
- **Parameters & Legal Ranges:**
  - `DATA_WIDTH = 8` ($\ge 1$)
  - `KEEP_ENABLE = (DATA_WIDTH>8)` (`0` or `1`)
  - `KEEP_WIDTH = ((DATA_WIDTH+7)/8)` ($\ge 1$)
  - `LAST_ENABLE = 1` (`0` or `1`)
  - `ID_ENABLE = 0` (`0` or `1`), `ID_WIDTH = 8` ($\ge 1$)
  - `DEST_ENABLE = 0` (`0` or `1`), `DEST_WIDTH = 8` ($\ge 1$)
  - `USER_ENABLE = 1` (`0` or `1`), `USER_WIDTH = 1` ($\ge 1$)
  - `REG_TYPE = 2` (`0` = bypass, `1` = simple 1-stage buffer with bubble cycles, `>1` e.g. `2` = skid buffer with no bubble cycles)
- **Exact Ports:**
  - `input wire clk`, `input wire rst` (active-high synchronous reset)
  - Input AXI-S: `input wire [DATA_WIDTH-1:0] s_axis_tdata`, `input wire [KEEP_WIDTH-1:0] s_axis_tkeep`, `input wire s_axis_tvalid`, `output wire s_axis_tready`, `input wire s_axis_tlast`, `input wire [ID_WIDTH-1:0] s_axis_tid`, `input wire [DEST_WIDTH-1:0] s_axis_tdest`, `input wire [USER_WIDTH-1:0] s_axis_tuser`
  - Output AXI-S: `output wire [DATA_WIDTH-1:0] m_axis_tdata`, `output wire [KEEP_WIDTH-1:0] m_axis_tkeep`, `output wire m_axis_tvalid`, `input wire m_axis_tready`, `output wire m_axis_tlast`, `output wire [ID_WIDTH-1:0] m_axis_tid`, `output wire [DEST_WIDTH-1:0] m_axis_tdest`, `output wire [USER_WIDTH-1:0] m_axis_tuser`
- **Yosys 0.72 (`read_verilog -sv`):** **PASS**.

### 3.3 `axis_pipeline_register` (`alexforencich/verilog-axis`)
- **Files:** `rtl/axis_pipeline_register.v` (162 lines), `rtl/axis_register.v` (280 lines; instantiated `LENGTH` times).
- **License:** MIT (`COPYING`).
- **Parameters & Legal Ranges:**
  - Same AXI-S parameters as `axis_register` (`DATA_WIDTH = 8`, `KEEP_ENABLE = (DATA_WIDTH>8)`, `KEEP_WIDTH = ((DATA_WIDTH+7)/8)`, `LAST_ENABLE = 1`, `ID_ENABLE = 0`, `ID_WIDTH = 8`, `DEST_ENABLE = 0`, `DEST_WIDTH = 8`, `USER_ENABLE = 1`, `USER_WIDTH = 1`, `REG_TYPE = 2`)
  - `LENGTH = 2` (integer $\ge 0$; `0` wires input directly to output via `axis_*[0]`/`axis_*[LENGTH]`, $\ge 1$ generates `LENGTH` stages)
- **Exact Ports:** Identical to `axis_register` (`clk`, `rst`, `s_axis_*`, `m_axis_*`).
- **Yosys 0.72 (`read_verilog -sv`):** **PASS**.

### 3.4 `axis_srl_fifo` (`alexforencich/verilog-axis`)
- **Files:** `rtl/axis_srl_fifo.v` (199 lines; self-contained).
- **License:** MIT (`COPYING`).
- **Parameters & Legal Ranges:**
  - Same AXI-S parameters as `axis_register` (without `REG_TYPE`): `DATA_WIDTH = 8`, `KEEP_ENABLE = (DATA_WIDTH>8)`, `KEEP_WIDTH = ((DATA_WIDTH+7)/8)`, `LAST_ENABLE = 1`, `ID_ENABLE = 0`, `ID_WIDTH = 8`, `DEST_ENABLE = 0`, `DEST_WIDTH = 8`, `USER_ENABLE = 1`, `USER_WIDTH = 1`
  - `DEPTH = 16` (integer $\ge 2$; note line 134 `DEPTH-1` and line 185 `for (i = 0; i < DEPTH-1; ...)` and `$clog2(DEPTH+1)`)
- **Exact Ports:**
  - Same as `axis_register` (`clk`, `rst`, `s_axis_*`, `m_axis_*`) plus:
  - `output wire [$clog2(DEPTH+1)-1:0] count`
- **Yosys 0.72 (`read_verilog -sv`):** **PASS** (with `Replacing memory \data_reg with list of registers` info/warning).

### 3.5 `axis_fifo` (`alexforencich/verilog-axis`)
- **Files:** `rtl/axis_fifo.v` (566 lines; self-contained).
- **License:** MIT (`COPYING`).
- **Parameters & Legal Ranges:**
  - `DEPTH = 4096` (power of 2 cycles; note `ADDR_WIDTH = (KEEP_ENABLE && KEEP_WIDTH > 1) ? $clog2(DEPTH/KEEP_WIDTH) : $clog2(DEPTH)`, requires `DEPTH/KEEP_WIDTH >= 2` when `KEEP_ENABLE && KEEP_WIDTH > 1`, or `DEPTH >= 2` otherwise)
  - `DATA_WIDTH = 8`, `KEEP_ENABLE = (DATA_WIDTH>8)`, `KEEP_WIDTH = ((DATA_WIDTH+7)/8)`, `LAST_ENABLE = 1`, `ID_ENABLE = 0`, `ID_WIDTH = 8`, `DEST_ENABLE = 0`, `DEST_WIDTH = 8`, `USER_ENABLE = 1`, `USER_WIDTH = 1`
  - `RAM_PIPELINE = 1` ($\ge 0$; number of RAM output pipeline registers)
  - `OUTPUT_FIFO_ENABLE = 0` (`0` or `1`)
  - `FRAME_FIFO = 0` (`0` or `1`; if `1`, requires `LAST_ENABLE == 1`)
  - `USER_BAD_FRAME_VALUE = 1'b1`, `USER_BAD_FRAME_MASK = 1'b1`
  - `DROP_OVERSIZE_FRAME = FRAME_FIFO` (`0` or `1`; if `1`, requires `FRAME_FIFO == 1`)
  - `DROP_BAD_FRAME = 0` (`0` or `1`; if `1`, requires `FRAME_FIFO && DROP_OVERSIZE_FRAME` and nonzero `(USER_BAD_FRAME_MASK & {USER_WIDTH{1'b1}})`)
  - `DROP_WHEN_FULL = 0` (`0` or `1`; if `1`, requires `FRAME_FIFO && DROP_OVERSIZE_FRAME`)
  - `MARK_WHEN_FULL = 0` (`0` or `1`; if `1`, requires `!FRAME_FIFO && LAST_ENABLE` and nonzero `USER_BAD_FRAME_MASK`)
  - `PAUSE_ENABLE = 0` (`0` or `1`), `FRAME_PAUSE = FRAME_FIFO` (`0` or `1`)
- **Exact Ports:**
  - `clk`, `rst`, `s_axis_*`, `m_axis_*` (same as `axis_register`) plus:
  - `input wire pause_req`, `output wire pause_ack`
  - `output wire [$clog2(DEPTH):0] status_depth`, `output wire [$clog2(DEPTH):0] status_depth_commit`, `output wire status_overflow`, `output wire status_bad_frame`, `output wire status_good_frame`
- **Yosys 0.72 (`read_verilog -sv`):** **PASS** (with `Replacing memory \m_axis_pipe_reg with list of registers` info/warning).

### 3.6 `axis_arb_mux` (`alexforencich/verilog-axis`)
- **Files:** `rtl/axis_arb_mux.v` (310 lines), `rtl/arbiter.v` (159 lines), `rtl/priority_encoder.v` (92 lines).
- **License:** MIT (`COPYING`).
- **Parameters & Legal Ranges:**
  - `S_COUNT = 4` (integer $\ge 1$; note `CL_S_COUNT = $clog2(S_COUNT)`)
  - `DATA_WIDTH = 8`, `KEEP_ENABLE = (DATA_WIDTH>8)`, `KEEP_WIDTH = ((DATA_WIDTH+7)/8)`, `ID_ENABLE = 0`
  - `S_ID_WIDTH = 8` ($\ge 0$; internal `S_ID_WIDTH_INT = S_ID_WIDTH > 0 ? S_ID_WIDTH : 1`), `M_ID_WIDTH = S_ID_WIDTH+$clog2(S_COUNT)` (if `UPDATE_TID = 1`, requires `ID_ENABLE == 1` and `M_ID_WIDTH >= $clog2(S_COUNT)`)
  - `DEST_ENABLE = 0`, `DEST_WIDTH = 8`, `USER_ENABLE = 1`, `USER_WIDTH = 1`, `LAST_ENABLE = 1`
  - `UPDATE_TID = 0` (`0` or `1`; requires `ID_ENABLE == 1`)
  - `ARB_TYPE_ROUND_ROBIN = 0` (`0` = fixed priority, `1` = round-robin; benchmark target uses `ARB_TYPE_ROUND_ROBIN = 1`)
  - `ARB_LSB_HIGH_PRIORITY = 1` (`0` or `1`)
- **Exact Ports:**
  - `input wire clk`, `input wire rst`
  - Packed multi-port inputs: `input wire [S_COUNT*DATA_WIDTH-1:0] s_axis_tdata`, `input wire [S_COUNT*KEEP_WIDTH-1:0] s_axis_tkeep`, `input wire [S_COUNT-1:0] s_axis_tvalid`, `output wire [S_COUNT-1:0] s_axis_tready`, `input wire [S_COUNT-1:0] s_axis_tlast`, `input wire [S_COUNT*S_ID_WIDTH-1:0] s_axis_tid`, `input wire [S_COUNT*DEST_WIDTH-1:0] s_axis_tdest`, `input wire [S_COUNT*USER_WIDTH-1:0] s_axis_tuser`
  - Single output: `output wire [DATA_WIDTH-1:0] m_axis_tdata`, `output wire [KEEP_WIDTH-1:0] m_axis_tkeep`, `output wire m_axis_tvalid`, `input wire m_axis_tready`, `output wire m_axis_tlast`, `output wire [M_ID_WIDTH-1:0] m_axis_tid`, `output wire [DEST_WIDTH-1:0] m_axis_tdest`, `output wire [USER_WIDTH-1:0] m_axis_tuser`
- **Yosys 0.72 (`read_verilog -sv`):** **PASS**.

### 3.7 `axis_adapter` (`alexforencich/verilog-axis`)
- **Files:** `rtl/axis_adapter.v` (327 lines; self-contained).
- **License:** MIT (`COPYING`).
- **Parameters & Legal Ranges:**
  - `S_DATA_WIDTH = 8`, `S_KEEP_ENABLE = (S_DATA_WIDTH>8)`, `S_KEEP_WIDTH = ((S_DATA_WIDTH+7)/8)`
  - `M_DATA_WIDTH = 8`, `M_KEEP_ENABLE = (M_DATA_WIDTH>8)`, `M_KEEP_WIDTH = ((M_DATA_WIDTH+7)/8)`
  - `ID_ENABLE = 0`, `ID_WIDTH = 8`, `DEST_ENABLE = 0`, `DEST_WIDTH = 8`, `USER_ENABLE = 1`, `USER_WIDTH = 1`
  - **Enforced elaboration constraints** (`initial` check, lines 101–116): `S_DATA_WIDTH` evenly divisible by `S_BYTE_LANES` (`S_KEEP_ENABLE ? S_KEEP_WIDTH : 1`), `M_DATA_WIDTH` evenly divisible by `M_BYTE_LANES`, and `S_BYTE_SIZE == M_BYTE_SIZE`; additionally in upsize/downsize branches, the larger lane count must be an integer multiple of the smaller (`SEG_COUNT = max/min`).
- **Exact Ports:**
  - `input wire clk`, `input wire rst`
  - `input wire [S_DATA_WIDTH-1:0] s_axis_tdata`, `input wire [S_KEEP_WIDTH-1:0] s_axis_tkeep`, `input wire s_axis_tvalid`, `output wire s_axis_tready`, `input wire s_axis_tlast`, `input wire [ID_WIDTH-1:0] s_axis_tid`, `input wire [DEST_WIDTH-1:0] s_axis_tdest`, `input wire [USER_WIDTH-1:0] s_axis_tuser`
  - `output wire [M_DATA_WIDTH-1:0] m_axis_tdata`, `output wire [M_KEEP_WIDTH-1:0] m_axis_tkeep`, `output wire m_axis_tvalid`, `input wire m_axis_tready`, `output wire m_axis_tlast`, `output wire [ID_WIDTH-1:0] m_axis_tid`, `output wire [DEST_WIDTH-1:0] m_axis_tdest`, `output wire [USER_WIDTH-1:0] m_axis_tuser`
- **Yosys 0.72 (`read_verilog -sv`):** **PASS**.

### 3.8 BaseJump STL Single-Clock Credit Flow: `bsg_ready_to_credit_flow_converter`
*(Selection rationale in Section 4 below.)*
- **Files:**
  - `bsg_dataflow/bsg_ready_to_credit_flow_converter.sv` (62 lines)
  - `bsg_misc/bsg_counter_up_down_variable.sv` (53 lines)
  - Include: `bsg_misc/bsg_defines.sv` (237 lines)
- **License:** SHL-0.51 (`LICENSE`).
- **Parameters & Legal Ranges:**
  - `credit_initial_p` (required `BSG_INV_PARAM`; $0 \le \text{credit\_initial\_p} \le \text{credit\_max\_val\_p}$)
  - `credit_max_val_p` (required `BSG_INV_PARAM`; $\ge 1$, buffer credit capacity)
  - `decimation_p = 1` ($\ge 1$; credits returned per `credit_i` pulse)
  - `ptr_width_lp = `BSG_WIDTH(credit_max_val_p)`` (derived localparam)
- **Exact Ports:**
  - `input clk_i`, `input reset_i`
  - Input (valid/ready): `input v_i`, `output ready_and_o`
  - Output (valid/credit): `output v_o`, `input credit_i`
- **Yosys 0.72 (`read_verilog -sv -I.../bsg_misc`):** **PASS** (both at default parameters and with `-chparam credit_initial_p 4 -chparam credit_max_val_p 8`); `read_slang` **PASS**.

### 3.9 ITCH 5.0 Parser (`aayushpaudel1/itch-fpga`): `parser_top` (and `itch_parser`)
*(Detailed handshake & Yosys analysis in Section 5 below.)*
- **Recommended Top Module:** `parser_top` (`rtl/parser_top.sv`, 81 lines), which wraps the full MoldUDP64 framing + ITCH 5.0 parser front-end (`itch_top` ties `.cmd_ready(1'b1)` and is therefore backpressure-free internally).
- **Files for `parser_top`:**
  - `rtl/itch_pkg.sv` (54 lines)
  - `rtl/moldudp64_rx.sv` (181 lines)
  - `rtl/itch_parser.sv` (135 lines)
  - `rtl/parser_top.sv` (81 lines)
  - *(Note: `itch_parser` standalone needs only `rtl/itch_pkg.sv` + `rtl/itch_parser.sv`.)*
- **License:** MIT (`LICENSE`).
- **Parameters & Legal Ranges:** None (non-parameterized; byte-wide `8`-bit `s_tdata` input and fixed ITCH 5.0 command output fields).
- **Exact Ports (`parser_top`):**
  - Clock/Reset: `input logic clk`, `input logic rst`
  - Input (AXI-S byte stream): `input logic s_tvalid`, `output logic s_tready`, `input logic [7:0] s_tdata`, `input logic s_tlast`
  - Output (valid/ready decoded book command): `output logic cmd_valid`, `input logic cmd_ready`, `output logic [2:0] cmd_op`, `output logic [15:0] cmd_locate`, `output logic [63:0] cmd_ref`, `output logic [63:0] cmd_new_ref`, `output logic cmd_buy`, `output logic [31:0] cmd_price`, `output logic [31:0] cmd_shares`, `output logic [63:0] cmd_seq`
  - Status/Counters: `output logic rx_heartbeat`, `output logic rx_end_session`, `output logic rx_gap_flag`, `output logic [63:0] rx_expect_seq`, `output logic [31:0] rx_gap_count`, `output logic [31:0] rx_stale_count`, `output logic [31:0] rx_malformed_count`, `output logic [15:0] rx_heartbeat_count`, `output logic [31:0] p_cmd_count`, `output logic [31:0] p_skipped_count`, `output logic [31:0] p_malformed_count`
- **Yosys 0.72:**
  - Native `read_verilog -sv`: **FAIL** at `rtl/itch_pkg.sv:27` (`ERROR: syntax error, unexpected TOK_CONSTVAL` on `"S": return 8'd12;`). (`moldudp64_rx.sv` alone passes `read_verilog -sv`.)
  - Bundled `yosys -m slang` (`read_slang`): **PASS** for both `parser_top` and `itch_parser`.

---

## 4. BaseJump STL Credit-Flow Analysis (Requirement 3)

We surveyed all credit-related modules in `C:\dev\scratch\rtl\basejump_stl` (`bsg_async/bsg_async_credit_counter.sv`, `bsg_misc/bsg_counter_up_down.sv`, `bsg_misc/bsg_counter_up_down_variable.sv`, `bsg_dataflow/bsg_ready_to_credit_flow_converter.sv`, `bsg_dataflow/bsg_fifo_1r1w_small_credit_on_input.sv`, `bsg_dataflow/bsg_credit_to_token.sv`, `bsg_dataflow/bsg_flow_counter.sv`):

1. **`bsg_async_credit_counter` (`bsg_async/bsg_async_credit_counter.sv`)** — **Excluded** as requested: dual-clock CDC (`w_clk_i` / `r_clk_i`) with gray-code pointer synchronizers (`bsg_async_ptr_gray`, `bsg_launch_sync_sync`).
2. **`bsg_ready_to_credit_flow_converter` (`bsg_dataflow/bsg_ready_to_credit_flow_converter.sv`)** — **Best single-clock credit block**:
   - Converts upstream valid/ready (`v_i`, `ready_and_o`) to downstream valid/credit (`v_o`, `credit_i`) in a single clock domain (`clk_i`, `reset_i`).
   - Maintains credit balance `credit_cnt` via `bsg_counter_up_down_variable` (`init_val_p = credit_initial_p`, `max_val_p = credit_max_val_p`, `max_step_p = decimation_p`), asserting `ready_and_o = (credit_cnt != 0)` and `v_o = v_i & ready_and_o`, decrementing by 1 on `v_o` and incrementing by `decimation_p` on `credit_i`.
   - Cleanest possible alignment with `StreamLib/Spec/Chan.lean` and the credit-safety contract ("outstanding credits never exceed buffer depth"), **and** passes Yosys 0.72 native `read_verilog -sv` directly.
   - **Exact files:** `bsg_dataflow/bsg_ready_to_credit_flow_converter.sv`, `bsg_misc/bsg_counter_up_down_variable.sv`, include `bsg_misc/bsg_defines.sv`.
3. **`bsg_fifo_1r1w_small_credit_on_input` (`bsg_dataflow/bsg_fifo_1r1w_small_credit_on_input.sv`)** — **Complementary receiver-side credit FIFO** (can be paired with `bsg_ready_to_credit_flow_converter` if testing an end-to-end credit-controlled link):
   - Buffers incoming `data_i`/`v_i` into a `bsg_fifo_1r1w_small` (`ready_THEN_valid_p = 1`) and returns registered `credit_o <= yumi_i` on dequeue.
   - **Exact files (with `harden_p=0`, `els_p>2`):** `bsg_dataflow/bsg_fifo_1r1w_small_credit_on_input.sv`, `bsg_dataflow/bsg_fifo_1r1w_small.sv`, `bsg_dataflow/bsg_fifo_1r1w_small_unhardened.sv`, `bsg_dataflow/bsg_two_fifo.sv`, `bsg_dataflow/bsg_fifo_tracker.sv`, `bsg_misc/bsg_circular_ptr.sv`, `bsg_mem/bsg_mem_1r1w.sv`, `bsg_mem/bsg_mem_1r1w_synth.sv`, include `bsg_misc/bsg_defines.sv`.
   - Fails native `read_verilog -sv` at `bsg_circular_ptr.sv:35`, passes `yosys -m slang`.
4. **`bsg_counter_up_down` / `bsg_credit_to_token`** — Low-level building blocks without valid/ready handshakes (`up_i`/`down_i`/`count_o` and `credit_i`/`ready_i`/`token_o`).

---

## 5. ITCH 5.0 Parser Analysis (Requirement 4)

Inspecting `C:\dev\scratch\rtl\itch-fpga\rtl\`:
- **Architecture (`README.md`):** `moldudp64_rx -> itch_parser -> cmd_fifo -> order_book`.
- **Three candidate top levels:**
  1. **`parser_top` (`rtl/parser_top.sv`):** Instantiates `moldudp64_rx` + `itch_parser` and flattens `book_cmd_t` onto scalar/vector output ports. This is explicitly documented in `parser_top.sv` lines 1–2 as *"the layer-1 harness top, and the front half of itch_top"*.
     - **Input handshake:** Valid/ready (`s_tvalid`, `s_tready`, `s_tdata[7:0]`, `s_tlast`). Note `moldudp64_rx.sv` line 57: `assign s_tready = (state == MSG && emit_r) ? m_tready : 1'b1;` — standard valid/ready (independent of `s_tvalid`, propagates downstream `m_tready` during message payload emission).
     - **Output handshake:** Valid/ready (`cmd_valid`, `cmd_ready`, plus `cmd_*`). Note `itch_parser.sv` line 47: `assign s_tready = !(cmd_valid && !cmd_ready);` — holds off new input bytes while an unconsumed decoded command sits at the output until `cmd_ready` is asserted.
  2. **`itch_parser` (`rtl/itch_parser.sv`):** Just the ITCH 5.0 byte-stream-to-command parser (without MoldUDP64 UDP framing).
     - **Input handshake:** `s_tvalid` / `s_tready` (`s_tdata[7:0]`, `s_tlast`, `s_abort`, `s_seq[63:0]`).
     - **Output handshake:** `cmd_valid` / `cmd_ready` with packed struct `book_cmd_t cmd`.
  3. **`itch_top` (`rtl/itch_top.sv`):** Full feed handler + order book. **Not suitable as a valid/ready output block** because line 71 hard-wires `.cmd_ready(1'b1)` into `book_top` (`cmd_fifo` drops commands when full rather than backpressuring).
- **Verdict:** **`parser_top`** is the clean top module (full valid/ready on both input and output, zero packed-struct ports). Note for WP2/G1: native `read_verilog -sv` fails on `itch_pkg.sv:27` (`"S"` string literal in `case`), whereas `yosys -m slang` (`read_slang`) elaborates both `parser_top` and `itch_parser` cleanly.

---

## 6. Remaining Pool & Alternate Blocks (Verified Details)

### 6.1 BaseJump STL Alternates (`bespoke-silicon-group/basejump_stl`, `SHL-0.51`)

1. **`bsg_two_fifo`**
   - **Files:** `bsg_dataflow/bsg_two_fifo.sv` (147 lines), `bsg_mem/bsg_mem_1r1w.sv` (59 lines), `bsg_mem/bsg_mem_1r1w_synth.sv` (59 lines), include `bsg_misc/bsg_defines.sv`.
   - **Parameters:** `width_p` (`BSG_INV_PARAM`, $\ge 1$), `verbose_p = 0`, `allow_enq_deq_on_full_p = 0`, `ready_THEN_valid_p = allow_enq_deq_on_full_p`.
   - **Ports:** `clk_i`, `reset_i`, `ready_param_o`, `data_i[width_p-1:0]`, `v_i`, `v_o`, `data_o[width_p-1:0]`, `yumi_i`. *(Note: port name is `ready_param_o`, not `ready_o`.)*
   - **Yosys 0.72:** `read_verilog -sv` hangs at default `"inv"` width; passes with `-defer ... -chparam width_p 8` and with `read_slang`.

2. **`bsg_fifo_1r1w_small`** *(Note: file extension is `.sv`, correcting T-002's `.v`)*
   - **Files:** `bsg_dataflow/bsg_fifo_1r1w_small.sv` (67 lines), `bsg_dataflow/bsg_fifo_1r1w_small_unhardened.sv` (115 lines), `bsg_dataflow/bsg_two_fifo.sv` (147 lines), `bsg_dataflow/bsg_fifo_tracker.sv` (100 lines), `bsg_misc/bsg_circular_ptr.sv` (90 lines), `bsg_mem/bsg_mem_1r1w.sv` (59 lines), `bsg_mem/bsg_mem_1r1w_synth.sv` (59 lines), include `bsg_misc/bsg_defines.sv`. *(If `harden_p = 1`, additionally `bsg_dataflow/bsg_fifo_1r1w_small_hardened.sv`, `bsg_mem/bsg_mem_1r1w_sync.sv`, `bsg_mem/bsg_mem_1r1w_sync_synth.sv`, `bsg_misc/bsg_dff.sv`, `bsg_misc/bsg_dff_en.sv`, `bsg_misc/bsg_dff_en_bypass.sv`, `bsg_misc/bsg_dff_reset_set_clear.sv`.)*
   - **Parameters:** `width_p` (`BSG_INV_PARAM`, $\ge 1$), `els_p` (`BSG_INV_PARAM`, $\ge 2$), `harden_p = 0` (`0` or `1`), `ready_THEN_valid_p = 0` (`0` or `1`).
   - **Ports:** `clk_i`, `reset_i`, `v_i`, `ready_param_o`, `data_i[width_p-1:0]`, `v_o`, `data_o[width_p-1:0]`, `yumi_i`.
   - **Yosys 0.72:** `read_verilog -sv` **FAIL** (`bsg_circular_ptr.sv:35`); `read_slang` **PASS**.

3. **`bsg_round_robin_arb`** *(and newer preferred `bsg_arb_round_robin`)*
   - **Files (`bsg_round_robin_arb`):** `bsg_misc/bsg_round_robin_arb.sv` (5935 lines), include `bsg_misc/bsg_defines.sv`. *(Note comments line 2 recommend `bsg_misc/bsg_arb_round_robin.sv` + `bsg_misc/bsg_scan.sv`.)*
   - **Parameters (`bsg_round_robin_arb`):** `inputs_p` (`BSG_INV_PARAM`, legal range **$1 \le \text{inputs\_p} \le 24$** enforced by `initial assert`), `lg_inputs_p = `BSG_SAFE_CLOG2(inputs_p)``, `reset_on_sr_p = 1'b0`, `hold_on_sr_p = 1'b0`, `hold_on_valid_p = 1'b0`.
   - **Ports (`bsg_round_robin_arb`):** `clk_i`, `reset_i`, `grants_en_i`, `reqs_i[inputs_p-1:0]`, `grants_o[inputs_p-1:0]`, `sel_one_hot_o[inputs_p-1:0]`, `v_o`, `tag_o[lg_inputs_p-1:0]`, `yumi_i`.
   - **Yosys 0.72:** `bsg_round_robin_arb` **PASS** on both `read_verilog -sv` and `read_slang` (`bsg_arb_round_robin` fails `read_verilog -sv` at `bsg_scan.sv:69`, passes `read_slang`).

4. **`bsg_async_credit_counter`**
   - **Files:** `bsg_async/bsg_async_credit_counter.sv` (172 lines), `bsg_async/bsg_async_ptr_gray.sv` (164 lines), `bsg_async/bsg_launch_sync_sync.sv` (352 lines), include `bsg_misc/bsg_defines.sv` *(plus `bsg_misc/bsg_gray_to_binary.sv` when `BSG_HIDE_FROM_SYNTHESIS` is not defined)*.
   - **Parameters:** `max_tokens_p` (`BSG_INV_PARAM`, $\ge 1$), `lg_credit_to_token_decimation_p` (`BSG_INV_PARAM`, $\ge 0$), `count_negedge_p = 0`, `extra_margin_p = 0`, `check_excess_credits_p = 1`, `start_full_p = 1` *(note: T-002 wrote `start_with_credits_p`; actual parameter name is `start_full_p`)*, `use_async_w_reset_p = 0`.
   - **Ports:** `w_clk_i`, `w_inc_token_i`, `w_reset_i`, `r_clk_i`, `r_reset_i`, `r_dec_credit_i`, `r_infinite_credits_i`, `r_credits_avail_o`.
   - **Yosys 0.72:** `read_verilog -sv` **FAIL** (`bsg_launch_sync_sync.sv:279`); `read_slang` **PASS**.

5. **`bsg_counter_up_down`** (standalone counter) & **`bsg_credit_to_token`** & **`bsg_flow_counter`** & **`bsg_fifo_1r1w_small_credit_on_input`**
   - **`bsg_counter_up_down`**: `bsg_misc/bsg_counter_up_down.sv` (71 lines) + `bsg_defines.sv`. Params: `max_val_p`, `init_val_p`, `max_step_p` (`BSG_INV_PARAM`), `step_width_lp`, `ptr_width_lp`. Ports: `clk_i`, `reset_i`, `up_i[step_width_lp-1:0]`, `down_i[step_width_lp-1:0]`, `count_o[ptr_width_lp-1:0]`. Yosys `read_verilog -sv`: **PASS**.
   - **`bsg_credit_to_token`**: `bsg_dataflow/bsg_credit_to_token.sv` (56 lines) + `bsg_misc/bsg_counter_up_down_variable.sv` + `bsg_defines.sv`. Params: `decimation_p`, `max_val_p` (`BSG_INV_PARAM`). Ports: `clk_i`, `reset_i`, `credit_i`, `ready_i`, `token_o`. Yosys `read_verilog -sv`: **PASS** (with `-DYOSYS -DSYNTHESIS`).
   - **`bsg_fifo_1r1w_small_credit_on_input`**: Params: `width_p`, `els_p` (`BSG_INV_PARAM`), `harden_p = 0`. Ports: `clk_i`, `reset_i`, `data_i[width_p-1:0]`, `v_i`, `credit_o`, `v_o`, `data_o[width_p-1:0]`, `yumi_i`. Yosys `read_verilog -sv`: **FAIL**; `read_slang`: **PASS**.

### 6.2 OpenTitan Primitives (`lowRISC/opentitan`, `Apache-2.0`)

1. **`prim_fifo_sync`**
   - **Files (for default `Secure = 0`):**
     - `hw/ip/prim/rtl/prim_util_pkg.sv` (97 lines)
     - `hw/ip/prim/rtl/prim_fifo_sync_cnt.sv` (149 lines)
     - `hw/ip/prim/rtl/prim_fifo_sync.sv` (242 lines)
     - Includes (all in `hw/ip/prim/rtl/`): `prim_assert.sv`, `prim_fifo_assert.svh`, `prim_assert_yosys_macros.svh` (or `_dummy_` / `_standard_`), `prim_assert_sec_cm.svh`, `prim_flop_macros.sv`.
     - *(Note: `Secure = 1` additionally requires `prim_count_pkg.sv`, `prim_count.sv`, and `prim_flop` which lives outside `hw/ip/prim/rtl/`.)*
   - **Parameters & Legal Ranges:**
     - `Width = 16` (`int unsigned`, $\ge 1$)
     - `Pass = 1'b1` (`bit`, `0` or `1`; if `Depth == 0`, `ASSERT_INIT` requires `Pass == 1`)
     - `Depth = 4` (`int unsigned`, $\ge 0$: `0` = combinational passthrough, `1` = singleton, $\ge 2$ = circular buffer)
     - `OutputZeroIfEmpty = 1'b1` (`bit`), `NeverClears = 1'b0` (`bit`), `Secure = 1'b0` (`bit`)
   - **Exact Ports:** `clk_i`, `rst_ni` (active-low async reset), `clr_i`, `wvalid_i`, `wready_o`, `wdata_i[Width-1:0]`, `rvalid_o`, `rready_i`, `rdata_o[Width-1:0]`, `full_o`, `depth_o[DepthW-1:0]`, `err_o`.
   - **Yosys 0.72:** `read_verilog -sv` **FAIL** (`prim_util_pkg.sv:44`); `read_slang -DYOSYS` **PASS**.

2. **`prim_arbiter_tree`**
   - **Files:** `hw/ip/prim/rtl/prim_arbiter_tree.sv` (291 lines); includes in `hw/ip/prim/rtl/`: `prim_assert.sv`, `prim_assert_yosys_macros.svh`, `prim_assert_sec_cm.svh`, `prim_flop_macros.sv`.
   - **Parameters & Legal Ranges:** `N = 8` (`int`, `N > 0` enforced by `ASSERT_INIT`), `DW = 32` (`int`, $\ge 1$), `EnDataPort = 1` (`bit`, `0` or `1`), `IdxW = $clog2(N)`.
   - **Exact Ports:** `clk_i`, `rst_ni`, `req_chk_i`, `req_i[N-1:0]`, `data_i[DW-1:0] [N]` (unpacked array), `gnt_o[N-1:0]`, `idx_o[IdxW-1:0]`, `valid_o`, `data_o[DW-1:0]`, `ready_i`.
   - **Yosys 0.72:** `read_verilog -sv` **FAIL** (`prim_arbiter_tree.sv:51`); `read_slang -DYOSYS` **PASS**.

### 6.3 PULP Platform `common_cells` (`pulp-platform/common_cells`, `SHL-0.51`)

1. **`cc_spill_register`**
   - **Files:** `src/cc_spill_register.sv` (48 lines), `src/cc_spill_register_flushable.sv` (85 lines); includes `include/common_cells/assertions.svh`, `include/common_cells/registers.svh`.
   - **Parameters & Legal Ranges:** `type data_t = logic` (SV packed/logic type), `bit Bypass = 1'b0` (`0` or `1`).
   - **Exact Ports:** `clk_i`, `rst_ni` (active-low async reset), `clr_i`, `valid_i`, `ready_o`, `data_i` (`data_t`), `valid_o`, `ready_i`, `data_o` (`data_t`).
   - **Yosys 0.72:** `read_verilog -sv` **FAIL**; `read_slang` **PASS**.

2. **`cc_stream_fifo`**
   - **Files:** `src/cc_pkg.sv` (157 lines), `src/cc_fifo.sv` (138 lines), `src/cc_stream_fifo.sv` (69 lines); includes `include/common_cells/assertions.svh`, `include/common_cells/registers.svh`.
   - **Parameters & Legal Ranges:** `bit FallThrough = 1'b0` (`0` or `1`), `int unsigned DataWidth = 32` ($\ge 1$ for default `data_t`), `int unsigned Depth = 8` (`Depth > 0` asserted in `cc_fifo.sv:129` though `gen_pass_through` exists for `Depth == 0`; arbitrary positive integer up to `2**32`), `type data_t = logic [DataWidth-1:0]`.
   - **Exact Ports:** `clk_i`, `rst_ni`, `clr_i`, `flush_i`, `usage_o[UsageWidth-1:0]`, `data_i` (`data_t`), `valid_i`, `ready_o`, `data_o` (`data_t`), `valid_o`, `ready_i`.
   - **Yosys 0.72:** `read_verilog -sv` **FAIL**; `read_slang` **PASS**.

3. **`cc_rr_arb_tree`** *(evaluated alternate)*
   - **Files:** `src/cc_pkg.sv` (157 lines), `src/cc_lzc.sv` (103 lines), `src/cc_rr_arb_tree.sv` (295 lines); includes `include/common_cells/assertions.svh`, `include/common_cells/registers.svh`.
   - **Parameters & Legal Ranges:** `NumIn = 64` ($\ge 1$, `ASSERT_INIT(numin_0, NumIn)`), `DataWidth = 32`, `type data_t = logic [DataWidth-1:0]`, `ExtPrio = 1'b0`, `AxiVldRdy = 1'b0`, `LockIn = 1'b0` (`!(LockIn && ExtPrio)` asserted), `FairArb = 1'b1`.
   - **Exact Ports:** `clk_i`, `rst_ni`, `clr_i`, `rr_i` (`idx_t`), `req_i[NumIn-1:0]`, `gnt_o[NumIn-1:0]`, `data_i[NumIn-1:0]` (`data_t`), `req_o`, `gnt_i`, `data_o` (`data_t`), `idx_o` (`idx_t`).
   - **Yosys 0.72:** `read_verilog -sv` **FAIL**; `read_slang` **PASS**.

4. **`cc_credit_counter`** *(evaluated alternate)*
   - **Files:** `src/cc_credit_counter.sv` (57 lines); includes `include/common_cells/assertions.svh`, `include/common_cells/registers.svh`.
   - **Parameters & Legal Ranges:** `NumCredits = 0` ($\ge 1$ recommended; `$clog2(NumCredits)`), `InitCreditEmpty = 1'b0`.
   - **Exact Ports:** `clk_i`, `rst_ni`, `clr_i`, `credit_o` (`credit_cnt_t`), `credit_give_i`, `credit_take_i`, `credit_left_o`, `credit_crit_o`, `credit_full_o`.
   - **Yosys 0.72:** `read_verilog -sv` **FAIL**; `read_slang` **PASS**.
