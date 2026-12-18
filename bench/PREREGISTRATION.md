# Benchmark Pre-Registration

> **Status: FROZEN on 2026-12-17**, approved by the student, before any Lean proof work on these blocks. The commit
> that adds this file is the timestamp of record. Prepared from Antigravity's T-002 and T-008 verification reports
> and reviewed by the orchestrator.
> **Rule (`research/RESEARCH_PLAN.md` §3.3):** This list and its criteria are frozen **before** any Lean proof work on these blocks begins, so benchmarks cannot be cherry-picked after seeing which proofs are easy. Any post-freeze addition, removal, or substitution must be recorded as a pre-registration deviation in the paper (§6.4).

---

## 1. Selection Criteria (`research/RESEARCH_PLAN.md` §3.3)

Every benchmark block satisfies all six pre-registered criteria:

1. **Third-party code:** Authored outside this project in an established public repository.
2. **Valid/ready (or credit) streaming interfaces:** Uses standard valid/ready handshaking (`tvalid`/`tready`, `i_valid`/`o_ready`, `v_i`/`ready_and_o`, or `s_tvalid`/`s_tready` + `cmd_valid`/`cmd_ready`) compatible with `StreamLib/Spec/Chan.lean`.
3. **Parameterized:** Parameterized over data width, FIFO depth, stage count, port count, or credit capacity (with the exception of the fixed-format ITCH 5.0 parser case study, per §6.1).
4. **Permissive open license allowing redistribution:** MIT, Apache-2.0, or Solderpad Hardware License v0.51 (`SHL-0.51`); no `CC BY-NC` or strongly reciprocal copyleft licenses.
5. **Used in other projects / established reference:** established public RTL libraries, per their upstream documentation: `verilog-axis` (widely reused AXI-Stream library), `wb2axip` (ZipCPU's formally checked AXI reference cores), `basejump_stl` (BSG standard library), `itch-fpga` (README reports checking against a C++ golden model). These usage claims come from upstream documentation and were not independently verified.
6. **Inside the translator's subset:** Elaborated cleanly by Yosys 0.72 (`read_verilog -sv` for blocks 1–8; `yosys -m slang` `read_slang` bundled in OSS CAD Suite 2026-12-17 for block 9 `parser_top`).

---

## 2. Pinned Upstream Repositories

| Alias | Repository URL | Pinned Commit Hash | Commit Date | License | License File Location |
|---|---|---|---|---|---|
| `wb2axip` | `https://github.com/ZipCPU/wb2axip` | `2e8d3bc2d26ddc33d1881022a2a2b9d3f0c16b9b` | 2026-06-02 | Apache-2.0 | `README.md` (§Licensing) + `rtl/skidbuffer.v` header |
| `verilog-axis` | `https://github.com/alexforencich/verilog-axis` | `48ff7a7e2ef782cf778d47910cf85835c64b1bce` | 2025-02-27 | MIT | `COPYING` |
| `basejump_stl` | `https://github.com/bespoke-silicon-group/basejump_stl` | `c398e4394d52d8988ea1affd458c552452e78129` | 2026-12-17 | SHL-0.51 | `LICENSE` |
| `itch-fpga` | `https://github.com/aayushpaudel1/itch-fpga` | `b38c51633eb610492da9109d61fb1a969851baff` | 2026-08-18 | MIT | `LICENSE` |

*(Note: `alexforencich/verilog-axis` was officially deprecated on 2025-02-27 in favor of `fpganinja/taxi`, which uses `CERN-OHL-S 2.0` and SV interfaces; per criteria 4 and 6, we pin the final MIT Verilog-2001 commit of `verilog-axis`.)*

---

## 3. Pre-Registered Benchmark Suite (9 Blocks)

Target count from `research/RESEARCH_PLAN.md` §3.3: **6–10 blocks**, covering every contract family in §3.1 and §6.1.

| # | Block (`top`) | Repo | Exact RTL Files (Relative to Repo Root) | Contract Family / Role | Key Parameters Under Study | Yosys 0.72 Frontend |
|---|---|---|---|---|---|---|
| 1 | `skidbuffer` | `wb2axip` | `rtl/skidbuffer.v` *(baseline SBY: `bench/formal/skidbuffer.sby`)* | Safety + 1-cycle stall-relative latency (skid buffer); SymbiYosys baseline (RQ2/RQ5) | `DW`, `OPT_OUTREG`, `OPT_LOWPOWER`, `OPT_PASSTHROUGH=0` | `read_verilog -sv` |
| 2 | `axis_register` | `verilog-axis` | `rtl/axis_register.v` | Safety + 0/1-cycle latency across `REG_TYPE` 0, 1, 2 | `DATA_WIDTH`, `REG_TYPE` (0, 1, 2), AXI-S sideband enables | `read_verilog -sv` |
| 3 | `axis_pipeline_register` | `verilog-axis` | `rtl/axis_pipeline_register.v`, `rtl/axis_register.v` | Carloni-style LID composition + `LENGTH`-stage latency sweep (`1..32`, RQ2) | `DATA_WIDTH`, `REG_TYPE`, `LENGTH` | `read_verilog -sv` |
| 4 | `axis_srl_fifo` | `verilog-axis` | `rtl/axis_srl_fifo.v` | Parametric `DEPTH` shift-register FIFO safety & latency | `DATA_WIDTH`, `DEPTH` | `read_verilog -sv` |
| 5 | `axis_fifo` | `verilog-axis` | `rtl/axis_fifo.v` | Parametric `DEPTH` circular-buffer FIFO (`depth = 2..1024`, RQ2 sweep) | `DEPTH`, `DATA_WIDTH`, `RAM_PIPELINE`, `OUTPUT_FIFO_ENABLE`, `FRAME_FIFO` | `read_verilog -sv` |
| 6 | `axis_arb_mux` | `verilog-axis` | `rtl/axis_arb_mux.v`, `rtl/arbiter.v`, `rtl/priority_encoder.v` | `S_COUNT`-port round-robin arbiter bounded wait (`ARB_TYPE_ROUND_ROBIN=1`) | `S_COUNT`, `DATA_WIDTH`, `ARB_TYPE_ROUND_ROBIN=1`, `ARB_LSB_HIGH_PRIORITY` | `read_verilog -sv` |
| 7 | `axis_adapter` | `verilog-axis` | `rtl/axis_adapter.v` | Width converter safety + upsize/downsize/bypass latency (§6.1) | `S_DATA_WIDTH`, `M_DATA_WIDTH`, `S_KEEP_*`, `M_KEEP_*` | `read_verilog -sv` |
| 8 | `bsg_ready_to_credit_flow_converter` | `basejump_stl` | `bsg_dataflow/bsg_ready_to_credit_flow_converter.sv`, `bsg_misc/bsg_counter_up_down_variable.sv`, `bsg_misc/bsg_defines.sv` | Single-clock credit-link safety (§3.1 / §6.1) | `credit_initial_p`, `credit_max_val_p`, `decimation_p` | `read_verilog -sv -I bsg_misc` |
| 9 | `parser_top` | `itch-fpga` | `rtl/itch_pkg.sv`, `rtl/moldudp64_rx.sv`, `rtl/itch_parser.sv`, `rtl/parser_top.sv` | HFT ITCH 5.0 + MoldUDP64 valid/ready parser case study (§6.1) | Fixed ITCH 5.0 byte-stream & `book_cmd_t` ports | `yosys -m slang` (`read_slang`) |

---

## 4. Pre-Registered Notes & Scope Boundaries

1. **Front ends (gate G1, decided in `orchestration/DECISIONS/ADR-001-translator-option-A.md`):** blocks 1–8 are read with Yosys 0.72 native `read_verilog -sv`. Block 9 (`parser_top`) uses SystemVerilog features (`itch_pkg.sv`) that native `read_verilog` rejects, so it is read with the `yosys-slang` plugin bundled in OSS CAD Suite 2026-12-17 (`read_slang`). Both produce the same Yosys JSON netlist.
2. **BaseJump credit scope:** `bsg_ready_to_credit_flow_converter` is the single-clock sender-side credit flow block (`v_i`/`ready_and_o` to `v_o`/`credit_i`). The pre-registered credit evaluation is this block alone. Pairing it with a receiver (for example `bsg_fifo_1r1w_small_credit_on_input`) for an end-to-end credit link would be an addition under section 5. `bsg_async_credit_counter` is excluded because it is dual-clock (clock-domain crossing), outside the single-clock model.
3. **Backup pool (verified candidates not in the primary 9):** listed for transparency. Using any of them as a substitute counts as a deviation under section 5.
   - `lowRISC/opentitan` (`3f96cde9ef13d11a8bb1bd12710461d41b905172`, Apache-2.0): `prim_fifo_sync`, `prim_arbiter_tree` (both pass `read_slang -DYOSYS`).
   - `pulp-platform/common_cells` (`7bc4cf929b4140a340bc485cd39cb821e8fac9ed`, SHL-0.51): `cc_spill_register`, `cc_stream_fifo`, `cc_rr_arb_tree`, `cc_credit_counter` (all pass `read_slang`).
   - `basejump_stl`: `bsg_two_fifo`, `bsg_fifo_1r1w_small`, `bsg_round_robin_arb`.

---

## 5. Deviation Policy

1. Every block in section 3 is evaluated and reported in the paper, including partial results and failures.
2. Any change after the freeze (dropping a block, substituting a block, changing a pinned commit, changing the
   parameter points under study, or adding a block) is logged in `bench/DEVIATIONS.md` with the date, the change, and
   the reason, and the paper reports every entry.
3. Adding blocks is allowed and expected to be reported as additions. Dropping a block because its proof is hard is
   reported as a failure to prove, not removed silently.
4. Upstream RTL is used read-only at the pinned commits. Any local patch (for example, a lowering step a front end
   needs) is kept as a separate, documented diff and logged in `bench/DEVIATIONS.md`.
