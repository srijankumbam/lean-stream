# Model-Checking Baseline Harness (WP6 / RQ2)

This directory contains the SymbiYosys (`sby`) formal property wrappers and resumable sweep runner used to evaluate model checkers (k-induction and IC3/PDR) on the exact streaming contracts formalized in `StreamLib/Spec/` (spec v3, signed off at G2 in `orchestration/DECISIONS/ADR-002-G2-spec-signoff.md`): `Chan.lean`, `Stage.lean`, `Contracts.lean`, `Arbiter.lean`, `BeatMap.lean`, and `Credit.lean`.

## Directory Layout

- `wrappers/`: Self-contained SystemVerilog property wrappers (`*_prop.sv`), one per block, with all properties and contract mappings in one place.
- `invariants/`: Separate hand-written strengthening invariant modules (`*_inv.sv`) for `smtbmc` k-induction and the T-014 recorded metrics snapshot (`invariant_metrics.json`), kept isolated from `wrappers/` so unstrengthened runs remain reproducible.
- `sweep.py`: Config-driven, resumable sweep runner over `(block, parameter_point, property, engine)`.
- `run_strengthened.py`: Strengthened k-induction runner that binds `invariants/*_inv.sv` via Yosys `flatten; [memory_map;] connect -set`, writes `<job_id>__strengthened.json` into `--results-dir`, and writes `invariant_metrics.json` into the sibling directory `<results-dir>_metrics/` (or `--metrics-out`), never into `--results-dir` itself, whose `*.json` files are read as job records with an overwrite guard (`--overwrite-metrics` required to replace an existing file). It never writes unconditionally into `baseline/invariants/` and never overwrites T-011 results.
- `run_scaling.py`: Parameter-scaling probe runner (T-022 / V-002 T14-2) that runs the unchanged parametric `*_inv.sv` files at FIFO `DEPTH=16, 32` and pipeline `LENGTH=8` and writes new files into `eval/results/baseline/scaling_t022/` (leaving T-011/T-014 files and `sweep.py --summary` untouched).
- `runs/`: Ignored scratch directory for generated `.sby` files and temporary SBY workdirs (cleaned after each job unless `--keep-runs` is passed).

Results are written per job as JSON files under `eval/results/baseline/`.

---

## Mapping to `StreamLib/Spec/` Contracts (v3 / ADR-002)

For `skidbuffer`, `axis_register`, `axis_pipeline_register`, `axis_srl_fifo`, `axis_fifo`, `axis_arb_mux`, and `axis_adapter`, every wrapper instantiates the unmodified third-party RTL at its pinned commit with reset held low from cycle 0 (`rst = 1'b0`), matching `StreamLib.Stage.init` / `ArbStage.init`. For `bsg_ready_to_credit_flow_converter` and `parser_top` (whose internal registers initialize synchronously on reset rather than via inline `reg = 0` initializers), the wrapper pulses synchronous reset high for cycle 0 (`rst_r = 1'b1`) and releases it at cycle 1 (`rst_r = 1'b0`), gating all assumptions and assertions on `!rst_r` so cycle 1+ starts in `init`.

| Wrapper Construct | `StreamLib/Spec/` Definition | Encoding Details |
|---|---|---|
| `prev_in_stall` / `assume(...)` | `Chan.SourceStable` / `Stage.Admissible` / `ArbStage.Admissible` / `CreditSender.Admissible` | If `in_valid && !in_ready` at cycle `t`, assumes `in_valid` stays `1` and payload (`tdata`, `tkeep`, `tlast`) stays constant at cycle `t + 1`. |
| `PROP_SAFETY` (1:1 buffers) | `Stage.Refines s id` & `Stage.Capacity C` | Tracks bounded occupancy `occ ∈ [0, C]` (`0 <= occ_next <= C`, no underflow/spurious output) plus a Wolper-style data-independence `$anyconst magic_val` marker transferred at most once to check exact FIFO ordering, data integrity, no drop, no duplication, and no reordering. |
| `PROP_OUT_STABLE` | `Stage.OutStable` / `ArbStage.OutStable` | Asserts `Chan.SourceStable` on the output channel (`out_valid && !out_ready` at `t` implies `out_valid` and stable output payload at `t + 1`). |
| `PROP_LATENCY` | `Stage.LatencyBound s L` / `Stage.LatencyBoundMap s N L` | Closed-window stall-relative latency bound: `tIn + L + out.stalls tIn (T + 1) ≤ T → k < out.count (T + 1)` (or `CompletesAt N j tIn` for `axis_adapter`). While the tracked item has not exited at or before cycle `T`, non-output-stall cycles in `[tIn, T]` never exceed `L`. Counter `lat_cnt` is bounded (`0..L`). |
| `PROP_ACCEPT` | `Stage.AcceptBound s A` | Closed-window stall-relative acceptance bound: `t + A + out.stalls t (T + 1) ≤ T → in.count t < in.count (T + 1)`. Whenever `in_stall` holds at `T`, asserts that non-output-stall cycles `acc_cnt` since the current offer began do not exceed `A`. Bounded (`0..A`). |
| `PROP_SAFETY` (`axis_arb_mux`) | `ArbStage.RefinesMerge` & `ArbStage.Capacity` | Stated under plain `ArbStage.Admissible` (no packet assumptions). Tracks total occupancy in `[0, S_COUNT + 2]`, no spurious output, per-port ordering (`magic_a` before `magic_b` on `magic_port`), `tlast` preservation, and packet atomicity (`magic_c` from another port cannot exit strictly between `magic_a` and `magic_b` of the same packet). |
| `PROP_BOUNDED_WAIT` (`axis_arb_mux`) | `ArbStage.BoundedWait` under `PacketAdmissible` | Assumes ADR-002 (a) source discipline (`isLast := tlast`, `Chan.MaxPacket`, `Chan.PacketContinuous` with `MAX_PKT`, `GAP`), and asserts per-port closed-window wait `wait_cnt[i] + !out_stall <= WAIT_BOUND`. |
| `PROP_SAFETY` / `PROP_LATENCY` (`axis_adapter`) | `Stage.Refines`, `Stage.CapacityMap`, `Stage.LatencyBoundMap` | Covers `bypass` (1:1), `upsize` (`SEG_COUNT` input beats or early `tlast` determine 1 output word; `BeatMap.ofSpec`), and `downsize` (1 input word determines `1..SEG_COUNT` output beats per `s_axis_tkeep`). |
| `PROP_CREDIT_SAFE` (`bsg_ready_to_credit_flow_converter`) | `CreditSender.CreditSafe` & `CreditSender.PassThrough` | No honesty assumption on `credit_i`: tracks saturating credit balance (`sat_bal >= credit_cnt`, 1-inductive even if counter wraps) to check `out.count (t + 1) <= C0 + d * credit.count t` and `v_o == (v_i && ready_and_o)`. |
| `PROP_CREDIT_LIVE` (`bsg_ready_to_credit_flow_converter`) | `CreditSender.CreditLive` under `CreditSender.CreditBounded` | Assumes honest credit return (`C0 + d * credit.count t <= Cmax + out.count t`) and asserts immediate acceptance whenever `v_i` is high and a credit is available. |
| `PROP_SAFETY` (`parser_top`) | `Stage.NoSpurious`, `Stage.CapacityMap`, `Stage.Refines` | Checks no spurious output before input bytes arrive, decoded command count conservation (`p_cmd_count - out_cmd_count == cmd_valid`, capacity `1`), and `book_cmd_t` structural well-formedness (`cmd_op <= 5`, zeroed unused fields). `LatencyBoundMap` and `AcceptBound` are omitted (see below). |

### Note on `parser_top` Safety-Only Scope

`parser_top` chains `moldudp64_rx` (20-byte header + 16-bit message count + 16-bit message length + 64-bit sequence filtering) into `itch_parser` (36-byte message buffer + 19..50-byte known-message / up-to-65,535-byte unknown-message decoding). Encoding `BeatMap.ofSpec F` in SystemVerilog formal would duplicate the entire MoldUDP64 + ITCH 5.0 parser inside the wrapper, and bounding `LatencyBoundMap` across `>= 41`-cycle minimum frames (and up to `65,535`-byte skipped messages) is impractical for automated model checking. Consequently, the `parser_top` formal baseline covers `PROP_SAFETY` and `PROP_OUT_STABLE` only; full functional refinement and beat-mapped timing composition (`SeqLatencyMap`) belong to Lean (ADR-002 (d)). Note also that formal BMC on `parser_top` already surfaced a real wraparound subtlety: `cmd_seq` can be `0` if a MoldUDP64 packet starts at `2^64 - 1` and emits a second message after `seq_r` wraps mod `2^64`.

### Tight Contract Parameters

All tight bounds below were validated against the RTL with both positive proofs (`PASS`) and negative falsifications (`CAP - 1`, `LAT - 1`, `ACC - 1`, `WAIT_BOUND - 1` producing counterexamples):

| Block | Parameter Point | `CAP` | `LAT` | `ACC` | `WAIT_BOUND` |
|---|---|---:|---:|---:|---:|
| `skidbuffer` | `OPT_OUTREG=1` | `2` | `1` | `1` | - |
| `skidbuffer` | `OPT_OUTREG=0` | `1` | `0` | `1` | - |
| `axis_register` | `REG_TYPE=2` (skid) | `2` | `1` | `1` | - |
| `axis_register` | `REG_TYPE=1` (simple) | `1` | `1` | `1` | - |
| `axis_pipeline_register` | `REG_TYPE=2`, `LENGTH=N` | `2N` | `2N - 1` | `N` | - |
| `axis_pipeline_register` | `REG_TYPE=1`, `LENGTH=N` | `N` | `max(1, 2(N - 1))` | `N` | - |
| `axis_srl_fifo` | `DEPTH=D` | `D` | `max(1, D - 1)` | `1` | - |
| `axis_fifo` | `DEPTH=D`, `RAM_PIPELINE=1` | `D + 2` | `D + 1` | `1` | - |
| `axis_arb_mux` | `S_COUNT=S`, `MAX_PKT=P`, `GAP=G` | `S + 2` | - | - | `(S - 1) * ((P - 1)(G + 1) + 1) + 1` |
| `axis_adapter` | `upsize` (`8 -> 32`) | `2` | `1` | `1` | - |
| `axis_adapter` | `downsize` (`32 -> 8`, `SEG_COUNT=4`) | `5` | `4` | `4` | - |
| `axis_adapter` | `bypass` (`8 -> 8`) | `0` | `0` | `0` | - |
| `bsg_ready_to_credit_flow_converter` | `C0, Cmax, d ∈ {1, 2}` | - | - | - | - |
| `parser_top` | fixed ITCH 5.0 | `1` (cmds) | - | - | - |

*(Note: For `axis_register`, `axis_pipeline_register`, `axis_srl_fifo`, and `axis_fifo`, sideband enables `KEEP_ENABLE`, `LAST_ENABLE`, `ID_ENABLE`, `DEST_ENABLE`, `USER_ENABLE` are set to `0` so `DEPTH` always measures beats cleanly even at `DATA_WIDTH=64` (`axis_fifo` otherwise scales `ADDR_WIDTH` by `DEPTH / KEEP_WIDTH`), and `axis_fifo` uses standard streaming mode `FRAME_FIFO=0, OUTPUT_FIFO_ENABLE=0, PAUSE_ENABLE=0`.)*

---

## Planned Main Comparator & Fairness Notes (V-001 T11-1 / T11-4)

**Main RQ2 comparator:** Per `orchestration/reviews/V-001.md` (T11-1), **IC3/PDR (`abc_pdr` and `ric3`) are the primary model-checking comparators** for RQ2, because they prove safety and timing properties purely from the black-box module boundary without hand-written internal invariants. **`smtbmc` (`bitwuzla`) k-induction is reported in two complementary forms**: (1) unstrengthened boundary-only runs (explicitly labeled as lacking strengthening invariants, where `INDUCTION_FAILED` occurred on 45 of the 64 `smtbmc` jobs of the five T-011 blocks at T-014 time; currently 63 of 95 `smtbmc` baseline jobs: 46 of 64 on the T-011 blocks after the T-017 TIMEOUT refresh, plus 17 of 31 on the four T-017 blocks, which have no strengthening invariants), and (2) strengthened `k=1` (and baseline SBY unrolling depth `sby_depth = max(20, LAT + 10)`) k-induction runs (`baseline/run_strengthened.py`) reported **together with their manual invariant cost, counted as invariant text written once** (primary) and per-job sum (secondary), plus the T-022 threats to validity below.

Following Pan and Batten (MEMOCODE 2023) and `research/RESEARCH_PLAN.md` §3.4, each model-checking engine is given a clean, competitive configuration rather than crippled defaults:

1. **Best-in-class SMT solver for `smtbmc` (`bitwuzla`):** Uses `smtbmc bitwuzla` with `--presat --unroll` (SBY defaults for `smtbmc`), selecting Bitwuzla `0.9.1` over older solvers (`z3`, `boolector`) for bit-vector + array reasoning. `sby_depth` is set to `max(20, LAT + 10)` so basecase checks well beyond the latency bound while induction attempts `k`-induction from `k = sby_depth` down to `1`.
2. **AIGER IC3/PDR engines (`abc pdr` and `aiger rIC3`):**
   - `abc pdr`: Uses SBY's standard `fold; strash; pdr -v -l` pipeline on the bit-blasted AIGER netlist.
   - `aiger rIC3`: Uses `rIC3 1.5.2` with its default portfolio engine (`-e portfolio`, combining IC3/CTG, preprocessing, `frts`, and `scorr` with `--witness`).
3. **Bounded auxiliary monitors (no 32-bit wraparound counters):** All auxiliary state (`occ`, `tr_pos`, `lat_cnt`, `acc_cnt`) uses minimal `$clog2(...)` bitwidths bounded by `CAP`, `LAT`, and `ACC`. Using naive 32-bit transfer counters (`in_cnt`, `out_cnt`) would introduce `2^32` reachable counter states and wraparound bugs, artificially crippling IC3/PDR.
4. **Sequential per-job execution (`1` job at a time):** `sweep.py` executes one `(block, param, property, engine)` job at a time under `/usr/bin/time -v` and a process-group timeout (`start_new_session=True` + `killpg`) so parallel portfolio workers or concurrent runs do not distort wall-clock time or peak RSS memory.
5. **Preventing vacuous `skidbuffer.v` `-formal` interaction:** `wb2axip/rtl/skidbuffer.v` contains an internal `` `ifdef FORMAL `` block that assumes `i_reset` at cycle 0 (`!f_past_valid`). Because our harness holds reset low from cycle 0 (`i_reset = 1'b0`), upstream RTL files are read with `read_verilog -sv` (without `-formal`), while only `wrappers/*_prop.sv` is read with `-formal`. This avoids `PREUNSAT` vacuity (verified both via `smtbmc` PREUNSAT checks and negative `CAP-1`/`LAT-1`/`ACC-1` falsifications).
6. **No modification of third-party RTL and no hand-written internal invariants:** Third-party RTL under `C:\dev\scratch\rtl\` is read-only, and Yosys `read_verilog -sv` does not resolve cross-module hierarchical references (`dut.<internal_reg>`). Consequently, all wrappers observe only the module ports (`Stage` boundary). When `smtbmc` passes basecase and fails induction (`INDUCTION_FAILED`), `sweep.py` records `strengthening_invariants_needed: true`.

---

## Usage

Run `sweep.py` and `run_strengthened.py` from **Windows Python** (recommended): the script automatically re-executes inside WSL Ubuntu (`wsl -d Ubuntu -e bash -lc ...`) with `$HOME/tools/oss-cad-suite/bin` prepended to `PATH` and converts Windows `--rtl-root` / `--results-dir` / `--runs-dir` paths to `/mnt/...`. If invoking directly inside WSL Ubuntu, `sweep.py` also ensures `$HOME/tools/oss-cad-suite/bin` is on `PATH` (or invoke via `bash scripts/eda.sh python3 baseline/sweep.py ...`).

```powershell
# Preview smoke sweep jobs (285 jobs across all 9 blocks)
python baseline/sweep.py --dry-run

# Run smoke sweep (resumable; skips existing JSONs in eval/results/baseline/)
python baseline/sweep.py --preset smoke --timeout 60

# Run smoke sweep for specific blocks only
python baseline/sweep.py --preset smoke --blocks axis_arb_mux axis_adapter bsg_ready_to_credit_flow_converter parser_top --timeout 60

# Print summary of existing results
python baseline/sweep.py --summary

# Full RQ2 sweep (for fixed evaluation machine / Colab B)
python baseline/sweep.py --preset full --timeout 3600

# Run strengthened k-induction (T-014) on all 45 INDUCTION_FAILED + 6 smtbmc TIMEOUT jobs
# (writes invariant_metrics.json into <results-dir>_metrics/ unless --metrics-out is passed;
#  refuses to overwrite an existing metrics file unless --overwrite-metrics is set)
python baseline/run_strengthened.py --include-timeouts --check-depth-20 --timeout 60 --results-dir <new_dir>

# Run T-022 parameter-scaling probes (FIFO DEPTH 16/32, pipeline LENGTH 8)
python baseline/run_scaling.py --timeout 60
```

---

## Strengthening Invariant Cost for `smtbmc` k-Induction (T-014 / T-022 / RQ2-RQ3)

In the unstrengthened T-011 smoke sweep (192 jobs, 60s timeout), `smtbmc bitwuzla` proved only 13/64 jobs (`out_stable` on `skidbuffer`, `axis_register`, `axis_pipeline_register`, and `axis_fifo`), hitting `INDUCTION_FAILED` on 45 jobs and `TIMEOUT` on 6 `safety` jobs.

### How Internal Signals Are Bound Without Touching Read-Only RTL

Because Yosys `read_verilog -sv` treats cross-module hierarchical paths as undriven wires and `read_slang` rejects `axis_srl_fifo.v:144` (`initial` nonblocking assignment), each `baseline/invariants/<block>_inv.sv` wraps `<block>_prop` as `prop`, declares local probe wires (`inv_*`) and combinational `always @(*) assert(...)` invariants (never `assume(...)`, so every invariant is proved inductively from step 0), and is wired in the SBY script via:

```text
prep -top <block>_inv
flatten
[memory_map]              # axis_fifo PROP_SAFETY only, to expose dut.mem[0..DEPTH-1]
connect -set \inv_<sig> \prop.<hierarchical_path>
```

Because `baseline/wrappers/*_prop.sv` and `baseline/sweep.py` are untouched, unstrengthened T-011 runs remain bit-for-bit reproducible. Note: `run_strengthened.py` defaults its metrics summary to `<results-dir>_metrics/invariant_metrics.json` (outside the results directory, so `sweep.py --summary` and the runner's own job loader never read it as a job record; V-004 T22-1), or `--metrics-out <path>`, and refuses to overwrite an existing metrics table without `--overwrite-metrics`.

### Cost Summary: Invariant Text Written Once (Primary) vs. Per-Variant and Per-Job Views (Secondary)

All 45 `INDUCTION_FAILED` jobs **and** all 6 `smtbmc` `TIMEOUT` jobs in the T-011 smoke sweep pass at `k = 1` (`0.77s`–`2.80s`, `60.62s` total) and also pass with the **exact same invariant text** at T-011's **SBY unrolling depth** `sby_depth = 20` (`1.14s`–`20.90s`, `145.24s` total). Note that `sby_depth = 20` is **SBY's unrolling depth, NOT the FIFO's `DEPTH` parameter** (parameter scaling to `DEPTH=16, 32` and `LENGTH=8` is reported separately below).

To compare fairly with Lean (where one proof covers all parameter values), **the primary cost metric is invariant text written once**, measured on the `.sv` sources: each line counts once, however many variants (`OPT_OUTREG`, `REG_TYPE`) or parameter points use it. The per-variant and per-job figures below are secondary views (V-004 T-022 item 2):

| Accounting Basis | Scope | Lines | Notes |
|---|---|---:|---|
| **Invariant text written once (primary)** | 5 `*_inv.sv` files | **246** | 222 nonblank, non-comment lines inside `` `ifdef PROP_* `` bodies plus 24 lines of combinational helper declarations that exist only for the invariants. Per file (bodies): `axis_fifo` 37, `axis_srl_fifo` 33, `axis_register` 33, `axis_pipeline_register` 104, `skidbuffer` 15. |
| Per-variant active lines, deduplicated by `(block, property, lines)` (secondary) | 23 cases | 249 | Sum of the per-variant line counts hard-coded in `run_strengthened.py`. **Not** text written once: text shared by two variants is counted once per variant (`skidbuffer` 26 vs 15 in the source, `axis_pipeline_register` 123 vs 104), and variant-guard lines active in neither count are omitted (`axis_register` 30 vs 33). |
| Per-variant active lines by `(block, variant, property)` (secondary) | 25 cases | 264 | As above, with `axis_register` and `axis_pipeline_register` `accept` counted separately for `REG_TYPE=1` and `REG_TYPE=2`. |
| Total `.sv` files incl. wrapper boilerplate | 5 `*_inv.sv` files (full files) | 523 | Adds 277 per-block boilerplate lines (module header, `prop` instantiation, probe wires). This is per-block plumbing, closer to Lean's per-block statements than to its shared library. |
| *Per-job sum (secondary; double-counts reuse)* | *45 `INDUCTION_FAILED` jobs* | *578* | *Counts the same invariant text once per parameter point.* |
| *Per-job sum (secondary; double-counts reuse)* | *All 51 strengthened jobs (45 + 6 `TIMEOUT`)* | *674* | *Adds the 6 `TIMEOUT` jobs (96 per-job lines) that reuse the same `safety` invariants.* |

Per-block / per-variant breakdown (`Active Inv Lines` is the per-variant count, a secondary view; the primary written-once total is 246 above; `Jobs` shows how many T-011 jobs reuse that invariant text; `Per-Job Sum` is secondary):

| Block | Variant / Param | Property | Baseline | Active Inv Lines | Jobs Reusing | Per-Job Sum (sec.) | Asserts | DUT Sigs | Mon Sigs | Param-Dep | `k` | `t(k=1)` | `t(sby_d=20)` |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|
| `skidbuffer` | `OPT_OUTREG=0` | `accept` | `INDUCTION_FAILED` | 1 | 1 | 1 | 1 | 0 | 1 | no | 1 | 0.91s | 1.15s |
| `skidbuffer` | `OPT_OUTREG=0` | `latency` | `INDUCTION_FAILED` | 6 | 1 | 6 | 4 | 1 | 4 | no | 1 | 0.82s | 1.62s |
| `skidbuffer` | `OPT_OUTREG=0` | `safety` | `INDUCTION_FAILED` | 4 | 1 | 4 | 4 | 2 | 4 | no | 1 | 1.05s | 2.27s |
| `skidbuffer` | `OPT_OUTREG=1` | `accept` | `INDUCTION_FAILED` | 2 | 1 | 2 | 2 | 2 | 1 | no | 1 | 0.85s | 1.28s |
| `skidbuffer` | `OPT_OUTREG=1` | `latency` | `INDUCTION_FAILED` | 7 | 1 | 7 | 5 | 2 | 4 | no | 1 | 0.95s | 1.38s |
| `skidbuffer` | `OPT_OUTREG=1` | `safety` | `INDUCTION_FAILED` | 6 | 1 | 6 | 6 | 3 | 4 | no | 1 | 0.79s | 2.10s |
| `axis_register` | `REG_TYPE=1` | `accept` | `INDUCTION_FAILED` | 3 | 1 | 3 | 3 | 0 | 1 | no | 1 | 1.19s | 1.67s |
| `axis_register` | `REG_TYPE=1` | `latency` | `INDUCTION_FAILED` | 7 | 1 | 7 | 5 | 0 | 4 | no | 1 | 1.20s | 2.26s |
| `axis_register` | `REG_TYPE=1` | `safety` | `INDUCTION_FAILED` | 5 | 1 | 5 | 5 | 0 | 4 | no | 1 | 1.31s | 2.66s |
| `axis_register` | `REG_TYPE=2` | `accept` | `INDUCTION_FAILED` | 3 | 1 | 3 | 3 | 1 | 1 | no | 1 | 1.24s | 1.49s |
| `axis_register` | `REG_TYPE=2` | `latency` | `INDUCTION_FAILED` | 8 | 1 | 8 | 6 | 1 | 4 | no | 1 | 1.02s | 1.84s |
| `axis_register` | `REG_TYPE=2` | `safety` | `INDUCTION_FAILED` | 7 | 1 | 7 | 7 | 2 | 4 | no | 1 | 1.11s | 2.38s |
| `axis_pipeline_register` | `REG_TYPE=1, L=1/2/4` | `accept` | `INDUCTION_FAILED` | 12 | 3 | 36 | 4 | `2L` (2/4/8) | 1 | yes (`for` over `L`) | 1 | 0.92–1.10s | 1.60–7.39s |
| `axis_pipeline_register` | `REG_TYPE=1, L=1/2/4` | `latency` | `INDUCTION_FAILED` | 39 | 3 | 117 | 8 | `2L` (2/4/8) | 4 | yes (`for` over `L`) | 1 | 0.95–1.28s | 1.90–3.17s |
| `axis_pipeline_register` | `REG_TYPE=1, L=1/2/4` | `safety` | `INDUCTION_FAILED` | 14 | 3 | 42 | 5 | `3L` (3/6/12) | 4 | yes (`for` over `L`) | 1 | 1.10–1.19s | 2.17–2.67s |
| `axis_pipeline_register` | `REG_TYPE=2, L=1/2/4` | `accept` | `INDUCTION_FAILED` | 12 | 3 | 36 | 4 | `3L` (3/6/12) | 1 | yes (`for` over `L`) | 1 | 0.77–2.30s | 1.18–5.89s |
| `axis_pipeline_register` | `REG_TYPE=2, L=1/2/4` | `latency` | `INDUCTION_FAILED` | 40 | 3 | 120 | 8 | `3L` (3/6/12) | 4 | yes (`for` over `L`) | 1 | 0.83–1.73s | 1.56–3.69s |
| `axis_pipeline_register` | `REG_TYPE=2, L=1/2/4` | `safety` | `1 INF, 2 TIMEOUT` | 18 | 3 | 54 | 7 | `5L` (5/10/20) | 4 | yes (`for` over `L`) | 1 | 0.86–1.71s | 2.01–6.88s |
| `axis_srl_fifo` | `DEPTH=2/4/8` | `out_stable` | `INDUCTION_FAILED` | 7 | 3 | 21 | 5 | 3 | 2 | no | 1 | 0.96–1.81s | 1.51–1.99s |
| `axis_srl_fifo` | `DEPTH=2/4/8` | `accept` | `INDUCTION_FAILED` | 4 | 3 | 12 | 4 | 3 | 1 | no | 1 | 0.91–0.98s | 1.42–1.51s |
| `axis_srl_fifo` | `DEPTH=2/4/8` | `latency` | `INDUCTION_FAILED` | 10 | 3 | 30 | 8 | 3 | 4 | no | 1 | 0.96–1.39s | 2.04–2.31s |
| `axis_srl_fifo` | `DEPTH=2/4/8` | `safety` | `1 INF, 2 TIMEOUT` | 12 | 3 | 36 | 7 | `3+D` (5/7/11) | 4 | yes (`for` over `D`) | 1 | 1.06–1.84s | 3.07–5.76s |
| `axis_fifo` | `DEPTH=2/4/8` | `accept` | `INDUCTION_FAILED` | 3 | 3 | 9 | 3 | 3 | 1 | no | 1 | 1.09–1.47s | 1.14–1.55s |
| `axis_fifo` | `DEPTH=2/4/8` | `latency` | `INDUCTION_FAILED` | 16 | 3 | 48 | 7 | 4 | 4 | no | 1 | 1.18–2.80s | 1.96–2.63s |
| `axis_fifo` | `DEPTH=2/4/8` | `safety` | `1 INF, 2 TIMEOUT` | 18 | 3 | 54 | 8 | `6+D` (8/10/14) | 4 | yes (`for` over `D`) | 1 | 0.94–2.16s | 3.73–20.90s |

### Parameter-Scaling Tests Beyond T-011/T-014 Sizes (T-022 / V-002 T14-2)

The unchanged `*_inv.sv` files were run via `python baseline/run_scaling.py --timeout 60` (results in `eval/results/baseline/scaling_t022/`) on larger parameter points at both `k = 1` and the baseline SBY unrolling depth `max(20, LAT + 10)`:

| Block | Parameters | Property | `k = 1` Status | `t(k=1)` | `sby_depth` | `sby_depth` Status | `t(sby_depth)` |
|---|---|---|---|---:|---:|---|---:|
| `axis_fifo` | `DEPTH=16, RAM_PIPELINE=1` | `accept` | `PASS` | 0.68s | 27 | `PASS` | 1.14s |
| `axis_fifo` | `DEPTH=16, RAM_PIPELINE=1` | `latency` | `PASS` | 0.67s | 27 | `PASS` | 3.26s |
| `axis_fifo` | `DEPTH=16, RAM_PIPELINE=1` | `safety` | `PASS` | 15.51s | 27 | **`TIMEOUT`** | 60.06s |
| `axis_fifo` | `DEPTH=32, RAM_PIPELINE=1` | `accept` | `PASS` | 1.00s | 43 | `PASS` | 4.31s |
| `axis_fifo` | `DEPTH=32, RAM_PIPELINE=1` | `latency` | `PASS` | 1.30s | 43 | `PASS` | 12.80s |
| `axis_fifo` | `DEPTH=32, RAM_PIPELINE=1` | `safety` | **`TIMEOUT`** | 60.05s | 43 | **`TIMEOUT`** | 60.03s |
| `axis_srl_fifo` | `DEPTH=16` | `out_stable` | `PASS` | 0.66s | 25 | `PASS` | 1.59s |
| `axis_srl_fifo` | `DEPTH=16` | `accept` | `PASS` | 0.72s | 25 | `PASS` | 1.13s |
| `axis_srl_fifo` | `DEPTH=16` | `latency` | `PASS` | 0.69s | 25 | `PASS` | 1.49s |
| `axis_srl_fifo` | `DEPTH=16` | `safety` | `PASS` | 1.31s | 25 | `PASS` | 16.12s |
| `axis_srl_fifo` | `DEPTH=32` | `out_stable` | `PASS` | 0.63s | 41 | `PASS` | 3.80s |
| `axis_srl_fifo` | `DEPTH=32` | `accept` | `PASS` | 0.62s | 41 | `PASS` | 1.39s |
| `axis_srl_fifo` | `DEPTH=32` | `latency` | `PASS` | 0.70s | 41 | `PASS` | 3.31s |
| `axis_srl_fifo` | `DEPTH=32` | `safety` | `PASS` | 2.02s | 41 | `PASS` | 54.90s |
| `axis_pipeline_register` | `REG_TYPE=1, LENGTH=8` | `accept` | `PASS` | 0.73s | 24 | `PASS` | 1.82s |
| `axis_pipeline_register` | `REG_TYPE=1, LENGTH=8` | `latency` | `PASS` | 0.94s | 24 | `PASS` | 3.10s |
| `axis_pipeline_register` | `REG_TYPE=1, LENGTH=8` | `safety` | `PASS` | 1.05s | 24 | `PASS` | 4.37s |
| `axis_pipeline_register` | `REG_TYPE=2, LENGTH=8` | `accept` | `PASS` | 0.77s | 25 | `PASS` | 1.87s |
| `axis_pipeline_register` | `REG_TYPE=2, LENGTH=8` | `latency` | `PASS` | 1.94s | 25 | `PASS` | 10.63s |
| `axis_pipeline_register` | `REG_TYPE=2, LENGTH=8` | `safety` | `PASS` | 1.61s | 25 | `PASS` | 17.30s |

**Honest summary (`19/20 PASS` at `k=1`, `18/20 PASS` at `sby_depth`):**
- Non-`safety` properties (`accept`, `latency`, `out_stable`) scale cleanly with zero invariant edits at `k = 1` (`0.62s`–`1.94s`) and at `sby_depth` (`1.13s`–`12.80s`).
- `axis_pipeline_register` (`LENGTH=8`, both `REG_TYPE=1` and `2`) and `axis_srl_fifo` (`DEPTH=16, 32`) pass all properties with unchanged text, though `axis_srl_fifo` `DEPTH=32` `safety` already climbs to `54.90s` at `sby_depth = 41` (vs. `2.02s` at `k = 1`).
- **`axis_fifo` `safety` hits the 60s timeout wall starting at `DEPTH=16`–`32`:** `DEPTH=16` passes `k=1` in `15.51s` (up from `2.16s` at `DEPTH=8`) but times out in basecase (step 25/27) at `sby_depth=27` (`60.06s`); `DEPTH=32` times out at `k=1` (induction step 0, `60.05s`) and at `sby_depth=43` (`60.03s`, where induction actually passed at `49s` while basecase timed out at step 22/43). Larger depths (`DEPTH >= 64`) require a longer timeout or a different memory abstraction; even with exact hand-written per-slot invariants, Yosys `memory_map` + SMT solving does not remain instant at larger `DEPTH`.

### Key Takeaways (Honest Assessment)

1. **Easy cases exist and are genuinely small:** `accept` on `skidbuffer` (`OPT_OUTREG=0`: 1 line, 0 DUT internal signals; `OPT_OUTREG=1`: 2 lines, 2 DUT signals), `axis_register` (3 lines, 0–1 DUT signals), `axis_srl_fifo` (4 lines, 3 DUT signals), and `axis_fifo` (3 lines, 3 DUT signals), as well as `out_stable` on `axis_srl_fifo` (7 lines, 3 DUT signals) and `latency` on both FIFOs (10–16 lines, 3–4 DUT signals), are `O(1)` in `DEPTH` and require no per-slot invariants. On `axis_register` (`REG_TYPE=1`), all three failing properties strengthen purely from port signals plus wrapper monitor registers (`0` DUT internal signals), though `REG_TYPE=1` still requires noting its cycle-0 reset quirk (`!s_axis_tready && !m_axis_tvalid` at `t=0`).
2. **Where manual effort concentrates (`safety` on FIFOs and all pipeline properties):**
   - `safety` (`Refines` + `Capacity`) on `axis_srl_fifo`, `axis_fifo`, and `axis_pipeline_register` requires **parameter-dependent per-slot invariants** (`for` loops binding every `data_reg[j]`, `mem[k]`, or `pipe_reg[i]` slot) tying `magic_val` to the exact queue offset `tr_pos`. On `axis_fifo`, this also requires Yosys `memory_map` to expose `mem[0..DEPTH-1]`, which already hits the 60s timeout at `DEPTH=16` (`sby_depth=27`) and `DEPTH=32` (`k=1` and `sby_depth=43`).
   - `latency` on `axis_pipeline_register` requires the highest per-block human effort (`39–40` lines): for `REG_TYPE=1` (bubble-inserting stages), an arbitrary downstream occupancy pattern needs an exact backward `avail_stalls` potential function (`rem_lat`) accounting for how empty stages overlap with draining downstream stages.
3. **Unrolling-depth stability vs. parameter scaling:** Because every invariant module writes 1-inductive combinational state invariants (`always @(*)`), **zero rewrites are needed when changing SBY's unrolling depth (`k=1` vs. `sby_depth=20`)** on the T-011 smoke points (51/51 `PASS` at both depths). On larger parameter instances (`DEPTH=16, 32`; `LENGTH=8`), the same unchanged text passes `19/20` jobs at `k=1` and `18/20` at `sby_depth`, but `axis_fifo` `safety` times out at 60s — proving per-instance model checking still faces solver-scaling limits even when parametric invariants are provided.

### Threats to Validity & How the Paper Should Present This (T-022 / V-002 T14-3)

**Threats to validity:**
1. **Known tight bounds (hindsight bias):** Every invariant in `baseline/invariants/` was authored *after* the tight contract constants (`CAP`, `LAT`, `ACC`) had already been discovered and validated via T-011/IC3 counterexamples and RTL inspection. The invariant cost therefore omits the prerequisite effort of finding the tight bounds and inspecting internal RTL signal names (e.g., `dut.LOGIC.REG_OUTPUT.ro_valid`, `dut.genblk1.temp_m_axis_tvalid_reg`).
2. **Unrecorded authoring time and iterations:** Wall-clock human/agent authoring time and failed-attempt counts were **not** logged when T-014 was performed. Line counts (unique invariant lines and boilerplate) are therefore a structural proxy for effort, not a direct measurement of engineering hours.
3. **Internal-signal coupling:** Unlike black-box IC3/PDR and Lean's `Stage`-boundary contracts, the strengthened invariants bind internal DUT registers (up to `5L` or `6 + D` signals) and wrapper monitor registers (`1–4` signals). They break if RTL hierarchy or register naming changes.
4. **Fixed 60s timeout and small `DATA_WIDTH=8`:** All T-014 and T-022 runs use `DATA_WIDTH=8` and a 60s timeout on one WSL machine; timeouts on `axis_fifo` `DEPTH=16/32` `safety` reflect this budget rather than proof impossibility.

**Recommended paper presentation (RQ2 & RQ3):**
- Lead RQ2 with **automatic boundary-only IC3/PDR (`abc_pdr` and `ric3`)** as the primary comparator against Lean, because neither requires manual internal invariants.
- Report **unstrengthened `smtbmc` k-induction** separately to illustrate where black-box k-induction stalls (`INDUCTION_FAILED` / `TIMEOUT`).
- Report **strengthened `smtbmc` k-induction** as a secondary, manual-invariant data point, quoting **invariant text written once** (246 lines = 222 property-body lines + 24 helper lines; 523 with 277 lines of per-block boilerplate) as the primary cost, and the per-variant counts (249 / 264) only as secondary views, — keeping the per-job sums (578 / 674) only in a clearly labeled secondary column or footnote — and explicitly contrasting:
  - *Model checking prerequisites*: bound discovery + internal register inspection + hand-written invariants (with authoring time marked "not recorded" for T-014; log time/attempts on any future invariant runs).
  - *Lean prerequisites*: one-time shared proof infrastructure (reported separately, per V-002 V2-4) + per-family symbolic proofs covering all parameter values without re-running at larger `DEPTH`/`LENGTH`.
- Report the T-022 scaling outcomes honestly, including the 3 timeouts on `axis_fifo` `DEPTH=16/32` `safety` at 60s, instead of claiming parameter independence from the `sby_depth=20` result.

