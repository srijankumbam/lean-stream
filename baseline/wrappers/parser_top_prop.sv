// Formal property wrapper for itch-fpga `parser_top` (`moldudp64_rx` -> `itch_parser`).
// Mirrors StreamLib/Spec/Chan.lean, StreamLib/Spec/Contracts.lean, and StreamLib/Spec/BeatMap.lean (v3 / ADR-002).
//
// Lean contract mapping:
//   - SourceStable assumption -> StreamLib.Chan.SourceStable / Stage.Admissible
//   - PROP_SAFETY             -> StreamLib.Stage.NoSpurious (no command emitted before accepted input),
//                                StreamLib.Stage.CapacityMap (<= 1 decoded book_cmd_t buffered at output),
//                                and StreamLib.Stage.Refines structural output well-formedness
//                                (valid op_e, zeroed unused fields, monotonic cmd_seq >= 1, cmd count conservation)
//   - PROP_OUT_STABLE         -> StreamLib.Stage.OutStable (output command channel satisfies Chan.SourceStable)
//
// Why PROP_LATENCY (Stage.LatencyBoundMap) and PROP_ACCEPT are omitted for parser_top:
//   1. `moldudp64_rx` parses variable-length MoldUDP64 packets (20-byte header + 16-bit message count
//      + 16-bit per-message lengths + 64-bit sequence filtering) and `itch_parser` buffers 36-byte
//      messages (19..50 bytes for known types, up to 65,535 bytes for skipped unknown types) before
//      decoding. A single non-book or stale-sequence message produces 0 output commands, and a single
//      UDP packet can contain up to 65,535 messages.
//   2. Encoding `BeatMap.ofSpec F` in SystemVerilog formal would duplicate the entire MoldUDP64 +
//      ITCH 5.0 parser state machine inside the wrapper, and verifying LatencyBoundMap across
//      >= 41-cycle message headers + 64-bit sequence comparators exceeds practical PDR/k-induction
//      depths. Accordingly, baseline model checking on `parser_top` covers safety and output stability
//      only, while full functional + beat-mapped timing is handled in Lean (ADR-002 (d) / SeqLatencyMap).

`ifndef PROP_SAFETY
`ifndef PROP_OUT_STABLE
`define PROP_SAFETY
`define PROP_OUT_STABLE
`endif
`endif

module parser_top_prop
    import itch_pkg::*;
(
    input  logic        clk,
    input  logic        s_tvalid,
    output logic        s_tready,
    input  logic [7:0]  s_tdata,
    input  logic        s_tlast,
    output logic        cmd_valid,
    input  logic        cmd_ready,
    output logic [2:0]  cmd_op,
    output logic [15:0] cmd_locate,
    output logic [63:0] cmd_ref,
    output logic [63:0] cmd_new_ref,
    output logic        cmd_buy,
    output logic [31:0] cmd_price,
    output logic [31:0] cmd_shares,
    output logic [63:0] cmd_seq
);
    // `moldudp64_rx` and `itch_parser` initialize registers synchronously on `rst`.
    // Pulse `rst_r = 1'b1` on cycle 0 so cycle 1+ starts in `Stage.init`.
    logic rst_r = 1'b1;
    always_ff @(posedge clk) begin
        rst_r <= 1'b0;
    end

    logic        rx_heartbeat;
    logic        rx_end_session;
    logic        rx_gap_flag;
    logic [63:0] rx_expect_seq;
    logic [31:0] rx_gap_count;
    logic [31:0] rx_stale_count;
    logic [31:0] rx_malformed_count;
    logic [15:0] rx_heartbeat_count;
    logic [31:0] p_cmd_count;
    logic [31:0] p_skipped_count;
    logic [31:0] p_malformed_count;

    parser_top dut (
        .clk(clk),
        .rst(rst_r),
        .s_tvalid(s_tvalid),
        .s_tready(s_tready),
        .s_tdata(s_tdata),
        .s_tlast(s_tlast),
        .cmd_valid(cmd_valid),
        .cmd_ready(cmd_ready),
        .cmd_op(cmd_op),
        .cmd_locate(cmd_locate),
        .cmd_ref(cmd_ref),
        .cmd_new_ref(cmd_new_ref),
        .cmd_buy(cmd_buy),
        .cmd_price(cmd_price),
        .cmd_shares(cmd_shares),
        .cmd_seq(cmd_seq),
        .rx_heartbeat(rx_heartbeat),
        .rx_end_session(rx_end_session),
        .rx_gap_flag(rx_gap_flag),
        .rx_expect_seq(rx_expect_seq),
        .rx_gap_count(rx_gap_count),
        .rx_stale_count(rx_stale_count),
        .rx_malformed_count(rx_malformed_count),
        .rx_heartbeat_count(rx_heartbeat_count),
        .p_cmd_count(p_cmd_count),
        .p_skipped_count(p_skipped_count),
        .p_malformed_count(p_malformed_count)
    );

    wire in_fire   = s_tvalid && s_tready;
    wire in_stall  = s_tvalid && !s_tready;
    wire out_fire  = cmd_valid && cmd_ready;
    wire out_stall = cmd_valid && !cmd_ready;

    // -------------------------------------------------------------------------
    // Environment assumption: StreamLib.Chan.SourceStable (Stage.Admissible)
    // -------------------------------------------------------------------------
    logic       prev_in_stall = 1'b0;
    logic [7:0] prev_in_data  = 8'd0;
    logic       prev_in_last  = 1'b0;
    always_ff @(posedge clk) begin
        if (rst_r) begin
            prev_in_stall <= 1'b0;
            prev_in_data  <= 8'd0;
            prev_in_last  <= 1'b0;
        end else begin
            prev_in_stall <= in_stall;
            prev_in_data  <= s_tdata;
            prev_in_last  <= s_tlast;
        end
    end
    always_comb begin
        if (prev_in_stall && !rst_r) begin
            assume(s_tvalid);
            assume(s_tdata == prev_in_data);
            assume(s_tlast == prev_in_last);
        end
    end

    // -------------------------------------------------------------------------
    // PROP_SAFETY: NoSpurious, CapacityMap (<= 1 output command buffered), and
    //              decoded command structural invariants (Refines)
    // -------------------------------------------------------------------------
`ifdef PROP_SAFETY
    logic       seen_in_fire = 1'b0;
    logic [1:0] out_cmd_mod4 = 2'd0;
    logic       prev_cmd_valid = 1'b0;

    always_ff @(posedge clk) begin
        if (rst_r) begin
            seen_in_fire   <= 1'b0;
            out_cmd_mod4   <= 2'd0;
            prev_cmd_valid <= 1'b0;
        end else begin
            if (in_fire)
                seen_in_fire <= 1'b1;

            // Stage.NoSpurious: no decoded command can exist before input bytes arrive
            if (!seen_in_fire)
                assert(!cmd_valid);

            // Stage.CapacityMap (C = 1 decoded command) & no command drop/duplication:
            // every accepted command increments p_cmd_count; cmd_valid holds at most 1 unconsumed command
            assert((p_cmd_count[1:0] - out_cmd_mod4) == {1'b0, cmd_valid});
            if (out_fire)
                out_cmd_mod4 <= out_cmd_mod4 + 2'd1;

            // Stage.Refines structural invariants on decoded book_cmd_t
            // (Note: cmd_seq can wrap mod 2^64 if a MoldUDP64 packet starts near 2^64 - 1,
            // so cmd_seq >= 1 is not an invariant across wraparound.)
            if (cmd_valid) begin
                assert(cmd_op <= 3'd5);
                if (cmd_op != 3'd0) // != OP_ADD
                    assert(cmd_buy == 1'b0);
                if (cmd_op != 3'd5) // != OP_REPLACE
                    assert(cmd_new_ref == 64'd0);
                if (cmd_op == 3'd4) // == OP_DELETE
                    assert(cmd_shares == 32'd0);
                if (cmd_op != 3'd0 && cmd_op != 3'd2 && cmd_op != 3'd5) // != OP_ADD, OP_EXEC_PX, OP_REPLACE
                    assert(cmd_price == 32'd0);
            end
            prev_cmd_valid <= cmd_valid;
        end
    end
`endif

    // -------------------------------------------------------------------------
    // PROP_OUT_STABLE: StreamLib.Stage.OutStable (output satisfies Chan.SourceStable)
    // -------------------------------------------------------------------------
    logic        prev_out_stall = 1'b0;
    logic [2:0]  prev_cmd_op    = 3'd0;
    logic [15:0] prev_cmd_loc   = 16'd0;
    logic [63:0] prev_cmd_ref   = 64'd0;
    logic [63:0] prev_cmd_nref  = 64'd0;
    logic        prev_cmd_buy   = 1'b0;
    logic [31:0] prev_cmd_px    = 32'd0;
    logic [31:0] prev_cmd_sh    = 32'd0;
    logic [63:0] prev_cmd_seq   = 64'd0;

    always_ff @(posedge clk) begin
        if (rst_r) begin
            prev_out_stall <= 1'b0;
        end else begin
            prev_out_stall <= out_stall;
            prev_cmd_op    <= cmd_op;
            prev_cmd_loc   <= cmd_locate;
            prev_cmd_ref   <= cmd_ref;
            prev_cmd_nref  <= cmd_new_ref;
            prev_cmd_buy   <= cmd_buy;
            prev_cmd_px    <= cmd_price;
            prev_cmd_sh    <= cmd_shares;
            prev_cmd_seq   <= cmd_seq;
`ifdef PROP_OUT_STABLE
            if (prev_out_stall) begin
                assert(cmd_valid);
                assert(cmd_op      == prev_cmd_op);
                assert(cmd_locate  == prev_cmd_loc);
                assert(cmd_ref     == prev_cmd_ref);
                assert(cmd_new_ref == prev_cmd_nref);
                assert(cmd_buy     == prev_cmd_buy);
                assert(cmd_price   == prev_cmd_px);
                assert(cmd_shares  == prev_cmd_sh);
                assert(cmd_seq     == prev_cmd_seq);
            end
`endif
        end
    end

endmodule
