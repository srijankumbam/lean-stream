// Formal property wrapper for ZipCPU wb2axip `skidbuffer`.
// Mirrors StreamLib/Spec/Chan.lean and StreamLib/Spec/Contracts.lean (draft v2).
//
// Lean contract mapping:
//   - SourceStable assumption -> StreamLib.Chan.SourceStable / Stage.Admissible
//   - PROP_SAFETY             -> StreamLib.Stage.Refines (F = id: no drop/dup/reorder)
//                                and StreamLib.Stage.Capacity (C = OPT_OUTREG ? 2 : 1)
//   - PROP_OUT_STABLE         -> StreamLib.Stage.OutStable
//   - PROP_LATENCY            -> StreamLib.Stage.LatencyBound (L = OPT_OUTREG ? 1 : 0, closed window [tIn, T])
//   - PROP_ACCEPT             -> StreamLib.Stage.AcceptBound (A = 1, closed window [t, T])

`ifndef PROP_SAFETY
`ifndef PROP_OUT_STABLE
`ifndef PROP_LATENCY
`ifndef PROP_ACCEPT
`define PROP_SAFETY
`define PROP_OUT_STABLE
`define PROP_LATENCY
`define PROP_ACCEPT
`endif
`endif
`endif
`endif

module skidbuffer_prop #(
    parameter DW = 8,
    parameter [0:0] OPT_LOWPOWER = 0,
    parameter [0:0] OPT_OUTREG = 1,
    parameter CAP = (OPT_OUTREG ? 2 : 1),
    parameter LAT = (OPT_OUTREG ? 1 : 0),
    parameter ACC = 1
) (
    input  wire          i_clk,
    input  wire          i_valid,
    output wire          o_ready,
    input  wire [DW-1:0] i_data,
    output wire          o_valid,
    input  wire          i_ready,
    output wire [DW-1:0] o_data
);
    // Reset is tied low from cycle 0: with OPT_INITIAL=1, `skidbuffer`
    // initializes its registers to the exact reset state, matching
    // `StreamLib.Stage.init` (state immediately after reset release).
    skidbuffer #(
        .OPT_LOWPOWER(OPT_LOWPOWER),
        .OPT_OUTREG(OPT_OUTREG),
        .OPT_PASSTHROUGH(1'b0),
        .DW(DW),
        .OPT_INITIAL(1'b1)
    ) dut (
        .i_clk(i_clk),
        .i_reset(1'b0),
        .i_valid(i_valid),
        .o_ready(o_ready),
        .i_data(i_data),
        .o_valid(o_valid),
        .i_ready(i_ready),
        .o_data(o_data)
    );

    wire in_fire   = i_valid && o_ready;
    wire in_stall  = i_valid && !o_ready;
    wire out_fire  = o_valid && i_ready;
    wire out_stall = o_valid && !i_ready;

    // -------------------------------------------------------------------------
    // Environment assumption: StreamLib.Chan.SourceStable (Stage.Admissible)
    // -------------------------------------------------------------------------
    reg prev_in_stall = 1'b0;
    reg [DW-1:0] prev_in_data = {DW{1'b0}};
    always @(posedge i_clk) begin
        prev_in_stall <= in_stall;
        prev_in_data  <= i_data;
    end
    always @(*) begin
        if (prev_in_stall) begin
            assume(i_valid);
            assume(i_data == prev_in_data);
        end
    end

    // -------------------------------------------------------------------------
    // Auxiliary occupancy & data-independence tracked-item state
    // -------------------------------------------------------------------------
    localparam OCC_W = $clog2(CAP + 2) + 1;
    localparam LAT_W = $clog2(LAT + 2) + 1;
    localparam ACC_W = $clog2(ACC + 2) + 1;

    reg [OCC_W-1:0] occ = {OCC_W{1'b0}};
    wire [OCC_W-1:0] occ_after_out = occ - {{(OCC_W-1){1'b0}}, out_fire};
    wire [OCC_W-1:0] occ_next = occ + {{(OCC_W-1){1'b0}}, in_fire} - {{(OCC_W-1){1'b0}}, out_fire};

    (* anyconst *) reg [DW-1:0] magic_val;
    localparam [1:0] TR_IDLE = 2'd0, TR_FLIGHT = 2'd1, TR_DONE = 2'd2;
    reg [1:0] tr_state = TR_IDLE;
    reg [OCC_W-1:0] tr_pos = {OCC_W{1'b0}};
    reg [LAT_W-1:0] lat_cnt = {LAT_W{1'b0}};

    always @(*) begin
        if (tr_state != TR_IDLE && i_valid)
            assume(i_data != magic_val);
    end

    wire tr_capture  = (tr_state == TR_IDLE) && in_fire && (i_data == magic_val);
    wire tr_pass_now = tr_capture && (occ == {OCC_W{1'b0}}) && out_fire;
    wire tr_exit_now = (tr_state == TR_FLIGHT) && out_fire && (tr_pos == {OCC_W{1'b0}});

    always @(posedge i_clk) begin
        occ <= occ_next;

`ifdef PROP_SAFETY
        // Stage.Refines (no spurious output) & Stage.Capacity C
        assert(!(occ == {OCC_W{1'b0}} && out_fire && !in_fire));
        assert(occ_next <= CAP[OCC_W-1:0]);
`endif

        if (tr_state == TR_IDLE) begin
            if (tr_capture) begin
                if (tr_pass_now) begin
`ifdef PROP_SAFETY
                    assert(o_data == magic_val);
`endif
                    tr_state <= TR_DONE;
                end else begin
`ifdef PROP_SAFETY
                    if (out_fire) assert(o_data != magic_val);
`endif
                    tr_state <= TR_FLIGHT;
                    tr_pos <= occ_after_out;
                    if (!out_stall) begin
`ifdef PROP_LATENCY
                        assert(LAT > 0);
`endif
                        lat_cnt <= {{(LAT_W-1){1'b0}}, 1'b1};
                    end else begin
                        lat_cnt <= {LAT_W{1'b0}};
                    end
                end
            end else begin
`ifdef PROP_SAFETY
                if (out_fire) assert(o_data != magic_val);
`endif
            end
        end else if (tr_state == TR_FLIGHT) begin
            if (out_fire) begin
                if (tr_pos == {OCC_W{1'b0}}) begin
`ifdef PROP_SAFETY
                    assert(o_data == magic_val);
`endif
                    tr_state <= TR_DONE;
                end else begin
`ifdef PROP_SAFETY
                    assert(o_data != magic_val);
`endif
                    tr_pos <= tr_pos - {{(OCC_W-1){1'b0}}, 1'b1};
                end
            end
            if (!tr_exit_now) begin
`ifdef PROP_LATENCY
                // Stage.LatencyBound LAT: closed window [tIn, T]
                assert(lat_cnt + {{(LAT_W-1){1'b0}}, !out_stall} <= LAT[LAT_W-1:0]);
`endif
                if (!out_stall) lat_cnt <= lat_cnt + {{(LAT_W-1){1'b0}}, 1'b1};
            end
        end else begin
`ifdef PROP_SAFETY
            if (out_fire) assert(o_data != magic_val);
`endif
        end
    end

    // -------------------------------------------------------------------------
    // Stage.AcceptBound ACC: closed window [t, T]
    // -------------------------------------------------------------------------
    reg [ACC_W-1:0] acc_cnt = {ACC_W{1'b0}};
    always @(posedge i_clk) begin
        if (in_stall) begin
`ifdef PROP_ACCEPT
            assert(acc_cnt + {{(ACC_W-1){1'b0}}, !out_stall} <= ACC[ACC_W-1:0]);
`endif
            if (!out_stall) acc_cnt <= acc_cnt + {{(ACC_W-1){1'b0}}, 1'b1};
        end else begin
            acc_cnt <= {ACC_W{1'b0}};
        end
    end

    // -------------------------------------------------------------------------
    // Stage.OutStable: output satisfies Chan.SourceStable
    // -------------------------------------------------------------------------
    reg prev_out_stall = 1'b0;
    reg [DW-1:0] prev_out_data = {DW{1'b0}};
    always @(posedge i_clk) begin
        prev_out_stall <= out_stall;
        prev_out_data  <= o_data;
`ifdef PROP_OUT_STABLE
        if (prev_out_stall) begin
            assert(o_valid);
            assert(o_data == prev_out_data);
        end
`endif
    end

endmodule
