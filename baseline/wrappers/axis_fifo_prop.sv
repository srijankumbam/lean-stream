// Formal property wrapper for verilog-axis `axis_fifo`.
// Mirrors StreamLib/Spec/Chan.lean and StreamLib/Spec/Contracts.lean (draft v2).
//
// Scope: standard streaming FIFO mode (FRAME_FIFO=0, MARK_WHEN_FULL=0,
// OUTPUT_FIFO_ENABLE=0, PAUSE_ENABLE=0, sidebands disabled).
//
// Lean contract mapping:
//   - SourceStable assumption -> StreamLib.Chan.SourceStable / Stage.Admissible
//   - PROP_SAFETY             -> StreamLib.Stage.Refines (F = id: no drop/dup/reorder)
//                                and StreamLib.Stage.Capacity (C = DEPTH + RAM_PIPELINE + 1)
//   - PROP_OUT_STABLE         -> StreamLib.Stage.OutStable
//   - PROP_LATENCY            -> StreamLib.Stage.LatencyBound (L = DEPTH + RAM_PIPELINE, closed window [tIn, T])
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

module axis_fifo_prop #(
    parameter DEPTH = 4,
    parameter DATA_WIDTH = 8,
    parameter RAM_PIPELINE = 1,
    parameter CAP = (DEPTH + RAM_PIPELINE + 1),
    parameter LAT = (DEPTH + RAM_PIPELINE),
    parameter ACC = 1
) (
    input  wire                  clk,
    input  wire [DATA_WIDTH-1:0] s_axis_tdata,
    input  wire                  s_axis_tvalid,
    output wire                  s_axis_tready,
    output wire [DATA_WIDTH-1:0] m_axis_tdata,
    output wire                  m_axis_tvalid,
    input  wire                  m_axis_tready
);
    // Reset is tied low from cycle 0: `axis_fifo` initializes its control
    // pointers and valid pipeline registers to their exact reset state,
    // matching `StreamLib.Stage.init`.
    axis_fifo #(
        .DEPTH(DEPTH),
        .DATA_WIDTH(DATA_WIDTH),
        .KEEP_ENABLE(0),
        .LAST_ENABLE(0),
        .ID_ENABLE(0),
        .DEST_ENABLE(0),
        .USER_ENABLE(0),
        .RAM_PIPELINE(RAM_PIPELINE),
        .OUTPUT_FIFO_ENABLE(0),
        .FRAME_FIFO(0),
        .DROP_OVERSIZE_FRAME(0),
        .DROP_BAD_FRAME(0),
        .DROP_WHEN_FULL(0),
        .MARK_WHEN_FULL(0),
        .PAUSE_ENABLE(0),
        .FRAME_PAUSE(0)
    ) dut (
        .clk(clk),
        .rst(1'b0),
        .s_axis_tdata(s_axis_tdata),
        .s_axis_tkeep(1'b0),
        .s_axis_tvalid(s_axis_tvalid),
        .s_axis_tready(s_axis_tready),
        .s_axis_tlast(1'b0),
        .s_axis_tid(8'b0),
        .s_axis_tdest(8'b0),
        .s_axis_tuser(1'b0),
        .m_axis_tdata(m_axis_tdata),
        .m_axis_tkeep(),
        .m_axis_tvalid(m_axis_tvalid),
        .m_axis_tready(m_axis_tready),
        .m_axis_tlast(),
        .m_axis_tid(),
        .m_axis_tdest(),
        .m_axis_tuser(),
        .pause_req(1'b0),
        .pause_ack(),
        .status_depth(),
        .status_depth_commit(),
        .status_overflow(),
        .status_bad_frame(),
        .status_good_frame()
    );

    wire in_fire   = s_axis_tvalid && s_axis_tready;
    wire in_stall  = s_axis_tvalid && !s_axis_tready;
    wire out_fire  = m_axis_tvalid && m_axis_tready;
    wire out_stall = m_axis_tvalid && !m_axis_tready;

    // -------------------------------------------------------------------------
    // Environment assumption: StreamLib.Chan.SourceStable (Stage.Admissible)
    // -------------------------------------------------------------------------
    reg prev_in_stall = 1'b0;
    reg [DATA_WIDTH-1:0] prev_in_data = {DATA_WIDTH{1'b0}};
    always @(posedge clk) begin
        prev_in_stall <= in_stall;
        prev_in_data  <= s_axis_tdata;
    end
    always @(*) begin
        if (prev_in_stall) begin
            assume(s_axis_tvalid);
            assume(s_axis_tdata == prev_in_data);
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

    (* anyconst *) reg [DATA_WIDTH-1:0] magic_val;
    localparam [1:0] TR_IDLE = 2'd0, TR_FLIGHT = 2'd1, TR_DONE = 2'd2;
    reg [1:0] tr_state = TR_IDLE;
    reg [OCC_W-1:0] tr_pos = {OCC_W{1'b0}};
    reg [LAT_W-1:0] lat_cnt = {LAT_W{1'b0}};

    always @(*) begin
        if (tr_state != TR_IDLE && s_axis_tvalid)
            assume(s_axis_tdata != magic_val);
    end

    wire tr_capture  = (tr_state == TR_IDLE) && in_fire && (s_axis_tdata == magic_val);
    wire tr_pass_now = tr_capture && (occ == {OCC_W{1'b0}}) && out_fire;
    wire tr_exit_now = (tr_state == TR_FLIGHT) && out_fire && (tr_pos == {OCC_W{1'b0}});

    always @(posedge clk) begin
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
                    assert(m_axis_tdata == magic_val);
`endif
                    tr_state <= TR_DONE;
                end else begin
`ifdef PROP_SAFETY
                    if (out_fire) assert(m_axis_tdata != magic_val);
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
                if (out_fire) assert(m_axis_tdata != magic_val);
`endif
            end
        end else if (tr_state == TR_FLIGHT) begin
            if (out_fire) begin
                if (tr_pos == {OCC_W{1'b0}}) begin
`ifdef PROP_SAFETY
                    assert(m_axis_tdata == magic_val);
`endif
                    tr_state <= TR_DONE;
                end else begin
`ifdef PROP_SAFETY
                    assert(m_axis_tdata != magic_val);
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
            if (out_fire) assert(m_axis_tdata != magic_val);
`endif
        end
    end

    // -------------------------------------------------------------------------
    // Stage.AcceptBound ACC: closed window [t, T]
    // -------------------------------------------------------------------------
    reg [ACC_W-1:0] acc_cnt = {ACC_W{1'b0}};
    always @(posedge clk) begin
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
    reg [DATA_WIDTH-1:0] prev_out_data = {DATA_WIDTH{1'b0}};
    always @(posedge clk) begin
        prev_out_stall <= out_stall;
        prev_out_data  <= m_axis_tdata;
`ifdef PROP_OUT_STABLE
        if (prev_out_stall) begin
            assert(m_axis_tvalid);
            assert(m_axis_tdata == prev_out_data);
        end
`endif
    end
endmodule
