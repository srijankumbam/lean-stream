// Formal property wrapper for verilog-axis `axis_adapter` (bypass, upsize, downsize).
// Mirrors StreamLib/Spec/Chan.lean, StreamLib/Spec/Contracts.lean, and StreamLib/Spec/BeatMap.lean (v3 / ADR-002).
//
// Lean contract mapping:
//   - SourceStable assumption -> StreamLib.Chan.SourceStable / Stage.Admissible
//   - PROP_SAFETY             -> StreamLib.Stage.Refines (beat-mapped chunking/unpacking/bypass)
//                                and StreamLib.Stage.CapacityMap (BeatMap.ofSpec F) C
//   - PROP_OUT_STABLE         -> StreamLib.Stage.OutStable
//   - PROP_LATENCY            -> StreamLib.Stage.LatencyBoundMap (BeatMap.ofSpec F) L
//                                (closed window [tIn, T] from completing input transfer to output beat j)
//   - PROP_ACCEPT             -> StreamLib.Stage.AcceptBound A (closed window [t, T])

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

module axis_adapter_prop #(
    parameter S_DATA_WIDTH  = 8,
    parameter S_KEEP_ENABLE = (S_DATA_WIDTH > 8),
    parameter S_KEEP_WIDTH  = ((S_DATA_WIDTH + 7) / 8),
    parameter M_DATA_WIDTH  = 32,
    parameter M_KEEP_ENABLE = (M_DATA_WIDTH > 8),
    parameter M_KEEP_WIDTH  = ((M_DATA_WIDTH + 7) / 8),
    parameter S_BYTE_LANES  = S_KEEP_ENABLE ? S_KEEP_WIDTH : 1,
    parameter M_BYTE_LANES  = M_KEEP_ENABLE ? M_KEEP_WIDTH : 1,
    parameter SEG_COUNT     = (M_BYTE_LANES == S_BYTE_LANES) ? 1 :
                              ((M_BYTE_LANES > S_BYTE_LANES) ? (M_BYTE_LANES / S_BYTE_LANES) :
                                                               (S_BYTE_LANES / M_BYTE_LANES)),
    parameter CAP           = (M_BYTE_LANES == S_BYTE_LANES) ? 0 :
                              ((M_BYTE_LANES > S_BYTE_LANES) ? 2 : (SEG_COUNT + 1)),
    parameter LAT           = (M_BYTE_LANES == S_BYTE_LANES) ? 0 :
                              ((M_BYTE_LANES > S_BYTE_LANES) ? 1 : SEG_COUNT),
    parameter ACC           = (M_BYTE_LANES == S_BYTE_LANES) ? 0 :
                              ((M_BYTE_LANES > S_BYTE_LANES) ? 1 : SEG_COUNT)
) (
    input  wire                    clk,
    input  wire [S_DATA_WIDTH-1:0] s_axis_tdata,
    input  wire [S_KEEP_WIDTH-1:0] s_axis_tkeep,
    input  wire                    s_axis_tvalid,
    output wire                    s_axis_tready,
    input  wire                    s_axis_tlast,
    output wire [M_DATA_WIDTH-1:0] m_axis_tdata,
    output wire [M_KEEP_WIDTH-1:0] m_axis_tkeep,
    output wire                    m_axis_tvalid,
    input  wire                    m_axis_tready,
    output wire                    m_axis_tlast
);
    // Reset is tied low from cycle 0: `axis_adapter` initializes all state
    // registers to their exact reset values, matching `StreamLib.Stage.init`.
    axis_adapter #(
        .S_DATA_WIDTH(S_DATA_WIDTH),
        .S_KEEP_ENABLE(S_KEEP_ENABLE),
        .S_KEEP_WIDTH(S_KEEP_WIDTH),
        .M_DATA_WIDTH(M_DATA_WIDTH),
        .M_KEEP_ENABLE(M_KEEP_ENABLE),
        .M_KEEP_WIDTH(M_KEEP_WIDTH),
        .ID_ENABLE(0),
        .DEST_ENABLE(0),
        .USER_ENABLE(0)
    ) dut (
        .clk(clk),
        .rst(1'b0),
        .s_axis_tdata(s_axis_tdata),
        .s_axis_tkeep(s_axis_tkeep),
        .s_axis_tvalid(s_axis_tvalid),
        .s_axis_tready(s_axis_tready),
        .s_axis_tlast(s_axis_tlast),
        .s_axis_tid(8'b0),
        .s_axis_tdest(8'b0),
        .s_axis_tuser(1'b0),
        .m_axis_tdata(m_axis_tdata),
        .m_axis_tkeep(m_axis_tkeep),
        .m_axis_tvalid(m_axis_tvalid),
        .m_axis_tready(m_axis_tready),
        .m_axis_tlast(m_axis_tlast),
        .m_axis_tid(),
        .m_axis_tdest(),
        .m_axis_tuser()
    );

    wire in_fire   = s_axis_tvalid && s_axis_tready;
    wire in_stall  = s_axis_tvalid && !s_axis_tready;
    wire out_fire  = m_axis_tvalid && m_axis_tready;
    wire out_stall = m_axis_tvalid && !m_axis_tready;
    wire [S_KEEP_WIDTH-1:0] s_tkeep_int = S_KEEP_ENABLE ? s_axis_tkeep : {S_KEEP_WIDTH{1'b1}};

    // -------------------------------------------------------------------------
    // Environment assumption: StreamLib.Chan.SourceStable (Stage.Admissible)
    // -------------------------------------------------------------------------
    reg prev_in_stall = 1'b0;
    reg [S_DATA_WIDTH-1:0] prev_in_data = {S_DATA_WIDTH{1'b0}};
    reg [S_KEEP_WIDTH-1:0] prev_in_keep = {S_KEEP_WIDTH{1'b0}};
    reg prev_in_last = 1'b0;
    always @(posedge clk) begin
        prev_in_stall <= in_stall;
        prev_in_data  <= s_axis_tdata;
        prev_in_keep  <= s_axis_tkeep;
        prev_in_last  <= s_axis_tlast;
    end
    always @(*) begin
        if (prev_in_stall) begin
            assume(s_axis_tvalid);
            assume(s_axis_tdata == prev_in_data);
            if (S_KEEP_ENABLE) assume(s_axis_tkeep == prev_in_keep);
            assume(s_axis_tlast == prev_in_last);
        end
    end

    localparam OCC_W = $clog2(CAP + SEG_COUNT + 2) + 1;
    localparam LAT_W = $clog2(LAT + 2) + 1;
    localparam ACC_W = $clog2(ACC + 2) + 1;

    // -------------------------------------------------------------------------
    // Mode-specific BeatMap monitors: Refines, CapacityMap, LatencyBoundMap
    // -------------------------------------------------------------------------
    generate
        if (M_BYTE_LANES == S_BYTE_LANES) begin : gen_bypass
            // 1:1 combinational bypass (BeatMap.oneToOne; CAP=0, LAT=0, ACC=0)
            always @(posedge clk) begin
`ifdef PROP_SAFETY
                assert(in_fire == out_fire);
                if (out_fire) begin
                    assert(m_axis_tdata == s_axis_tdata);
                    assert(m_axis_tlast == s_axis_tlast);
                    if (M_KEEP_ENABLE && S_KEEP_ENABLE)
                        assert(m_axis_tkeep == s_axis_tkeep);
                end
`endif
`ifdef PROP_LATENCY
                if (in_fire) begin
                    assert(out_fire || (LAT > 0));
                end
`endif
            end

        end else if (M_BYTE_LANES > S_BYTE_LANES) begin : gen_upsize
            // Upsizing: SEG_COUNT input beats (or fewer at tlast) determine 1 output beat.
            // Mirrors Stage.Refines, Stage.CapacityMap (C=2), Stage.LatencyBoundMap (L=1).
            localparam SEG_DATA_W = S_DATA_WIDTH;
            localparam SEG_KEEP_W = S_BYTE_LANES;
            localparam SEG_IDX_W  = (SEG_COUNT > 1) ? $clog2(SEG_COUNT) : 1;

            reg [SEG_IDX_W-1:0] in_seg = {SEG_IDX_W{1'b0}};
            wire word_complete = in_fire && (s_axis_tlast || (in_seg == SEG_COUNT - 1));

            reg [OCC_W-1:0] out_occ = {OCC_W{1'b0}};
            wire [OCC_W-1:0] out_occ_after_out = out_occ - {{(OCC_W-1){1'b0}}, out_fire};
            wire [OCC_W-1:0] out_occ_next = out_occ + {{(OCC_W-1){1'b0}}, word_complete} - {{(OCC_W-1){1'b0}}, out_fire};

            (* anyconst *) reg [SEG_DATA_W-1:0] magic_val;
            localparam [1:0] TR_IDLE = 2'd0, TR_ASSEMBLE = 2'd1, TR_FLIGHT = 2'd2, TR_DONE = 2'd3;
            reg [1:0] tr_state = TR_IDLE;
            reg [SEG_IDX_W-1:0] tr_seg = {SEG_IDX_W{1'b0}};
            reg [SEG_KEEP_W-1:0] tr_keep = {SEG_KEEP_W{1'b0}};
            reg tr_last = 1'b0;
            reg [OCC_W-1:0] tr_pos = {OCC_W{1'b0}};
            reg [LAT_W-1:0] lat_cnt = {LAT_W{1'b0}};

            always @(*) begin
                if (tr_state != TR_IDLE && s_axis_tvalid)
                    assume(s_axis_tdata != magic_val);
            end

            wire tr_capture_beat = (tr_state == TR_IDLE) && in_fire && (s_axis_tdata == magic_val);
            wire tr_exit_now     = (tr_state == TR_FLIGHT) && out_fire && (tr_pos == {OCC_W{1'b0}});

            integer si;
            always @(posedge clk) begin
                if (word_complete)
                    in_seg <= {SEG_IDX_W{1'b0}};
                else if (in_fire)
                    in_seg <= in_seg + {{(SEG_IDX_W-1){1'b0}}, 1'b1};

                out_occ <= out_occ_next;

`ifdef PROP_SAFETY
                // Stage.NoSpurious & Stage.CapacityMap
                assert(!(out_occ == {OCC_W{1'b0}} && out_fire && !word_complete));
                assert(out_occ_next <= CAP[OCC_W-1:0]);
`endif

                if (tr_state == TR_IDLE) begin
`ifdef PROP_SAFETY
                    if (out_fire) begin
                        for (si = 0; si < SEG_COUNT; si = si + 1)
                            if (m_axis_tkeep[si*SEG_KEEP_W +: SEG_KEEP_W] != {SEG_KEEP_W{1'b0}})
                                assert(m_axis_tdata[si*SEG_DATA_W +: SEG_DATA_W] != magic_val);
                    end
`endif
                    if (tr_capture_beat) begin
                        tr_seg  <= in_seg;
                        tr_keep <= s_tkeep_int;
                        if (word_complete) begin
                            tr_state <= TR_FLIGHT;
                            tr_last  <= s_axis_tlast;
                            tr_pos   <= out_occ_after_out;
                            if (!out_stall) begin
`ifdef PROP_LATENCY
                                assert(LAT > 0);
`endif
                                lat_cnt <= {{(LAT_W-1){1'b0}}, 1'b1};
                            end else begin
                                lat_cnt <= {LAT_W{1'b0}};
                            end
                        end else begin
                            tr_state <= TR_ASSEMBLE;
                        end
                    end
                end else if (tr_state == TR_ASSEMBLE) begin
`ifdef PROP_SAFETY
                    if (out_fire) begin
                        for (si = 0; si < SEG_COUNT; si = si + 1)
                            if (m_axis_tkeep[si*SEG_KEEP_W +: SEG_KEEP_W] != {SEG_KEEP_W{1'b0}})
                                assert(m_axis_tdata[si*SEG_DATA_W +: SEG_DATA_W] != magic_val);
                    end
`endif
                    if (word_complete) begin
                        // Chan.CompletesAt N j tIn: completing beat finishes the output word
                        tr_state <= TR_FLIGHT;
                        tr_last  <= s_axis_tlast;
                        tr_pos   <= out_occ_after_out;
                        if (!out_stall) begin
`ifdef PROP_LATENCY
                            assert(LAT > 0);
`endif
                            lat_cnt <= {{(LAT_W-1){1'b0}}, 1'b1};
                        end else begin
                            lat_cnt <= {LAT_W{1'b0}};
                        end
                    end
                end else if (tr_state == TR_FLIGHT) begin
                    if (out_fire) begin
                        if (tr_pos == {OCC_W{1'b0}}) begin
`ifdef PROP_SAFETY
                            assert(m_axis_tdata[tr_seg*SEG_DATA_W +: SEG_DATA_W] == magic_val);
                            if (M_KEEP_ENABLE)
                                assert(m_axis_tkeep[tr_seg*SEG_KEEP_W +: SEG_KEEP_W] == tr_keep);
                            assert(m_axis_tlast == tr_last);
                            for (si = 0; si < SEG_COUNT; si = si + 1) begin
                                if (si != tr_seg && m_axis_tkeep[si*SEG_KEEP_W +: SEG_KEEP_W] != {SEG_KEEP_W{1'b0}})
                                    assert(m_axis_tdata[si*SEG_DATA_W +: SEG_DATA_W] != magic_val);
                            end
`endif
                            tr_state <= TR_DONE;
                        end else begin
`ifdef PROP_SAFETY
                            for (si = 0; si < SEG_COUNT; si = si + 1)
                                if (m_axis_tkeep[si*SEG_KEEP_W +: SEG_KEEP_W] != {SEG_KEEP_W{1'b0}})
                                    assert(m_axis_tdata[si*SEG_DATA_W +: SEG_DATA_W] != magic_val);
`endif
                            tr_pos <= tr_pos - {{(OCC_W-1){1'b0}}, 1'b1};
                        end
                    end else begin
`ifdef PROP_SAFETY
                        assert(out_occ_next != {OCC_W{1'b0}});
`endif
                    end
                    if (!tr_exit_now) begin
`ifdef PROP_LATENCY
                        // Stage.LatencyBoundMap LAT: closed window [tIn, T]
                        assert(lat_cnt + {{(LAT_W-1){1'b0}}, !out_stall} <= LAT[LAT_W-1:0]);
`endif
                        if (!out_stall) lat_cnt <= lat_cnt + {{(LAT_W-1){1'b0}}, 1'b1};
                    end
                end else begin
`ifdef PROP_SAFETY
                    if (out_fire) begin
                        for (si = 0; si < SEG_COUNT; si = si + 1)
                            if (m_axis_tkeep[si*SEG_KEEP_W +: SEG_KEEP_W] != {SEG_KEEP_W{1'b0}})
                                assert(m_axis_tdata[si*SEG_DATA_W +: SEG_DATA_W] != magic_val);
                    end
`endif
                end
            end

        end else begin : gen_downsize
            // Downsizing: 1 input word determines `num_beats` in [1, SEG_COUNT] output beats.
            // Mirrors Stage.Refines, Stage.CapacityMap (C=SEG_COUNT+1), Stage.LatencyBoundMap (L=SEG_COUNT).
            localparam SEG_DATA_W = M_DATA_WIDTH;
            localparam SEG_KEEP_W = M_BYTE_LANES;
            localparam SEG_IDX_W  = (SEG_COUNT > 1) ? $clog2(SEG_COUNT) : 1;
            localparam NB_W       = $clog2(SEG_COUNT + 1) + 1;

            reg [NB_W-1:0] num_beats;
            integer bi;
            always @(*) begin
                num_beats = {{(NB_W-1){1'b0}}, 1'b1};
                if (S_KEEP_ENABLE) begin
                    for (bi = 1; bi < SEG_COUNT; bi = bi + 1) begin
                        if ((s_tkeep_int >> (bi * SEG_KEEP_W)) != {S_KEEP_WIDTH{1'b0}})
                            num_beats = bi[NB_W-1:0] + {{(NB_W-1){1'b0}}, 1'b1};
                    end
                end else begin
                    num_beats = SEG_COUNT[NB_W-1:0];
                end
            end

            reg [OCC_W-1:0] out_occ = {OCC_W{1'b0}};
            wire [OCC_W-1:0] out_occ_after_out = out_occ - {{(OCC_W-1){1'b0}}, out_fire};
            wire [OCC_W-1:0] out_occ_next = out_occ
                + (in_fire ? {{(OCC_W-NB_W){1'b0}}, num_beats} : {OCC_W{1'b0}})
                - {{(OCC_W-1){1'b0}}, out_fire};

            (* anyconst *) reg [SEG_DATA_W-1:0] magic_val;
            (* anyconst *) reg [SEG_IDX_W-1:0]  magic_seg;
            localparam [1:0] TR_IDLE = 2'd0, TR_FLIGHT = 2'd1, TR_DONE = 2'd2;
            reg [1:0] tr_state = TR_IDLE;
            reg tr_last = 1'b0;
            reg [OCC_W-1:0] tr_pos = {OCC_W{1'b0}};
            reg [LAT_W-1:0] lat_cnt = {LAT_W{1'b0}};

            integer si;
            always @(*) begin
                if (s_axis_tvalid) begin
                    for (si = 0; si < SEG_COUNT; si = si + 1) begin
                        if (si[NB_W-1:0] < num_beats) begin
                            if (tr_state != TR_IDLE || si[SEG_IDX_W-1:0] != magic_seg)
                                assume(s_axis_tdata[si*SEG_DATA_W +: SEG_DATA_W] != magic_val);
                        end
                    end
                end
            end

            wire tr_capture = (tr_state == TR_IDLE) && in_fire
                && ({{(NB_W-SEG_IDX_W){1'b0}}, magic_seg} < num_beats)
                && (s_axis_tdata[magic_seg*SEG_DATA_W +: SEG_DATA_W] == magic_val);
            wire tr_exit_now = (tr_state == TR_FLIGHT) && out_fire && (tr_pos == {OCC_W{1'b0}});

            always @(posedge clk) begin
                out_occ <= out_occ_next;

`ifdef PROP_SAFETY
                // Stage.NoSpurious & Stage.CapacityMap
                assert(!(out_occ == {OCC_W{1'b0}} && out_fire && !in_fire));
                assert(out_occ_next <= CAP[OCC_W-1:0]);
`endif

                if (tr_state == TR_IDLE) begin
`ifdef PROP_SAFETY
                    if (out_fire) assert(m_axis_tdata != magic_val);
`endif
                    if (tr_capture) begin
                        tr_state <= TR_FLIGHT;
                        tr_pos   <= out_occ_after_out + {{(OCC_W-SEG_IDX_W){1'b0}}, magic_seg};
                        tr_last  <= s_axis_tlast && ({{(NB_W-SEG_IDX_W){1'b0}}, magic_seg} == (num_beats - {{(NB_W-1){1'b0}}, 1'b1}));
                        if (!out_stall) begin
`ifdef PROP_LATENCY
                            assert(LAT > 0);
`endif
                            lat_cnt <= {{(LAT_W-1){1'b0}}, 1'b1};
                        end else begin
                            lat_cnt <= {LAT_W{1'b0}};
                        end
                    end
                end else if (tr_state == TR_FLIGHT) begin
                    if (out_fire) begin
                        if (tr_pos == {OCC_W{1'b0}}) begin
`ifdef PROP_SAFETY
                            assert(m_axis_tdata == magic_val);
                            assert(m_axis_tlast == tr_last);
`endif
                            tr_state <= TR_DONE;
                        end else begin
`ifdef PROP_SAFETY
                            assert(m_axis_tdata != magic_val);
`endif
                            tr_pos <= tr_pos - {{(OCC_W-1){1'b0}}, 1'b1};
                        end
                    end else begin
`ifdef PROP_SAFETY
                        assert(out_occ_next != {OCC_W{1'b0}});
`endif
                    end
                    if (!tr_exit_now) begin
`ifdef PROP_LATENCY
                        // Stage.LatencyBoundMap LAT: closed window [tIn, T]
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
        end
    endgenerate

    // -------------------------------------------------------------------------
    // PROP_ACCEPT: StreamLib.Stage.AcceptBound ACC (closed window [t, T])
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
    // PROP_OUT_STABLE: StreamLib.Stage.OutStable (output satisfies Chan.SourceStable)
    // -------------------------------------------------------------------------
    reg prev_out_stall = 1'b0;
    reg [M_DATA_WIDTH-1:0] prev_out_data = {M_DATA_WIDTH{1'b0}};
    reg [M_KEEP_WIDTH-1:0] prev_out_keep = {M_KEEP_WIDTH{1'b0}};
    reg prev_out_last = 1'b0;
    always @(posedge clk) begin
        prev_out_stall <= out_stall;
        prev_out_data  <= m_axis_tdata;
        prev_out_keep  <= m_axis_tkeep;
        prev_out_last  <= m_axis_tlast;
`ifdef PROP_OUT_STABLE
        if (prev_out_stall) begin
            assert(m_axis_tvalid);
            assert(m_axis_tdata == prev_out_data);
            if (M_KEEP_ENABLE) assert(m_axis_tkeep == prev_out_keep);
            assert(m_axis_tlast == prev_out_last);
        end
`endif
    end

endmodule
