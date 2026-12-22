// Formal property wrapper for verilog-axis `axis_arb_mux` (ARB_TYPE_ROUND_ROBIN=1, LAST_ENABLE=1).
// Mirrors StreamLib/Spec/Chan.lean, StreamLib/Spec/Contracts.lean, and StreamLib/Spec/Arbiter.lean (v3 / ADR-002).
//
// Lean contract mapping:
//   - SourceStable assumption -> StreamLib.Chan.SourceStable / ArbStage.Admissible
//   - MaxPacket + PacketContinuous assumptions (active under PROP_BOUNDED_WAIT)
//                             -> StreamLib.Chan.MaxPacket, StreamLib.Chan.PacketContinuous,
//                                and StreamLib.ArbStage.PacketAdmissible (ADR-002 (a))
//   - PROP_SAFETY             -> StreamLib.ArbStage.RefinesMerge (per-port ordering, no drop/dup/invent,
//                                no packet interleaving) and StreamLib.ArbStage.Capacity (CAP = S_COUNT + 2),
//                                stated under plain ArbStage.Admissible (no packet discipline assumed)
//   - PROP_OUT_STABLE         -> StreamLib.ArbStage.OutStable (output satisfies Chan.SourceStable)
//   - PROP_BOUNDED_WAIT       -> StreamLib.ArbStage.BoundedWait (per-port stall-relative wait bound W
//                                under ArbStage.PacketAdmissible)

`ifndef PROP_SAFETY
`ifndef PROP_OUT_STABLE
`ifndef PROP_BOUNDED_WAIT
`define PROP_SAFETY
`define PROP_OUT_STABLE
`define PROP_BOUNDED_WAIT
`endif
`endif
`endif

module axis_arb_mux_prop #(
    parameter S_COUNT = 2,
    parameter DATA_WIDTH = 8,
    parameter ARB_TYPE_ROUND_ROBIN = 1,
    parameter ARB_LSB_HIGH_PRIORITY = 1,
    parameter MAX_PKT = 2,
    parameter GAP = 0,
    parameter CAP = S_COUNT + 2,
    parameter WAIT_BOUND = ((S_COUNT - 1) * ((MAX_PKT - 1) * (GAP + 1) + 1)) + 1
) (
    input  wire                          clk,
    input  wire [S_COUNT*DATA_WIDTH-1:0] s_axis_tdata,
    input  wire [S_COUNT-1:0]            s_axis_tvalid,
    output wire [S_COUNT-1:0]            s_axis_tready,
    input  wire [S_COUNT-1:0]            s_axis_tlast,
    output wire [DATA_WIDTH-1:0]         m_axis_tdata,
    output wire                          m_axis_tvalid,
    input  wire                          m_axis_tready,
    output wire                          m_axis_tlast
);
    // Reset is tied low from cycle 0: `axis_arb_mux` and `arbiter` initialize
    // all state registers to their exact reset values, matching `ArbStage.init`.
    axis_arb_mux #(
        .S_COUNT(S_COUNT),
        .DATA_WIDTH(DATA_WIDTH),
        .KEEP_ENABLE(0),
        .ID_ENABLE(0),
        .DEST_ENABLE(0),
        .USER_ENABLE(0),
        .LAST_ENABLE(1),
        .UPDATE_TID(0),
        .ARB_TYPE_ROUND_ROBIN(ARB_TYPE_ROUND_ROBIN),
        .ARB_LSB_HIGH_PRIORITY(ARB_LSB_HIGH_PRIORITY)
    ) dut (
        .clk(clk),
        .rst(1'b0),
        .s_axis_tdata(s_axis_tdata),
        .s_axis_tkeep({S_COUNT{1'b1}}),
        .s_axis_tvalid(s_axis_tvalid),
        .s_axis_tready(s_axis_tready),
        .s_axis_tlast(s_axis_tlast),
        .s_axis_tid({(S_COUNT*8){1'b0}}),
        .s_axis_tdest({(S_COUNT*8){1'b0}}),
        .s_axis_tuser({S_COUNT{1'b0}}),
        .m_axis_tdata(m_axis_tdata),
        .m_axis_tkeep(),
        .m_axis_tvalid(m_axis_tvalid),
        .m_axis_tready(m_axis_tready),
        .m_axis_tlast(m_axis_tlast),
        .m_axis_tid(),
        .m_axis_tdest(),
        .m_axis_tuser()
    );

    wire [S_COUNT-1:0] in_fire  = s_axis_tvalid & s_axis_tready;
    wire [S_COUNT-1:0] in_stall = s_axis_tvalid & ~s_axis_tready;
    wire out_fire  = m_axis_tvalid && m_axis_tready;
    wire out_stall = m_axis_tvalid && !m_axis_tready;

    // -------------------------------------------------------------------------
    // Environment assumption: StreamLib.ArbStage.Admissible (per-port SourceStable)
    //   ∀ i t, (inChan i).stall t = true → valid (t+1) ∧ data (t+1) = data t
    //   (here the beat payload α carries both tdata and tlast)
    // -------------------------------------------------------------------------
    reg [S_COUNT-1:0]            prev_in_stall = {S_COUNT{1'b0}};
    reg [S_COUNT*DATA_WIDTH-1:0] prev_in_data  = {(S_COUNT*DATA_WIDTH){1'b0}};
    reg [S_COUNT-1:0]            prev_in_last  = {S_COUNT{1'b0}};

    genvar gi;
    generate
        for (gi = 0; gi < S_COUNT; gi = gi + 1) begin : gen_src_stable
            always @(posedge clk) begin
                prev_in_stall[gi] <= in_stall[gi];
                prev_in_data[gi*DATA_WIDTH +: DATA_WIDTH] <= s_axis_tdata[gi*DATA_WIDTH +: DATA_WIDTH];
                prev_in_last[gi]  <= s_axis_tlast[gi];
            end
            always @(*) begin
                if (prev_in_stall[gi]) begin
                    assume(s_axis_tvalid[gi]);
                    assume(s_axis_tdata[gi*DATA_WIDTH +: DATA_WIDTH] == prev_in_data[gi*DATA_WIDTH +: DATA_WIDTH]);
                    assume(s_axis_tlast[gi] == prev_in_last[gi]);
                end
            end
        end
    endgenerate

`ifdef PROP_BOUNDED_WAIT
    // -------------------------------------------------------------------------
    // ADR-002 (a) source assumptions: StreamLib.ArbStage.PacketAdmissible
    //   (a) isLast := tlast
    //   (b) Chan.MaxPacket (openBeats < MAX_PKT)
    //   (c) Chan.PacketContinuous (while 0 < openBeats, valid rises within GAP cycles)
    // Only assumed for PROP_BOUNDED_WAIT; PROP_SAFETY and PROP_OUT_STABLE hold
    // under plain ArbStage.Admissible without packet discipline.
    // -------------------------------------------------------------------------
    localparam PKT_W = $clog2(MAX_PKT + 2) + 1;
    localparam GAP_W = $clog2(GAP + 2) + 1;

    reg [PKT_W-1:0] open_beats [0:S_COUNT-1];
    reg [GAP_W-1:0] gap_cnt    [0:S_COUNT-1];

    integer pi;
    initial begin
        for (pi = 0; pi < S_COUNT; pi = pi + 1) begin
            open_beats[pi] = {PKT_W{1'b0}};
            gap_cnt[pi]    = {GAP_W{1'b0}};
        end
    end

    generate
        for (gi = 0; gi < S_COUNT; gi = gi + 1) begin : gen_pkt_assumptions
            always @(*) begin
                // Chan.MaxPacket: at most MAX_PKT - 1 non-last beats transferred before a tlast beat
                if (s_axis_tvalid[gi] && (open_beats[gi] == MAX_PKT[PKT_W-1:0] - {{(PKT_W-1){1'b0}}, 1'b1})) begin
                    assume(s_axis_tlast[gi]);
                end
                // Chan.PacketContinuous: once a packet has started (0 < openBeats),
                // valid must assert within GAP cycles
                if ((open_beats[gi] != {PKT_W{1'b0}}) && (gap_cnt[gi] >= GAP[GAP_W-1:0])) begin
                    assume(s_axis_tvalid[gi]);
                end
            end

            wire [PKT_W-1:0] open_next = in_fire[gi]
                ? (s_axis_tlast[gi] ? {PKT_W{1'b0}} : (open_beats[gi] + {{(PKT_W-1){1'b0}}, 1'b1}))
                : open_beats[gi];

            always @(posedge clk) begin
                open_beats[gi] <= open_next;
                if (open_next == {PKT_W{1'b0}}) begin
                    gap_cnt[gi] <= {GAP_W{1'b0}};
                end else if (s_axis_tvalid[gi]) begin
                    gap_cnt[gi] <= {GAP_W{1'b0}};
                end else begin
                    gap_cnt[gi] <= gap_cnt[gi] + {{(GAP_W-1){1'b0}}, 1'b1};
                end
            end
        end
    endgenerate
`endif

    // -------------------------------------------------------------------------
    // PROP_SAFETY: StreamLib.ArbStage.Capacity (CAP = S_COUNT + 2) and
    //              StreamLib.ArbStage.RefinesMerge
    //
    // Uses three distinct data-independent (* anyconst *) markers (magic_a,
    // magic_b, magic_c), each transferred at most once across all ports:
    //   1. No spurious output & total occupancy in [0, CAP].
    //   2. Per-port ordering & data/tlast integrity: if magic_a and magic_b both
    //      enter on the same port p (magic_a before magic_b), magic_a exits
    //      before magic_b, with matching tlast, neither dropped nor duplicated.
    //   3. No packet interleaving: if magic_a (with !tlast) and magic_b enter on
    //      port p in the SAME packet (no tlast on p between them), and magic_c
    //      enters on a different port q != p, then magic_c cannot exit strictly
    //      between magic_a and magic_b.
    // -------------------------------------------------------------------------
`ifdef PROP_SAFETY
    localparam OCC_W = $clog2(CAP + S_COUNT + 2) + 1;
    localparam PORT_W = (S_COUNT > 1) ? $clog2(S_COUNT) : 1;

    reg [OCC_W-1:0] total_occ = {OCC_W{1'b0}};

    reg [OCC_W-1:0] in_fire_sum;
    integer fi;
    always @(*) begin
        in_fire_sum = {OCC_W{1'b0}};
        for (fi = 0; fi < S_COUNT; fi = fi + 1)
            in_fire_sum = in_fire_sum + {{(OCC_W-1){1'b0}}, in_fire[fi]};
    end
    wire [OCC_W-1:0] total_occ_next = total_occ + in_fire_sum - {{(OCC_W-1){1'b0}}, out_fire};

    (* anyconst *) reg [PORT_W-1:0]     magic_port;
    (* anyconst *) reg [DATA_WIDTH-1:0] magic_a;
    wire [DATA_WIDTH-1:0] magic_b = magic_a ^ {{(DATA_WIDTH-1){1'b0}}, 1'b1};
    wire [DATA_WIDTH-1:0] magic_c = magic_a ^ {{(DATA_WIDTH-2){1'b0}}, 2'b10};

    always @(*) begin
        assume({{(32-PORT_W){1'b0}}, magic_port} < S_COUNT);
    end

    localparam [1:0] ST_IDLE = 2'd0, ST_FLIGHT = 2'd1, ST_DONE = 2'd2;
    reg [1:0] st_a = ST_IDLE, st_b = ST_IDLE, st_c = ST_IDLE;
    reg last_a = 1'b0, last_b = 1'b0, last_c = 1'b0;
    reg a_before_b      = 1'b0;
    reg ab_same_pkt     = 1'b0;
    reg pkt_open_from_a = 1'b0;

    reg [OCC_W-1:0] cnt_offer_c;
    reg fire_c;
    reg fire_last_c;

    always @(*) begin
        // magic_a and magic_b are dedicated to magic_port (at most once each)
        for (fi = 0; fi < S_COUNT; fi = fi + 1) begin
            if (s_axis_tvalid[fi]) begin
                if (fi[PORT_W-1:0] != magic_port) begin
                    assume(s_axis_tdata[fi*DATA_WIDTH +: DATA_WIDTH] != magic_a);
                    assume(s_axis_tdata[fi*DATA_WIDTH +: DATA_WIDTH] != magic_b);
                end else begin
                    assume(s_axis_tdata[fi*DATA_WIDTH +: DATA_WIDTH] != magic_c);
                    if (st_a != ST_IDLE) assume(s_axis_tdata[fi*DATA_WIDTH +: DATA_WIDTH] != magic_a);
                    if (st_b != ST_IDLE) assume(s_axis_tdata[fi*DATA_WIDTH +: DATA_WIDTH] != magic_b);
                end
            end
        end

        // magic_c appears at most once across ports != magic_port
        cnt_offer_c = {OCC_W{1'b0}};
        fire_c = 1'b0;
        fire_last_c = 1'b0;
        for (fi = 0; fi < S_COUNT; fi = fi + 1) begin
            if ((fi[PORT_W-1:0] != magic_port) && s_axis_tvalid[fi] &&
                (s_axis_tdata[fi*DATA_WIDTH +: DATA_WIDTH] == magic_c)) begin
                cnt_offer_c = cnt_offer_c + {{(OCC_W-1){1'b0}}, 1'b1};
                if (in_fire[fi]) begin
                    fire_c = 1'b1;
                    fire_last_c = s_axis_tlast[fi];
                end
            end
        end
        assume(cnt_offer_c <= {{(OCC_W-1){1'b0}}, 1'b1});
        if (st_c != ST_IDLE) assume(cnt_offer_c == {OCC_W{1'b0}});
    end

    wire fire_a      = in_fire[magic_port] && (s_axis_tdata[magic_port*DATA_WIDTH +: DATA_WIDTH] == magic_a);
    wire fire_last_a = s_axis_tlast[magic_port];
    wire fire_b      = in_fire[magic_port] && (s_axis_tdata[magic_port*DATA_WIDTH +: DATA_WIDTH] == magic_b);
    wire fire_last_b = s_axis_tlast[magic_port];

    wire out_is_a = out_fire && (m_axis_tdata == magic_a);
    wire out_is_b = out_fire && (m_axis_tdata == magic_b);
    wire out_is_c = out_fire && (m_axis_tdata == magic_c);

    always @(posedge clk) begin
        total_occ <= total_occ_next;

        // ArbStage.Capacity & NoSpurious
        assert(!(total_occ == {OCC_W{1'b0}} && out_fire && in_fire_sum == {OCC_W{1'b0}}));
        assert(total_occ_next <= CAP[OCC_W-1:0]);

        // Marker A transitions & assertions
        if (st_a == ST_IDLE) begin
            assert(!out_is_a);
            if (fire_a) begin
                st_a <= ST_FLIGHT;
                last_a <= fire_last_a;
                pkt_open_from_a <= !fire_last_a;
            end
        end else if (st_a == ST_FLIGHT) begin
            if (out_is_a) begin
                assert(m_axis_tlast == last_a);
                st_a <= ST_DONE;
            end else begin
                assert(total_occ_next != {OCC_W{1'b0}});
            end
        end else begin
            assert(!out_is_a);
        end

        // Track whether magic_port stays in the same packet until magic_b arrives
        if (st_a != ST_IDLE && st_b == ST_IDLE) begin
            if (fire_b && pkt_open_from_a) begin
                ab_same_pkt <= 1'b1;
            end
            if (in_fire[magic_port] && s_axis_tlast[magic_port] && !fire_b) begin
                pkt_open_from_a <= 1'b0;
            end
        end

        // Marker B transitions & per-port ordering assertion
        if (st_b == ST_IDLE) begin
            assert(!out_is_b);
            if (fire_b) begin
                st_b <= ST_FLIGHT;
                last_b <= fire_last_b;
                if (st_a != ST_IDLE) begin
                    a_before_b <= 1'b1;
                end
            end
        end else if (st_b == ST_FLIGHT) begin
            if (out_is_b) begin
                assert(m_axis_tlast == last_b);
                // Per-port ordering on magic_port: A preceded B, so A must have exited first
                if (a_before_b) begin
                    assert(st_a == ST_DONE);
                end
                st_b <= ST_DONE;
            end else begin
                assert(total_occ_next != {OCC_W{1'b0}});
            end
        end else begin
            assert(!out_is_b);
        end

        // Marker C transitions & no-packet-interleaving assertion
        if (st_c == ST_IDLE) begin
            assert(!out_is_c);
            if (fire_c) begin
                st_c <= ST_FLIGHT;
                last_c <= fire_last_c;
            end
        end else if (st_c == ST_FLIGHT) begin
            if (out_is_c) begin
                assert(m_axis_tlast == last_c);
                // Packet atomicity: if A and B are in the same packet on magic_port,
                // beat C from another port cannot exit strictly between A and B.
                if (ab_same_pkt) begin
                    assert(!(st_a == ST_DONE && st_b != ST_DONE));
                end
                st_c <= ST_DONE;
            end else begin
                assert(total_occ_next != {OCC_W{1'b0}});
            end
        end else begin
            assert(!out_is_c);
        end
    end
`endif

    // -------------------------------------------------------------------------
    // PROP_BOUNDED_WAIT: StreamLib.ArbStage.BoundedWait WAIT_BOUND
    //   ∀ e, PacketAdmissible isLast MAX_PKT GAP e → ∀ i t, inValid i t = true →
    //     ∀ T, t + W + out.stalls t (T + 1) ≤ T → (inChan i).count t < (inChan i).count (T + 1)
    // -------------------------------------------------------------------------
`ifdef PROP_BOUNDED_WAIT
    localparam WAIT_W = $clog2(WAIT_BOUND + 2) + 1;
    reg [WAIT_W-1:0] wait_cnt [0:S_COUNT-1];
    integer wi;
    initial begin
        for (wi = 0; wi < S_COUNT; wi = wi + 1)
            wait_cnt[wi] = {WAIT_W{1'b0}};
    end
    generate
        for (gi = 0; gi < S_COUNT; gi = gi + 1) begin : gen_bounded_wait
            always @(posedge clk) begin
                if (in_stall[gi]) begin
                    assert(wait_cnt[gi] + {{(WAIT_W-1){1'b0}}, !out_stall} <= WAIT_BOUND[WAIT_W-1:0]);
                    if (!out_stall)
                        wait_cnt[gi] <= wait_cnt[gi] + {{(WAIT_W-1){1'b0}}, 1'b1};
                end else begin
                    wait_cnt[gi] <= {WAIT_W{1'b0}};
                end
            end
        end
    endgenerate
`endif

    // -------------------------------------------------------------------------
    // PROP_OUT_STABLE: StreamLib.ArbStage.OutStable (output satisfies Chan.SourceStable)
    // -------------------------------------------------------------------------
    reg prev_out_stall = 1'b0;
    reg [DATA_WIDTH-1:0] prev_out_data = {DATA_WIDTH{1'b0}};
    reg prev_out_last = 1'b0;
    always @(posedge clk) begin
        prev_out_stall <= out_stall;
        prev_out_data  <= m_axis_tdata;
        prev_out_last  <= m_axis_tlast;
`ifdef PROP_OUT_STABLE
        if (prev_out_stall) begin
            assert(m_axis_tvalid);
            assert(m_axis_tdata == prev_out_data);
            assert(m_axis_tlast == prev_out_last);
        end
`endif
    end

endmodule
