// Strengthening invariants for `axis_srl_fifo_prop` (verilog-axis `axis_srl_fifo`).
// Kept separate from `baseline/wrappers/axis_srl_fifo_prop.sv` so unstrengthened
// T-011 baseline runs remain 100% reproducible.
//
// Internal signals bound via Yosys `flatten; connect -set` after `prep`:
//   DUT internal:
//     - inv_ptr_reg   <- prop.dut.ptr_reg
//     - inv_full_reg  <- prop.dut.full_reg
//     - inv_empty_reg <- prop.dut.empty_reg
//     - inv_data_reg  <- prop.dut.data_reg[0..DEPTH-1] (PROP_SAFETY only)
//   Monitor internal (`axis_srl_fifo_prop`):
//     - inv_occ, inv_tr_state, inv_tr_pos, inv_lat_cnt, inv_acc_cnt,
//       inv_magic_val, inv_prev_out_stall, inv_prev_out_data

module axis_srl_fifo_inv #(
    parameter DATA_WIDTH = 8,
    parameter DEPTH = 4,
    parameter CAP = DEPTH,
    parameter LAT = (DEPTH <= 1 ? 1 : DEPTH - 1),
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
    axis_srl_fifo_prop #(
        .DATA_WIDTH(DATA_WIDTH),
        .DEPTH(DEPTH),
        .CAP(CAP),
        .LAT(LAT),
        .ACC(ACC)
    ) prop (
        .clk(clk),
        .s_axis_tdata(s_axis_tdata),
        .s_axis_tvalid(s_axis_tvalid),
        .s_axis_tready(s_axis_tready),
        .m_axis_tdata(m_axis_tdata),
        .m_axis_tvalid(m_axis_tvalid),
        .m_axis_tready(m_axis_tready)
    );

    localparam PTR_W = $clog2(DEPTH + 1);
    localparam OCC_W = $clog2(CAP + 2) + 1;
    localparam LAT_W = $clog2(LAT + 2) + 1;
    localparam ACC_W = $clog2(ACC + 2) + 1;

    wire [PTR_W-1:0] inv_ptr_reg;
    wire inv_full_reg;
    wire inv_empty_reg;
    wire [DEPTH*DATA_WIDTH-1:0] inv_data_reg;

    wire [OCC_W-1:0] inv_occ;
    wire [1:0] inv_tr_state;
    wire [OCC_W-1:0] inv_tr_pos;
    wire [LAT_W-1:0] inv_lat_cnt;
    wire [ACC_W-1:0] inv_acc_cnt;
    wire [DATA_WIDTH-1:0] inv_magic_val;
    wire inv_prev_out_stall;
    wire [DATA_WIDTH-1:0] inv_prev_out_data;

    localparam [1:0] TR_IDLE = 2'd0, TR_FLIGHT = 2'd1, TR_DONE = 2'd2;
    wire in_stall = s_axis_tvalid && !s_axis_tready;
    integer j;

    always @(*) begin
`ifdef PROP_OUT_STABLE
        assert(inv_ptr_reg <= DEPTH[PTR_W-1:0]);
        assert(inv_full_reg == (inv_ptr_reg == DEPTH[PTR_W-1:0]));
        assert(inv_empty_reg == (inv_ptr_reg == {PTR_W{1'b0}}));
        if (inv_prev_out_stall) begin
            assert(m_axis_tvalid);
            assert(m_axis_tdata == inv_prev_out_data);
        end
`endif

`ifdef PROP_ACCEPT
        assert(inv_ptr_reg <= DEPTH[PTR_W-1:0]);
        assert(inv_full_reg == (inv_ptr_reg == DEPTH[PTR_W-1:0]));
        assert(inv_empty_reg == (inv_ptr_reg == {PTR_W{1'b0}}));
        if (in_stall) assert(inv_acc_cnt == {ACC_W{1'b0}});
`endif

`ifdef PROP_LATENCY
        assert(inv_ptr_reg <= DEPTH[PTR_W-1:0]);
        assert(inv_full_reg == (inv_ptr_reg == DEPTH[PTR_W-1:0]));
        assert(inv_empty_reg == (inv_ptr_reg == {PTR_W{1'b0}}));
        assert(inv_occ == {{(OCC_W-PTR_W){1'b0}}, inv_ptr_reg});
        assert(inv_tr_state != 2'd3);
        if (inv_tr_state == TR_FLIGHT) begin
            assert(inv_tr_pos < inv_occ);
            assert(inv_lat_cnt <= LAT[LAT_W-1:0]);
            assert({1'b0, {{(LAT_W-OCC_W){1'b0}}, inv_tr_pos}} + {1'b0, inv_lat_cnt} <= {1'b0, LAT[LAT_W-1:0]});
        end
`endif

`ifdef PROP_SAFETY
        assert(inv_ptr_reg <= DEPTH[PTR_W-1:0]);
        assert(inv_full_reg == (inv_ptr_reg == DEPTH[PTR_W-1:0]));
        assert(inv_empty_reg == (inv_ptr_reg == {PTR_W{1'b0}}));
        assert(inv_occ == {{(OCC_W-PTR_W){1'b0}}, inv_ptr_reg});
        assert(inv_tr_state != 2'd3);
        if (inv_tr_state == TR_FLIGHT) assert(inv_tr_pos < inv_occ);
        for (j = 0; j < DEPTH; j = j + 1) begin
            if (j[PTR_W-1:0] < inv_ptr_reg) begin
                assert((inv_data_reg[j*DATA_WIDTH +: DATA_WIDTH] == inv_magic_val) ==
                       (inv_tr_state == TR_FLIGHT && ({{(OCC_W-PTR_W){1'b0}}, inv_ptr_reg} - {{(OCC_W-1){1'b0}}, 1'b1} - j[OCC_W-1:0]) == inv_tr_pos));
            end
        end
`endif
    end
endmodule
