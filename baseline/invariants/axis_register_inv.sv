// Strengthening invariants for `axis_register_prop` (verilog-axis `axis_register`, REG_TYPE 1, 2).
// Kept separate from `baseline/wrappers/axis_register_prop.sv` so unstrengthened
// T-011 baseline runs remain 100% reproducible.
//
// Internal signals bound via Yosys `flatten; connect -set` after `prep`:
//   DUT internal (REG_TYPE > 1 only):
//     - inv_temp_valid <- prop.dut.genblk1.temp_m_axis_tvalid_reg
//     - inv_temp_data  <- prop.dut.genblk1.temp_m_axis_tdata_reg
//   Monitor internal (`axis_register_prop`):
//     - inv_occ, inv_tr_state, inv_tr_pos, inv_lat_cnt, inv_acc_cnt, inv_magic_val

module axis_register_inv #(
    parameter DATA_WIDTH = 8,
    parameter REG_TYPE = 2,
    parameter CAP = (REG_TYPE > 1 ? 2 : (REG_TYPE == 1 ? 1 : 0)),
    parameter LAT = (REG_TYPE == 0 ? 0 : 1),
    parameter ACC = (REG_TYPE == 0 ? 0 : 1)
) (
    input  wire                  clk,
    input  wire [DATA_WIDTH-1:0] s_axis_tdata,
    input  wire                  s_axis_tvalid,
    output wire                  s_axis_tready,
    output wire [DATA_WIDTH-1:0] m_axis_tdata,
    output wire                  m_axis_tvalid,
    input  wire                  m_axis_tready
);
    axis_register_prop #(
        .DATA_WIDTH(DATA_WIDTH),
        .REG_TYPE(REG_TYPE),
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

    localparam OCC_W = $clog2(CAP + 2) + 1;
    localparam LAT_W = $clog2(LAT + 2) + 1;
    localparam ACC_W = $clog2(ACC + 2) + 1;

    wire inv_temp_valid;
    wire [DATA_WIDTH-1:0] inv_temp_data;
    wire [OCC_W-1:0] inv_occ;
    wire [1:0] inv_tr_state;
    wire [OCC_W-1:0] inv_tr_pos;
    wire [LAT_W-1:0] inv_lat_cnt;
    wire [ACC_W-1:0] inv_acc_cnt;
    wire [DATA_WIDTH-1:0] inv_magic_val;

    localparam [1:0] TR_IDLE = 2'd0, TR_FLIGHT = 2'd1, TR_DONE = 2'd2;
    wire in_stall = s_axis_tvalid && !s_axis_tready;

    always @(*) begin
`ifdef PROP_ACCEPT
        if (REG_TYPE == 1) begin
            assert(!(s_axis_tready && m_axis_tvalid));
            if (!s_axis_tready && !m_axis_tvalid) assert(inv_acc_cnt == {ACC_W{1'b0}});
        end else if (REG_TYPE > 1) begin
            if (inv_temp_valid) assert(!s_axis_tready && m_axis_tvalid);
            if (!s_axis_tready && !inv_temp_valid) assert(!m_axis_tvalid && inv_acc_cnt == {ACC_W{1'b0}});
        end
        if (in_stall) assert(inv_acc_cnt == {ACC_W{1'b0}});
`endif

`ifdef PROP_LATENCY
        if (REG_TYPE == 1) begin
            assert(!(s_axis_tready && m_axis_tvalid));
            assert(inv_occ == {{(OCC_W-1){1'b0}}, m_axis_tvalid});
        end else if (REG_TYPE > 1) begin
            if (inv_temp_valid) assert(!s_axis_tready && m_axis_tvalid);
            if (!s_axis_tready && !inv_temp_valid) assert(!m_axis_tvalid);
            assert(inv_occ == ({{(OCC_W-1){1'b0}}, m_axis_tvalid} + {{(OCC_W-1){1'b0}}, inv_temp_valid}));
        end
        assert(inv_tr_state != 2'd3);
        if (inv_tr_state == TR_FLIGHT) begin
            assert(inv_tr_pos < inv_occ);
            assert(inv_lat_cnt <= ((inv_tr_pos == {OCC_W{1'b0}}) ? LAT[LAT_W-1:0] : {LAT_W{1'b0}}));
        end
`endif

`ifdef PROP_SAFETY
        if (REG_TYPE == 1) begin
            assert(!(s_axis_tready && m_axis_tvalid));
            assert(inv_occ == {{(OCC_W-1){1'b0}}, m_axis_tvalid});
        end else if (REG_TYPE > 1) begin
            if (inv_temp_valid) assert(!s_axis_tready && m_axis_tvalid);
            if (!s_axis_tready && !inv_temp_valid) assert(!m_axis_tvalid);
            assert(inv_occ == ({{(OCC_W-1){1'b0}}, m_axis_tvalid} + {{(OCC_W-1){1'b0}}, inv_temp_valid}));
        end
        assert(inv_tr_state != 2'd3);
        if (inv_tr_state == TR_FLIGHT) assert(inv_tr_pos < inv_occ);
        if (m_axis_tvalid) assert((m_axis_tdata == inv_magic_val) == (inv_tr_state == TR_FLIGHT && inv_tr_pos == {OCC_W{1'b0}}));
        if (REG_TYPE > 1 && inv_temp_valid) assert((inv_temp_data == inv_magic_val) == (inv_tr_state == TR_FLIGHT && inv_tr_pos == {{(OCC_W-1){1'b0}}, 1'b1}));
`endif
    end
endmodule
