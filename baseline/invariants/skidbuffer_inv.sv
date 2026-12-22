// Strengthening invariants for `skidbuffer_prop` (wb2axip `skidbuffer`).
// Kept separate from `baseline/wrappers/skidbuffer_prop.sv` so unstrengthened
// T-011 baseline runs remain 100% reproducible.
//
// Internal signals bound via Yosys `flatten; connect -set` after `prep`:
//   DUT internal:
//     - inv_r_valid    <- prop.dut.LOGIC.r_valid
//     - inv_ro_valid   <- prop.dut.LOGIC.REG_OUTPUT.ro_valid (OPT_OUTREG=1 only)
//     - inv_r_data     <- prop.dut.LOGIC.r_data
//   Monitor internal (`skidbuffer_prop`):
//     - inv_occ, inv_tr_state, inv_tr_pos, inv_lat_cnt, inv_acc_cnt, inv_magic_val

module skidbuffer_inv #(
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
    skidbuffer_prop #(
        .DW(DW),
        .OPT_LOWPOWER(OPT_LOWPOWER),
        .OPT_OUTREG(OPT_OUTREG),
        .CAP(CAP),
        .LAT(LAT),
        .ACC(ACC)
    ) prop (
        .i_clk(i_clk),
        .i_valid(i_valid),
        .o_ready(o_ready),
        .i_data(i_data),
        .o_valid(o_valid),
        .i_ready(i_ready),
        .o_data(o_data)
    );

    localparam OCC_W = $clog2(CAP + 2) + 1;
    localparam LAT_W = $clog2(LAT + 2) + 1;
    localparam ACC_W = $clog2(ACC + 2) + 1;

    wire inv_r_valid;
    wire inv_ro_valid;
    wire [DW-1:0] inv_r_data;
    wire [OCC_W-1:0] inv_occ;
    wire [1:0] inv_tr_state;
    wire [OCC_W-1:0] inv_tr_pos;
    wire [LAT_W-1:0] inv_lat_cnt;
    wire [ACC_W-1:0] inv_acc_cnt;
    wire [DW-1:0] inv_magic_val;

    localparam [1:0] TR_IDLE = 2'd0, TR_FLIGHT = 2'd1, TR_DONE = 2'd2;
    wire in_stall = i_valid && !o_ready;

    always @(*) begin
`ifdef PROP_ACCEPT
        if (OPT_OUTREG && inv_r_valid) assert(inv_ro_valid);
        if (in_stall) assert(inv_acc_cnt == {ACC_W{1'b0}});
`endif

`ifdef PROP_LATENCY
        assert(inv_occ == ({{(OCC_W-1){1'b0}}, inv_r_valid} + (OPT_OUTREG ? {{(OCC_W-1){1'b0}}, inv_ro_valid} : {OCC_W{1'b0}})));
        if (OPT_OUTREG && inv_r_valid) assert(inv_ro_valid);
        assert(inv_tr_state != 2'd3);
        if (inv_tr_state == TR_FLIGHT) begin
            assert(inv_tr_pos < inv_occ);
            assert(inv_lat_cnt <= ((OPT_OUTREG && inv_tr_pos == {OCC_W{1'b0}}) ? LAT[LAT_W-1:0] : {LAT_W{1'b0}}));
        end
`endif

`ifdef PROP_SAFETY
        assert(inv_occ == ({{(OCC_W-1){1'b0}}, inv_r_valid} + (OPT_OUTREG ? {{(OCC_W-1){1'b0}}, inv_ro_valid} : {OCC_W{1'b0}})));
        if (OPT_OUTREG && inv_r_valid) assert(inv_ro_valid);
        assert(inv_tr_state != 2'd3);
        if (inv_tr_state == TR_FLIGHT) assert(inv_tr_pos < inv_occ);
        if (inv_r_valid) assert((inv_r_data == inv_magic_val) == (inv_tr_state == TR_FLIGHT && inv_tr_pos == (OPT_OUTREG ? {{(OCC_W-1){1'b0}}, 1'b1} : {OCC_W{1'b0}})));
        if (OPT_OUTREG && o_valid) assert((o_data == inv_magic_val) == (inv_tr_state == TR_FLIGHT && inv_tr_pos == {OCC_W{1'b0}}));
`endif
    end
endmodule
