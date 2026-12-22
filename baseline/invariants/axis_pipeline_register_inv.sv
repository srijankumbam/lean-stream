// Strengthening invariants for `axis_pipeline_register_prop` (verilog-axis `axis_pipeline_register`).
// Kept separate from `baseline/wrappers/axis_pipeline_register_prop.sv` so unstrengthened
// T-011 baseline runs remain 100% reproducible.
//
// Internal signals bound via Yosys `flatten; connect -set` after `prep`:
//   DUT internal per stage i in 0..LENGTH-1:
//     - inv_stg_ready[i]      <- prop.dut.pipe_reg[i].reg_inst.genblk1[.genblk1].s_axis_tready_reg
//     - inv_stg_valid[i]      <- prop.dut.pipe_reg[i].reg_inst.genblk1[.genblk1].m_axis_tvalid_reg
//     - inv_stg_data[i]       <- prop.dut.pipe_reg[i].reg_inst.genblk1[.genblk1].m_axis_tdata_reg
//     - inv_stg_temp_valid[i] <- prop.dut.pipe_reg[i].reg_inst.genblk1.temp_m_axis_tvalid_reg (REG_TYPE > 1)
//     - inv_stg_temp_data[i]  <- prop.dut.pipe_reg[i].reg_inst.genblk1.temp_m_axis_tdata_reg  (REG_TYPE > 1)
//   Monitor internal (`axis_pipeline_register_prop`):
//     - inv_occ, inv_tr_state, inv_tr_pos, inv_lat_cnt, inv_acc_cnt, inv_magic_val

module axis_pipeline_register_inv #(
    parameter DATA_WIDTH = 8,
    parameter REG_TYPE = 2,
    parameter LENGTH = 2,
    parameter CAP = (REG_TYPE > 1 ? 2 * LENGTH : (REG_TYPE == 1 ? LENGTH : 0)),
    parameter LAT = (REG_TYPE == 0 ? 0 : (REG_TYPE > 1 ? (2 * LENGTH - 1) : (LENGTH <= 1 ? 1 : 2 * (LENGTH - 1)))),
    parameter ACC = (REG_TYPE == 0 ? 0 : LENGTH)
) (
    input  wire                  clk,
    input  wire [DATA_WIDTH-1:0] s_axis_tdata,
    input  wire                  s_axis_tvalid,
    output wire                  s_axis_tready,
    output wire [DATA_WIDTH-1:0] m_axis_tdata,
    output wire                  m_axis_tvalid,
    input  wire                  m_axis_tready
);
    axis_pipeline_register_prop #(
        .DATA_WIDTH(DATA_WIDTH),
        .REG_TYPE(REG_TYPE),
        .LENGTH(LENGTH),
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

    wire [LENGTH-1:0] inv_stg_ready;
    wire [LENGTH-1:0] inv_stg_valid;
    wire [LENGTH-1:0] inv_stg_temp_valid;
    wire [LENGTH*DATA_WIDTH-1:0] inv_stg_data;
    wire [LENGTH*DATA_WIDTH-1:0] inv_stg_temp_data;

    wire [OCC_W-1:0] inv_occ;
    wire [1:0] inv_tr_state;
    wire [OCC_W-1:0] inv_tr_pos;
    wire [LAT_W-1:0] inv_lat_cnt;
    wire [ACC_W-1:0] inv_acc_cnt;
    wire [DATA_WIDTH-1:0] inv_magic_val;

    localparam [1:0] TR_IDLE = 2'd0, TR_FLIGHT = 2'd1, TR_DONE = 2'd2;
    wire in_stall = s_axis_tvalid && !s_axis_tready;

    integer idx;
    reg [OCC_W-1:0] total_occ;
    reg [OCC_W-1:0] after_occ [0:LENGTH-1];
    reg [ACC_W-1:0] first_ready;
    reg             found_ready;
    reg [LAT_W-1:0] avail_stalls;
    reg [OCC_W-1:0] mag_stage;
    reg             mag_in_temp;
    reg             mag_found;
    reg [LAT_W-1:0] rem_lat;
    reg             any_init_bubble;

    always @(*) begin
`ifdef PROP_ACCEPT
        found_ready = 1'b0;
        first_ready = LENGTH[ACC_W-1:0];
        for (idx = 0; idx < LENGTH; idx = idx + 1) begin
            if (REG_TYPE == 1) begin
                assert(!(inv_stg_ready[idx] && inv_stg_valid[idx]));
                if (!inv_stg_ready[idx] && !inv_stg_valid[idx]) assert(inv_acc_cnt == {ACC_W{1'b0}});
            end else begin
                if (inv_stg_temp_valid[idx]) assert(!inv_stg_ready[idx] && inv_stg_valid[idx]);
                if (!inv_stg_ready[idx] && !inv_stg_temp_valid[idx]) assert(!inv_stg_valid[idx] && inv_acc_cnt == {ACC_W{1'b0}});
            end
            if (!found_ready && inv_stg_ready[idx]) begin
                found_ready = 1'b1;
                first_ready = idx[ACC_W-1:0];
            end
        end
        assert(inv_acc_cnt <= ACC[ACC_W-1:0]);
        if (in_stall) assert(inv_acc_cnt <= (LENGTH[ACC_W-1:0] - first_ready));
`endif

`ifdef PROP_LATENCY
        total_occ = {OCC_W{1'b0}};
        mag_found = 1'b0;
        mag_stage = {OCC_W{1'b0}};
        mag_in_temp = 1'b0;
        any_init_bubble = 1'b0;
        for (idx = LENGTH - 1; idx >= 0; idx = idx - 1) begin
            after_occ[idx] = total_occ;
            if (REG_TYPE == 1) begin
                assert(!(inv_stg_ready[idx] && inv_stg_valid[idx]));
                if (!inv_stg_ready[idx] && !inv_stg_valid[idx]) any_init_bubble = 1'b1;
                total_occ = total_occ + {{(OCC_W-1){1'b0}}, inv_stg_valid[idx]};
            end else begin
                if (inv_stg_temp_valid[idx]) assert(!inv_stg_ready[idx] && inv_stg_valid[idx]);
                if (!inv_stg_ready[idx] && !inv_stg_temp_valid[idx]) begin
                    assert(!inv_stg_valid[idx]);
                    any_init_bubble = 1'b1;
                end
                total_occ = total_occ + {{(OCC_W-1){1'b0}}, inv_stg_valid[idx]} + {{(OCC_W-1){1'b0}}, inv_stg_temp_valid[idx]};
            end
            if (inv_tr_state == TR_FLIGHT) begin
                if (inv_stg_valid[idx] && after_occ[idx] == inv_tr_pos) begin
                    mag_found = 1'b1;
                    mag_stage = idx[OCC_W-1:0];
                    mag_in_temp = 1'b0;
                end else if (REG_TYPE > 1 && inv_stg_temp_valid[idx] && (after_occ[idx] + {{(OCC_W-1){1'b0}}, inv_stg_valid[idx]}) == inv_tr_pos) begin
                    mag_found = 1'b1;
                    mag_stage = idx[OCC_W-1:0];
                    mag_in_temp = 1'b1;
                end
            end
        end
        assert(inv_occ == total_occ);
        assert(inv_tr_state != 2'd3);
        if (any_init_bubble) assert(inv_lat_cnt == {LAT_W{1'b0}});
        if (inv_tr_state == TR_FLIGHT) begin
            assert(inv_tr_pos < total_occ);
            assert(mag_found);
            assert(inv_lat_cnt <= LAT[LAT_W-1:0]);
            if (REG_TYPE == 1) begin
                rem_lat = {LAT_W{1'b0}};
                avail_stalls = {LAT_W{1'b0}};
                for (idx = LENGTH - 1; idx >= 0; idx = idx - 1) begin
                    if (idx[OCC_W-1:0] > mag_stage) begin
                        if (inv_stg_valid[idx]) begin
                            rem_lat = rem_lat + {{(LAT_W-2){1'b0}}, 2'd2};
                            avail_stalls = avail_stalls + {{(LAT_W-1){1'b0}}, 1'b1};
                        end else if (avail_stalls > 0) begin
                            avail_stalls = avail_stalls - {{(LAT_W-1){1'b0}}, 1'b1};
                        end else begin
                            rem_lat = rem_lat + {{(LAT_W-1){1'b0}}, 1'b1};
                        end
                    end
                end
                assert({1'b0, inv_lat_cnt} + {1'b0, rem_lat} <= {1'b0, LAT[LAT_W-1:0]});
            end else begin
                rem_lat = {{(LAT_W-1){1'b0}}, mag_in_temp};
                for (idx = 0; idx < LENGTH; idx = idx + 1) begin
                    if (idx[OCC_W-1:0] > mag_stage) begin
                        rem_lat = rem_lat + ((inv_stg_valid[idx] && inv_stg_temp_valid[idx]) ? {{(LAT_W-2){1'b0}}, 2'd2} : {{(LAT_W-1){1'b0}}, 1'b1});
                    end
                end
                assert({1'b0, inv_lat_cnt} + {1'b0, rem_lat} <= {1'b0, LAT[LAT_W-1:0]});
            end
        end
`endif

`ifdef PROP_SAFETY
        total_occ = {OCC_W{1'b0}};
        for (idx = LENGTH - 1; idx >= 0; idx = idx - 1) begin
            after_occ[idx] = total_occ;
            if (REG_TYPE == 1) begin
                assert(!(inv_stg_ready[idx] && inv_stg_valid[idx]));
                total_occ = total_occ + {{(OCC_W-1){1'b0}}, inv_stg_valid[idx]};
            end else begin
                if (inv_stg_temp_valid[idx]) assert(!inv_stg_ready[idx] && inv_stg_valid[idx]);
                if (!inv_stg_ready[idx] && !inv_stg_temp_valid[idx]) assert(!inv_stg_valid[idx]);
                total_occ = total_occ + {{(OCC_W-1){1'b0}}, inv_stg_valid[idx]} + {{(OCC_W-1){1'b0}}, inv_stg_temp_valid[idx]};
            end
        end
        assert(inv_occ == total_occ);
        assert(inv_tr_state != 2'd3);
        if (inv_tr_state == TR_FLIGHT) assert(inv_tr_pos < total_occ);
        for (idx = 0; idx < LENGTH; idx = idx + 1) begin
            if (inv_stg_valid[idx]) begin
                assert((inv_stg_data[idx*DATA_WIDTH +: DATA_WIDTH] == inv_magic_val) == (inv_tr_state == TR_FLIGHT && after_occ[idx] == inv_tr_pos));
            end
            if (REG_TYPE > 1 && inv_stg_temp_valid[idx]) begin
                assert((inv_stg_temp_data[idx*DATA_WIDTH +: DATA_WIDTH] == inv_magic_val) == (inv_tr_state == TR_FLIGHT && (after_occ[idx] + {{(OCC_W-1){1'b0}}, inv_stg_valid[idx]}) == inv_tr_pos));
            end
        end
`endif
    end
endmodule
