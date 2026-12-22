// Strengthening invariants for `axis_fifo_prop` (verilog-axis `axis_fifo`, RAM_PIPELINE=1).
// Kept separate from `baseline/wrappers/axis_fifo_prop.sv` so unstrengthened
// T-011 baseline runs remain 100% reproducible.
//
// Internal signals bound via Yosys `flatten; [memory_map;] connect -set` after `prep`:
//   DUT internal:
//     - inv_wr_ptr        <- prop.dut.wr_ptr_reg
//     - inv_wr_ptr_commit <- prop.dut.wr_ptr_commit_reg
//     - inv_rd_ptr        <- prop.dut.rd_ptr_reg
//     - inv_pipe_valid    <- prop.dut.m_axis_tvalid_pipe_reg (PROP_LATENCY, PROP_SAFETY)
//     - inv_pipe_data     <- prop.dut.m_axis_pipe_reg[0..RAM_PIPELINE] (PROP_SAFETY)
//     - inv_mem_flat      <- prop.dut.mem[0..DEPTH-1] via `memory_map` (PROP_SAFETY)
//   Monitor internal (`axis_fifo_prop`):
//     - inv_occ, inv_tr_state, inv_tr_pos, inv_lat_cnt, inv_acc_cnt, inv_magic_val

module axis_fifo_inv #(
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
    axis_fifo_prop #(
        .DEPTH(DEPTH),
        .DATA_WIDTH(DATA_WIDTH),
        .RAM_PIPELINE(RAM_PIPELINE),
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

    localparam ADDR_W = $clog2(DEPTH);
    localparam OCC_W = $clog2(CAP + 2) + 1;
    localparam LAT_W = $clog2(LAT + 2) + 1;
    localparam ACC_W = $clog2(ACC + 2) + 1;

    wire [ADDR_W:0] inv_wr_ptr;
    wire [ADDR_W:0] inv_wr_ptr_commit;
    wire [ADDR_W:0] inv_rd_ptr;
    wire [RAM_PIPELINE:0] inv_pipe_valid;
    wire [(RAM_PIPELINE+1)*DATA_WIDTH-1:0] inv_pipe_data;
    wire [DEPTH*DATA_WIDTH-1:0] inv_mem_flat;

    wire [OCC_W-1:0] inv_occ;
    wire [1:0] inv_tr_state;
    wire [OCC_W-1:0] inv_tr_pos;
    wire [LAT_W-1:0] inv_lat_cnt;
    wire [ACC_W-1:0] inv_acc_cnt;
    wire [DATA_WIDTH-1:0] inv_magic_val;

    localparam [1:0] TR_IDLE = 2'd0, TR_FLIGHT = 2'd1, TR_DONE = 2'd2;
    wire in_stall = s_axis_tvalid && !s_axis_tready;
    wire [ADDR_W:0] mem_occ = inv_wr_ptr - inv_rd_ptr;
    wire [OCC_W-1:0] pipe_occ = {{(OCC_W-1){1'b0}}, inv_pipe_valid[0]} + {{(OCC_W-1){1'b0}}, inv_pipe_valid[1]};
    wire [OCC_W-1:0] total_occ = {{(OCC_W-(ADDR_W+1)){1'b0}}, mem_occ} + pipe_occ;

    reg [LAT_W-1:0] rem_lat;
    integer k;
    reg [ADDR_W-1:0] slot_addr;
    reg [OCC_W-1:0] slot_pos;

    always @(*) begin
`ifdef PROP_ACCEPT
        assert(inv_wr_ptr_commit == inv_wr_ptr);
        assert(mem_occ <= DEPTH[ADDR_W:0]);
        if (in_stall) assert(inv_acc_cnt == {ACC_W{1'b0}});
`endif

`ifdef PROP_LATENCY
        assert(inv_wr_ptr_commit == inv_wr_ptr);
        assert(mem_occ <= DEPTH[ADDR_W:0]);
        assert(inv_occ == total_occ);
        assert(inv_tr_state != 2'd3);
        if (inv_tr_state == TR_FLIGHT) begin
            assert(inv_tr_pos < total_occ);
            assert(inv_lat_cnt <= LAT[LAT_W-1:0]);
            if (inv_pipe_valid[1] && inv_tr_pos == {OCC_W{1'b0}}) begin
                rem_lat = {LAT_W{1'b0}};
            end else if (inv_pipe_valid[0] && inv_tr_pos == {{(OCC_W-1){1'b0}}, inv_pipe_valid[1]}) begin
                rem_lat = {{(LAT_W-1){1'b0}}, 1'b1};
            end else begin
                rem_lat = {{(LAT_W-OCC_W){1'b0}}, (inv_tr_pos - pipe_occ)} + {{(LAT_W-2){1'b0}}, 2'd2};
            end
            assert({1'b0, inv_lat_cnt} + {1'b0, rem_lat} <= {1'b0, LAT[LAT_W-1:0]});
        end
`endif

`ifdef PROP_SAFETY
        assert(inv_wr_ptr_commit == inv_wr_ptr);
        assert(mem_occ <= DEPTH[ADDR_W:0]);
        assert(inv_occ == total_occ);
        assert(inv_tr_state != 2'd3);
        if (inv_tr_state == TR_FLIGHT) assert(inv_tr_pos < total_occ);
        if (inv_pipe_valid[1]) begin
            assert((inv_pipe_data[1*DATA_WIDTH +: DATA_WIDTH] == inv_magic_val) == (inv_tr_state == TR_FLIGHT && inv_tr_pos == {OCC_W{1'b0}}));
        end
        if (inv_pipe_valid[0]) begin
            assert((inv_pipe_data[0*DATA_WIDTH +: DATA_WIDTH] == inv_magic_val) == (inv_tr_state == TR_FLIGHT && inv_tr_pos == {{(OCC_W-1){1'b0}}, inv_pipe_valid[1]}));
        end
        for (k = 0; k < DEPTH; k = k + 1) begin
            if (k[ADDR_W:0] < mem_occ) begin
                slot_addr = inv_rd_ptr[ADDR_W-1:0] + k[ADDR_W-1:0];
                slot_pos = pipe_occ + k[OCC_W-1:0];
                assert((inv_mem_flat[slot_addr*DATA_WIDTH +: DATA_WIDTH] == inv_magic_val) == (inv_tr_state == TR_FLIGHT && slot_pos == inv_tr_pos));
            end
        end
`endif
    end
endmodule
