// Formal property wrapper for BaseJump STL `bsg_ready_to_credit_flow_converter`.
// Mirrors StreamLib/Spec/Chan.lean and StreamLib/Spec/Credit.lean (v3 / ADR-002).
//
// Lean contract mapping:
//   - SourceStable assumption -> StreamLib.CreditSender.Admissible
//   - PROP_CREDIT_SAFE        -> StreamLib.CreditSender.CreditSafe (no honesty assumption on credit_i:
//                                out.count (t + 1) <= credit_initial_p + decimation_p * credit.count t)
//                                and StreamLib.CreditSender.PassThrough (v_o == (v_i && ready_and_o))
//   - PROP_CREDIT_LIVE        -> StreamLib.CreditSender.CreditLive under CreditSender.CreditBounded
//                                (honest credit return: credit_initial_p + d * credit.count t <= Cmax + out.count t)

`include "bsg_defines.sv"

`ifndef PROP_CREDIT_SAFE
`ifndef PROP_CREDIT_LIVE
`define PROP_CREDIT_SAFE
`define PROP_CREDIT_LIVE
`endif
`endif

module bsg_ready_to_credit_flow_converter_prop #(
    parameter credit_initial_p = 4,
    parameter credit_max_val_p = 4,
    parameter decimation_p     = 1
) (
    input  wire clk_i,
    input  wire v_i,
    output wire ready_and_o,
    output wire v_o,
    input  wire credit_i
);
    // `bsg_counter_up_down_variable` initializes its register synchronously on
    // `reset_i` (no inline initial value). Drive `reset_i = 1'b1` on cycle 0 so
    // cycle 1+ starts in `CreditSender.init` with `credit_cnt == credit_initial_p`.
    reg rst_r = 1'b1;
    always @(posedge clk_i) begin
        rst_r <= 1'b0;
    end

    bsg_ready_to_credit_flow_converter #(
        .credit_initial_p(credit_initial_p),
        .credit_max_val_p(credit_max_val_p),
        .decimation_p(decimation_p)
    ) dut (
        .clk_i(clk_i),
        .reset_i(rst_r),
        .v_i(v_i),
        .ready_and_o(ready_and_o),
        .v_o(v_o),
        .credit_i(credit_i)
    );

    wire in_stall = v_i && !ready_and_o;

    // -------------------------------------------------------------------------
    // Environment assumption: StreamLib.CreditSender.Admissible
    //   (inChan).SourceStable: once valid is raised while !ready, valid holds.
    //   Gated on !rst_r so cycle 0 synchronous reset never creates a false stall.
    // -------------------------------------------------------------------------
    reg prev_in_stall = 1'b0;
    always @(posedge clk_i) begin
        if (rst_r)
            prev_in_stall <= 1'b0;
        else
            prev_in_stall <= in_stall;
    end
    always @(*) begin
        if (prev_in_stall && !rst_r) begin
            assume(v_i);
        end
    end

    // -------------------------------------------------------------------------
    // PROP_CREDIT_SAFE: StreamLib.CreditSender.CreditSafe & PassThrough
    //   CreditSafe: out.count (t + 1) <= C0 + d * credit.count t (no honesty assumed!)
    //   PassThrough: out.fire t == in.fire t (i.e. v_o == (v_i && ready_and_o))
    //
    // To keep monitor state bounded when an arbitrary (dishonest) credit_i pulses
    // repeatedly without bound, `sat_bal` tracks available credits clamped at
    // SAT_MAX = (1 << PTR_W). Since credit_cnt <= (1 << PTR_W) - 1 < SAT_MAX,
    // `sat_bal >= credit_cnt` and `sat_bal <= true_bal` are both 1-inductive!
    // -------------------------------------------------------------------------
`ifdef PROP_CREDIT_SAFE
    localparam PTR_W   = `BSG_WIDTH(credit_max_val_p);
    localparam SAT_MAX = (1 << PTR_W);
    localparam BAL_W   = PTR_W + $clog2(decimation_p + 2) + 2;

    reg [BAL_W-1:0] sat_bal = credit_initial_p[BAL_W-1:0];

    wire [BAL_W-1:0] sat_next_raw = sat_bal
        - {{(BAL_W-1){1'b0}}, v_o}
        + (credit_i ? decimation_p[BAL_W-1:0] : {BAL_W{1'b0}});
    wire [BAL_W-1:0] sat_next = (sat_next_raw > SAT_MAX[BAL_W-1:0])
        ? SAT_MAX[BAL_W-1:0]
        : sat_next_raw;

    always @(posedge clk_i) begin
        if (rst_r) begin
            sat_bal <= credit_initial_p[BAL_W-1:0];
        end else begin
            // CreditSafe: sending a beat requires at least 1 available credit
            if (v_o) begin
                assert(sat_bal >= {{(BAL_W-1){1'b0}}, 1'b1});
            end
            // PassThrough: no buffering or delay of its own
            assert(v_o == (v_i && ready_and_o));
            sat_bal <= sat_next;
        end
    end
`endif

    // -------------------------------------------------------------------------
    // PROP_CREDIT_LIVE: StreamLib.CreditSender.CreditLive under CreditBounded
    //   CreditBounded: ∀ t, C0 + d * credit.count t <= Cmax + out.count t
    //   CreditLive: if v_i && (out.count t < C0 + d * credit.count t), then v_i && ready_and_o
    // -------------------------------------------------------------------------
`ifdef PROP_CREDIT_LIVE
    localparam LIVE_W = $clog2(credit_max_val_p + decimation_p + 2) + 2;
    reg [LIVE_W-1:0] live_bal = credit_initial_p[LIVE_W-1:0];

    wire [LIVE_W-1:0] live_next = live_bal
        - {{(LIVE_W-1){1'b0}}, v_o}
        + (credit_i ? decimation_p[LIVE_W-1:0] : {LIVE_W{1'b0}});

    // CreditBounded assumption: receiver never over-returns beyond credit_max_val_p
    always @(*) begin
        if (!rst_r) begin
            assume(live_next <= credit_max_val_p[LIVE_W-1:0]);
        end
    end

    always @(posedge clk_i) begin
        if (rst_r) begin
            live_bal <= credit_initial_p[LIVE_W-1:0];
        end else begin
            // CreditLive: available credit + valid input => immediate handshake
            if (v_i && (live_bal > {LIVE_W{1'b0}})) begin
                assert(v_i && ready_and_o);
            end
            live_bal <= live_next;
        end
    end
`endif

endmodule
