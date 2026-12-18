#include "Vaxis_register.h"
#include <iostream>
int main() {
    Vaxis_register dut;
    unsigned value;
    for (int cycle = 0; cycle < 10000; ++cycle) {
        dut.clk = 0;
        if (!(std::cin >> value)) return 2; dut.rst = value;
        if (!(std::cin >> value)) return 2; dut.s_axis_tdata = value;
        if (!(std::cin >> value)) return 2; dut.s_axis_tkeep = value;
        if (!(std::cin >> value)) return 2; dut.s_axis_tvalid = value;
        if (!(std::cin >> value)) return 2; dut.s_axis_tlast = value;
        if (!(std::cin >> value)) return 2; dut.s_axis_tid = value;
        if (!(std::cin >> value)) return 2; dut.s_axis_tdest = value;
        if (!(std::cin >> value)) return 2; dut.s_axis_tuser = value;
        if (!(std::cin >> value)) return 2; dut.m_axis_tready = value;
        dut.eval();
        std::cout << unsigned(dut.s_axis_tready) << " " << unsigned(dut.m_axis_tdata) << " " << unsigned(dut.m_axis_tkeep) << " " << unsigned(dut.m_axis_tvalid) << " " << unsigned(dut.m_axis_tlast) << " " << unsigned(dut.m_axis_tid) << " " << unsigned(dut.m_axis_tdest) << " " << unsigned(dut.m_axis_tuser) << '\n';
        dut.clk = 1;
        dut.eval();
    }
    dut.final();
}
