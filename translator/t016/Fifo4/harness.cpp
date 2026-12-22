#include "Vaxis_fifo.h"
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>

int main(int argc, char** argv) {
    if (argc < 5) return 2;
    Verilated::commandArgs(argc, argv);
    bool legal = std::string(argv[1]) == "axi-legal" || std::string(argv[1]) == "protocol-aware";
    Vaxis_fifo dut;
    std::ifstream candidates(argv[2]);
    std::ofstream stimulus(argv[3]);
    if (!candidates || !stimulus) return 2;
    
    
    std::array<uint64_t, 10> row{}, previous{};
    uint64_t stalled = 0;
    for (int cycle = 0; cycle < 10000; ++cycle) {
        for (auto& value : row) if (!(candidates >> value)) return 2;
        
        if (legal && !row[0]) {
            for (unsigned lane = 0; lane < 1; ++lane) {
                if (!(stalled & (UINT64_C(1) << lane))) continue;
                uint64_t mask;
                mask = UINT64_C(1) << (1 * lane);
                row[3] = (row[3] & ~mask) | (previous[3] & mask);
                mask = UINT64_C(255) << (8 * lane);
                row[1] = (row[1] & ~mask) | (previous[1] & mask);
                mask = UINT64_C(1) << (1 * lane);
                row[2] = (row[2] & ~mask) | (previous[2] & mask);
                mask = UINT64_C(1) << (1 * lane);
                row[4] = (row[4] & ~mask) | (previous[4] & mask);
                mask = UINT64_C(255) << (8 * lane);
                row[5] = (row[5] & ~mask) | (previous[5] & mask);
                mask = UINT64_C(255) << (8 * lane);
                row[6] = (row[6] & ~mask) | (previous[6] & mask);
                mask = UINT64_C(1) << (1 * lane);
                row[7] = (row[7] & ~mask) | (previous[7] & mask);
            }
        }
        
        dut.clk = 0;
        dut.rst = row[0];
        dut.s_axis_tdata = row[1];
        dut.s_axis_tkeep = row[2];
        dut.s_axis_tvalid = row[3];
        dut.s_axis_tlast = row[4];
        dut.s_axis_tid = row[5];
        dut.s_axis_tdest = row[6];
        dut.s_axis_tuser = row[7];
        dut.m_axis_tready = row[8];
        dut.pause_req = row[9];
        dut.eval();
        for (unsigned k = 0; k < row.size(); ++k) {
            if (k) stimulus << ' ';
            stimulus << row[k];
        }
        stimulus << '\n';
        std::cout << uint64_t(dut.s_axis_tready) << " " << uint64_t(dut.m_axis_tdata) << " " << uint64_t(dut.m_axis_tkeep) << " " << uint64_t(dut.m_axis_tvalid) << " " << uint64_t(dut.m_axis_tlast) << " " << uint64_t(dut.m_axis_tid) << " " << uint64_t(dut.m_axis_tdest) << " " << uint64_t(dut.m_axis_tuser) << " " << uint64_t(dut.pause_ack) << " " << uint64_t(dut.status_depth) << " " << uint64_t(dut.status_depth_commit) << " " << uint64_t(dut.status_overflow) << " " << uint64_t(dut.status_bad_frame) << " " << uint64_t(dut.status_good_frame) << '\n';
        stalled = row[3] & ~uint64_t(dut.s_axis_tready);
        if (row[0]) stalled = 0;
        previous = row;
        
        
        dut.clk = 1;
        dut.eval();
    }
    dut.final();
}
