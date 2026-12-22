#include "Vparser_top.h"
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>

int main(int argc, char** argv) {
    if (argc < 5) return 2;
    Verilated::commandArgs(argc, argv);
    bool legal = std::string(argv[1]) == "axi-legal" || std::string(argv[1]) == "protocol-aware";
    Vparser_top dut;
    std::ifstream candidates(argv[2]);
    std::ofstream stimulus(argv[3]);
    if (!candidates || !stimulus) return 2;
    std::ifstream packet(argv[4]);
    uint64_t byte = 0, last = 0;
    if (legal && !(packet >> byte >> last)) return 3;
    
    std::array<uint64_t, 5> row{}, previous{};
    uint64_t stalled = 0;
    for (int cycle = 0; cycle < 10000; ++cycle) {
        for (auto& value : row) if (!(candidates >> value)) return 2;
        if (legal) { row[2] = byte; row[3] = last; }
        if (legal && !row[0]) {
            for (unsigned lane = 0; lane < 1; ++lane) {
                if (!(stalled & (UINT64_C(1) << lane))) continue;
                uint64_t mask;
                mask = UINT64_C(1) << (1 * lane);
                row[1] = (row[1] & ~mask) | (previous[1] & mask);
                mask = UINT64_C(255) << (8 * lane);
                row[2] = (row[2] & ~mask) | (previous[2] & mask);
                mask = UINT64_C(1) << (1 * lane);
                row[3] = (row[3] & ~mask) | (previous[3] & mask);
            }
        }
        
        dut.clk = 0;
        dut.rst = row[0];
        dut.s_tvalid = row[1];
        dut.s_tdata = row[2];
        dut.s_tlast = row[3];
        dut.cmd_ready = row[4];
        dut.eval();
        for (unsigned k = 0; k < row.size(); ++k) {
            if (k) stimulus << ' ';
            stimulus << row[k];
        }
        stimulus << '\n';
        std::cout << uint64_t(dut.s_tready) << " " << uint64_t(dut.cmd_valid) << " " << uint64_t(dut.cmd_op) << " " << uint64_t(dut.cmd_locate) << " " << uint64_t(dut.cmd_ref) << " " << uint64_t(dut.cmd_new_ref) << " " << uint64_t(dut.cmd_buy) << " " << uint64_t(dut.cmd_price) << " " << uint64_t(dut.cmd_shares) << " " << uint64_t(dut.cmd_seq) << " " << uint64_t(dut.rx_heartbeat) << " " << uint64_t(dut.rx_end_session) << " " << uint64_t(dut.rx_gap_flag) << " " << uint64_t(dut.rx_expect_seq) << " " << uint64_t(dut.rx_gap_count) << " " << uint64_t(dut.rx_stale_count) << " " << uint64_t(dut.rx_malformed_count) << " " << uint64_t(dut.rx_heartbeat_count) << " " << uint64_t(dut.p_cmd_count) << " " << uint64_t(dut.p_skipped_count) << " " << uint64_t(dut.p_malformed_count) << '\n';
        stalled = row[1] & ~uint64_t(dut.s_tready);
        if (row[0]) stalled = 0;
        previous = row;
        if (legal && !row[0] && row[1] && dut.s_tready)
            if (!(packet >> byte >> last)) return 3;
        
        dut.clk = 1;
        dut.eval();
    }
    dut.final();
}
