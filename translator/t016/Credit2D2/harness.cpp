#include "Vbsg_ready_to_credit_flow_converter.h"
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>

int main(int argc, char** argv) {
    if (argc < 5) return 2;
    Verilated::commandArgs(argc, argv);
    bool legal = std::string(argv[1]) == "axi-legal" || std::string(argv[1]) == "protocol-aware";
    Vbsg_ready_to_credit_flow_converter dut;
    std::ifstream candidates(argv[2]);
    std::ofstream stimulus(argv[3]);
    if (!candidates || !stimulus) return 2;
    
    int credits = 2;
    std::array<uint64_t, 3> row{}, previous{};
    uint64_t stalled = 0;
    for (int cycle = 0; cycle < 10000; ++cycle) {
        for (auto& value : row) if (!(candidates >> value)) return 2;
        
        if (legal && !row[0]) {
            for (unsigned lane = 0; lane < 1; ++lane) {
                if (!(stalled & (UINT64_C(1) << lane))) continue;
                uint64_t mask;
                mask = UINT64_C(1) << (1 * lane);
                row[1] = (row[1] & ~mask) | (previous[1] & mask);
            }
        }
        if (legal && credits + 2 > 2) row[2] = 0;
        dut.clk_i = 0;
        dut.reset_i = row[0];
        dut.v_i = row[1];
        dut.credit_i = row[2];
        dut.eval();
        for (unsigned k = 0; k < row.size(); ++k) {
            if (k) stimulus << ' ';
            stimulus << row[k];
        }
        stimulus << '\n';
        std::cout << uint64_t(dut.ready_and_o) << " " << uint64_t(dut.v_o) << '\n';
        stalled = row[1] & ~uint64_t(dut.ready_and_o);
        if (row[0]) stalled = 0;
        previous = row;
        
        if (legal) {
            if (row[0]) credits = 2;
            else credits += 2 * int(row[2]) - int(dut.v_o);
        }
        dut.clk_i = 1;
        dut.eval();
    }
    dut.final();
}
