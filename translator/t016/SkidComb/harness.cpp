#include "Vskidbuffer.h"
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>

int main(int argc, char** argv) {
    if (argc < 5) return 2;
    Verilated::commandArgs(argc, argv);
    bool legal = std::string(argv[1]) == "axi-legal" || std::string(argv[1]) == "protocol-aware";
    Vskidbuffer dut;
    std::ifstream candidates(argv[2]);
    std::ofstream stimulus(argv[3]);
    if (!candidates || !stimulus) return 2;
    
    
    std::array<uint64_t, 4> row{}, previous{};
    uint64_t stalled = 0;
    for (int cycle = 0; cycle < 10000; ++cycle) {
        for (auto& value : row) if (!(candidates >> value)) return 2;
        
        if (legal && !row[0]) {
            for (unsigned lane = 0; lane < 1; ++lane) {
                if (!(stalled & (UINT64_C(1) << lane))) continue;
                uint64_t mask;
                mask = UINT64_C(1) << (1 * lane);
                row[1] = (row[1] & ~mask) | (previous[1] & mask);
                mask = UINT64_C(255) << (8 * lane);
                row[2] = (row[2] & ~mask) | (previous[2] & mask);
            }
        }
        
        dut.i_clk = 0;
        dut.i_reset = row[0];
        dut.i_valid = row[1];
        dut.i_data = row[2];
        dut.i_ready = row[3];
        dut.eval();
        for (unsigned k = 0; k < row.size(); ++k) {
            if (k) stimulus << ' ';
            stimulus << row[k];
        }
        stimulus << '\n';
        std::cout << uint64_t(dut.o_ready) << " " << uint64_t(dut.o_valid) << " " << uint64_t(dut.o_data) << '\n';
        stalled = row[1] & ~uint64_t(dut.o_ready);
        if (row[0]) stalled = 0;
        previous = row;
        
        
        dut.i_clk = 1;
        dut.eval();
    }
    dut.final();
}
