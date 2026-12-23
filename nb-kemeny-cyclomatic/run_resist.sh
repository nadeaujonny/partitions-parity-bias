#!/bin/sh
# c = 4..7 from scratch (about 25 minutes on 2 cores, most of it c = 7; needs numpy, networkx, g++). Work files go to ./work
set -e; mkdir -p work/b; cp nbk_resist.py nbk_c5.py check_resist.py work/; g++ -O3 -march=native -fopenmp -o work/kernels alpha-scan/kernels.cpp; cd work
run() { ./kernels $1 b 2; python3 nbk_resist.py lb $1 $3; python3 nbk_resist.py scan $1 0 2 b/b$1_v*.bin & python3 nbk_resist.py scan $1 1 2 b/b$1_v*.bin; wait; python3 nbk_resist.py fin $1 $2 $3; }
run 4 5 1500; run 5 5 1200; run 6 5 1600; run 7 6 2000; python3 check_resist.py
