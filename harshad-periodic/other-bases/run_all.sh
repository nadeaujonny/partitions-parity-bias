#!/bin/sh
# Reproduces every number in README.md. About 15 minutes on 2 cores.
set -e
gcc -O2 -o minperb minperb.c; gcc -O2 -o minperb16 minperb16.c; gcc -O2 -o perb perb.c
# Usage: ./minperb b beta K S2 Lmax [Lstore]  -> least w with s_b(w)=S2, s_b(beta*w)=beta (w = c*N1+j, b^K = c*beta)
#        ONLYJ0=1 ...                         -> least start of the shifted orientation (s=beta first)
run(){ name=$1; shift; echo "== $name: $*"; ./minperb16 "$@"; }
feas(){ name=$1; shift; echo "== $name (other orientation, ONLYJ0): $*"; ONLYJ0=1 ./minperb "$@"; }
{
run b6_16_81      6 81 4 16 17 17
feas b6_81_16     6 81 4 16 40
run b12_243_1024  12 1024 5 243 97 97
feas b12_1024_243 12 1024 5 243 102 102
run b21_1701_2401 21 2401 4 1701 119 119
feas b21_2401_1701 21 2401 4 1701 300
run b24_162_2048  24 2048 4 162 106 106
feas b24_2048_162 24 2048 4 162 300
run b30_1944_12500 30 12500 5 1944 448 448
feas b30_12500_1944 30 12500 5 1944 520
run b15_10935_15625 15 15625 6 10935 1135 1135
feas b15_15625_10935 15 15625 6 10935 1250
echo "== b15_729_15625: 15 15625 6 729 1250"; ./minperb 15 15625 6 729 1250
feas b15_15625_729 15 15625 6 729 1250
echo "== perb cross-check base 12"; ./perb 12 243 1024 105
} > run_output.txt 2>&1
python3 verify.py > verify_output.txt
{ echo "== perb base 6, pair (81,96)"; ./perb 6 81 96 40; echo "== perb base 6, pair (16,81)"; ./perb 6 16 81 40; } >> run_output.txt
