#!/bin/sh
# usage: run.sh c THRESH THREADS TMPDIR   e.g. run.sh 7 8.0 2 /tmp/k   (c = 8: threshold 8.5, about 15 minutes on 2 cores)
set -e; mkdir -p "$4"; g++ -O3 -march=native -fopenmp -o "$4/kernels" kernels.cpp; gcc -O3 -march=native -ffast-math -fno-finite-math-only -o "$4/alpha" alpha.c -lm
"$4/kernels" $1 "$4" $3 > "$4/count$1.txt"; i=0; while [ $i -lt $3 ]; do (cat "$4"/b$1_v*.bin | "$4/alpha" $i $3 $2 > "$4/r$1_$i" 2> "$4/e$1_$i") & i=$((i+1)); done; wait
cat "$4"/r$1_? | sort -gr > top_c$1.txt; tail -n 1 "$4/count$1.txt"; for f in "$4"/e$1_?; do tail -n 1 $f; done
