"""Check the minimal witness for Peet-Pena-Rivera-Rivera-Wegeleben, arXiv:2612.12178, Sec. 5.3.
Reads witness.txt (output of ./minper 15625 6400 1865 1865), forms w = 64*N1 + j and checks:
  s(w) = 6400, s(15625 w) = 15625, and that w, 15625w, 10^8 w, ... is a periodic Harshad sequence."""
import re, sys
sys.set_int_max_str_digits(100000)
t = open('witness.txt').read()
j = int(re.search(r'^j (\d+)', t, re.M).group(1))
N1 = int(re.search(r'^N1 (\d+)', t, re.M).group(1))
w = 64 * N1 + j
s = lambda x: sum(map(int, str(x)))
seq = [w]
for i in range(8):
    seq.append(seq[-1] * (15625 if i % 2 == 0 else 6400))
assert s(w) == 6400 and s(15625 * w) == 15625
assert all(seq[i + 1] % s(seq[i + 1]) == 0 and seq[i + 1] // s(seq[i + 1]) == seq[i] for i in range(8))
assert seq[2] == 10**8 * w
open('w_min.txt', 'w').write(str(w) + '\n')
print("w has", len(str(w)), "digits; s(w) =", s(w), "; 15625w has", len(str(15625 * w)), "digits, s =", s(15625 * w))
print("periodic Harshad chain (L=2, k=8) verified for 8 steps")
print("w =", str(w)[:50], "...", str(w)[-30:])
