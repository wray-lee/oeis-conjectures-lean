# Upper bounds for patterns that end in an adjacent pair

These programs give upper bounds for the dimension of the space of homomesic combinations of
the `k!` vincular patterns of length `k` whose last two letters must be adjacent, under Lehmer
code rotation on `S_n`. The lower bound `k` is proved in `Proofs/LehmerAdj_Low.lean`. All ranks
are computed modulo a prime, so the bounds are rigorous if the programs are correct. They are
not formalized.

Python 3 with `numpy` and `psutil`. The programs set idle priority and use a Windows API for it.

## Fourier coefficients

```
python smallchar2.py k n mask D rmax workers
```

`mask` has `k-1` digits, `D` is a common multiple of the orders of the characters, and `rmax` is
the largest number of digits in a character. The last line prints `kernel dim<=k` when the bound
is reached. For `k <= 4` the program first compares some rows with the independent `smallchar.py`.

| k | mask | n: D, rmax |
|---|------|------------|
| 4 | 001 | 8: 420, 4; 9, 10, 11, 12: 420, 3 |
| 5 | 0001 | 9: 2520, 5; 10, 11: 420, 4; 12, 13, 14: 60, 3; 15, 18: 6, 3 |
| 6 | 00001 | 11: 2520, 6; 12: 2520, 4; 13, 14, 15: 60, 4; 18: 6, 4 |

The longest run (`k=6`, `n=18`) took 36 minutes. The others took less than 7 minutes each.

## Orbit sums

```
gcc -O3 -march=native -o mk_orb.exe mk_orb.c
python dims.py k n workers mask
```

Here `mask` is a number whose bit `i` says that the letters `i` and `i+1` are adjacent, so the last
two letters are `2^(k-2)`: 16 for `k=6` and 32 for `k=7`. `k=6` with `n=12, 13, 14` gives 6.
`k=7` with `n=14` gives 7 from 5140 orbits in 55 minutes.
