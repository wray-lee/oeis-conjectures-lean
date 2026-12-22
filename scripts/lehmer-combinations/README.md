# Dimensions of the spaces of homomesic pattern combinations

`orbsum.c` computes exact orbit sums of all classical pattern counts of length `K` under
Lehmer code rotation on `S_n`. `dimensions.py` turns them into upper bounds for the dimension
of the space `H(k, n)` of homomesic linear combinations. A rank modulo a prime never exceeds
the rank over the rationals, so the bounds are rigorous.

    gcc -O2 -o orbsum orbsum.c
    python dimensions.py ./orbsum

The run takes about a minute. The bounds for `n = k, k+1, ...` are `6 5 5 4 4` for `k = 3`,
`23 23 13 13 7` for `k = 4`, and `119 109 109 73 12 12` for `k = 5`. They are attained: either the
rank is the number of orbits minus one, or the bound equals the lower bound proved in the paper.
