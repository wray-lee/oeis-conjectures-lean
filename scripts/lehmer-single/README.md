# Finite checks for single vincular patterns under Lehmer code rotation

The theorem no longer depends on these scripts: `Proofs/LehmerEdge_All.lean`
proves every length `k >= 4` in Lean by a different finite check. The scripts are
kept as an independent computation for `k <= 19`.

Dependencies: numpy, sympy. psutil is optional (used only to lower
process priority; the scripts run without it).

Run each script from this directory:

    python roots.py
    python survivor_exclusion.py
    python identically_zero_family.py

## roots.py

For 4 <= k <= 19, enumerate every integer root m >= 1 of S(m), where
S(m) is k! times the average over all permutations in S_n of the pattern
count weighted by the sign (-1)^(L_{n-2}+L_{n-4}), n = k+m. S(m) reduces to
an integer quadratic per mask type and last four pattern values. Roots
passing the integrality condition k! | lcm(1..n) * C(m+B, B) are the
survivors. The script also runs two self-checks first (closed forms vs
merged sequence enumeration, 744 cases; quadratic roots vs direct class
counts, 317952 checks, both with 0 mismatches).

Expected output excerpt (weighted counts, i.e. counted with mask
multiplicity; ident0_last4 counts last-four values whose S is
identically zero):

    4 {'k': 4, 'roots_mw': 14, 'survivors_mw': 14, 'maxroot': 5, 'ident0_last4': 0}
    7 {'k': 7, 'roots_mw': 4138, 'survivors_mw': 2416, 'maxroot': 55, 'ident0_last4': 24}
    11 {'k': 11, 'roots_mw': 616474, 'survivors_mw': 78954, 'maxroot': 208, 'ident0_last4': 88}
    15 {'k': 15, 'roots_mw': 34294258, 'survivors_mw': 9900, 'maxroot': 239, 'ident0_last4': 192}
    16 {'k': 16, 'roots_mw': 48078352, 'survivors_mw': 0, 'maxroot': 221, 'ident0_last4': 0}
    17 {'k': 17, 'roots_mw': 202817916, 'survivors_mw': 1020, 'maxroot': 305, 'ident0_last4': 0}
    19 {'k': 19, 'roots_mw': 1589285922, 'survivors_mw': 0, 'maxroot': 1225, 'ident0_last4': 336}

Full survivor counts (weighted): k=4:14, 5:124, 6:924, 7:2416, 8:3234,
9:3320, 10:7572, 11:78954, 12:856, 13:32016, 14:15288, 15:9900, 16:0,
17:1020, 18:0, 19:0. The script asserts this table. Runtime about
30 seconds on an 8 worker machine (k=17 and k=19 dominate).

## survivor_exclusion.py

For every surviving point with k <= 17, expanded to last six pattern
values and concrete masks, at least one of the two character sums with
(-1)^(L_{n-2}+L_{n-6}) and (-1)^(L_{n-4}+L_{n-6}) is nonzero. Counts are
done by a placement DP over the last six positions times insertion sign
sums, modulo the prime 1004535809, with exact sampling. A self-check
against full enumeration at n=6 (292 cases) runs first.

Expected output excerpt:

    {'k': 6, 'points': 1848, 'bothzero_mod': 0, 'exact_sample_bad': 0}
    {'k': 11, 'points': 3316068, 'bothzero_mod': 0, 'exact_sample_bad': 0}
    {'k': 17, 'points': 159120, 'bothzero_mod': 0, 'exact_sample_bad': 0}

k=4,5 are checked exactly (no double zero). k=16 has no surviving
points. Runtime about 30 seconds.

## identically_zero_family.py

The mask 1...101 family where S(m) can vanish identically, for
k = 3 mod 4. Checks the two slope polynomial identities by direct
insertion counting, the bound 1/rho8 <= 116 for the zero-slope
subfamily (c >= 6, coefficients nonnegative after c = 6+t), and:

- for 20 <= k <= 39: when S(m) is not identically zero, its roots satisfy
  m <= 3(k+1)(k+2)+1, and no such m is admissible.
- for 19 <= k <= 55 (k = 3 mod 4): no admissible m with
  |rho|(m-3) <= 7, i.e. no residual points. Root bounds M range from
  272 (k=27) to 2103 (k=51).
- for k = 7, 11, 15: every pattern in the family listed with all its
  roots. k=7: 144 patterns, roots {1: 18, 2: 4}, the 4 roots at m=2
  (n=9) are admissible and are excluded by the second character, whose
  sum over S_9 is 100. k=11: 3696 patterns, roots
  {1: 416, 5: 8, 7: 10, 14: 28, 33: 4}, none admissible. k=15: 21120
  patterns, roots {1: 2270, 22: 36, 79: 68, 98: 34}, none admissible.

Runtime about 3 seconds.
