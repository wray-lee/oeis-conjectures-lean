/* Search k in [lo, hi) with sigma(k) | F(k) and 24 does not divide k (counterexamples to R. Israel's A258748 comment).
   Segmented sieve for sigma, fast-doubling F(k) mod sigma(k) with 128-bit products. OpenMP over blocks.
   Self-check: also counts all terms (any k) so the count can be compared with the b-file (1000 terms <= 4737360).
   usage: srch lo hi */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 fibmod(u64 n, u64 m) { /* F(n) mod m, fast doubling */
  u64 a = 0, b = 1 % m; /* F(0), F(1) */
  for (int i = 63; i >= 0; i--) {
    u64 t = (u64)(((u128)a * ((2 * (u128)b + m - a) % m)) % m);  /* F(2k) = F(k)(2F(k+1)-F(k)) */
    u64 s = (u64)(((u128)a * a + (u128)b * b) % m);               /* F(2k+1) */
    a = t; b = s;
    if ((n >> i) & 1) { u64 c = (a + b) % m; a = b; b = c; }
  }
  return a;
}
int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: srch lo hi\n"); return 2; }
  u64 lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
  if (lo < 1 || hi <= lo) { fprintf(stderr, "bad range\n"); return 2; }
  u64 sq = (u64)sqrtl((long double)hi) + 2;
  char *comp = calloc(sq + 1, 1); u64 *pr = malloc(sizeof(u64) * (sq + 1)); long np = 0;
  for (u64 i = 2; i <= sq; i++) if (!comp[i]) { pr[np++] = i; for (u64 j = i * i; j <= sq; j += i) comp[j] = 1; }
  const u64 B = 1 << 22; long nb = (long)((hi - lo + B - 1) / B);
  u64 total = 0, bad = 0;
  #pragma omp parallel for schedule(dynamic) reduction(+:total,bad)
  for (long bi = 0; bi < nb; bi++) {
    u64 L = lo + (u64)bi * B, R = L + B < hi ? L + B : hi, n = R - L;
    u64 *rem = malloc(8 * n), *sg = malloc(8 * n);
    for (u64 i = 0; i < n; i++) { rem[i] = L + i; sg[i] = 1; }
    for (long t = 0; t < np; t++) {
      u64 p = pr[t]; if (p * p >= R) break;
      for (u64 k = ((L + p - 1) / p) * p; k < R; k += p) {
        u64 i = k - L, pe = 1, s = 1;
        while (rem[i] % p == 0) { rem[i] /= p; pe *= p; s += pe; }
        sg[i] *= s;
      }
    }
    for (u64 i = 0; i < n; i++) {
      u64 k = L + i, s = sg[i];
      if (rem[i] > 1) s *= rem[i] + 1;
      if (fibmod(k, s) == 0) { total++; if (k > 1 && k % 24) { bad++;
        #pragma omp critical
        { printf("COUNTEREXAMPLE %llu sigma %llu\n", k, s); fflush(stdout); } } }
    }
    free(rem); free(sg);
  }
  printf("range %llu %llu terms %llu non24 %llu\n", lo, hi, total, bad);
  return 0;
}
