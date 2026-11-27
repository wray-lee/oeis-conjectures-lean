// A262999 search: a(n) = #{(k,m) : k,m >= 1, n = pi(k(k+1)/2) + pi(m^2)}.
// Usage: search X   -> sieves primes up to X, reports n in [2, pi(X)-1] with a(n)=0 or a(n)=1.
// Memory: two bitsets of pi(X) bits + one sieve segment.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef unsigned long long u64;

static int cmpu64(const void *a, const void *b) {
  u64 x = *(const u64 *)a, y = *(const u64 *)b;
  return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: search X\n"); return 1; }
  u64 X = strtoull(argv[1], 0, 10);
  // checkpoints: triangular numbers and squares <= X
  u64 nk = 0, nm = 0;
  while ((nk + 1) * (nk + 2) / 2 <= X) nk++;
  while ((nm + 1) * (nm + 1) <= X) nm++;
  u64 ncp = nk + nm;
  u64 *cp = malloc(ncp * sizeof(u64));
  for (u64 k = 1; k <= nk; k++) cp[k - 1] = k * (k + 1) / 2;
  for (u64 m = 1; m <= nm; m++) cp[nk + m - 1] = m * m;
  u64 *cps = malloc(ncp * sizeof(u64));
  memcpy(cps, cp, ncp * sizeof(u64));
  qsort(cps, ncp, sizeof(u64), cmpu64);
  u64 *cpi = malloc(ncp * sizeof(u64));  // pi at sorted checkpoints

  // base primes up to sqrt(X)
  u64 r = (u64)sqrtl((long double)X) + 2;
  char *small = calloc(r + 1, 1);
  u64 *bp = malloc((r + 1) * sizeof(u64)); u64 nbp = 0;
  for (u64 i = 2; i <= r; i++) if (!small[i]) { bp[nbp++] = i; for (u64 j = i * i; j <= r; j += i) small[j] = 1; }

  // segmented odd-only sieve; seg[i] represents lo + 2i
  const u64 SEG = 1 << 22;
  char *seg = malloc(SEG);
  u64 pi = 0, ci = 0;
  while (ci < ncp && cps[ci] < 2) cpi[ci++] = 0;
  if (X >= 2) pi = 1;  // the prime 2
  while (ci < ncp && cps[ci] < 3) cpi[ci++] = pi;
  for (u64 lo = 3; lo <= X; lo += 2 * SEG) {
    u64 hi = lo + 2 * SEG - 2; if (hi > X) hi = X;  // inclusive
    u64 len = (hi - lo) / 2 + 1;
    memset(seg, 1, len);
    for (u64 b = 1; b < nbp; b++) {  // skip 2
      u64 p = bp[b];
      if (p * p > hi) break;
      u64 s = p * p;
      if (s < lo) { s = ((lo + p - 1) / p) * p; if (!(s & 1)) s += p; }
      for (u64 j = (s - lo) / 2; j < len; j += p) seg[j] = 0;
    }
    for (u64 i = 0; i < len; i++) {
      u64 v = lo + 2 * i;
      pi += seg[i];
      // pi(v+1) = pi(v) for odd v >= 3; every checkpoint >= 3 is some v or v+1
      while (ci < ncp && cps[ci] <= v + 1) cpi[ci++] = pi;
    }
  }
  while (ci < ncp) cpi[ci++] = pi;
  u64 N = pi;  // pi(X); any argument > X has pi >= N, so n <= N-1 is fully covered
  fprintf(stderr, "X=%llu pi(X)=%llu nk=%llu nm=%llu\n", X, N, nk, nm);

  // look up pi at each original checkpoint via binary search
  u64 *T = malloc(nk * sizeof(u64)), *S = malloc(nm * sizeof(u64));
  for (u64 i = 0; i < ncp; i++) {
    u64 c = cp[i], a = 0, b = ncp;
    while (a < b) { u64 mid = (a + b) / 2; if (cps[mid] < c) a = mid + 1; else b = mid; }
    if (i < nk) T[i] = cpi[a]; else S[i - nk] = cpi[a];
  }
  u64 W = N / 64 + 1;
  u64 *once = calloc(W, 8), *twice = calloc(W, 8);
  if (!once || !twice) { fprintf(stderr, "oom\n"); return 2; }
  for (u64 j = 0; j < nm; j++) {
    u64 s = S[j];
    if (s >= N) break;
    for (u64 i = 0; i < nk; i++) {
      u64 n = T[i] + s;
      if (n >= N) break;
      u64 w = n >> 6, bit = 1ULL << (n & 63);
      twice[w] |= once[w] & bit;
      once[w] |= bit;
    }
  }
  u64 zeros = 0, ones = 0;
  printf("X=%llu checked n in [2,%llu]\n", X, N - 1);
  for (u64 n = 2; n < N; n++) {
    u64 w = n >> 6, bit = 1ULL << (n & 63);
    if (!(once[w] & bit)) { zeros++; if (zeros <= 100) printf("ZERO %llu\n", n); }
    else if (!(twice[w] & bit)) { ones++; if (ones <= 100) printf("ONE %llu\n", n); }
  }
  printf("zeros=%llu ones=%llu\n", zeros, ones);
  return 0;
}
