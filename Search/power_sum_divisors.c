// Exhaustive searches quoted in the note on two questions of R. Israel (OEIS A057490, A057283).
// Build: gcc -O2 -fopenmp -o s power_sum_divisors.c    Run: ./s
// Every k is tested directly by modular exponentiation; all moduli are below 2^32,
// so products of two residues fit in an unsigned 64-bit integer.
#include <assert.h>
#include <stdio.h>
#include <stdint.h>
typedef uint64_t u;
static u pm(u b, u e, u m) { u r = 1 % m; b %= m; while (e) { if (e & 1) r = r * b % m; b = b * b % m; e >>= 1; } return r; }
// (lo^k + ... + hi^k) mod k; composite bases reuse the powers of their factors
static u S(int lo, int hi, u k) {
  u v[13], s = 0; v[1] = 1 % k;
  for (int a = 2; a <= hi; a++) {
    int d = 0;
    for (int p = 2; p * p <= a; p++) if (a % p == 0) { d = p; break; }
    v[a] = d ? v[d] * v[a / d] % k : pm(a, k, k);
  }
  for (int a = lo; a <= hi; a++) s += v[a];
  return s % k;
}
// all k <= limit coprime to p1 * p2 with k | lo^k + ... + hi^k
static void run(const char *name, int lo, int hi, u p1, u p2, u limit) {
  #pragma omp parallel for schedule(dynamic, 4096)
  for (long long kk = 1; kk <= (long long)limit; kk++) {
    u k = kk;
    if (k % p1 == 0 || k % p2 == 0) continue;
    if (S(lo, hi, k) == 0) {
      #pragma omp critical
      { printf("%s %llu\n", name, (unsigned long long)k); fflush(stdout); }
    }
  }
  printf("%s done %llu\n", name, (unsigned long long)limit); fflush(stdout);
}
int main(void) {
  assert(S(2, 8, 12317783ULL) == 0 && S(2, 8, 11) != 0);
  run("A057490", 2, 8, 5, 7, 2100000000ULL);
  run("A057283", 3, 10, 2, 13, 2500000000ULL);
  return 0;
}
