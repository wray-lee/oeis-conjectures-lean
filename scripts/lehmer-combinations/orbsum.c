/* Orbit sums of all classical pattern counts of length K under Lehmer code rotation on S_n.
   Usage: orbsum n K orbits seed. Prints one row of K! integers per orbit; patterns are ordered
   by their Lehmer codes. The first orbit is that of the identity, the others start at random codes. */
#include <stdio.h>
#include <stdlib.h>
static long long gcd(long long a, long long b) { return b ? gcd(b, a % b) : a; }
int main(int argc, char **argv) {
  if (argc != 5) { fprintf(stderr, "usage: orbsum n K orbits seed\n"); return 2; }
  int n = atoi(argv[1]), K = atoi(argv[2]), R = atoi(argv[3]);
  if (n < 1 || n > 16 || K < 1 || K > 8 || K > n) { fprintf(stderr, "need K <= n <= 16, K <= 8\n"); return 2; }
  srand(atoi(argv[4]));
  long long P = 1; for (int i = 2; i <= n; i++) P = P / gcd(P, i) * i;
  int F = 1; for (int i = 2; i <= K; i++) F *= i;
  long long *S = malloc(sizeof(long long) * F);
  if (!S) return 1;
  for (int r = 0; r < R; r++) {
    int L[16], s[16];
    for (int i = 0; i < n; i++) L[i] = r == 0 ? 0 : rand() % (n - i);
    for (int p = 0; p < F; p++) S[p] = 0;
    for (long long t = 0; t < P; t++) {
      int a[16], m = n;
      for (int i = 0; i < n; i++) a[i] = i;
      for (int i = 0; i < n; i++) {
        int d = (L[i] + t) % (n - i); s[i] = a[d];
        for (int j = d; j < m - 1; j++) a[j] = a[j + 1];
        m--;
      }
      int x[8]; for (int i = 0; i < K; i++) x[i] = i;
      for (;;) {
        int id = 0;
        for (int i = 0; i < K; i++) {
          int q = 0; for (int j = i + 1; j < K; j++) q += s[x[j]] < s[x[i]];
          id = id * (K - i) + q;
        }
        S[id]++;
        int i = K - 1; while (i >= 0 && x[i] == n - K + i) i--;
        if (i < 0) break;
        x[i]++; for (int j = i + 1; j < K; j++) x[j] = x[j - 1] + 1;
      }
    }
    for (int p = 0; p < F; p++) printf("%lld ", S[p]);
    puts("");
  }
  free(S); return 0;
}
