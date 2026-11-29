# Five OEIS conjectures and questions settled in Lean 4

This repository contains Lean 4 + Mathlib formalizations, checked by the Lean kernel, that settle five conjectures or questions stated on OEIS pages:

| Sequence | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| [A262999](https://oeis.org/A262999) (Z.-W. Sun, 2015) | "a(n) > 0 for all n > 1, and a(n) = 1 only for n = 3, 5, 7, 35, 37, 217, 7439, 10381." | **False.** a(7872413) = 1 |
| [A390815](https://oeis.org/A390815) (C. H. R. Dequatre, 2026) | "all terms are prime" and "for n >= 4 if sigma(n) does not divide n!, then n is a square" | **Both true** |
| [A001110](https://oeis.org/A001110) (I. N. Ianakiev, 2014) | "I conjecture that for n=2k+1 a(n) is deficient" | **False.** a(77224455) is abundant |
| [A258748](https://oeis.org/A258748) (R. Israel, 2015) | "It appears that a(n) is divisible by 24 for n > 1" | **False.** 12005000 is a term |
| [A230032](https://oeis.org/A230032) (2013) | "Is it true that 6 divides each term of the sequence?" | **No.** 3569485918 is a term |

All theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The source has no `sorry`, no `native_decide` and no custom `axiom`. The large computations use `decide +kernel`; a few small finite checks use plain `decide`. Both forms are checked by the kernel.

## A262999

a(n) is the number of ordered pairs (k, m) with k, m > 0 and n = π(k(k+1)/2) + π(m²).

```lean
theorem A262999.pairSet_eq : pairSet 7872413 = {(15015, 4749)}
theorem A262999.a_eq_one : a 7872413 = 1
theorem A262999.not_conjecture : ¬ Conjecture                -- the list as printed on OEIS
theorem A262999.not_conjectureWith590 : ¬ ConjectureWith590  -- the list with 590 added
```

The OEIS entry's own example line gives a(590) = 1, but the printed list leaves 590 out. That omission is a typo, not a mathematical counterexample. `ConjectureWith590` adds 590 to the list, and n = 7872413 refutes it as well. So the refutation does not rely on the typo.

The only representation is 7872413 = π(112732620) + π(22553001), where 112732620 = 15015·15016/2 and 22553001 = 4749².

**How the proof works.**
- Prime counts at every needed point are certified by a windowed bitmask sieve. The sieve runs in the kernel over 275 windows up to 1.4·10⁸.
- A two-pointer merge with a soundness proof (`walk_sound`) then rules out every other pair.
- The sieve and popcount infrastructure is copied from Neal Patel's [A262995 refutation](https://github.com/thatnealpatel/proofs) ([source file at commit e0c9810](https://github.com/thatnealpatel/proofs/blob/e0c9810910fd2faa896326257d0a7b95216756cc/Proofs/Sorry/NumberComplexity/A262995Refutation.lean); MIT licence, full notice in `LICENSE-patel-MIT.txt`). The copied code is marked in `Proofs/A262999/Basic.lean`.

**Computational data (not formalized):**
- `search.c` was run as `./search 23000000000`, sieving to 2.3·10¹⁰. It checks every n with 2 ≤ n ≤ π(2.3·10¹⁰) − 1 = 1,008,309,543.
- The values with a(n) = 1 that it reports are 3, 5, 7, 35, 37, 217, 590, 7439, 10381, 7872413 and 75179236.
- It reports no n with a(n) = 0. The positivity clause stays open: this is an unformalized search, not a proof.
- `scripts/a262999/verify_one.py` independently recounts single values with `sympy.primepi`. It confirms a(590) = 1, a(10381) = 1, a(7872413) = 1 and a(75179236) = 1, the last with the unique pair (53948, 6517).

## A390815

```lean
theorem A390815.terms_prime (n : ℕ) (h : 1 < ((n ! : ℚ) / (σ 1 n : ℚ)).den) :
    ((n ! : ℚ) / (σ 1 n : ℚ)).den.Prime
theorem A390815.square_of_not_dvd (n : ℕ) (hn : 4 ≤ n) (h : ¬ σ 1 n ∣ n !) : IsSquare n
theorem A390815.not_dvd_iff (n : ℕ) (hn : 0 < n) : ¬ σ 1 n ∣ n ! ↔ n = 3 ∨ (σ 1 n).Prime
```

The terms of A390815 are the reduced denominators of n!/σ(n) that exceed 1. `terms_prime` says that every such denominator is prime, which is exactly the claim "all terms are prime".

`not_dvd_iff` is the characterization recorded without proof in a comment on [A325436](https://oeis.org/A325436). Both conjectures follow from it. We found no published proof of it, but we do not claim priority: the result is elementary, and the contribution here is a checked formalization. The argument is elementary: induction over coprime factorizations, plus a separate treatment of prime powers.

## A001110

a(n) = A001109(n)², where A001109 is s(0) = 0, s(1) = 1, s(n+2) = 6s(n+1) − s(n).

```lean
theorem A001110.a_N_abundant : Nat.Abundant (a N)           -- N = 77224455, odd
theorem A001110.not_conjecture : ¬ ∀ k, Nat.Deficient (a (2 * k + 1))
```

A 2016 comment on the OEIS page argues the conjecture is true; a Nov 2026 comment by Scott M. Foltz points out that the argument fails (a(9) already has four distinct prime factors) and that the conjecture stays open beyond odd n ≤ 121.

**How the proof works.**
- s is a divisibility sequence: s(m) divides s(mk). This comes from the addition formula s(m+n+1) = s(m+1)s(n+1) − s(m)s(n).
- N = 77224455 = 3³·5·7·11·17·19·23 = lcm(3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27). For 25 primes p, the kernel checks that p divides s(z) for some z ≤ 27 with z | N, so p² divides a(N).
- The 25 squares are pairwise coprime, so their product D divides a(N), and σ(D)/D = ∏(1 + 1/p + 1/p²) ≈ 2.000999 > 2. Mathlib's `Nat.Abundant.of_dvd` finishes.

N is not claimed to be the least counterexample. `scripts/a001110/leandata.py` chooses the certificate; `scripts/a001110/minn.py` shows by the same argument (87 primes below 2·10⁵, bound 2.0203) that a(135135) is abundant too. That second value is computation only, not formalized.

## A258748

A258748 lists the numbers k such that σ(k) divides Fibonacci(k).

```lean
theorem A258748.sigma_dvd_fib : σ 1 k ∣ Nat.fib k          -- k = 12005000
theorem A258748.not_conjecture : ¬ ∀ n, 1 < n → σ 1 n ∣ Nat.fib n → 24 ∣ n
```

k = 12005000 = 2³·5⁴·7⁴ is not divisible by 3, so it is not divisible by 24. σ(k) = 32813715 = 3·5·11·71·2801, and each of these primes has its Fibonacci entry point (4, 5, 10, 70, 700) dividing k.

**How the proof works.** σ(k) comes from multiplicativity. F(k) mod σ(k) is computed in `ZMod 32813715` by binary fast doubling (`Nat.fib_two_mul`, `Nat.fib_two_mul_add_one`). The function is proved correct for all n < 2^f and then evaluated for n = k with `decide +kernel` in 24 steps.

**Computational data (not formalized):** `scripts/a258748/srch.c` (segmented sieve for σ, fast doubling mod σ) reproduces the 1000 terms of the b-file up to 4737360. Up to 10⁹ it finds 22221 terms, and 12005000 is the only one not divisible by 24, so it is the smallest counterexample.

## A230032

A230032 lists the numbers n with φ(σ(n)) + σ(φ(n)) < n. The 1000 terms in the b-file (up to 98489154) are all multiples of 6, and the entry asks whether 6 divides every term.

```lean
theorem A230032.n_mem : Nat.totient (σ 1 n) + σ 1 (Nat.totient n) < n      -- n = 3569485918
theorem A230032.not_all_div_six : ¬ ∀ m, Nat.totient (σ 1 m) + σ 1 (Nat.totient m) < m → 6 ∣ m
```

n = 2p with p = 1784742959 a safe prime ((p − 1)/2 = 892371479 is prime) and p + 1 = 2⁴·3·5·7·11·13·17·19·23. Then σ(n) = 3(p + 1) has many small prime factors, so φ(σ(n)) = 875888640 is small; φ(n) = 2q and σ(φ(n)) = 3(q + 1) = 2677114440. The sum 3553003080 is below n, and 3 ∤ n.

The construction adapts M. F. Hasler's criterion for terms of the form 6p (in the entry) to the form 2p. `scripts/a230032/cons.py` searches p = 223092870·t − 1 and finds t = 8 first. The proof computes σ and φ from these factorizations; the two primality facts are proved by `norm_num`. n is not claimed to be the least term not divisible by 6.

## Build

You need Lean `v4.36.0` (see `lean-toolchain`) and Mathlib tag `v4.36.0`. The exact Mathlib commit is pinned in `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

We built this from a fresh clone, reusing a prebuilt Mathlib, on Windows 11 x86-64 with one Lean process at a time.
- `lake build` finished with "Build completed successfully (2832 jobs)" before A001110 was added. `Proofs/A001110.lean`, `Proofs/A258748.lean` and `Proofs/A230032.lean` were then built on their own with `lake build Proofs.<name>` (each well under a minute, under 3.3 GB).
- `Proofs/A262999/C0` to `C5` took about 3 minutes each and `Main` about 1 minute.
- Each chunk file needed up to about 4-5 GB of memory for lake and lean together.

To regenerate `Proofs/A262999/*.lean`, run `python scripts/a262999/gen.py`. It needs numpy and about 1.2 GB of memory, and its output is identical to the committed files.

## Provenance

These results were found and formalized with Claude (Anthropic), an AI research assistant, working under the repository owner's direction. The Lean kernel checked every claim listed above as a theorem. The numerical searches in `scripts/` are evidence only, and the text above marks them as such.
