# Two OEIS conjectures settled in Lean 4

This repository contains Lean 4 + Mathlib formalizations, checked by the Lean kernel, that settle two conjectures stated on OEIS pages:

| Sequence | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| [A262999](https://oeis.org/A262999) (Z.-W. Sun, 2015) | "a(n) > 0 for all n > 1, and a(n) = 1 only for n = 3, 5, 7, 35, 37, 217, 7439, 10381." | **False.** a(7872413) = 1 |
| [A390815](https://oeis.org/A390815) (C. H. R. Dequatre, 2026) | "all terms are prime" and "for n >= 4 if sigma(n) does not divide n!, then n is a square" | **Both true** |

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

## Build

You need Lean `v4.36.0` (see `lean-toolchain`) and Mathlib tag `v4.36.0`. The exact Mathlib commit is pinned in `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

We built this from a fresh clone, reusing a prebuilt Mathlib, on Windows 11 x86-64 with one Lean process at a time.
- `lake build` finished with "Build completed successfully (2832 jobs)".
- `Proofs/A262999/C0` to `C5` took about 3 minutes each and `Main` about 1 minute.
- Each chunk file needed up to about 4-5 GB of memory for lake and lean together.

To regenerate `Proofs/A262999/*.lean`, run `python scripts/a262999/gen.py`. It needs numpy and about 1.2 GB of memory, and its output is identical to the committed files.

## Provenance

These results were found and formalized with Claude (Anthropic), an AI research assistant, working under the repository owner's direction. The Lean kernel checked every claim listed above as a theorem. The numerical searches in `scripts/` are evidence only, and the text above marks them as such.
