# Two OEIS conjectures settled in Lean 4

This repository has kernel-checked Lean 4 + Mathlib proofs for two conjectures stated on OEIS pages:

| Sequence | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| [A262999](https://oeis.org/A262999) (Z.-W. Sun, 2015) | "a(n) > 0 for all n > 1, and a(n) = 1 only for n = 3, 5, 7, 35, 37, 217, 7439, 10381." | **False.** a(7872413) = 1 |
| [A390815](https://oeis.org/A390815) (C. H. R. Dequatre, 2026) | "all terms are prime" and "for n >= 4 if sigma(n) does not divide n!, then n is a square" | **Both true** |

All theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The source has no `sorry` and no `native_decide`; every computation is a `decide +kernel` check.

## A262999

a(n) is the number of ordered pairs (k, m) with k, m > 0 and n = π(k(k+1)/2) + π(m²).

```lean
theorem A262999.pairSet_eq : pairSet 7872413 = {(15015, 4749)}
theorem A262999.a_eq_one : a 7872413 = 1
theorem A262999.not_conjecture : ¬ Conjecture                -- the list as printed on OEIS
theorem A262999.not_conjectureWith590 : ¬ ConjectureWith590  -- the list with 590 added
```

The OEIS entry's own example line gives a(590) = 1, but the printed list leaves 590 out. `ConjectureWith590` adds 590 to the list, so the refutation does not depend on that omission.

The only representation is 7872413 = π(112732620) + π(22553001), where 112732620 = 15015·15016/2 and 22553001 = 4749².

**How the proof works.**
- Prime counts at every needed point are certified by a windowed bitmask sieve. The sieve runs in the kernel over 275 windows up to 1.4·10⁸.
- A two-pointer merge with a soundness proof (`walk_sound`) then rules out every other pair.
- The sieve and popcount infrastructure is copied from Neal Patel's [A262995 refutation](https://github.com/thatnealpatel/proofs) (MIT licence, see `LICENSE-patel-MIT.txt`). The copied code is marked in `Proofs/A262999/Basic.lean`.

**Computational data (not formalized):**
- `scripts/a262999/search.c` checked every n ≤ 1,008,309,543.
- The values with a(n) = 1 in that range are 3, 5, 7, 35, 37, 217, 590, 7439, 10381, 7872413 and 75179236.
- No n ≥ 2 in that range has a(n) = 0, so the positivity clause is still open.

## A390815

```lean
theorem A390815.terms_prime (n : ℕ) (h : 1 < ((n ! : ℚ) / (σ 1 n : ℚ)).den) :
    ((n ! : ℚ) / (σ 1 n : ℚ)).den.Prime
theorem A390815.square_of_not_dvd (n : ℕ) (hn : 4 ≤ n) (h : ¬ σ 1 n ∣ n !) : IsSquare n
theorem A390815.not_dvd_iff (n : ℕ) (hn : 0 < n) : ¬ σ 1 n ∣ n ! ↔ n = 3 ∨ (σ 1 n).Prime
```

`not_dvd_iff` proves the characterization stated without proof in the comments of [A325436](https://oeis.org/A325436). Both conjectures follow from it. The argument is elementary: induction over coprime factorizations, plus a separate treatment of prime powers.

## Build

You need Lean `v4.36.0` (see `lean-toolchain`) and Mathlib `v4.36.0`.

```sh
lake exe cache get
lake build
```

On a single core, `Proofs/A262999/C0` to `C5` take about 3 minutes each and `Main` about 1 minute. The kernel check of one window needs about 3 GB of memory.

To regenerate `Proofs/A262999/*.lean`, run `python scripts/a262999/gen.py`. It needs numpy and about 1.2 GB of memory, and its output is identical to the committed files.

## Provenance

These results were found and formalized with Claude (Anthropic), an AI research assistant, working under the repository owner's direction. The Lean kernel checked every claim listed above as a theorem. The numerical searches in `scripts/` are evidence only, and the text above marks them as such.
