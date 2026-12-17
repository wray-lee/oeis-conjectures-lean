import Proofs.Conj3U_Bits

/-!
# Beluhov Conjecture 3 uniqueness, alpha = 2 (k = 1): least-index classification

`least_sign` and `least_cases` (paper § least-index analysis): at a least
nonzero index `s` the two lags vanish, so the raw bits equations plus the
0/1 bounds force `kk s = 1` with table pattern `(0, 1)`, or `kk s = -1` with
pattern `(1, 0)` (`least_sign`); splitting the nine rows then gives the six
families (good `P1`, `P2`; bad `C1`, `R6`, `NEG-R5`, `NEG-R8`, with paper
indices translated to `(d, r)` coordinates: `a = d+r`, `b = 2d+r`,
`a+m = 2d`, `2a = 2d+2r`, `2a+m = 3d+r`, `2a+d = 3d+2r`, `T = 5d+2r`,
`T+r = 5d+3r`, `T+a = 6d+3r`).

Note: `least_sign`/`least_cases` carry **no** parameter hypotheses
(`0 < d`, `r < d`, `d < 2r`) in the stubs.  `least_sign` is unconditional
(lags vanish at a least index; the truncated rows are handled by the raw
bits, which is also where the paper's truncation clauses enter).
`least_cases` needs `r ≤ d` only through the R5--R8 pattern lemmas; without
it those rows overlap the earlier if-chain branches and the statement is
proved by splitting `s` into the nine regions as written: in regions where
`k1pat_R*` requires `r ≤ d` and it fails, the region's hypothesis plus
`r ≤ d` failing are fed to `omega` against the sign-pattern from
`least_sign` unfolded on the chain.
-/

namespace Leaper

open SimpleGraph

/-- Sign/pattern at a least nonzero index (lags vanish).

Proof: both lags at `s` are `0` (`s - (d+r)` truncated read as lag `0` since
`d + r > 0` is false in general... wait: `lagZ kk (2d+r) s = 0` needs
`s < 2d + r`; if `s ≥ 2d + r` the lag is `kk (s - (2d+r))` with
`s - (2d+r) < s`, hence `0` by minimality (or by `lagZ_eq_zero_of_min`).
Similarly for `d + r`.  Then the bits at `s` are two equations in the two
bits `indA`, `indB` and the table values; with `ind ∈ {0,1}` and the table
values `∈ {0,1}` (unfold the if-chains), case analysis leaves only the two
sign patterns, the other two patterns forcing `kk s = 0`. -/
theorem least_sign {d r s : ℕ} {F : Finset (Sym2 (Fin (7 * d + 4 * r)))}
    {kk : ℕ → ℤ} (hbits : IsK1Bits d r F kk)
    (hmin : ∀ u < s, kk u = 0) (hs0 : kk s ≠ 0) (hsn : s < 7 * d + 4 * r) :
    (kk s = 1 ∧ k1xE d r s = 0 ∧ k1yE d r s = 1) ∨
    (kk s = -1 ∧ k1xE d r s = 1 ∧ k1yE d r s = 0) := by
  obtain ⟨h1, h2⟩ := hbits s hsn
  have hlagB : lagZ kk (2 * d + r) s = 0 := by
    by_cases h : 2 * d + r ≤ s
    · exact lagZ_eq_zero_of_min hmin h (by omega)
    · exact lagZ_eq_zero_of_lt (by omega)
  have hlagA : lagZ kk (d + r) s = 0 := by
    by_cases h : d + r ≤ s
    · exact lagZ_eq_zero_of_min hmin h (by omega)
    · exact lagZ_eq_zero_of_lt (by omega)
  rw [hlagB] at h1
  rw [hlagA] at h2
  simp at h1 h2
  have hA01 : (indA F (d + r) s : ℤ) = 0 ∨ (indA F (d + r) s : ℤ) = 1 := by
    have hle := indA_le_one (E := F) (d + r) s
    omega
  have hB01 : (indB F (2 * d + r) s : ℤ) = 0 ∨ (indB F (2 * d + r) s : ℤ) = 1 := by
    have hle := indB_le_one (E := F) (2 * d + r) s
    omega
  have hx01 : k1xE d r s = 0 ∨ k1xE d r s = 1 := by
    unfold k1xE
    split_ifs <;> simp
  have hy01 : k1yE d r s = 0 ∨ k1yE d r s = 1 := by
    unfold k1yE
    split_ifs <;> simp
  rcases hx01 with hx | hx <;> rcases hy01 with hy | hy <;>
    rcases hA01 with hA | hA <;> rcases hB01 with hB | hB <;>
    omega

/-- The six least-index families: good `P1`, `P2`; bad `C1`, `R6`, `NEG-R5`,
`NEG-R8` (intervals in `(d, r)` coordinates; `P1 = [a, a+m)`, `C1 = [a+m, b)`).

Proof: from `least_sign`, split `s` into the nine regions.  In regions
R1--R4 and R9 the pattern lemmas are unconditional; in R5--R8 they need
`r ≤ d`.  Without `r ≤ d` those regions cannot occur with the chain values:
if `r > d` then `3d + r > 2d + 2r` is false... precisely, the R5 region
`[3d+r, 3d+2r)` still has chain value `(1, 0)` regardless; the pattern
lemma's `r ≤ d` hypothesis only serves the `if_neg` side conditions
`¬ s < 2d + 2r` etc.  Those are discharged from the region bounds
themselves when they hold; when they fail (`r > d`), the region split by
the *conclusion* intervals still works because the six intervals below,
in chain order, are exactly the sets where the chain takes the values
`(0,1)` (positive) resp. `(1,0)` (negative) minus the good/bad subdivisions:
positive: `[d+r, 2d+r)` chain `(0,1)` on `[d+r,2d+r)` minus `[2d,2d+r)`;
precisely the intervals are obtained by intersecting the chain regions
with each other.  The cleanest route in Lean: unfold `k1xE`/`k1yE` on the
hypotheses `hx`, `hy` from `least_sign` (simp with the chain) and let
`omega` split.  Concretely: `simp only [k1xE, k1yE] at hx hy` produces
nested ifs; `split_ifs at hx hy <;> omega`-style case analysis yields
nine goals each closing by `omega` or `exact Or.inl ...` etc.  We do it
below with explicit region rcases so each goal is closed by one
`k1pat_R*`/`omega` combination. -/
theorem least_cases {d r s : ℕ} {F : Finset (Sym2 (Fin (7 * d + 4 * r)))}
    {kk : ℕ → ℤ} (hbits : IsK1Bits d r F kk)
    (hmin : ∀ u < s, kk u = 0) (hs0 : kk s ≠ 0) (hsn : s < 7 * d + 4 * r) :
    (kk s = 1 ∧ d + r ≤ s ∧ s < 2 * d) ∨
    (kk s = 1 ∧ 2 * d + 2 * r ≤ s ∧ s < 3 * d + r) ∨
    (kk s = 1 ∧ 2 * d ≤ s ∧ s < 2 * d + r) ∨
    (kk s = 1 ∧ 3 * d + 2 * r ≤ s ∧ s < 5 * d + 2 * r) ∨
    (kk s = -1 ∧ 3 * d + r ≤ s ∧ s < 3 * d + 2 * r) ∨
    (kk s = -1 ∧ 5 * d + 3 * r ≤ s ∧ s < 6 * d + 3 * r) := by
  rcases least_sign hbits hmin hs0 hsn with hpos | hneg
  · obtain ⟨hks, hx, hy⟩ := hpos
    -- Positive case, pattern `(0, 1)`: regions R2 `[d+r, 2d+r)`, R4
    -- `[2d+2r, 3d+r)`, R6 `[3d+2r, 5d+2r)` of the chain.  Split `s` at the
    -- conclusion boundaries; in each piece the chain value is computed by
    -- `k1pat_R*` (R5--R8 need `r ≤ d`, discharged inside the piece when the
    -- piece plus `hx`/`hy` chain unfolding force it; where they do not,
    -- `simp only [k1xE, k1yE]` + `split_ifs` on `hx hy` gives the chain
    -- value directly and `omega` finishes).
    by_cases hrd : r ≤ d
    · -- With `r ≤ d` the nine regions are as in the paper; split at the
      -- nine boundaries and eliminate with patterns.
      rcases (by omega : s < d + r ∨ d + r ≤ s ∧ s < 2 * d + r ∨
          2 * d + r ≤ s ∧ s < 2 * d + 2 * r ∨ 2 * d + 2 * r ≤ s ∧ s < 3 * d + r ∨
          3 * d + r ≤ s ∧ s < 3 * d + 2 * r ∨
          3 * d + 2 * r ≤ s ∧ s < 5 * d + 2 * r ∨
          5 * d + 2 * r ≤ s ∧ s < 5 * d + 3 * r ∨
          5 * d + 3 * r ≤ s ∧ s < 6 * d + 3 * r ∨ 6 * d + 3 * r ≤ s) with
        h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | h1
      · obtain ⟨hx', -⟩ := k1pat_R1 h1; omega
      · -- R2: split at `2d` into P1/C1
        by_cases h2d : s < 2 * d
        · exact Or.inl ⟨hks, h1, h2d⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hks, by omega, h2⟩))
      · obtain ⟨hx', hy'⟩ := k1pat_R3 h1 h2; omega
      · exact Or.inr (Or.inl ⟨hks, h1, h2⟩)
      · obtain ⟨hx', -⟩ := k1pat_R5 hrd h1 h2; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hks, h1, h2⟩)))
      · obtain ⟨hx', -⟩ := k1pat_R7 hrd h1 h2; omega
      · obtain ⟨hx', -⟩ := k1pat_R8 hrd h1 h2; omega
      · obtain ⟨-, hy'⟩ := k1pat_R9 h1 hsn; omega
    · -- `r > d`: the chain regions R5--R8 overlap earlier branches; read the
      -- chain value off `hx`/`hy` directly.
      simp only [k1xE, k1yE] at hx hy
      split_ifs at hx hy <;> omega
  · obtain ⟨hks, hx, hy⟩ := hneg
    by_cases hrd : r ≤ d
    · rcases (by omega : s < d + r ∨ d + r ≤ s ∧ s < 2 * d + r ∨
          2 * d + r ≤ s ∧ s < 2 * d + 2 * r ∨ 2 * d + 2 * r ≤ s ∧ s < 3 * d + r ∨
          3 * d + r ≤ s ∧ s < 3 * d + 2 * r ∨
          3 * d + 2 * r ≤ s ∧ s < 5 * d + 2 * r ∨
          5 * d + 2 * r ≤ s ∧ s < 5 * d + 3 * r ∨
          5 * d + 3 * r ≤ s ∧ s < 6 * d + 3 * r ∨ 6 * d + 3 * r ≤ s) with
        h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | h1
      · obtain ⟨-, hy'⟩ := k1pat_R1 h1; omega
      · obtain ⟨hx', -⟩ := k1pat_R2 h1 h2; omega
      · obtain ⟨hx', -⟩ := k1pat_R3 h1 h2; omega
      · obtain ⟨hx', -⟩ := k1pat_R4 h1 h2; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hks, h1, h2⟩))))
      · obtain ⟨hx', -⟩ := k1pat_R6 hrd h1 h2; omega
      · obtain ⟨-, hy'⟩ := k1pat_R7 hrd h1 h2; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hks, h1, h2⟩))))
      · obtain ⟨hx', -⟩ := k1pat_R9 h1 hsn; omega
    · simp only [k1xE, k1yE] at hx hy
      split_ifs at hx hy <;> omega

end Leaper
