import Proofs.Conj3U_Least

/-!
# Beluhov Conjecture 3 uniqueness, alpha = 2 (k = 1): bad-family exclusions

Route B (direct sweep on a tour): when the least nonzero defect index `s`
lies in a bad family (C1, R6, NEG-R5, NEG-R8), the local rules propagate
forced values of `kk` from `s` until two of them collide — at an explicit
position (`v = s+a` for NEG-R8, `v_d = t+a+b+d` for NEG-R5 and the C1 low
branch, `v = s+b` / `v = s+b+d` for R6).  All steps are `local_interior` /
`local_truncB` / `local_R9` applications at concrete positions plus
`k1pat_R*` row values plus `omega` on the lag indices, following the
corrected chains of the paper reviews
(`.scratch/r50-conj3/uniq5/k1v3/verify-logic/report.txt`):

- NEG-R8 (review N1): at `v = s+a ∈ R9` the two lags are `kk s = -1` and
  `kk (s-d) = 0` (not `kk (s+d)`; `s+a-b = s-d`), so the R9 lag equality
  already fails.
- R6 (review N4 + G-R6a): the boundary is `s < T+r-d = 4d+3r` (not `T-d`);
  the step `k_{s+d} = 1` at `v = s+b` needs the extra bound
  `k_{s+d} ∈ {0,1}` (both lags `< s`), which needs `0 < r`, hence the added
  hypothesis `d < 2r` (see `changes.txt`; the bound is false under `r < d`
  alone, e.g. `(d,r) = (1,0)`).
- C1 (review N3a): `k_{s+m} ∈ {0,1}` because both lags at `s+m`, namely
  `s-2r` and `s-d-2r`, are `< s` (not because `s+m < s`).

The C1 tail branch (`d+2r ≤ s`, `k_{s+d} = 1`) is *not* in this module: the
paper chain there contains the false steps N2a/N2b and awaits the uniq6
rewrite.  A preceding probe
(`.scratch/r50-conj3/lean-uniq/probe-bad/probe.py`, `d ≤ 20`, every
admissible pair and every `s` in the family ranges) verified each forced
value below step by step.
-/

namespace Leaper

open SimpleGraph

/-! ## Lag helpers -/

/-- If `v - t < s` (read through the `lagZ` guard), the lag at `v` vanishes
under minimality below `s`. -/
private theorem lagZ_min_zero {kk : ℕ → ℤ} {s t v : ℕ}
    (hmin : ∀ u < s, kk u = 0) (h : v < s + t) : lagZ kk t v = 0 := by
  by_cases ht : t ≤ v
  · exact lagZ_eq_zero_of_min hmin ht (by omega)
  · exact lagZ_eq_zero_of_lt (by omega)

/-- A lag with known index, as an equation `lagZ kk t v = kk w`. -/
private theorem lagZ_at {kk : ℕ → ℤ} {t v w : ℕ} (h : t ≤ v) (e : v - t = w) :
    lagZ kk t v = kk w := by
  simp only [lagZ, if_pos h, e]

/-! ## NEG-R8 -/

/-- (NEG) in `R8`: `kk s = -1` with `s ∈ [T+r, T+a)`.  At `v = s+a ∈ R9` the
two lags are `kk s = -1` and `kk (s-d) = 0` (`v-b = s+a-b = s-d < s`), so the
R9 lag equality fails (review N1's corrected, shorter chain). -/
theorem neg_R8_excl {d r s : ℕ} (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = -1) (h1 : 5 * d + 3 * r ≤ s) (h2 : s < 6 * d + 3 * r) : False := by
  obtain ⟨hlagEq, -⟩ := local_R9 hbits (v := s + (d + r)) (by omega) (by omega)
  have hA : lagZ kk (d + r) (s + (d + r)) = kk s := lagZ_at (by omega) (by omega)
  have hB : lagZ kk (2 * d + r) (s + (d + r)) = 0 := lagZ_min_zero hmin (by omega)
  rw [hA, hs, hB] at hlagEq
  omega

/-! ## NEG-R5 -/

/-- (NEG) in `R5`: `kk s = -1` with `s ∈ [2a+m, 2a+d)`.  Forced chain:
`kk (s+a) = 1` (pattern `(0,1)`, lags `(kk s, kk (s-d)) = (-1, 0)`); the R9
position `v₀ = s+a+b` then forces `kk (s+b) = 1` (eq. S0);
`kk (s+2d) ∈ {0,1}` (x-set at `s+2d ∈ R6`, b-lag `kk (s-r) = 0`); the
truncated y-bit at `w₁ = s+b+d ∈ R8` gives `kk w₁ = -kk (s+2d) ∈ {0,-1}`;
but the R9 position `v_d = s+a+b+d` has lags `kk w₁` and `kk (s+b) = 1`,
contradiction. -/
theorem neg_R5_excl {d r s : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = -1) (h1 : 3 * d + r ≤ s) (h2 : s < 3 * d + 2 * r) : False := by
  -- `kk (s+a) = 1`: row R6 `(0,1)`, lags `(-1, 0)`.
  have hsa : kk (s + (d + r)) = 1 := by
    have hloc := local_interior hbits (v := s + (d + r)) (by omega) (by omega)
    have hpat : k1xE d r (s + (d + r)) = 0 ∧ k1yE d r (s + (d + r)) = 1 := k1pat_R6 (by omega) (by omega) (by omega)
    have hA : lagZ kk (d + r) (s + (d + r)) = kk s := lagZ_at (by omega) (by omega)
    have hB : lagZ kk (2 * d + r) (s + (d + r)) = 0 := lagZ_min_zero hmin (by omega)
    rw [hB, hpat.1, hA, hs, hpat.2] at hloc
    obtain ⟨hx, hy⟩ := hloc
    simp at hx hy
    omega
  -- (S0) `kk (s+b) = 1` from the R9 position `s+a+b`.
  have hsb : kk (s + (2 * d + r)) = 1 := by
    obtain ⟨hlagEq, -⟩ := local_R9 hbits (v := s + (d + r) + (2 * d + r))
      (by omega) (by omega)
    have eA : lagZ kk (d + r) (s + (d + r) + (2 * d + r)) = kk (s + (2 * d + r)) :=
      lagZ_at (by omega) (by omega)
    have eB : lagZ kk (2 * d + r) (s + (d + r) + (2 * d + r)) = kk (s + (d + r)) :=
      lagZ_at (by omega) (by omega)
    rw [eA, eB, hsa] at hlagEq
    exact hlagEq
  -- `kk (s+2d) ∈ {0,1}`: x-set at `s+2d ∈ R6`, b-lag `kk (s-r) = 0`.
  have h2d : kk (s + 2 * d) = 0 ∨ kk (s + 2 * d) = 1 := by
    have hloc := local_interior hbits (v := s + 2 * d) (by omega) (by omega)
    have hpat : k1xE d r (s + 2 * d) = 0 ∧ k1yE d r (s + 2 * d) = 1 := k1pat_R6 (by omega) (by omega) (by omega)
    have hB : lagZ kk (2 * d + r) (s + 2 * d) = 0 := lagZ_min_zero hmin (by omega)
    rw [hB, hpat.1] at hloc
    obtain ⟨hx, -⟩ := hloc
    simp at hx
    omega
  -- Truncated y-bit at `w₁ = s+b+d ∈ R8`: `kk w₁ = -kk (s+2d)`.
  have hw1 : kk (s + (2 * d + r) + d) = -kk (s + 2 * d) := by
    have htr := local_truncB hbits (v := s + (2 * d + r) + d) (by omega) (by omega)
    have hpat : k1yE d r (s + (2 * d + r) + d) = 0 := (k1pat_R8 (by omega) (by omega) (by omega)).2
    have eA : lagZ kk (d + r) (s + (2 * d + r) + d) = kk (s + 2 * d) :=
      lagZ_at (by omega) (by omega)
    rw [hpat, eA] at htr
    simp at htr
    omega
  -- R9 position `v_d`: lags `kk w₁` and `kk (s+b) = 1` would have to agree.
  obtain ⟨hlagEq, -⟩ := local_R9 hbits (v := s + (d + r) + (2 * d + r) + d)
    (by omega) (by omega)
  have eA : lagZ kk (d + r) (s + (d + r) + (2 * d + r) + d) =
      kk (s + (2 * d + r) + d) := lagZ_at (by omega) (by omega)
  have eB : lagZ kk (2 * d + r) (s + (d + r) + (2 * d + r) + d) =
      kk (s + (2 * d + r)) := lagZ_at (by omega) (by omega)
  rw [eA, eB, hw1, hsb] at hlagEq
  rcases h2d with h | h <;> omega

/-! ## R6 -/

/-- (R6): `kk s = 1` with `s ∈ [2a+d, T)`.  First `k_{s+d} = 1` (eq. R6a): at
`v = s+b` the truncated y-bit gives `kk (s+b) = -k_{s+d}` and the x-bit
`1 + kk s + kk (s+b) ∈ {0,1}` (row R8), resp. the R9 lag equality (row R9),
force `k_{s+d} = 1` — supplemented by the bound `k_{s+d} ∈ {0,1}` from
`s+d`'s own lags `(kk (s-r), kk (s-d-r)) = (0,0)` (review G-R6a; this bound
is where `0 < r`, i.e. `d < 2r`, is consumed).  Then: if `s ≥ T+r-d` then
`s+d ∈ R8` and the truncated y-bit gives `k_{s+d} = 0`; if `s+d ∈ R7` the
local rule gives `0` immediately; else `s+b+d ∈ R9` (boundary `T+r-d`,
review N4) has lags `k_{s+2d} ∈ {0,-1}` and `k_{s+d} = 1`, contradiction.
(`hmr` added to the Stubs signature; see `changes.txt`.) -/
theorem r6_excl {d r s : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (h1 : 3 * d + 2 * r ≤ s) (h2 : s < 5 * d + 2 * r) : False := by
  have hr0 : 0 < r := by omega
  have hlagA0 : lagZ kk (d + r) (s + d) = 0 := lagZ_min_zero hmin (by omega)
  have hlagB0 : lagZ kk (2 * d + r) (s + d) = 0 := lagZ_min_zero hmin (by omega)
  -- `k_{s+d} ∈ {0,1}` from locality/truncation at `s+d` (lags `(0,0)`).
  have hsd : kk (s + d) = 0 ∨ kk (s + d) = 1 := by
    by_cases hu : s + d < 5 * d + 2 * r
    · have hloc := local_interior hbits (v := s + d) (by omega) (by omega)
      have hpat : k1xE d r (s + d) = 0 ∧ k1yE d r (s + d) = 1 := k1pat_R6 (by omega) (by omega) hu
      rw [hlagB0, hpat.1] at hloc
      obtain ⟨hx, -⟩ := hloc
      simp at hx
      omega
    · by_cases hu2 : s + d < 5 * d + 3 * r
      · have hloc := local_interior hbits (v := s + d) (by omega) (by omega)
        have hpat : k1xE d r (s + d) = 1 ∧ k1yE d r (s + d) = 1 := k1pat_R7 (by omega) (by omega) hu2
        rw [hlagB0, hpat.1, hlagA0, hpat.2] at hloc
        obtain ⟨hx, hy⟩ := hloc
        simp at hx hy
        omega
      · have htr := local_truncB hbits (v := s + d) (by omega) (by omega)
        have hpat : k1yE d r (s + d) = 0 := (k1pat_R8 (by omega) (by omega) (by omega)).2
        rw [hpat, hlagA0] at htr
        simp at htr
        omega
  -- eq. R6a: `k_{s+d} = 1`, from the bits at `v = s+b`.
  have heq : kk (s + d) = 1 := by
    by_cases hv : s + (2 * d + r) < 6 * d + 3 * r
    · -- `s+b ∈ R8`: truncated y gives `kk (s+b) = -k_{s+d}`, x-bit bounds it.
      have htr := local_truncB hbits (v := s + (2 * d + r)) (by omega) (by omega)
      have hpat : k1xE d r (s + (2 * d + r)) = 1 ∧ k1yE d r (s + (2 * d + r)) = 0 := k1pat_R8 (by omega) (by omega) hv
      have eA : lagZ kk (d + r) (s + (2 * d + r)) = kk (s + d) :=
        lagZ_at (by omega) (by omega)
      rw [hpat.2, eA] at htr
      obtain ⟨h1x, -⟩ := hbits (s + (2 * d + r)) (by omega)
      have eB : lagZ kk (2 * d + r) (s + (2 * d + r)) = kk s :=
        lagZ_at (by omega) (by omega)
      rw [eB, hpat.1, hs] at h1x
      have hle := indA_le_one (E := F) (d + r) (s + (2 * d + r))
      simp at htr h1x
      omega
    · -- `s+b ∈ R9`: the lag equality is `k_{s+d} = kk s`.
      obtain ⟨hlagEq, -⟩ := local_R9 hbits (v := s + (2 * d + r)) (by omega) (by omega)
      have eA : lagZ kk (d + r) (s + (2 * d + r)) = kk (s + d) :=
        lagZ_at (by omega) (by omega)
      have eB : lagZ kk (2 * d + r) (s + (2 * d + r)) = kk s :=
        lagZ_at (by omega) (by omega)
      rw [eA, eB, hs] at hlagEq
      exact hlagEq
  by_cases hbr : 4 * d + 3 * r ≤ s
  · -- `s ≥ T+r-d`: `s+d ∈ R8`, truncated y gives `k_{s+d} = 0 ≠ 1`.
    have htr := local_truncB hbits (v := s + d) (by omega) (by omega)
    have hpat : k1yE d r (s + d) = 0 := (k1pat_R8 (by omega) (by omega) (by omega)).2
    rw [hpat, hlagA0] at htr
    simp at htr
    omega
  · by_cases hu : 5 * d + 2 * r ≤ s + d
    · -- `s+d ∈ R7`: locality (lags `(0,0)`, pattern `(1,1)`) gives `0 ≠ 1`.
      have hloc := local_interior hbits (v := s + d) (by omega) (by omega)
      have hpat : k1xE d r (s + d) = 1 ∧ k1yE d r (s + d) = 1 := k1pat_R7 (by omega) (by omega) (by omega)
      rw [hlagB0, hpat.1, hlagA0, hpat.2] at hloc
      obtain ⟨hx, hy⟩ := hloc
      simp at hx hy
      omega
    · -- `s+d ∈ R6`; `k_{s+2d} ∈ {0,-1}`, but R9 at `s+b+d` needs it to be `1`.
      have hw : kk (s + 2 * d) = -1 ∨ kk (s + 2 * d) = 0 := by
        by_cases hw8 : s + 2 * d < 5 * d + 3 * r
        · -- `s+2d ∈ R7`: x-set `{-1,0}` (b-lag `kk (s-r) = 0`).
          have hloc := local_interior hbits (v := s + 2 * d) (by omega) (by omega)
          have hpat : k1xE d r (s + 2 * d) = 1 ∧ k1yE d r (s + 2 * d) = 1 := k1pat_R7 (by omega) (by omega) hw8
          have hB : lagZ kk (2 * d + r) (s + 2 * d) = 0 :=
            lagZ_min_zero hmin (by omega)
          rw [hB, hpat.1] at hloc
          obtain ⟨hx, -⟩ := hloc
          simp at hx
          omega
        · -- `s+2d ∈ R8`: truncated y, `kk (s+2d) = -k_{s+d-r}`, and the
          -- latter is in `{0,1}` (row R6 at `s+d-r`, lags `< s`).
          have hp : kk (s + d - r) = 0 ∨ kk (s + d - r) = 1 := by
            have hloc := local_interior hbits (v := s + d - r) (by omega) (by omega)
            have hpat : k1xE d r (s + d - r) = 0 ∧ k1yE d r (s + d - r) = 1 := k1pat_R6 (by omega) (by omega) (by omega)
            have hB : lagZ kk (2 * d + r) (s + d - r) = 0 :=
              lagZ_min_zero hmin (by omega)
            rw [hB, hpat.1] at hloc
            obtain ⟨hx, -⟩ := hloc
            simp at hx
            omega
          have htr := local_truncB hbits (v := s + 2 * d) (by omega) (by omega)
          have hpat : k1yE d r (s + 2 * d) = 0 := (k1pat_R8 (by omega) (by omega) (by omega)).2
          have eA : lagZ kk (d + r) (s + 2 * d) = kk (s + d - r) :=
            lagZ_at (by omega) (by omega)
          rw [hpat, eA] at htr
          simp at htr
          rcases hp with hp | hp <;> omega
      obtain ⟨hlagEq, -⟩ := local_R9 hbits (v := s + (2 * d + r) + d)
        (by omega) (by omega)
      have eA : lagZ kk (d + r) (s + (2 * d + r) + d) = kk (s + 2 * d) :=
        lagZ_at (by omega) (by omega)
      have eB : lagZ kk (2 * d + r) (s + (2 * d + r) + d) = kk (s + d) :=
        lagZ_at (by omega) (by omega)
      rw [eA, eB, heq] at hlagEq
      rcases hw with hw | hw <;> omega

/-! ## C1 common part -/

/-- (C1) common forced values at `t = s+a`, `s+r`, `t+a`, `t+b`:
`k_t = -1` (row R5, lags `(1,0)`); `k_{s+r} = 0` (row R3, lags
`(k_{s-d}, k_{s-2d}) = (0,0)`); `k_{t+a} = 1` (row R6, lags `(-1,0)`);
`k_{t+b} = 1` (R9 lag equality at `t+a+b`). -/
theorem c1_common {d r s : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (h1 : 2 * d ≤ s) (h2 : s < 2 * d + r) :
    kk (s + (d + r)) = -1 ∧ kk (s + r) = 0 ∧
      kk (s + (d + r) + (d + r)) = 1 ∧ kk (s + (d + r) + (2 * d + r)) = 1 := by
  have hsr : kk (s + r) = 0 := by
    have hloc := local_interior hbits (v := s + r) (by omega) (by omega)
    have hpat : k1xE d r (s + r) = 0 ∧ k1yE d r (s + r) = 0 := k1pat_R3 (by omega) (by omega)
    have hA : lagZ kk (d + r) (s + r) = 0 := lagZ_min_zero hmin (by omega)
    have hB : lagZ kk (2 * d + r) (s + r) = 0 := lagZ_min_zero hmin (by omega)
    rw [hB, hpat.1, hA, hpat.2] at hloc
    obtain ⟨hx, hy⟩ := hloc
    simp at hx hy
    omega
  have ht : kk (s + (d + r)) = -1 := by
    have hloc := local_interior hbits (v := s + (d + r)) (by omega) (by omega)
    have hpat : k1xE d r (s + (d + r)) = 1 ∧ k1yE d r (s + (d + r)) = 0 := k1pat_R5 (by omega) (by omega) (by omega)
    have hA : lagZ kk (d + r) (s + (d + r)) = kk s := lagZ_at (by omega) (by omega)
    have hB : lagZ kk (2 * d + r) (s + (d + r)) = 0 := lagZ_min_zero hmin (by omega)
    rw [hB, hpat.1, hA, hs, hpat.2] at hloc
    obtain ⟨hx, hy⟩ := hloc
    simp at hx hy
    omega
  have hta : kk (s + (d + r) + (d + r)) = 1 := by
    have hloc := local_interior hbits (v := s + (d + r) + (d + r)) (by omega) (by omega)
    have hpat : k1xE d r (s + (d + r) + (d + r)) = 0 ∧ k1yE d r (s + (d + r) + (d + r)) = 1 := k1pat_R6 (by omega) (by omega) (by omega)
    have hA : lagZ kk (d + r) (s + (d + r) + (d + r)) = kk (s + (d + r)) :=
      lagZ_at (by omega) (by omega)
    have hB : lagZ kk (2 * d + r) (s + (d + r) + (d + r)) = kk (s + r) :=
      lagZ_at (by omega) (by omega)
    rw [hB, hsr, hpat.1, hA, ht, hpat.2] at hloc
    obtain ⟨hx, hy⟩ := hloc
    simp at hx hy
    omega
  have htb : kk (s + (d + r) + (2 * d + r)) = 1 := by
    obtain ⟨hlagEq, -⟩ := local_R9 hbits
      (v := s + (d + r) + (d + r) + (2 * d + r)) (by omega) (by omega)
    have eA : lagZ kk (d + r) (s + (d + r) + (d + r) + (2 * d + r)) =
        kk (s + (d + r) + (2 * d + r)) := lagZ_at (by omega) (by omega)
    have eB : lagZ kk (2 * d + r) (s + (d + r) + (d + r) + (2 * d + r)) =
        kk (s + (d + r) + (d + r)) := lagZ_at (by omega) (by omega)
    rw [eA, eB, hta] at hlagEq
    exact hlagEq
  exact ⟨ht, hsr, hta, htb⟩

/-- (C1) `kk (s+m) ∈ {0,1}` (`m = d-r`): both lags at `s+m` are the indices
`s-2r` and `s-d-2r`, both `< s` (review N3a; *not* "`s+m < s`"), and
`s+m ∈ R2 ∪ R3 ∪ R4` has `xE = 0` in each row, so the x-set is `{0,1}`. -/
theorem c1_km_mem {d r s : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (h1 : 2 * d ≤ s) (h2 : s < 2 * d + r) :
    kk (s + (d - r)) = 0 ∨ kk (s + (d - r)) = 1 := by
  have hxE : k1xE d r (s + (d - r)) = 0 := by
    rcases (by omega : s + (d - r) < 2 * d + r ∨
        2 * d + r ≤ s + (d - r) ∧ s + (d - r) < 2 * d + 2 * r ∨
        2 * d + 2 * r ≤ s + (d - r)) with h | ⟨h1', h2'⟩ | h
    · exact (k1pat_R2 (by omega) h).1
    · exact (k1pat_R3 h1' h2').1
    · exact (k1pat_R4 h (by omega)).1
  have hloc := local_interior hbits (v := s + (d - r)) (by omega) (by omega)
  have hB : lagZ kk (2 * d + r) (s + (d - r)) = 0 := lagZ_min_zero hmin (by omega)
  rw [hB, hxE] at hloc
  obtain ⟨hx, -⟩ := hloc
  simp at hx
  omega

/-- (C1) `kk (s+d) ∈ {0,1}`, and `kk (s+d) = 0` on the low branch
`s < d+2r` (where `s+d ∈ R3`, pattern `(0,0)`, lags `(0,0)`): the
membership uses the x-set `{0,1}` in R3/R4 alike. -/
theorem c1_sd_mem {d r s : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (h1 : 2 * d ≤ s) (h2 : s < 2 * d + r) :
    (kk (s + d) = 0 ∨ kk (s + d) = 1) ∧ (s < d + 2 * r → kk (s + d) = 0) := by
  have hlagA0 : lagZ kk (d + r) (s + d) = 0 := lagZ_min_zero hmin (by omega)
  have hlagB0 : lagZ kk (2 * d + r) (s + d) = 0 := lagZ_min_zero hmin (by omega)
  have h0 : s < d + 2 * r → kk (s + d) = 0 := by
    intro hlow
    have hloc := local_interior hbits (v := s + d) (by omega) (by omega)
    have hpat : k1xE d r (s + d) = 0 ∧ k1yE d r (s + d) = 0 := k1pat_R3 (by omega) (by omega)
    rw [hlagB0, hpat.1, hlagA0, hpat.2] at hloc
    obtain ⟨hx, hy⟩ := hloc
    simp at hx hy
    omega
  refine ⟨?_, h0⟩
  by_cases hlow : s < d + 2 * r
  · exact Or.inl (h0 hlow)
  · have hloc := local_interior hbits (v := s + d) (by omega) (by omega)
    have hpat : k1xE d r (s + d) = 0 ∧ k1yE d r (s + d) = 1 := k1pat_R4 (by omega) (by omega)
    rw [hlagB0, hpat.1] at hloc
    obtain ⟨hx, -⟩ := hloc
    simp at hx
    omega

/-- (C1) low branch `s < d+2r` (so `k_{s+d} = 0` by `c1_sd_mem`): the same
`v_d` contradiction as NEG-R5 — `kk (t+2d) ∈ {0,1}` (x-set, b-lag
`k_{s+d} = 0`), truncated y at `t+b+d ∈ R8` gives `kk (t+b+d) = -kk (t+2d)`,
but R9 at `v_d = t+a+b+d` would need it to equal `k_{t+b} = 1`. -/
theorem c1_low_excl {d r s : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (h1 : 2 * d ≤ s) (h2 : s < 2 * d + r)
    (h3 : kk (s + d) = 0) : False := by
  obtain ⟨-, -, -, htb⟩ := c1_common hd hr hbits hmin hs h1 h2
  have hw2 : kk (s + (d + r) + 2 * d) = 0 ∨ kk (s + (d + r) + 2 * d) = 1 := by
    have hloc := local_interior hbits (v := s + (d + r) + 2 * d) (by omega) (by omega)
    have hpat : k1xE d r (s + (d + r) + 2 * d) = 0 ∧ k1yE d r (s + (d + r) + 2 * d) = 1 := k1pat_R6 (by omega) (by omega) (by omega)
    have eB : lagZ kk (2 * d + r) (s + (d + r) + 2 * d) = kk (s + d) :=
      lagZ_at (by omega) (by omega)
    rw [eB, h3, hpat.1] at hloc
    obtain ⟨hx, -⟩ := hloc
    simp at hx
    omega
  have hw1 : kk (s + (d + r) + (2 * d + r) + d) = -kk (s + (d + r) + 2 * d) := by
    have htr := local_truncB hbits (v := s + (d + r) + (2 * d + r) + d)
      (by omega) (by omega)
    have hpat : k1yE d r (s + (d + r) + (2 * d + r) + d) = 0 := (k1pat_R8 (by omega) (by omega) (by omega)).2
    have eA : lagZ kk (d + r) (s + (d + r) + (2 * d + r) + d) =
        kk (s + (d + r) + 2 * d) := lagZ_at (by omega) (by omega)
    rw [hpat, eA] at htr
    simp at htr
    omega
  obtain ⟨hlagEq, -⟩ := local_R9 hbits
    (v := s + (d + r) + (d + r) + (2 * d + r) + d) (by omega) (by omega)
  have eA : lagZ kk (d + r) (s + (d + r) + (d + r) + (2 * d + r) + d) =
      kk (s + (d + r) + (2 * d + r) + d) := lagZ_at (by omega) (by omega)
  have eB : lagZ kk (2 * d + r) (s + (d + r) + (d + r) + (2 * d + r) + d) =
      kk (s + (d + r) + (2 * d + r)) := lagZ_at (by omega) (by omega)
  rw [eA, eB, hw1, htb] at hlagEq
  rcases hw2 with h | h <;> omega

end Leaper
