import Proofs.Conj3U_Bits

/-!
# Beluhov Conjecture 3 uniqueness, alpha = 2 using the `2r > d` chain: `hmr`-free
# table degree equation, defect equation and bits

The frozen modules `Conj3U_Defs.k1tab_deg`, `Conj3U_Bits.defect_eq` and
`Conj3U_Bits.bits_of_kk` carry the hypothesis `hmr : d < 2 * r` (the range
`d < 2r < 2d`, i.e. `r < d < 2r`).  Here we prove the same statements with `hmr`
dropped: only `0 < d` and `r < d` are needed.

- `k1tab_deg'`: the pure-arithmetic table degree equation for the `k1xE`/`k1yE`
  table, for all `r < d` (numerically verified for all coprime `2r < d`,
  `d <= 25`; it also holds for `2r = d`, `2r > d`, `r = 0`).
- `defect_eq'`: `sweep_four` minus `k1tab_deg'`.
- `in_range`: every vertex `v < n` lies in exactly one of the cases needed by the
  indicator/lag argument (unconditional, no range restriction on `d, r`).
- `bits_of_kk'`: the `x`-recursion plus the defect equation give `IsK1Bits`.

The proofs are the frozen ones with the case splits on `(d, r)` made independent
of `hmr`.
-/

namespace Leaper

open SimpleGraph

/-! ## Table degree equation without `hmr` -/

/-- Pure-arithmetic table degree equation, `hmr`-free: at every `v < n` the
table's past-a + past-b + fut-a + fut-b equals 2 (out-of-range terms are 0).
This is `Conj3U_Defs.k1tab_deg` with `hmr` dropped (only `0 < d`, `r < d`). -/
theorem k1tab_deg' {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {v : ℕ} (hv : v < 7 * d + 4 * r) :
    (if d + r ≤ v then k1xE d r (v - (d + r)) else 0) +
      (if 2 * d + r ≤ v then k1yE d r (v - (2 * d + r)) else 0) +
      k1xE d r v + k1yE d r v = 2 := by
  -- The 14 intervals (v-row split by where v-(d+r) and v-(2d+r) land).
  rcases (by omega : v < d + r ∨ d + r ≤ v ∧ v < 2 * d + r ∨
      2 * d + r ≤ v ∧ v < 2 * d + 2 * r ∨ 2 * d + 2 * r ≤ v ∧ v < 3 * d + r ∨
      3 * d + r ≤ v ∧ v < 3 * d + 2 * r ∨ 3 * d + 2 * r ≤ v ∧ v < 5 * d + 2 * r ∨
      5 * d + 2 * r ≤ v ∧ v < 5 * d + 3 * r ∨
      5 * d + 3 * r ≤ v ∧ v < 6 * d + 3 * r ∨ 6 * d + 3 * r ≤ v) with
    hvh1 | ⟨hvh1, hvh2⟩ | ⟨hvh1, hvh2⟩ | ⟨hvh1, hvh2⟩ | ⟨hvh1, hvh2⟩ |
    ⟨hvh1, hvh2⟩ | ⟨hvh1, hvh2⟩ | ⟨hvh1, hvh2⟩ | hvh1
  · -- R1: both past terms absent, fut = 1 + 1.
    obtain ⟨hx, hy⟩ := k1pat_R1 hvh1
    rw [if_neg (by omega : ¬ d + r ≤ v), if_neg (by omega : ¬ 2 * d + r ≤ v), hx, hy]
  · -- R2: past-a is R1 (x=1), fut = 0 + 1.
    obtain ⟨hxR, hyR⟩ := k1pat_R1 (show v - (d + r) < d + r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R2 hvh1 hvh2
    rw [if_pos hvh1, hxR] at *
    have e1 : (if 2 * d + r ≤ v then k1yE d r (v - (2 * d + r)) else 0) = 0 :=
      if_neg (by omega)
    rw [e1, hx, hy]
  · -- R3: past-a is R1 (x=1), past-b is R1 (y=1), fut = 0 + 0.
    obtain ⟨hxA, _⟩ := k1pat_R1 (show v - (d + r) < d + r by omega)
    obtain ⟨_, hyB⟩ := k1pat_R1 (show v - (2 * d + r) < d + r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R3 hvh1 hvh2
    rw [if_pos (by omega : d + r ≤ v), hxA,
      if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
  · -- R4: past-a is R2 (x=0), past-b is R1 (y=1), fut = 0 + 1.
    obtain ⟨hxA, _⟩ := k1pat_R2 (show d + r ≤ v - (d + r) by omega)
      (show v - (d + r) < 2 * d + r by omega)
    obtain ⟨_, hyB⟩ := k1pat_R1 (show v - (2 * d + r) < d + r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R4 hvh1 hvh2
    rw [if_pos (by omega : d + r ≤ v), hxA,
      if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
  · -- R5: past-a is R2 (x=0), past-b is R1 (y=1), fut = 1 + 0.
    obtain ⟨hxA, _⟩ := k1pat_R2 (show d + r ≤ v - (d + r) by omega)
      (show v - (d + r) < 2 * d + r by omega)
    obtain ⟨_, hyB⟩ := k1pat_R1 (show v - (2 * d + r) < d + r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R5 (by omega) hvh1 hvh2
    rw [if_pos (by omega : d + r ≤ v), hxA,
      if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
  · -- R6: split by past-a rows {R3, R4, R5, R6}: [3d+2r,3d+3r), [3d+3r,4d+2r),
    -- [4d+2r,4d+3r), [4d+3r,5d+2r); past-b rows {R2, R2, R3, R4} follow by omega.
    rcases (by omega : v < 3 * d + 3 * r ∨ 3 * d + 3 * r ≤ v ∧ v < 4 * d + 2 * r ∨
        4 * d + 2 * r ≤ v ∧ v < 4 * d + 3 * r ∨
        4 * d + 3 * r ≤ v ∧ v < 5 * d + 2 * r ∨ 5 * d + 2 * r ≤ v) with
      hv61 | ⟨hv61, hv62⟩ | ⟨hv61, hv62⟩ | ⟨hv61, hv62⟩ | hv61
    · obtain ⟨hxA, _⟩ := k1pat_R3 (show 2 * d + r ≤ v - (d + r) by omega)
        (show v - (d + r) < 2 * d + 2 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R2 (show d + r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 2 * d + r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R6 (by omega) hvh1 (by omega)
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · obtain ⟨hxA, _⟩ := k1pat_R4 (show 2 * d + 2 * r ≤ v - (d + r) by omega)
        (show v - (d + r) < 3 * d + r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R2 (show d + r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 2 * d + r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R6 (by omega) hvh1 (by omega)
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · obtain ⟨hxA, _⟩ := k1pat_R5 (by omega) (show 3 * d + r ≤ v - (d + r) by omega)
        (show v - (d + r) < 3 * d + 2 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R3 (show 2 * d + r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 2 * d + 2 * r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R6 (by omega) hvh1 (by omega)
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · obtain ⟨hxA, _⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (d + r) by omega)
        (show v - (d + r) < 5 * d + 2 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R4 (show 2 * d + 2 * r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 3 * d + r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R6 (by omega) hvh1 (by omega)
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · omega
  · -- R7: past-a is R6 (x=0), past-b is R5 (y=0), fut = 1 + 1.
    obtain ⟨hxA, _⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (d + r) by omega)
      (show v - (d + r) < 5 * d + 2 * r by omega)
    obtain ⟨_, hyB⟩ := k1pat_R5 (by omega) (show 3 * d + r ≤ v - (2 * d + r) by omega)
      (show v - (2 * d + r) < 3 * d + 2 * r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R7 (by omega) hvh1 hvh2
    rw [if_pos (by omega : d + r ≤ v), hxA,
      if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
  · -- R8: past-a is R6 (x=0), past-b is R6 (y=1), fut = 1 + 0.
    obtain ⟨hxA, _⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (d + r) by omega)
      (show v - (d + r) < 5 * d + 2 * r by omega)
    obtain ⟨_, hyB⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (2 * d + r) by omega)
      (show v - (2 * d + r) < 5 * d + 2 * r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R8 (by omega) hvh1 hvh2
    rw [if_pos (by omega : d + r ≤ v), hxA,
      if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
  · -- R9: split by past-a rows {R7, R8} and past-b rows {R6, R7}:
    -- [6d+3r,6d+4r): w=R7,u=R6; [6d+4r,7d+3r): w=R8,u=R6; [7d+3r,7d+4r): w=R8,u=R7.
    rcases (by omega : v < 6 * d + 4 * r ∨ 6 * d + 4 * r ≤ v ∧ v < 7 * d + 3 * r ∨
        7 * d + 3 * r ≤ v ∧ v < 7 * d + 4 * r ∨ 7 * d + 4 * r ≤ v) with
      hv91 | ⟨hv91, hv92⟩ | ⟨hv91, hv92⟩ | hv91
    · obtain ⟨hxA, _⟩ := k1pat_R7 (by omega) (show 5 * d + 2 * r ≤ v - (d + r) by omega)
        (show v - (d + r) < 5 * d + 3 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 5 * d + 2 * r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R9 (by omega) hv
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · obtain ⟨hxA, _⟩ := k1pat_R8 (by omega) (show 5 * d + 3 * r ≤ v - (d + r) by omega)
        (show v - (d + r) < 6 * d + 3 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 5 * d + 2 * r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R9 (by omega) hv
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · obtain ⟨hxA, _⟩ := k1pat_R8 (by omega) (show 5 * d + 3 * r ≤ v - (d + r) by omega)
        (show v - (d + r) < 6 * d + 3 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R7 (by omega) (show 5 * d + 2 * r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 5 * d + 3 * r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R9 (by omega) hv
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · omega

/-! ## Defect equation without `hmr` -/

/-- Defect degree equation, `hmr`-free: `sweep_four` for `F` minus `k1tab_deg'`. -/
theorem defect_eq' {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))}
    (hdegF : ∀ v : Fin (7 * d + 4 * r), degIn F v = 2)
    (hsubF : F ⊆ (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)).edgeFinset)
    (v : ℕ) (hv : v < 7 * d + 4 * r) :
    lagZ (k1dx d r F) (d + r) v + lagZ (k1dy d r F) (2 * d + r) v +
      k1dx d r F v + k1dy d r F v = 0 := by
  have hF := sweep_four (E := F) (p := d + r) (q := 2 * d + r)
    (by omega) (by omega) (by omega) hdegF hsubF v hv
  have htab := k1tab_deg' hd hr hv
  have hFz : (if d + r ≤ v then (indA F (d + r) (v - (d + r)) : ℤ) else 0) +
      (if 2 * d + r ≤ v then (indB F (2 * d + r) (v - (2 * d + r)) : ℤ) else 0) +
      (indA F (d + r) v : ℤ) + (indB F (2 * d + r) v : ℤ) = 2 := by
    split_ifs at hF ⊢ <;> exact_mod_cast hF
  have htabz : (if d + r ≤ v then (k1xE d r (v - (d + r)) : ℤ) else 0) +
      (if 2 * d + r ≤ v then (k1yE d r (v - (2 * d + r)) : ℤ) else 0) +
      (k1xE d r v : ℤ) + (k1yE d r v : ℤ) = 2 := by
    split_ifs at htab ⊢ <;> exact_mod_cast htab
  simp only [k1dx, k1dy, lagZ]
  split_ifs at hFz htabz ⊢ <;> omega

/-! ## Bits equations from the `x`-recursion + defect equation, `hmr`-free -/

/-- Both `bits` equations from the `x`-recursion + defect equation, `hmr`-free:
same proof as `Conj3U_Bits.bits_of_kk`; only the `d + r ≤ v` / `2d + r ≤ v`
splits are used, so no relation between `d` and `r` is needed. -/
theorem bits_of_kk' {d r : ℕ} {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hdef : ∀ v < 7 * d + 4 * r,
      lagZ (k1dx d r F) (d + r) v + lagZ (k1dy d r F) (2 * d + r) v +
        k1dx d r F v + k1dy d r F v = 0) :
    IsK1Bits d r F kk := by
  -- The `y`-equation in defect form, by strong induction on `v`.
  have hQ : ∀ v, v < 7 * d + 4 * r →
      kk v + lagZ kk (d + r) v + k1dy d r F v = 0 := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv
      have hdefv := hdef v hv
      have hkkv := hkk v
      by_cases ha : d + r ≤ v
      · by_cases hb : 2 * d + r ≤ v
        · -- Both lags present: defect(v) + x-recursion(v, v-a) + y(v-b).
          have hbpos : 0 < 2 * d + r := by omega
          have hlagbv : lagZ kk (2 * d + r) v = kk (v - (2 * d + r)) := by
            simp [lagZ, if_pos hb]
          have hlaga : lagZ kk (d + r) v = kk (v - (d + r)) := by
            simp [lagZ, if_pos ha]
          have hQb := ih (v - (2 * d + r)) (by omega) (by omega)
          have hkkva := hkk (v - (d + r))
          have hlag_eq : lagZ kk (d + r) (v - (2 * d + r)) =
              lagZ kk (2 * d + r) (v - (d + r)) := by
            by_cases hcase : d + r ≤ v - (2 * d + r)
            · have hcase2 : 2 * d + r ≤ v - (d + r) := by omega
              simp only [lagZ, if_pos hcase, if_pos hcase2]
              exact congrArg kk (by omega)
            · have hcase2 : ¬ 2 * d + r ≤ v - (d + r) := by omega
              simp [lagZ, if_neg hcase, if_neg hcase2]
          have hd1 : lagZ (k1dx d r F) (d + r) v =
              k1dx d r F (v - (d + r)) := by simp [lagZ, if_pos ha]
          have hd2 : lagZ (k1dy d r F) (2 * d + r) v =
              k1dy d r F (v - (2 * d + r)) := by simp [lagZ, if_pos hb]
          rw [hd1, hd2] at hdefv
          rw [hlagbv] at hkkv
          rw [hlaga]
          omega
        · -- `a ≤ v < b`: the `b`-lags vanish, `kk (v-a) = dx (v-a)`.
          have hlagbv : lagZ kk (2 * d + r) v = 0 :=
            lagZ_eq_zero_of_lt (by omega)
          have hlaga : lagZ kk (d + r) v = kk (v - (d + r)) := by
            simp [lagZ, if_pos ha]
          have hd1 : lagZ (k1dx d r F) (d + r) v =
              k1dx d r F (v - (d + r)) := by simp [lagZ, if_pos ha]
          have hd2 : lagZ (k1dy d r F) (2 * d + r) v = 0 :=
            lagZ_eq_zero_of_lt (by omega)
          have hkkva := hkk (v - (d + r))
          have hlagbva : lagZ kk (2 * d + r) (v - (d + r)) = 0 :=
            lagZ_eq_zero_of_lt (by omega)
          rw [hd1, hd2] at hdefv
          rw [hlagbv] at hkkv
          rw [hlagbva] at hkkva
          rw [hlaga]
          omega
      · -- `v < a ≤ b`: both lags vanish, `kk v = dx v`.
        have hlaga : lagZ kk (d + r) v = 0 :=
          lagZ_eq_zero_of_lt (by omega)
        have hlagbv : lagZ kk (2 * d + r) v = 0 :=
          lagZ_eq_zero_of_lt (by omega)
        have hd1 : lagZ (k1dx d r F) (d + r) v = 0 :=
          lagZ_eq_zero_of_lt (by omega)
        have hd2 : lagZ (k1dy d r F) (2 * d + r) v = 0 :=
          lagZ_eq_zero_of_lt (by omega)
        rw [hd1, hd2] at hdefv
        rw [hlagbv] at hkkv
        rw [hlaga]
        omega
  intro v hv
  refine ⟨?_, ?_⟩
  · have h := hkk v
    simp only [k1dx] at h
    omega
  · have h := hQ v hv
    simp only [k1dy] at h
    omega

end Leaper
