import Proofs.Conj3UK_Defs

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: defect equation and bits

General-`k` counterpart of `Proofs.Conj3U_Bits`, with `(a, b) = ((2k-1)d + r, 2kd + r)`
and `n = 4kb - d` (see `Proofs.Conj3UK_Defs` for the indicator tables `kxE`, `kyE` and
the table degree equation `kEtab_deg`).  Everything here uses only `kEtab_deg` and
`sweep_four`; the `x`-recursion and the strong-induction argument carry over verbatim.
-/

namespace Leaper

open SimpleGraph

/-! ## Indicators, lags, defect -/

/-- Lagged value of an integer sequence, `0` below the lag. -/
def lagZK (kk : ℕ → ℤ) (s v : ℕ) : ℤ :=
  if s ≤ v then kk (v - s) else 0

/-- `x`-defect of `F` against the explicit tour table. -/
noncomputable def kdx (k d r : ℕ) (F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d))))
    (v : ℕ) : ℤ :=
  (indA F ((2 * k - 1) * d + r) v : ℤ) - (kxE k d r v : ℤ)

/-- `y`-defect of `F` against the explicit tour table. -/
noncomputable def kdy (k d r : ℕ) (F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d))))
    (v : ℕ) : ℤ :=
  (indB F (2 * k * d + r) v : ℤ) - (kyE k d r v : ℤ)

/-- The two `bits` equations for a defect sequence `kk`. -/
def IsKBits (k d r : ℕ) (F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d))))
    (kk : ℕ → ℤ) : Prop :=
  ∀ v < 4 * k * (2 * k * d + r) - d,
    ((indA F ((2 * k - 1) * d + r) v : ℤ) =
        (kxE k d r v : ℤ) + lagZK kk (2 * k * d + r) v + kk v) ∧
    ((indB F (2 * k * d + r) v : ℤ) =
        (kyE k d r v : ℤ) - lagZK kk ((2 * k - 1) * d + r) v - kk v)

theorem lagZK_eq_zero_of_lt {kk : ℕ → ℤ} {s v : ℕ} (h : v < s) : lagZK kk s v = 0 := by
  simp only [lagZK, if_neg (by omega : ¬ s ≤ v)]

/-! ## Defect equation -/

/-- Defect degree equation: `sweep_four` for `F` minus `kEtab_deg`, over `ℤ`. -/
theorem kdefect_eq {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))}
    (hdegF : ∀ v : Fin (4 * k * (2 * k * d + r) - d), degIn F v = 2)
    (hsubF : F ⊆ (piGraph ((2 * k - 1) * d + r) (2 * k * d + r)
      (4 * k * (2 * k * d + r) - d)).edgeFinset)
    (v : ℕ) (hv : v < 4 * k * (2 * k * d + r) - d) :
    lagZK (kdx k d r F) ((2 * k - 1) * d + r) v +
      lagZK (kdy k d r F) (2 * k * d + r) v +
      kdx k d r F v + kdy k d r F v = 0 := by
  have h1k : 0 < 2 * k - 1 := by omega
  have h2k : 0 < 2 * k := by omega
  have ha0 : 0 < (2 * k - 1) * d + r := by
    have hp : 0 < (2 * k - 1) * d := Nat.mul_pos h1k hd
    omega
  have hb0 : 0 < 2 * k * d + r := by
    have hp : 0 < 2 * k * d := Nat.mul_pos h2k hd
    omega
  have hne : (2 * k - 1) * d + r ≠ 2 * k * d + r := by
    intro he
    have h2 : (2 * k - 1) * d = 2 * k * d := by omega
    have h3 : 2 * k - 1 = 2 * k := Nat.mul_right_cancel hd h2
    omega
  have hF := sweep_four (E := F) (p := (2 * k - 1) * d + r) (q := 2 * k * d + r)
    hne ha0 hb0 hdegF hsubF v hv
  have htab := kEtab_deg hk hd hr hmr hv
  have hFz : (if (2 * k - 1) * d + r ≤ v then
        (indA F ((2 * k - 1) * d + r) (v - ((2 * k - 1) * d + r)) : ℤ) else 0) +
      (if 2 * k * d + r ≤ v then
        (indB F (2 * k * d + r) (v - (2 * k * d + r)) : ℤ) else 0) +
      (indA F ((2 * k - 1) * d + r) v : ℤ) +
      (indB F (2 * k * d + r) v : ℤ) = 2 := by
    split_ifs at hF ⊢ <;> exact_mod_cast hF
  have htabz : (if (2 * k - 1) * d + r ≤ v then
        (kxE k d r (v - ((2 * k - 1) * d + r)) : ℤ) else 0) +
      (if 2 * k * d + r ≤ v then
        (kyE k d r (v - (2 * k * d + r)) : ℤ) else 0) +
      (kxE k d r v : ℤ) + (kyE k d r v : ℤ) = 2 := by
    split_ifs at htab ⊢ <;> exact_mod_cast htab
  simp only [kdx, kdy, lagZK]
  split_ifs at hFz htabz ⊢ <;> omega

theorem kindA_zero_of_ge {n : ℕ} {E : Finset (Sym2 (Fin n))} {a v : ℕ}
    (h : ¬ v + a < n) : indA E a v = 0 := by
  simp only [indA, h, ↓reduceDIte]

theorem kindB_zero_of_ge {n : ℕ} {E : Finset (Sym2 (Fin n))} {b v : ℕ}
    (h : ¬ v + b < n) : indB E b v = 0 := by
  simp only [indB, h, ↓reduceDIte]

/-! ## The defect sequence by the `x`-recursion -/

/-- Fuel recursion for the defect sequence. -/
def kkFuelK (dx : ℕ → ℤ) (b : ℕ) : ℕ → ℕ → ℤ
  | 0, v => dx v
  | f + 1, v => if b ≤ v then dx v - kkFuelK dx b f (v - b) else dx v

theorem kkFuelK_succ (dx : ℕ → ℤ) (b f v : ℕ) :
    kkFuelK dx b (f + 1) v =
      if b ≤ v then dx v - kkFuelK dx b f (v - b) else dx v := by
  simp only [kkFuelK]

theorem kkFuelK_irrel_step {dx : ℕ → ℤ} {b : ℕ} (hb : 0 < b) :
    ∀ f v, v < f → kkFuelK dx b (f + 1) v = kkFuelK dx b f v := by
  intro f
  induction f with
  | zero =>
    intro v hv
    exact absurd hv (Nat.not_lt_zero v)
  | succ f ih =>
    intro v hv
    by_cases hbv : b ≤ v
    · rw [kkFuelK_succ dx b (f + 1) v, kkFuelK_succ dx b f v,
        if_pos hbv, if_pos hbv, ih (v - b) (by omega)]
    · rw [kkFuelK_succ dx b (f + 1) v, kkFuelK_succ dx b f v,
        if_neg hbv, if_neg hbv]

theorem kkFuelK_irrel {dx : ℕ → ℤ} {b : ℕ} (hb : 0 < b) :
    ∀ f v, v < f → kkFuelK dx b f v = kkFuelK dx b (v + 1) v := by
  intro f
  induction f with
  | zero =>
    intro v hv
    exact absurd hv (Nat.not_lt_zero v)
  | succ f ih =>
    intro v hv
    by_cases h : v = f
    · subst h
      rfl
    · have hv' : v < f := by omega
      rw [kkFuelK_irrel_step hb f v hv', ih v hv']

/-- The defect sequence defined by the `x`-recursion alone. -/
theorem kk_existsK {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))) :
    ∃ kk : ℕ → ℤ, ∀ v, kk v = kdx k d r F v - lagZK kk (2 * k * d + r) v := by
  have hbpos : 0 < 2 * k * d + r := by
    have h1 : 0 < 2 * k * d := Nat.mul_pos (by omega) hd
    omega
  refine ⟨fun v => kkFuelK (kdx k d r F) (2 * k * d + r) (v + 1) v, fun v => ?_⟩
  show kkFuelK (kdx k d r F) (2 * k * d + r) (v + 1) v =
    kdx k d r F v - lagZK (fun w => kkFuelK (kdx k d r F) (2 * k * d + r) (w + 1) w)
      (2 * k * d + r) v
  rw [kkFuelK_succ]
  by_cases h : 2 * k * d + r ≤ v
  · rw [if_pos h]
    simp only [lagZK, if_pos h]
    rw [kkFuelK_irrel hbpos v (v - (2 * k * d + r)) (by omega)]
  · rw [if_neg h]
    simp only [lagZK, if_neg h]
    ring

/-! ## Both bits equations from the `x`-recursion + defect equation -/

/-- Basic facts about the two lags as atoms: positivity and ordering `a ≤ b < n`. -/
theorem k_lag_facts {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    0 < (2 * k - 1) * d + r ∧ 0 < 2 * k * d + r ∧
      (2 * k - 1) * d + r ≤ 2 * k * d + r ∧
      (2 * k - 1) * d + r < 4 * k * (2 * k * d + r) - d := by
  set a := (2 * k - 1) * d + r with hadef
  set b := 2 * k * d + r with hbdef
  set n := 4 * k * b - d with hndef
  have h2 : 2 ≤ 2 * k := by omega
  have h1 : 1 ≤ 2 * k - 1 := by omega
  have hapos : 0 < a := by
    have hp : 0 < (2 * k - 1) * d := Nat.mul_pos (by omega) hd
    omega
  have hbpos : 0 < b := by
    have hp : 0 < 2 * k * d := Nat.mul_pos (by omega) hd
    omega
  have hle : a ≤ b := by
    have h2' : 2 * k - 1 ≤ 2 * k := by omega
    have hmul : (2 * k - 1) * d ≤ 2 * k * d := Nat.mul_le_mul_right d h2'
    omega
  -- `a + d = b`, since `(2k-1)d + d = 2k d`.
  have habd : a + d = b := by
    have hstep : ((2 * k - 1) + 1) * d = (2 * k - 1) * d + d := by
      rw [Nat.add_mul, one_mul]
    have h2k : 2 * k - 1 + 1 = 2 * k := by omega
    have h2d : 2 * k * d = (2 * k - 1) * d + d := by
      calc 2 * k * d = ((2 * k - 1) + 1) * d := by rw [h2k]
        _ = (2 * k - 1) * d + d := hstep
    omega
  have hlt : a < n := by
    have h4k1 : 1 < 4 * k := by omega
    have hb4k : b < 4 * k * b := by
      have := Nat.mul_lt_mul_of_pos_right h4k1 hbpos
      simpa using this
    have hdb : d ≤ b := by omega
    have hn_eq : n = 4 * k * b - d := rfl
    omega
  exact ⟨hapos, hbpos, hle, hlt⟩

/-- Both `bits` equations from the `x`-recursion + defect equation, by strong
induction on `v`. -/
theorem bits_of_kkK {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = kdx k d r F v - lagZK kk (2 * k * d + r) v)
    (hdef : ∀ v < 4 * k * (2 * k * d + r) - d,
      lagZK (kdx k d r F) ((2 * k - 1) * d + r) v +
        lagZK (kdy k d r F) (2 * k * d + r) v +
        kdx k d r F v + kdy k d r F v = 0) :
    IsKBits k d r F kk := by
  have ha0 : 0 < (2 * k - 1) * d + r := by
    have h1 : 0 < (2 * k - 1) * d :=
      Nat.mul_pos (by omega) hd
    omega
  have hb0 : 0 < 2 * k * d + r := by
    have h1 : 0 < 2 * k * d := Nat.mul_pos (by omega) hd
    omega
  obtain ⟨ha0', hb0', hab, han⟩ := k_lag_facts (k := k) (d := d) (r := r) hk hd
  have hQ : ∀ v, v < 4 * k * (2 * k * d + r) - d →
      kk v + lagZK kk ((2 * k - 1) * d + r) v + kdy k d r F v = 0 := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv
      have hdefv := hdef v hv
      have hkkv := hkk v
      by_cases ha : (2 * k - 1) * d + r ≤ v
      · by_cases hb : 2 * k * d + r ≤ v
        · have hlagbv : lagZK kk (2 * k * d + r) v = kk (v - (2 * k * d + r)) := by
            simp [lagZK, if_pos hb]
          have hlaga : lagZK kk ((2 * k - 1) * d + r) v = kk (v - ((2 * k - 1) * d + r)) := by
            simp [lagZK, if_pos ha]
          have hQb := ih (v - (2 * k * d + r)) (by omega) (by omega)
          have hkkva := hkk (v - ((2 * k - 1) * d + r))
          have hlag_eq : lagZK kk ((2 * k - 1) * d + r) (v - (2 * k * d + r)) =
              lagZK kk (2 * k * d + r) (v - ((2 * k - 1) * d + r)) := by
            by_cases hcase : (2 * k - 1) * d + r ≤ v - (2 * k * d + r)
            · have hcase2 : 2 * k * d + r ≤ v - ((2 * k - 1) * d + r) := by omega
              simp only [lagZK, if_pos hcase, if_pos hcase2]
              exact congrArg kk (by omega)
            · have hcase2 : ¬ 2 * k * d + r ≤ v - ((2 * k - 1) * d + r) := by omega
              simp [lagZK, if_neg hcase, if_neg hcase2]
          have hd1 : lagZK (kdx k d r F) ((2 * k - 1) * d + r) v =
              kdx k d r F (v - ((2 * k - 1) * d + r)) := by simp [lagZK, if_pos ha]
          have hd2 : lagZK (kdy k d r F) (2 * k * d + r) v =
              kdy k d r F (v - (2 * k * d + r)) := by simp [lagZK, if_pos hb]
          rw [hd1, hd2] at hdefv
          rw [hlagbv] at hkkv
          rw [hlaga]
          omega
        · have hlagbv : lagZK kk (2 * k * d + r) v = 0 :=
            lagZK_eq_zero_of_lt (by omega)
          have hlaga : lagZK kk ((2 * k - 1) * d + r) v = kk (v - ((2 * k - 1) * d + r)) := by
            simp [lagZK, if_pos ha]
          have hd1 : lagZK (kdx k d r F) ((2 * k - 1) * d + r) v =
              kdx k d r F (v - ((2 * k - 1) * d + r)) := by simp [lagZK, if_pos ha]
          have hd2 : lagZK (kdy k d r F) (2 * k * d + r) v = 0 :=
            lagZK_eq_zero_of_lt (by omega)
          have hkkva := hkk (v - ((2 * k - 1) * d + r))
          have hlagbva : lagZK kk (2 * k * d + r) (v - ((2 * k - 1) * d + r)) = 0 :=
            lagZK_eq_zero_of_lt (by omega)
          rw [hd1, hd2] at hdefv
          rw [hlagbv] at hkkv
          rw [hlagbva] at hkkva
          rw [hlaga]
          omega
      · have hlaga : lagZK kk ((2 * k - 1) * d + r) v = 0 :=
          lagZK_eq_zero_of_lt (by omega)
        have hlagbv : lagZK kk (2 * k * d + r) v = 0 :=
          lagZK_eq_zero_of_lt (by omega)
        have hd1 : lagZK (kdx k d r F) ((2 * k - 1) * d + r) v = 0 :=
          lagZK_eq_zero_of_lt (by omega)
        have hd2 : lagZK (kdy k d r F) (2 * k * d + r) v = 0 :=
          lagZK_eq_zero_of_lt (by omega)
        rw [hd1, hd2] at hdefv
        rw [hlagbv] at hkkv
        rw [hlaga]
        omega
  intro v hv
  refine ⟨?_, ?_⟩
  · have h := hkk v
    simp only [kdx] at h
    omega
  · have h := hQ v hv
    simp only [kdy] at h
    omega

/-! ## Local rules -/

/-- Interior local rule: both future bits genuine. -/
theorem klocal_interior {k d r : ℕ} {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))}
    {kk : ℕ → ℤ} (hbits : IsKBits k d r F kk) {v : ℕ}
    (hva : v + ((2 * k - 1) * d + r) < 4 * k * (2 * k * d + r) - d)
    (hvb : v + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d) :
    (kk v = -lagZK kk (2 * k * d + r) v - (kxE k d r v : ℤ) ∨
      kk v = 1 - lagZK kk (2 * k * d + r) v - (kxE k d r v : ℤ)) ∧
    (kk v = (kyE k d r v : ℤ) - lagZK kk ((2 * k - 1) * d + r) v ∨
      kk v = (kyE k d r v : ℤ) - lagZK kk ((2 * k - 1) * d + r) v - 1) := by
  have hv : v < 4 * k * (2 * k * d + r) - d := by omega
  obtain ⟨h1, h2⟩ := hbits v hv
  have hA01 : (indA F ((2 * k - 1) * d + r) v : ℤ) = 0 ∨
      (indA F ((2 * k - 1) * d + r) v : ℤ) = 1 := by
    have hle := indA_le_one (E := F) ((2 * k - 1) * d + r) v
    omega
  have hB01 : (indB F (2 * k * d + r) v : ℤ) = 0 ∨
      (indB F (2 * k * d + r) v : ℤ) = 1 := by
    have hle := indB_le_one (E := F) (2 * k * d + r) v
    omega
  refine ⟨?_, ?_⟩
  · rcases hA01 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hB01 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- Truncated `y`-rule on `[n - b, n)`: `kk v` is forced by `lagZK kk a v`. -/
theorem klocal_truncB {k d r : ℕ} {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))}
    {kk : ℕ → ℤ} (hbits : IsKBits k d r F kk) {v : ℕ}
    (hv1 : 4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ v)
    (hv2 : v < 4 * k * (2 * k * d + r) - d) :
    kk v = (kyE k d r v : ℤ) - lagZK kk ((2 * k - 1) * d + r) v := by
  obtain ⟨-, h2⟩ := hbits v hv2
  have hB : indB F (2 * k * d + r) v = 0 := kindB_zero_of_ge (by omega)
  rw [hB] at h2
  simp at h2
  omega

end Leaper
