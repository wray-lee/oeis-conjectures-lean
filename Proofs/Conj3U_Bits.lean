import Proofs.Conj3U_Defs

/-!
# Beluhov Conjecture 3 uniqueness, alpha = 2 (k = 1): defect equation and bits

`defect_eq` (sweep for `F` minus the pure-arithmetic table degree equation
`k1tab_deg` from `Conj3U_Defs`, replacing the blueprint's `E0` degree equation
plus indicator table), the defect sequence `kk` defined by the `x`-recursion
alone (`kk_exists`, via a fuel recursion; this replaces the paper's `ℤ[z]`
factorisation / UFD argument), `bits_of_kk` (both bits equations by strong
induction on `v`), and the local rules `local_interior` / `local_truncB` /
`local_R9`.
-/

namespace Leaper

open SimpleGraph

/-! ## Defect equation -/

/-- Defect degree equation: `sweep_four` for `F` minus `k1tab_deg` (the table's
degree equation), over `ℤ`. -/
theorem defect_eq {d r : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))}
    (hdegF : ∀ v : Fin (7 * d + 4 * r), degIn F v = 2)
    (hsubF : F ⊆ (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)).edgeFinset)
    (v : ℕ) (hv : v < 7 * d + 4 * r) :
    lagZ (k1dx d r F) (d + r) v + lagZ (k1dy d r F) (2 * d + r) v +
      k1dx d r F v + k1dy d r F v = 0 := by
  have hF := sweep_four (E := F) (p := d + r) (q := 2 * d + r)
    (by omega) (by omega) (by omega) hdegF hsubF v hv
  have htab := k1tab_deg hd hr hmr hv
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

/-! ## The defect sequence by the `x`-recursion (fuel) -/

/-- Fuel recursion for the defect sequence: `kkFuel dx b f v` approximates the
solution of `kk v = dx v - lagZ kk b v` from below-index `v` with `f` fuel.
Structural recursion on fuel, so the equation lemmas are plain. -/
def kkFuel (dx : ℕ → ℤ) (b : ℕ) : ℕ → ℕ → ℤ
  | 0, v => dx v
  | f + 1, v => if b ≤ v then dx v - kkFuel dx b f (v - b) else dx v

theorem kkFuel_succ (dx : ℕ → ℤ) (b f v : ℕ) :
    kkFuel dx b (f + 1) v =
      if b ≤ v then dx v - kkFuel dx b f (v - b) else dx v := by
  simp only [kkFuel]

/-- One extra fuel does not change the value at `v < f`. -/
theorem kkFuel_irrel_step {dx : ℕ → ℤ} {b : ℕ} (hb : 0 < b) :
    ∀ f v, v < f → kkFuel dx b (f + 1) v = kkFuel dx b f v := by
  intro f
  induction f with
  | zero =>
    intro v hv
    exact absurd hv (Nat.not_lt_zero v)
  | succ f ih =>
    intro v hv
    by_cases hbv : b ≤ v
    · rw [kkFuel_succ dx b (f + 1) v, kkFuel_succ dx b f v,
        if_pos hbv, if_pos hbv, ih (v - b) (by omega)]
    · rw [kkFuel_succ dx b (f + 1) v, kkFuel_succ dx b f v,
        if_neg hbv, if_neg hbv]

/-- Values with fuel above the index are independent of the fuel (equal to
fuel `v + 1`). -/
theorem kkFuel_irrel {dx : ℕ → ℤ} {b : ℕ} (hb : 0 < b) :
    ∀ f v, v < f → kkFuel dx b f v = kkFuel dx b (v + 1) v := by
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
      rw [kkFuel_irrel_step hb f v hv', ih v hv']

/-- The defect sequence defined by the `x`-recursion alone.  This replaces the
paper's `ℤ[z]` factorisation `(1+z^a)X + (1+z^b)Y = 0` and its gcd/UFD argument:
`kk v = dx v - lagZ kk b v` defines `kk` by strong recursion on `v` (fuel
`v + 1` at index `v`, `kkFuel_irrel` for the unfolding step). -/
theorem kk_exists {d r : ℕ} (F : Finset (Sym2 (Fin (7 * d + 4 * r)))) :
    ∃ kk : ℕ → ℤ, ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v := by
  by_cases hb : 2 * d + r = 0
  · -- Degenerate case `d = r = 0`: `n = 0`, both indicators and the table are
    -- identically `0`, so `dx ≡ 0` and `kk ≡ 0` works.
    have hd0 : d = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hd0
    subst hr0
    refine ⟨fun _ => 0, fun v => ?_⟩
    have hA : indA F (0 + 0) v = 0 :=
      indA_zero_of_ge (by omega)
    have hx : k1xE 0 0 v = 0 := by simp [k1xE]
    simp [k1dx, lagZ, hA, hx]
  · have hbpos : 0 < 2 * d + r := by omega
    refine ⟨fun v => kkFuel (k1dx d r F) (2 * d + r) (v + 1) v, fun v => ?_⟩
    show kkFuel (k1dx d r F) (2 * d + r) (v + 1) v =
      k1dx d r F v - lagZ (fun w => kkFuel (k1dx d r F) (2 * d + r) (w + 1) w)
        (2 * d + r) v
    rw [kkFuel_succ]
    by_cases h : 2 * d + r ≤ v
    · rw [if_pos h]
      simp only [lagZ, if_pos h]
      rw [kkFuel_irrel hbpos v (v - (2 * d + r)) (by omega)]
    · rw [if_neg h]
      simp [lagZ, if_neg h]

/-! ## Both bits equations from the `x`-recursion + defect equation -/

/-- Both `bits` equations from the `x`-recursion + defect equation, by strong
induction on `v`: the `x`-equation is the recursion itself; the `y`-equation
`kk v + lagZ kk a v + dy v = 0` follows from the defect equation at `v`, the
`x`-recursion at `v` and `v - a`, and the `y`-equation at `v - b` (the two
double lags `kk (v-a-b)` agree). -/
theorem bits_of_kk {d r : ℕ} {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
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

/-! ## Local rules -/

/-- Interior local rule: both future bits genuine (`v + a < n`, `v + b < n`). -/
theorem local_interior {d r : ℕ} {F : Finset (Sym2 (Fin (7 * d + 4 * r)))}
    {kk : ℕ → ℤ} (hbits : IsK1Bits d r F kk) {v : ℕ}
    (hva : v + (d + r) < 7 * d + 4 * r) (hvb : v + (2 * d + r) < 7 * d + 4 * r) :
    (kk v = -lagZ kk (2 * d + r) v - (k1xE d r v : ℤ) ∨
      kk v = 1 - lagZ kk (2 * d + r) v - (k1xE d r v : ℤ)) ∧
    (kk v = (k1yE d r v : ℤ) - lagZ kk (d + r) v ∨
      kk v = (k1yE d r v : ℤ) - lagZ kk (d + r) v - 1) := by
  have hv : v < 7 * d + 4 * r := by omega
  obtain ⟨h1, h2⟩ := hbits v hv
  have hA01 : (indA F (d + r) v : ℤ) = 0 ∨ (indA F (d + r) v : ℤ) = 1 := by
    have hle := indA_le_one (E := F) (d + r) v
    omega
  have hB01 : (indB F (2 * d + r) v : ℤ) = 0 ∨ (indB F (2 * d + r) v : ℤ) = 1 := by
    have hle := indB_le_one (E := F) (2 * d + r) v
    omega
  refine ⟨?_, ?_⟩
  · rcases hA01 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hB01 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- Truncated `y`-rule on `[n - b, n)`: `kk v` is forced by `lagZ kk a v`. -/
theorem local_truncB {d r : ℕ} {F : Finset (Sym2 (Fin (7 * d + 4 * r)))}
    {kk : ℕ → ℤ} (hbits : IsK1Bits d r F kk) {v : ℕ}
    (hv1 : 7 * d + 4 * r - (2 * d + r) ≤ v) (hv2 : v < 7 * d + 4 * r) :
    kk v = (k1yE d r v : ℤ) - lagZ kk (d + r) v := by
  obtain ⟨-, h2⟩ := hbits v hv2
  have hB : indB F (2 * d + r) v = 0 :=
    indB_zero_of_ge (by omega)
  rw [hB] at h2
  simp at h2
  omega

/-- Double-truncation rule on `R9 = [n - a, n)`: a solution exists iff the two
lagged values agree, and then `kk v = -lagZ kk a v`. -/
theorem local_R9 {d r : ℕ} {F : Finset (Sym2 (Fin (7 * d + 4 * r)))}
    {kk : ℕ → ℤ} (hbits : IsK1Bits d r F kk) {v : ℕ}
    (hv1 : 7 * d + 4 * r - (d + r) ≤ v) (hv2 : v < 7 * d + 4 * r) :
    lagZ kk (d + r) v = lagZ kk (2 * d + r) v ∧ kk v = -lagZ kk (d + r) v := by
  obtain ⟨h1, h2⟩ := hbits v hv2
  have hA : indA F (d + r) v = 0 := indA_zero_of_ge (by omega)
  have hB : indB F (2 * d + r) v = 0 := indB_zero_of_ge (by omega)
  obtain ⟨hx, hy⟩ := k1pat_R9 (show 6 * d + 3 * r ≤ v by omega) hv2
  rw [hA, hx] at h1
  rw [hB, hy] at h2
  simp at h1 h2
  constructor <;> omega

end Leaper
