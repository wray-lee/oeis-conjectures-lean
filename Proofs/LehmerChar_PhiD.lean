import Proofs.LehmerChar_Avg
import Proofs.LehmerChar_Integral
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
The `phiD` family for the mask `1...101` case (note-v3, Section on the
excluded mask): `phiD = (-1) ^ (L_{n-2} + L_{n-D})` for even `D`, its orbit
invariance, the homomesy bridge, and the `D`-window averaging machinery
(`tailCoeffD`, the `S_r` reduction, vanishing when the last two window
positions are unused, and `|tailCoeffD| ≤ 1 / k!`).  This is the
`D`-generalization of the `chi` machinery in `LehmerChar_Basic` and
`LehmerChar_Avg` (the case `D = 4` is `chi`).
-/

namespace LehmerHomomesy

/-! ### The character `phiD` -/

/-- `phiD = (-1) ^ (L_{n-2} + L_{n-D})` for even `D ≥ 2`. -/
def phiD {n D : ℕ} (hD : Even D) (hD2 : 2 ≤ D) (hn : D ≤ n) (σ : Equiv.Perm (Fin n)) : ℤ :=
  (-1) ^ ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + (lehmerCodeOf σ ⟨n - D, by omega⟩).1)

/-- Exponent parity form of `phiD`. -/
theorem phiD_eq_pow_parity {n D : ℕ} (hD : Even D) (hD2 : 2 ≤ D) (hn : D ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    phiD hD (by omega) hn σ = (-1) ^ (((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
      (lehmerCodeOf σ ⟨n - D, by omega⟩).1) % 2) := by
  unfold phiD
  have hmod : ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
      (lehmerCodeOf σ ⟨n - D, by omega⟩).1) =
      2 * (((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
        (lehmerCodeOf σ ⟨n - D, by omega⟩).1) / 2) +
        (((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
          (lehmerCodeOf σ ⟨n - D, by omega⟩).1) % 2) := (Nat.div_add_mod _ 2).symm
  rw [hmod, pow_add, pow_mul]
  simp

/-- `phiD` is invariant under Lehmer rotation: both digits change parity at
each step (their moduli `2` and `D` are even). -/
theorem phiD_lehmerRot_pow {n D : ℕ} (hD : Even D) (hD2 : 2 ≤ D) (hn : D ≤ n)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    phiD hD (by omega) hn ((lehmerRot ^ k) σ) = phiD hD (by omega) hn σ := by
  obtain ⟨d, hd⟩ := hD
  have hD : Even D := ⟨d, hd⟩
  have e2 : (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨n - 2, by omega⟩).1 =
      ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + k) % 2 := by
    have h := lehmerRot_pow_apply k σ ⟨n - 2, by omega⟩
    have hmod : n - (⟨n - 2, by omega⟩ : Fin n).1 = 2 := by simp only; omega
    have ecast : ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + k) %
        (n - (⟨n - 2, by omega⟩ : Fin n).1) =
        ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + k) % 2 := by
      exact congrArg (fun m => ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + k) % m) hmod
    rw [ecast] at h
    exact h
  have eD : (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨n - D, by omega⟩).1 =
      ((lehmerCodeOf σ ⟨n - D, by omega⟩).1 + k) % D := by
    have h := lehmerRot_pow_apply k σ ⟨n - D, by omega⟩
    have hmod : n - (⟨n - D, by omega⟩ : Fin n).1 = D := by simp only; omega
    have ecast : ((lehmerCodeOf σ ⟨n - D, by omega⟩).1 + k) %
        (n - (⟨n - D, by omega⟩ : Fin n).1) =
        ((lehmerCodeOf σ ⟨n - D, by omega⟩).1 + k) % D := by
      exact congrArg (fun m => ((lehmerCodeOf σ ⟨n - D, by omega⟩).1 + k) % m) hmod
    rw [ecast] at h
    exact h
  have hp1 := phiD_eq_pow_parity hD hD2 hn ((lehmerRot ^ k) σ)
  have hp2 := phiD_eq_pow_parity hD hD2 hn σ
  rw [hp1, hp2, e2, eD]
  have hpar2 : (((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + k) % 2 +
      ((lehmerCodeOf σ ⟨n - D, by omega⟩).1 + k) % D) % 2 =
      ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + (lehmerCodeOf σ ⟨n - D, by omega⟩).1) % 2 := by
    have eD2 : ∀ x : ℕ, x % D % 2 = x % 2 := fun x => Nat.mod_mod_of_dvd _ (by use d; omega)
    have step : ∀ a b : ℕ, (a % 2 + b % D) % 2 = (a + b) % 2 := by
      intro a b
      have h1 : (a % 2 + b % D) ≡ a + b [MOD 2] := by
        have ha : a % 2 ≡ a [MOD 2] := Nat.mod_modEq a 2
        have hb : b % D ≡ b [MOD 2] := (Nat.ModEq.of_dvd (show 2 ∣ D by use d; omega) (Nat.mod_modEq b D))
        exact Nat.ModEq.add ha hb
      exact h1
    have key := step ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + k)
      ((lehmerCodeOf σ ⟨n - D, by omega⟩).1 + k)
    have hkk : (((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + k) +
        ((lehmerCodeOf σ ⟨n - D, by omega⟩).1 + k)) % 2 =
        ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + (lehmerCodeOf σ ⟨n - D, by omega⟩).1) % 2 := by
      have h2k : ((k + k) % 2) = 0 := by omega
      calc (((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + k) +
            ((lehmerCodeOf σ ⟨n - D, by omega⟩).1 + k)) % 2
          = (((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + (lehmerCodeOf σ ⟨n - D, by omega⟩).1) +
              (k + k)) % 2 := by congr 1; omega
        _ = ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + (lehmerCodeOf σ ⟨n - D, by omega⟩).1) % 2 := by
            rw [Nat.add_mod, h2k]
            simp
    rw [key, hkk]
  rw [hpar2]

/-- The Lehmer digit at any position, unfolded (by definition). -/
theorem lehmerCodeOf_at {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    (lehmerCodeOf σ i).1 =
      (Finset.univ.filter (fun j => i < j ∧ σ j < σ i)).card := rfl

/-- `phiD` from the window values only (`D ≥ 4`): the `L_{n-D}` digit counts
the window positions after `n-D` with smaller value. -/
theorem phiD_eq_window {n D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    phiD hD (by omega) hn σ = (-1) ^ ((if σ ⟨n - 1, by omega⟩ < σ ⟨n - 2, by omega⟩ then 1 else 0) +
      (Finset.univ.filter (fun j => (⟨n - D, by omega⟩ : Fin n) < j ∧
        σ j < σ ⟨n - D, by omega⟩)).card) := by
  unfold phiD
  rw [lehmerCodeOf_last2 (by omega : 4 ≤ n) σ, lehmerCodeOf_at]

/-- `phiD` flips sign under `σ ↦ σ * swap (n-2) (n-1)` (for `4 ≤ D`): the
last-two indicator flips and the window count is unchanged. -/
theorem phiD_mul_swap_last_two {n D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    phiD hD (by omega) hn (σ * Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) =
      -phiD hD (by omega) hn σ := by
  classical
  set a : Fin n := ⟨n - 2, by omega⟩ with hadef
  set b : Fin n := ⟨n - 1, by omega⟩ with hbdef
  set c : Fin n := ⟨n - D, by omega⟩ with hcdef
  have hab : a ≠ b := by
    intro h; have := congrArg Fin.val h; simp only [hadef, hbdef] at this; omega
  have hca : c ≠ a := by
    intro h; have := congrArg Fin.val h; simp only [hcdef, hadef] at this; omega
  have hcb : c ≠ b := by
    intro h; have := congrArg Fin.val h; simp only [hcdef, hbdef] at this; omega
  have hτc : (σ * Equiv.swap a b) c = σ c := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hca hcb]
  have hτa : (σ * Equiv.swap a b) a = σ b := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hτb : (σ * Equiv.swap a b) b = σ a := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  -- The window count is invariant under the swap: reindex the filter by the swap.
  have hW : (Finset.univ.filter (fun j => c < j ∧ (σ * Equiv.swap a b) j < (σ * Equiv.swap a b) c)).card =
      (Finset.univ.filter (fun j => c < j ∧ σ j < σ c)).card := by
    apply Finset.card_bij (fun j _ => Equiv.swap a b j)
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      obtain ⟨hmem, hj1, hj2⟩ := hj
      have hjv : c.1 < j.1 := hj1
      have hcv1 : c.1 < a.1 := by simp only [hcdef, hadef]; omega
      have hcv2 : c.1 < b.1 := by simp only [hcdef, hbdef]; omega
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hswaple : (Equiv.swap a b j).1 = a.1 ∨ (Equiv.swap a b j).1 = b.1 ∨
            (Equiv.swap a b j).1 = j.1 := by
          by_cases hja : j = a
          · subst hja; exact Or.inr (Or.inl (by rw [Equiv.swap_apply_left]))
          · by_cases hjb : j = b
            · subst hjb; exact Or.inl (by rw [Equiv.swap_apply_right])
            · exact Or.inr (Or.inr (by rw [Equiv.swap_apply_of_ne_of_ne hja hjb]))
        rw [Fin.lt_def]
        rcases hswaple with h | h | h <;> omega
      · have e1 : (σ * Equiv.swap a b) j = σ (Equiv.swap a b j) := by
          rw [Equiv.Perm.mul_apply]
        rw [e1] at hj2
        rw [hτc] at hj2
        exact hj2
    · intro j1 _ j2 _ h
      exact (Equiv.swap a b).injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨hmem, hj1, hj2⟩ := hj
      have hjv : c.1 < j.1 := hj1
      have hcv1 : c.1 < a.1 := by simp only [hcdef, hadef]; omega
      have hcv2 : c.1 < b.1 := by simp only [hcdef, hbdef]; omega
      refine ⟨Equiv.swap a b j, ?_, Equiv.swap_apply_self a b j⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_cases hja : j = a
        · subst hja
          rw [Equiv.swap_apply_left]
          exact Fin.lt_def.mpr hcv2
        · by_cases hjb : j = b
          · subst hjb
            rw [Equiv.swap_apply_right]
            exact Fin.lt_def.mpr hcv1
          · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
            exact hj1
      · rw [hτc]
        have e1 : (σ * Equiv.swap a b) (Equiv.swap a b j) = σ j := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
        rw [e1]
        exact hj2
  rw [phiD_eq_window hD hD4 hn, phiD_eq_window hD hD4 hn, hτa, hτb, ← hcdef, hW]
  -- Both sides now differ only in the last-two indicator, which flips.
  have hne_ab : σ a ≠ σ b := σ.injective.ne hab
  by_cases h1 : σ b < σ a
  · have h2 : ¬ σ a < σ b := fun h => absurd (lt_trans h h1) (lt_irrefl _)
    have e1 : (if σ a < σ b then (1 : ℕ) else 0) = 0 := if_neg h2
    have e2 : (if σ b < σ a then (1 : ℕ) else 0) = 1 := if_pos h1
    rw [e1, e2, pow_add, pow_add, pow_one]
    simp [mul_assoc]
  · have h2 : σ a < σ b := by
      rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
      · exact hlt
      · exact absurd heq hne_ab
      · exact absurd hgt h1
    have e1 : (if σ a < σ b then (1 : ℕ) else 0) = 1 := if_pos h2
    have e2 : (if σ b < σ a then (1 : ℕ) else 0) = 0 := if_neg h1
    rw [e1, e2, pow_add, pow_add, pow_one]
    simp

/-! ### The homomesy bridge for `phiD` -/

theorem sum_phiD_eq_zero {n D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), phiD hD (by omega) hn σ = 0 := by
  classical
  have hswap : ∀ σ : Equiv.Perm (Fin n),
      phiD hD (by omega) hn (σ * Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) =
        -phiD hD (by omega) hn σ :=
    fun σ => phiD_mul_swap_last_two hD hD4 hn σ
  have hcomp : (∑ σ : Equiv.Perm (Fin n),
        phiD hD (by omega) hn (σ * Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩)) =
      ∑ σ : Equiv.Perm (Fin n), phiD hD (by omega) hn σ := by
    have h := Equiv.sum_comp
      (Equiv.mulRight (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩))
      (fun σ => phiD hD (by omega) hn σ)
    exact h
  have hneg : (∑ σ : Equiv.Perm (Fin n), phiD hD (by omega) hn σ) =
      ∑ σ : Equiv.Perm (Fin n),
        phiD hD (by omega) hn (σ * Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) := hcomp.symm
  rw [Finset.sum_congr rfl (fun σ _ => hswap σ)] at hneg
  have hneg2 : (∑ σ : Equiv.Perm (Fin n), phiD hD (by omega) hn σ) =
      -(∑ σ : Equiv.Perm (Fin n), phiD hD (by omega) hn σ) := by
    conv_lhs => rw [hneg]
    exact Finset.sum_neg_distrib (fun σ => phiD hD (by omega) hn σ)
  have h2 : (2 : ℤ) * (∑ σ : Equiv.Perm (Fin n), phiD hD (by omega) hn σ) = 0 := by linarith [hneg2]
  have : (∑ σ : Equiv.Perm (Fin n), phiD hD (by omega) hn σ) = 0 := by linarith
  exact this

theorem sum_mul_phiD_eq_zero_of_homomesic {n D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n)
    (f : Equiv.Perm (Fin n) → ℤ) (hf : IsHomomesicZ f) :
    ∑ σ, f σ * phiD hD (by omega) hn σ = 0 := by
  have hconst := (isHomomesicZ_iff_sum_eq f).mp hf
  set P := orbitPeriod n with hPdef
  set A : ℤ := ∑ j ∈ Finset.range P, f ((lehmerRot ^ j) 1) with hAdef
  have hPpos : (P : ℤ) ≠ 0 := by
    have hpos : 0 < P := orbitPeriod_pos n
    exact_mod_cast hpos.ne'
  have hdouble : (P : ℤ) * (∑ σ : Equiv.Perm (Fin n), f σ * phiD hD (by omega) hn σ) = 0 := by
    calc (P : ℤ) * (∑ σ : Equiv.Perm (Fin n), f σ * phiD hD (by omega) hn σ)
        = ∑ _j ∈ Finset.range P, ∑ σ : Equiv.Perm (Fin n), f σ * phiD hD (by omega) hn σ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.range P, ∑ σ : Equiv.Perm (Fin n),
            f ((lehmerRot ^ j) σ) * phiD hD (by omega) hn ((lehmerRot ^ j) σ) := by
          apply Finset.sum_congr rfl
          intro j _
          have hcomp := Equiv.sum_comp (lehmerRot ^ j) (fun σ => f σ * phiD hD (by omega) hn σ)
          rw [← hcomp]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Finset.range P,
            f ((lehmerRot ^ j) σ) * phiD hD (by omega) hn ((lehmerRot ^ j) σ) := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), A * phiD hD (by omega) hn σ := by
          apply Finset.sum_congr rfl
          intro σ _
          have hterm : ∀ j : ℕ, f ((lehmerRot ^ j) σ) * phiD hD (by omega) hn ((lehmerRot ^ j) σ) =
              f ((lehmerRot ^ j) σ) * phiD hD (by omega) hn σ := by
            intro j
            rw [phiD_lehmerRot_pow hD (by omega) hn σ j]
          rw [Finset.sum_congr rfl (fun j _ => hterm j)]
          rw [← Finset.sum_mul, hconst σ 1]
      _ = A * (∑ σ : Equiv.Perm (Fin n), phiD hD (by omega) hn σ) := by rw [Finset.mul_sum]
      _ = 0 := by
          rw [sum_phiD_eq_zero hD hD4 hn, mul_zero]
  exact (mul_eq_zero.mp hdouble).elim (fun h => absurd h hPpos) id

open Classical in
/-- `tailCoeffD`: average of `phiD` over permutations matching `pat` at `idx`. -/
noncomputable def tailCoeffD {n k D : ℕ} (hD : Even D) (hD2 : 2 ≤ D) (hn : D ≤ n)
    (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n) : ℚ :=
  (∑ σ : Equiv.Perm (Fin n), if Matches pat σ idx then (phiD hD (by omega) hn σ : ℚ) else 0) /
    (n.factorial : ℚ)

/-- `idx` uses the window position `n - D + t`. -/
def UsesTailD {n k : ℕ} (D : ℕ) (idx : Fin k → Fin n) (t : ℕ) : Prop :=
  ∃ a : Fin k, (idx a).1 + D = n + t

open Classical in
theorem sum_occGen_mul_phiD {n k D : ℕ} (hD : Even D) (hD2 : 2 ≤ D) (hn : D ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool) :
    ((∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ) * phiD hD (by omega) hn σ : ℤ) : ℚ) =
      n.factorial * ∑ idx ∈ Finset.univ.filter
        (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeffD hD hD2 hn pat idx := by
  classical
  have hfact : (n.factorial : ℚ) ≠ 0 := by
    have hpos : 0 < n.factorial := Nat.factorial_pos n
    exact_mod_cast hpos.ne'
  have hcard : ∀ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℚ) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        if Matches pat σ idx then (1 : ℚ) else 0 := by
    intro σ
    have hset : (Finset.univ.filter (isOccGen pat adj σ)) =
        (Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx)).filter
          (fun idx => Matches pat σ idx) := by
      ext idx
      constructor
      · intro hidx
        rw [Finset.mem_filter] at hidx ⊢
        obtain ⟨-, hocc⟩ := hidx
        obtain ⟨h1, h2, h3⟩ := hocc
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ idx, h1, h2⟩, h3⟩
      · intro hidx
        rw [Finset.mem_filter] at hidx ⊢
        obtain ⟨hmem, h3⟩ := hidx
        rw [Finset.mem_filter] at hmem
        obtain ⟨-, h1, h2⟩ := hmem
        exact ⟨Finset.mem_univ idx, h1, h2, h3⟩
    unfold occGen
    rw [hset, Finset.card_filter]
    push_cast
    rfl
  have hLHS : ((∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ) * phiD hD (by omega) hn σ : ℤ) : ℚ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ idx ∈ Finset.univ.filter
        (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
          (if Matches pat σ idx then (phiD hD (by omega) hn σ : ℚ) else 0) := by
    have hcast : ∀ σ : Equiv.Perm (Fin n),
        (((occGen pat adj σ : ℤ) * phiD hD (by omega) hn σ : ℤ) : ℚ) =
        (occGen pat adj σ : ℚ) * (phiD hD (by omega) hn σ : ℚ) := by
      intro σ
      push_cast
      ring
    push_cast
    apply Finset.sum_congr rfl
    intro σ _
    rw [hcard σ, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro idx _
    split_ifs <;> simp
  rw [hLHS, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro idx _
  unfold tailCoeffD
  rw [mul_div_cancel₀ _ hfact]

open Classical in
/-- Homomesy forces the `tailCoeffD` sum to vanish. -/
theorem sum_tailCoeffD_eq_zero_of_homomesic {n k D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    ∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
      tailCoeffD hD (by omega) hn pat idx = 0 := by
  have hbridge := sum_occGen_mul_phiD hD (by omega) hn pat adj
  have hzero := sum_mul_phiD_eq_zero_of_homomesic hD hD4 hn
    (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) hhom
  rw [hzero] at hbridge
  simp only [Int.cast_zero] at hbridge
  have hfact : (n.factorial : ℚ) ≠ 0 := by
    have hpos : 0 < n.factorial := Nat.factorial_pos n
    exact_mod_cast hpos.ne'
  exact (mul_eq_zero.mp hbridge.symm).elim (fun h => absurd h hfact) id

/-! ### The `D`-window finset and the `S_r` reduction -/


/-- The window positions `n-D, ..., n-1` as a finset of `Fin n`. -/
def tailD {n D : ℕ} (hn : D ≤ n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin D)).image (fun t => (⟨n - D + t.1, by have := t.2; omega⟩ : Fin n))

theorem mem_tailD {n D : ℕ} (hn : D ≤ n) (x : Fin n) :
    x ∈ tailD hn ↔ n - D ≤ x.1 := by
  unfold tailD
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    simp only
    omega
  · intro hx
    have hlt : x.1 - (n - D) < D := by have := x.2; omega
    exact ⟨⟨x.1 - (n - D), hlt⟩, Fin.ext (by simp only; omega)⟩

theorem card_tailD {n D : ℕ} (hn : D ≤ n) : (tailD hn).card = D := by
  classical
  have hinj : Function.Injective (fun t : Fin D => (⟨n - D + t.1, by have := t.2; omega⟩ : Fin n)) := by
    intro a b hab
    have hv := congrArg Fin.val hab
    simp only at hv
    exact Fin.ext (by omega)
  unfold tailD
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- `R = image idx ∪ window`. -/
def tailFinsetD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) : Finset (Fin n) :=
  Finset.univ.image idx ∪ tailD hn

/-- `r = |R|`. -/
def tailCardD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) : ℕ :=
  (tailFinsetD hn idx).card

theorem tailCardD_eq {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) :
    tailCardD hn idx = (tailFinsetD hn idx).card := rfl

/-- The increasing enumeration of `R`. -/
noncomputable def tailEmbD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) :
    Fin (tailCardD hn idx) ↪o Fin n :=
  (tailFinsetD hn idx).orderEmbOfFin (tailCardD_eq hn idx).symm

/-- The position of `idx a` inside `R`. -/
noncomputable def posOfIdxD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (a : Fin k) :
    Fin (tailCardD hn idx) :=
  ((tailFinsetD hn idx).orderIsoOfFin (tailCardD_eq hn idx).symm).symm
    ⟨idx a, by
      show idx a ∈ tailFinsetD hn idx
      unfold tailFinsetD
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩

/-- The position of the `t`-th window element (`t < D`). -/
noncomputable def posTailD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (t : ℕ) (ht : t < D) :
    Fin (tailCardD hn idx) :=
  ((tailFinsetD hn idx).orderIsoOfFin (tailCardD_eq hn idx).symm).symm
    ⟨⟨n - D + t, by omega⟩, by
      show (⟨n - D + t, by omega⟩ : Fin n) ∈ tailFinsetD hn idx
      unfold tailFinsetD
      apply Finset.mem_union_right
      rw [mem_tailD hn]
      simp only
      omega⟩

theorem tailEmbD_apply_posOfIdxD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (a : Fin k) :
    tailEmbD hn idx (posOfIdxD hn idx a) = idx a := by
  have hcoe : ∀ i : Fin (tailCardD hn idx),
      tailEmbD hn idx i =
        (((tailFinsetD hn idx).orderIsoOfFin (tailCardD_eq hn idx).symm i) : Fin n) := by
    intro i
    exact (Finset.coe_orderIsoOfFin_apply (tailFinsetD hn idx) (tailCardD_eq hn idx).symm i).symm
  rw [hcoe]
  show ((((tailFinsetD hn idx).orderIsoOfFin (tailCardD_eq hn idx).symm)
      (((tailFinsetD hn idx).orderIsoOfFin (tailCardD_eq hn idx).symm).symm ⟨idx a, _⟩)) : Fin n) = idx a
  simp

theorem tailEmbD_apply_posTailD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (t : ℕ) (ht : t < D) :
    tailEmbD hn idx (posTailD hn idx t ht) = ⟨n - D + t, by omega⟩ := by
  have hcoe : ∀ i : Fin (tailCardD hn idx),
      tailEmbD hn idx i =
        (((tailFinsetD hn idx).orderIsoOfFin (tailCardD_eq hn idx).symm i) : Fin n) := by
    intro i
    exact (Finset.coe_orderIsoOfFin_apply (tailFinsetD hn idx) (tailCardD_eq hn idx).symm i).symm
  rw [hcoe]
  show ((((tailFinsetD hn idx).orderIsoOfFin (tailCardD_eq hn idx).symm)
      (((tailFinsetD hn idx).orderIsoOfFin (tailCardD_eq hn idx).symm).symm ⟨⟨n - D + t, by omega⟩, _⟩)) : Fin n) =
    ⟨n - D + t, by omega⟩
  simp

/-- The value formula for `tailEmbD` in terms of `orderEmbOfFin`. -/
theorem tailEmbD_eq {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n)
    (i : Fin (tailCardD hn idx)) :
    tailEmbD hn idx i =
      (tailFinsetD hn idx).orderEmbOfFin rfl (Fin.cast (tailCardD_eq hn idx) i) := rfl

theorem posOfIdxD_val {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (a : Fin k) :
    (posOfIdxD hn idx a).val =
      (Finset.filter (· < idx a) (tailFinsetD hn idx)).card := by
  have h := orderEmbOfFin_rank (tailFinsetD hn idx) (Fin.cast (tailCardD_eq hn idx) (posOfIdxD hn idx a))
  rw [← tailEmbD_eq hn idx (posOfIdxD hn idx a), tailEmbD_apply_posOfIdxD hn idx a] at h
  have hval : (Fin.cast (tailCardD_eq hn idx) (posOfIdxD hn idx a)).val = (posOfIdxD hn idx a).val := rfl
  rw [hval] at h
  exact h.symm

theorem posTailD_val {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (t : ℕ) (ht : t < D) :
    (posTailD hn idx t ht).val =
      (Finset.filter (· < (⟨n - D + t, by omega⟩ : Fin n)) (tailFinsetD hn idx)).card := by
  have h := orderEmbOfFin_rank (tailFinsetD hn idx) (Fin.cast (tailCardD_eq hn idx) (posTailD hn idx t ht))
  rw [← tailEmbD_eq hn idx (posTailD hn idx t ht), tailEmbD_apply_posTailD hn idx t ht] at h
  have hval : (Fin.cast (tailCardD_eq hn idx) (posTailD hn idx t ht)).val = (posTailD hn idx t ht).val := rfl
  rw [hval] at h
  exact h.symm

/-! ### The used set, counts, and position values -/

/-- `T = {t < D | UsesTailD D idx t}`. -/
def usedTailD {n k : ℕ} (D : ℕ) (idx : Fin k → Fin n) : Finset ℕ :=
  Finset.filter (fun t => ∃ a : Fin k, (idx a).1 + D = n + t) (Finset.range D)

theorem mem_usedTailD {n k D : ℕ} (idx : Fin k → Fin n) (t : ℕ) (ht : t < D) :
    t ∈ usedTailD D idx ↔ UsesTailD D idx t := by
  unfold usedTailD UsesTailD
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨ht, h⟩

theorem lt_D_of_mem_usedTailD {n k D : ℕ} (idx : Fin k → Fin n) (t : ℕ)
    (ht : t ∈ usedTailD D idx) : t < D := by
  unfold usedTailD at ht
  rw [Finset.mem_filter] at ht
  exact Finset.mem_range.mp ht.1

/-- The non-window count `u = #{a | (idx a).1 < n - D}`. -/
def nonTailCountD {n k : ℕ} (D : ℕ) (idx : Fin k → Fin n) : ℕ :=
  (Finset.univ.filter (fun a => (idx a).1 < n - D)).card

theorem nonTailCountD_add_card_usedTailD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n)
    (h : StrictMono idx) : nonTailCountD D idx + (usedTailD D idx).card = k := by
  classical
  have hcard : (Finset.univ.filter (fun a => (idx a).1 < n - D)).card +
      (Finset.univ.filter (fun a => ¬ (idx a).1 < n - D)).card = k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hinj : Function.Injective idx := h.injective
  have hbij : (Finset.univ.filter (fun a => ¬ (idx a).1 < n - D)).card =
      (usedTailD D idx).card := by
    apply Finset.card_bij (fun a ha => (idx a).1 + D - n)
    · intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨_, hge⟩ := ha
      rw [mem_usedTailD]
      · refine ⟨a, ?_⟩
        have h1 : n - D ≤ (idx a).1 := by omega
        have h2 : (idx a).1 < n := (idx a).2
        omega
      · have h2 : (idx a).1 < n := (idx a).2
        omega
    · intro a₁ ha₁ a₂ ha₂ heq
      apply hinj
      apply Fin.ext
      rw [Finset.mem_filter] at ha₁ ha₂
      have h1' : n - D ≤ (idx a₁).1 := by omega
      have h2' : n - D ≤ (idx a₂).1 := by omega
      show (idx a₁).1 = (idx a₂).1
      omega
    · intro t ht
      have htD : t < D := lt_D_of_mem_usedTailD idx t ht
      rw [mem_usedTailD idx t htD] at ht
      obtain ⟨a, ha⟩ := ht
      refine ⟨a, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ a, ?_⟩
        have h2 : (idx a).1 < n := (idx a).2
        have h3 : (idx a).1 + D = n + t := ha
        omega
      · have h2 : (idx a).1 < n := (idx a).2
        omega
  unfold nonTailCountD
  omega

/-- Cardinality of `R`: `|R| = k + D - |T|`. -/
theorem tailCardD_eq_add {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (h : StrictMono idx) :
    tailCardD hn idx = k + D - (usedTailD D idx).card := by
  classical
  unfold tailCardD tailFinsetD
  have himg : (Finset.univ.image idx).card = k := by
    rw [Finset.card_image_of_injective _ h.injective, Finset.card_univ, Fintype.card_fin]
  have htail : (tailD hn).card = D := card_tailD hn
  have hinter : ((Finset.univ.image idx) ∩ tailD hn).card = (usedTailD D idx).card := by
    apply Finset.card_bij (fun y hy => y.1 + D - n)
    · intro y hy
      rw [Finset.mem_inter] at hy
      obtain ⟨hyimg, hytail⟩ := hy
      rw [Finset.mem_image] at hyimg
      obtain ⟨a, _, hay⟩ := hyimg
      have hyge : n - D ≤ y.1 := (mem_tailD hn y).mp hytail
      have hytD : y.1 + D - n < D := by
        have hy2 : y.1 < n := y.2
        omega
      rw [mem_usedTailD idx (y.1 + D - n) hytD]
      refine ⟨a, ?_⟩
      have hv : (idx a).1 = y.1 := congrArg Fin.val hay
      omega
    · intro y₁ hy₁ y₂ hy₂ heq
      apply Fin.ext
      show y₁.1 = y₂.1
      rw [Finset.mem_inter] at hy₁ hy₂
      have h1 : n - D ≤ y₁.1 := (mem_tailD hn y₁).mp hy₁.2
      have h2 : n - D ≤ y₂.1 := (mem_tailD hn y₂).mp hy₂.2
      omega
    · intro t ht
      have htD : t < D := lt_D_of_mem_usedTailD idx t ht
      rw [mem_usedTailD idx t htD] at ht
      obtain ⟨a, ha⟩ := ht
      refine ⟨⟨n - D + t, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_inter]
        constructor
        · rw [Finset.mem_image]
          refine ⟨a, Finset.mem_univ a, ?_⟩
          apply Fin.ext
          simp only
          omega
        · rw [mem_tailD hn]
          simp only
          omega
      · show (⟨n - D + t, by omega⟩ : Fin n).1 + D - n = t
        simp only
        omega
  have hU := Finset.card_union_add_card_inter (Finset.univ.image idx) (tailD hn)
  omega

theorem card_filter_idx_ltD {n k : ℕ} (idx : Fin k → Fin n) (h : StrictMono idx) (a : Fin k) :
    (Finset.univ.filter (fun b => idx b < idx a)).card = a.val := by
  have heq : Finset.univ.filter (fun b => idx b < idx a) = Finset.Iio a := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact h.lt_iff_lt
  rw [heq]
  exact Fin.card_Iio a

/-- `#{t ∈ window | t < ⟨n-D+s⟩} = s` for `s < D`. -/
theorem card_filter_tailD_lt {n D : ℕ} (hn : D ≤ n) (s : ℕ) (hs : s < D) :
    ((tailD hn).filter (· < (⟨n - D + s, by omega⟩ : Fin n))).card = s := by
  classical
  have hcard : ((tailD hn).filter (· < (⟨n - D + s, by omega⟩ : Fin n))).card =
      (Finset.range s).card := by
    apply Finset.card_bij (fun y _ => y.1 + D - n)
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨hyt, hylt⟩ := hy
      rw [Finset.mem_range]
      have hyge : n - D ≤ y.1 := (mem_tailD hn y).mp hyt
      have hylt' : y.1 < n - D + s := hylt
      have hy2 : y.1 < n := y.2
      omega
    · intro y₁ hy₁ y₂ hy₂ heq
      apply Fin.ext
      show y₁.1 = y₂.1
      have hge : ∀ y : Fin n, y ∈ tailD hn → n - D ≤ y.1 :=
        fun y hy => (mem_tailD hn y).mp hy
      have h1 : n - D ≤ y₁.1 := hge y₁ (Finset.mem_filter.mp hy₁).1
      have h2 : n - D ≤ y₂.1 := hge y₂ (Finset.mem_filter.mp hy₂).1
      omega
    · intro t ht
      rw [Finset.mem_range] at ht
      have htD : t < D := by omega
      refine ⟨⟨n - D + t, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        constructor
        · rw [mem_tailD hn]
          simp only
          omega
        · show (⟨n - D + t, by omega⟩ : Fin n) < ⟨n - D + s, by omega⟩
          rw [Fin.lt_def]
          simp only [Fin.val_mk]
          omega
      · simp only [Fin.val_mk]
        omega
  rw [hcard, Finset.card_range]

theorem filter_tailFinsetD_card {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (y : Fin n) :
    (Finset.filter (· < y) (tailFinsetD hn idx)).card =
      (Finset.filter (· < y) ((Finset.univ.image idx) \ tailD hn)).card +
        (Finset.filter (· < y) (tailD hn)).card := by
  classical
  have hdecomp : tailFinsetD hn idx = ((Finset.univ.image idx) \ tailD hn) ∪ tailD hn := by
    unfold tailFinsetD
    exact (Finset.sdiff_union_self_eq_union).symm
  rw [hdecomp, Finset.filter_union]
  have hdisj : Disjoint (Finset.filter (· < y) ((Finset.univ.image idx) \ tailD hn))
      (Finset.filter (· < y) (tailD hn)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    have hxsdiff : x ∈ (Finset.univ.image idx) \ tailD hn := hx1.1
    rw [Finset.mem_sdiff] at hxsdiff
    exact hxsdiff.2 hx2.1
  rw [Finset.card_union_of_disjoint hdisj]

theorem card_filter_sdiff_lt_idxD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n)
    (h : StrictMono idx) (a : Fin k) :
    (Finset.filter (· < idx a) ((Finset.univ.image idx) \ tailD hn)).card =
      (Finset.univ.filter (fun b => idx b < idx a ∧ (idx b).1 < n - D)).card := by
  classical
  have heq : Finset.filter (· < idx a) ((Finset.univ.image idx) \ tailD hn) =
      (Finset.univ.filter (fun b => idx b < idx a ∧ (idx b).1 < n - D)).image idx := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hximg, hxntail⟩, hxlta⟩
      obtain ⟨b, -, rfl⟩ := hximg
      have hblt : idx b < idx a := hxlta
      refine ⟨b, ⟨by exact hblt, ?_⟩, rfl⟩
      by_contra hcon
      push Not at hcon
      apply hxntail
      rw [mem_tailD hn]
      omega
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨hblt, hbnt⟩ := hb
      refine ⟨⟨?_, ?_⟩, hblt⟩
      · exact ⟨b, rfl⟩
      · rw [mem_tailD hn]
        omega
  rw [heq, Finset.card_image_of_injective _ h.injective]

theorem card_filter_sdiff_lt_idxD_eval {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n)
    (h : StrictMono idx) (a : Fin k) :
    (Finset.filter (· < idx a) ((Finset.univ.image idx) \ tailD hn)).card =
      if (idx a).1 < n - D then a.val else nonTailCountD D idx := by
  classical
  rw [card_filter_sdiff_lt_idxD hn idx h a]
  by_cases hnt : (idx a).1 < n - D
  · rw [if_pos hnt]
    have heq : Finset.univ.filter (fun b => idx b < idx a ∧ (idx b).1 < n - D) =
        Finset.Iio a := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · intro hb
        exact h.lt_iff_lt.mp hb.1
      · intro hb
        have hba : idx b < idx a := h hb
        refine ⟨hba, ?_⟩
        have hbv : (idx b).1 < (idx a).1 := hba
        omega
    rw [heq]
    exact Fin.card_Iio a
  · rw [if_neg hnt]
    have heq : Finset.univ.filter (fun b => idx b < idx a ∧ (idx b).1 < n - D) =
        Finset.univ.filter (fun b => (idx b).1 < n - D) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hb; exact hb.2
      · intro hb
        refine ⟨?_, hb⟩
        have hge : n - D ≤ (idx a).1 := by omega
        have hbv : idx b < idx a := by
          rw [Fin.lt_def]
          have h1 : (idx b).1 < n - D := hb
          omega
        exact hbv
    rw [heq]
    rfl

theorem posOfIdxD_val_of_nontail {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n)
    (h : StrictMono idx) (a : Fin k) (hnt : (idx a).1 < n - D) :
    (posOfIdxD hn idx a).val = a.val := by
  rw [posOfIdxD_val, filter_tailFinsetD_card hn idx (idx a),
    card_filter_sdiff_lt_idxD_eval hn idx h a]
  rw [if_pos hnt]
  have htail0 : (Finset.filter (· < idx a) (tailD hn)).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxt, hxlt⟩ := hx
    have hge : n - D ≤ x.1 := (mem_tailD hn x).mp hxt
    have : x.1 < (idx a).1 := hxlt
    omega
  rw [htail0, add_zero]

theorem posTailD_val_eq {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (h : StrictMono idx)
    (t : ℕ) (ht : t < D) :
    (posTailD hn idx t ht).val = nonTailCountD D idx + t := by
  classical
  rw [posTailD_val, filter_tailFinsetD_card hn idx ⟨n - D + t, by omega⟩,
    card_filter_tailD_lt hn t ht]
  have hsdiff : (Finset.filter (· < (⟨n - D + t, by omega⟩ : Fin n))
        ((Finset.univ.image idx) \ tailD hn)).card = nonTailCountD D idx := by
    have heq : Finset.filter (· < (⟨n - D + t, by omega⟩ : Fin n))
          ((Finset.univ.image idx) \ tailD hn) =
        (Finset.univ.filter (fun b => (idx b).1 < n - D)).image idx := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hximg, hxntail⟩, hxlt⟩
        obtain ⟨b, -, rfl⟩ := hximg
        refine ⟨b, ?_, rfl⟩
        by_contra hcon
        push Not at hcon
        apply hxntail
        rw [mem_tailD hn]
        omega
      · rintro ⟨b, hbnt, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact ⟨b, rfl⟩
        · rw [mem_tailD hn]
          omega
        · show idx b < ⟨n - D + t, by omega⟩
          rw [Fin.lt_def]
          simp only [Fin.val_mk]
          omega
    rw [heq, Finset.card_image_of_injective _ h.injective]
    rfl
  rw [hsdiff]

theorem posOfIdxD_val_tail {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (h : StrictMono idx)
    (a : Fin k) (t : ℕ) (ht : t < D) (ha : idx a = ⟨n - D + t, by omega⟩) :
    (posOfIdxD hn idx a).val = nonTailCountD D idx + t := by
  have h1 : (posOfIdxD hn idx a).val =
      (Finset.filter (· < idx a)
        ((Finset.univ.image idx) \ tailD hn)).card +
        (Finset.filter (· < idx a) (tailD hn)).card := by
    rw [posOfIdxD_val]
    exact filter_tailFinsetD_card hn idx (idx a)
  rw [ha] at h1
  rw [card_filter_tailD_lt hn t ht] at h1
  have h2 : (Finset.filter (· < (⟨n - D + t, by omega⟩ : Fin n))
        ((Finset.univ.image idx) \ tailD hn)).card = nonTailCountD D idx := by
    have heq : Finset.filter (· < (⟨n - D + t, by omega⟩ : Fin n))
          ((Finset.univ.image idx) \ tailD hn) =
        (Finset.univ.filter (fun b => (idx b).1 < n - D)).image idx := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hximg, hxntail⟩, hxlt⟩
        obtain ⟨b, -, rfl⟩ := hximg
        refine ⟨b, ?_, rfl⟩
        by_contra hcon
        push Not at hcon
        apply hxntail
        rw [mem_tailD hn]
        omega
      · rintro ⟨b, hbnt, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact ⟨b, rfl⟩
        · rw [mem_tailD hn]
          omega
        · show idx b < ⟨n - D + t, by omega⟩
          rw [Fin.lt_def]
          simp only [Fin.val_mk]
          omega
    rw [heq, Finset.card_image_of_injective _ h.injective]
    rfl
  omega

theorem usedTailD_eq_of_usesTailD_iff {n n' k D : ℕ} (idx : Fin k → Fin n) (idx' : Fin k → Fin n')
    (ht : ∀ t < D, UsesTailD D idx t ↔ UsesTailD D idx' t) :
    usedTailD D idx = usedTailD D idx' := by
  ext t
  by_cases htD : t < D
  · rw [mem_usedTailD idx t htD, mem_usedTailD idx' t htD]
    exact ht t htD
  · have h1 : t ∉ usedTailD D idx := fun hm => htD (lt_D_of_mem_usedTailD idx t hm)
    have h2 : t ∉ usedTailD D idx' := fun hm => htD (lt_D_of_mem_usedTailD idx' t hm)
    simp [h1, h2]

theorem nonTailCountD_eq_of_usedTailD_eq {n n' k D : ℕ} (idx : Fin k → Fin n) (idx' : Fin k → Fin n')
    (hn : D ≤ n) (hn' : D ≤ n') (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < D, UsesTailD D idx t ↔ UsesTailD D idx' t) :
    nonTailCountD D idx = nonTailCountD D idx' := by
  have h1 := nonTailCountD_add_card_usedTailD hn idx h
  have h2 := nonTailCountD_add_card_usedTailD hn' idx' h'
  have hT : (usedTailD D idx).card = (usedTailD D idx').card := by
    rw [usedTailD_eq_of_usesTailD_iff idx idx' ht]
  omega

theorem tailCardD_eq_of_usesTailD_iff {n n' k D : ℕ} (hn : D ≤ n) (hn' : D ≤ n')
    (idx : Fin k → Fin n) (idx' : Fin k → Fin n') (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < D, UsesTailD D idx t ↔ UsesTailD D idx' t) :
    tailCardD hn idx = tailCardD hn' idx' := by
  rw [tailCardD_eq_add hn idx h, tailCardD_eq_add hn' idx' h',
    usedTailD_eq_of_usesTailD_iff idx idx' ht]

/-- The `a`-th element is non-window on both sides or window on both sides,
with the same window index. -/
theorem idx_type_transferD {n n' k D : ℕ} (hn : D ≤ n) (hn' : D ≤ n')
    (idx : Fin k → Fin n) (idx' : Fin k → Fin n')
    (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < D, UsesTailD D idx t ↔ UsesTailD D idx' t) (a : Fin k) :
    ((idx a).1 < n - D ↔ (idx' a).1 < n' - D) ∧
    (∀ t : ℕ, ∀ htD : t < D, (idx a).1 = n - D + t → (idx' a).1 = n' - D + t) := by
  classical
  have hu : nonTailCountD D idx = nonTailCountD D idx' :=
    nonTailCountD_eq_of_usedTailD_eq idx idx' hn hn' h h' ht
  have hinit : ∀ (m : ℕ) (g : Fin k → Fin m) (hg : StrictMono g) (b : Fin k),
      (g b).1 < m - D ↔ b.val < nonTailCountD D g := by
    intro m g hg b
    constructor
    · intro hb
      have hsub : Finset.univ.filter (fun c => g c < g b) ⊆
          Finset.univ.filter (fun c => (g c).1 < m - D) := by
        intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ c, ?_⟩
        have hc2 : g c < g b := hc.2
        have h3 : (g c).1 < (g b).1 := hc2
        omega
      have hcard := Finset.card_le_card hsub
      rw [card_filter_idx_ltD g hg b] at hcard
      have hgoal : b.val < (Finset.univ.filter (fun c => (g c).1 < m - D)).card := by
        have hb2 : b ∈ Finset.univ.filter (fun c => (g c).1 < m - D) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ b, hb⟩
        have hss : Finset.univ.filter (fun c => g c < g b) ⊂
            Finset.univ.filter (fun c => (g c).1 < m - D) := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hsub, ?_⟩
          intro heq
          have hbmem : b ∈ Finset.univ.filter (fun c => (g c).1 < m - D) := hb2
          rw [← heq] at hbmem
          rw [Finset.mem_filter] at hbmem
          exact absurd hbmem.2 (by simp)
        have := Finset.card_lt_card hss
        rwa [card_filter_idx_ltD g hg b] at this
      exact hgoal
    · intro hb
      by_contra hcon
      push Not at hcon
      have hsub : Finset.univ.filter (fun c => (g c).1 < m - D) ⊆
          Finset.univ.filter (fun c => g c < g b) := by
        intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ c, ?_⟩
        rw [Fin.lt_def]
        have h1 : (g c).1 < m - D := hc.2
        omega
      have hcard := Finset.card_le_card hsub
      rw [card_filter_idx_ltD g hg b] at hcard
      unfold nonTailCountD at hb
      omega
  have hmem1 : (idx a).1 < n - D ↔ a.val < nonTailCountD D idx :=
    hinit n idx h a
  have hmem2 : (idx' a).1 < n' - D ↔ a.val < nonTailCountD D idx' :=
    hinit n' idx' h' a
  have hiff : (idx a).1 < n - D ↔ (idx' a).1 < n' - D := by
    rw [hu] at hmem1
    exact hmem1.trans hmem2.symm
  constructor
  · exact hiff
  · intro t htD ha
    have hav : (idx a).1 = n - D + t := ha
    have hnt : ¬ (idx a).1 < n - D := by
      intro hcon
      omega
    have hnt' : ¬ (idx' a).1 < n' - D := by
      intro hcon
      exact hnt (hiff.mpr hcon)
    have htailrank : ∀ (m : ℕ) (g : Fin k → Fin m) (hg : StrictMono g) (b : Fin k)
        (s : ℕ) (hsD : s < D), m ≥ D → (g b).1 = m - D + s →
        b.val = nonTailCountD D g + (Finset.filter (· < s) (usedTailD D g)).card := by
      intro m g hg b s hsD hmD hb
      have hsplit : Finset.univ.filter (fun c => g c < g b) =
          (Finset.univ.filter (fun c => (g c).1 < m - D)) ∪
            (Finset.univ.filter (fun c => ¬ (g c).1 < m - D ∧ g c < g b)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hc
          by_cases hnt2 : (g c).1 < m - D
          · exact Or.inl hnt2
          · exact Or.inr ⟨hnt2, hc⟩
        · intro hc
          rcases hc with hnt2 | ⟨hnt2, hlt⟩
          · have hbv : (g b).1 = m - D + s := hb
            rw [Fin.lt_def]
            omega
          · exact hlt
      have hdisj : Disjoint (Finset.univ.filter (fun c => (g c).1 < m - D))
          (Finset.univ.filter (fun c => ¬ (g c).1 < m - D ∧ g c < g b)) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rw [Finset.mem_filter] at hc1 hc2
        exact hc2.2.1 hc1.2
      have hcard1 : (Finset.univ.filter (fun c => g c < g b)).card = b.val :=
        card_filter_idx_ltD g hg b
      have hcard2 : (Finset.univ.filter (fun c => (g c).1 < m - D)).card =
          nonTailCountD D g := rfl
      have hcard3 : (Finset.univ.filter (fun c => ¬ (g c).1 < m - D ∧ g c < g b)).card =
          (Finset.filter (· < s) (usedTailD D g)).card := by
        have hbij : (Finset.univ.filter (fun c => ¬ (g c).1 < m - D ∧ g c < g b)).card =
            (Finset.filter (· < s) (usedTailD D g)).card := by
          apply Finset.card_bij (fun c _ => (g c).1 + D - m)
          · intro c hc
            rw [Finset.mem_filter] at hc
            obtain ⟨-, ⟨hnt, hlt⟩⟩ := hc
            rw [Finset.mem_filter]
            refine ⟨?_, ?_⟩
            · rw [mem_usedTailD g ((g c).1 + D - m) (by
                have h1 : (g c).1 < m := (g c).2
                have h2 : m - D ≤ (g c).1 := by omega
                omega)]
              refine ⟨c, ?_⟩
              have h2 : (g c).1 + D = m + ((g c).1 + D - m) := by
                omega
              exact h2
            · have hbv : (g b).1 = m - D + s := hb
              have h1 : (g c).1 < (g b).1 := hlt
              have h2 : (g c).1 + D - m < s := by
                have hnt2 : m - D ≤ (g c).1 := by omega
                omega
              exact h2
          · intro c₁ hc₁ c₂ hc₂ heq
            apply hg.injective
            apply Fin.ext
            show (g c₁).1 = (g c₂).1
            rw [Finset.mem_filter] at hc₁ hc₂
            have h1 : m - D ≤ (g c₁).1 := by omega
            have h2 : m - D ≤ (g c₂).1 := by omega
            omega
          · intro u hu
            rw [Finset.mem_filter] at hu
            obtain ⟨huT, hult⟩ := hu
            have huD : u < D := lt_D_of_mem_usedTailD g u huT
            rw [mem_usedTailD g u huD] at huT
            obtain ⟨c, hc⟩ := huT
            refine ⟨c, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ c, ?_, ?_⟩
              · have h1 : (g c).1 < m := (g c).2
                omega
              · rw [Fin.lt_def]
                have hbv : (g b).1 = m - D + s := hb
                omega
            · show (g c).1 + D - m = u
              omega
        exact hbij
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard2, hcard3] at hcard1
      omega
    have hr1 := htailrank n idx h a t htD hn ha
    have hge' : n' - D ≤ (idx' a).1 := by omega
    have hlt' : (idx' a).1 < n' := (idx' a).2
    have hT : usedTailD D idx = usedTailD D idx' := usedTailD_eq_of_usesTailD_iff idx idx' ht
    have htT : t ∈ usedTailD D idx' := by
      rw [← hT]
      rw [mem_usedTailD idx t htD]
      exact ⟨a, by omega⟩
    have hmono : ∀ x y : ℕ, x < y → y ∈ usedTailD D idx' →
        (Finset.filter (· < x) (usedTailD D idx')).card ≤
          (Finset.filter (· < y) (usedTailD D idx')).card := by
      intro x y _ _
      apply Finset.card_le_card
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, by omega⟩
    have hstrict : ∀ x y : ℕ, x < y → x ∈ usedTailD D idx' →
        (Finset.filter (· < x) (usedTailD D idx')).card <
          (Finset.filter (· < y) (usedTailD D idx')).card := by
      intro x y hxy hxT
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, by omega⟩
      · intro heq
        have hxmem : x ∈ Finset.filter (· < y) (usedTailD D idx') := by
          rw [Finset.mem_filter]
          exact ⟨hxT, hxy⟩
        rw [← heq] at hxmem
        rw [Finset.mem_filter] at hxmem
        omega
    rw [hT] at hr1
    -- t' determined by filter card equality; then (idx' a).1 = n' - D + t.
    have hr2 : ∀ s : ℕ, ∀ hsD : s < D, (idx' a).1 = n' - D + s →
        (a).val = nonTailCountD D idx' +
          (Finset.filter (· < s) (usedTailD D idx')).card := by
      intro s hsD hs
      exact htailrank n' idx' h' a s hsD hn' hs
    obtain ⟨s, hsD, hs⟩ : ∃ s < D, (idx' a).1 = n' - D + s := by
      refine ⟨(idx' a).1 + D - n', ?_, ?_⟩
      · have h2 := (idx' a).2; omega
      · have h2 := (idx' a).2; omega
    have hcard_eq : (Finset.filter (· < t) (usedTailD D idx')).card =
        (Finset.filter (· < s) (usedTailD D idx')).card := by
      have e1 := hr1
      have e2 := hr2 s hsD hs
      rw [hu] at e1
      omega
    have hs0val : (idx' a).1 = n' - D + s := hs
    have hs_eq : s = t := by
      rcases Nat.lt_trichotomy s t with h | h | h
      · have hmem : s ∈ usedTailD D idx' := by
          rw [mem_usedTailD idx' s hsD]
          exact ⟨a, by have h2 := (idx' a).2; omega⟩
        have := hstrict s t h hmem
        omega
      · exact h
      · have := hstrict t s h htT
        omega
    rw [hs_eq] at hs
    exact hs

/-! ### The `S_r` summand for `phiD` and the reduction -/

/-- The `S_r` analogue of `phiD`: `(-1)^([ρ q_{D-1} < ρ q_{D-2}] + #{o ≥ 1 : ρ q_o < ρ q_0})`. -/
def phiDR {r D : ℕ} (hD2 : 2 ≤ D) (q : Fin D → Fin r) (ρ : Equiv.Perm (Fin r)) : ℚ :=
  (-1 : ℚ) ^ ((if ρ (q ⟨D - 1, by omega⟩) < ρ (q ⟨D - 2, by omega⟩) then 1 else 0) +
    ∑ o : Fin (D - 1), if ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0)

theorem phiDR_eq_one_or_neg_one {r D : ℕ} (hD2 : 2 ≤ D) (q : Fin D → Fin r) (ρ : Equiv.Perm (Fin r)) :
    phiDR (by omega : 2 ≤ D) q ρ = 1 ∨ phiDR (by omega : 2 ≤ D) q ρ = -1 := by
  unfold phiDR
  rcases Nat.even_or_odd ((if ρ (q ⟨D - 1, by omega⟩) < ρ (q ⟨D - 2, by omega⟩) then 1 else 0) +
    ∑ o : Fin (D - 1), if ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0) with h | h
  · left
    obtain ⟨t, ht⟩ := h
    have h2 : ((if ρ (q ⟨D - 1, by omega⟩) < ρ (q ⟨D - 2, by omega⟩) then 1 else 0) +
      ∑ o : Fin (D - 1), if ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0) = 2 * t := by omega
    rw [h2, pow_mul]
    simp
  · right
    obtain ⟨t, ht⟩ := h
    have h2 : ((if ρ (q ⟨D - 1, by omega⟩) < ρ (q ⟨D - 2, by omega⟩) then 1 else 0) +
      ∑ o : Fin (D - 1), if ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0) = 2 * t + 1 := by omega
    rw [h2, pow_add, pow_mul]
    simp

theorem posTailD_ne {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (t s : ℕ) (ht : t < D)
    (hs : s < D) (h : t ≠ s) : posTailD hn idx t ht ≠ posTailD hn idx s hs := by
  intro heq
  have h1 : tailEmbD hn idx (posTailD hn idx t ht) = tailEmbD hn idx (posTailD hn idx s hs) := by
    rw [heq]
  rw [tailEmbD_apply_posTailD, tailEmbD_apply_posTailD] at h1
  have hv := congrArg Fin.val h1
  simp only at hv
  omega

theorem posOfIdxD_ne_posTailD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (t : ℕ) (ht : t < D)
    (hnot : ¬ UsesTailD D idx t) (a : Fin k) : posOfIdxD hn idx a ≠ posTailD hn idx t ht := by
  intro heq
  apply hnot
  refine ⟨a, ?_⟩
  have h1 : tailEmbD hn idx (posOfIdxD hn idx a) = tailEmbD hn idx (posTailD hn idx t ht) := by
    rw [heq]
  rw [tailEmbD_apply_posOfIdxD, tailEmbD_apply_posTailD] at h1
  have hv := congrArg Fin.val h1
  simp only at hv
  omega

theorem exists_posOfIdxD_eq_posTailD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (t : ℕ)
    (ht : t < D) (huse : UsesTailD D idx t) : ∃ a : Fin k, posOfIdxD hn idx a = posTailD hn idx t ht := by
  obtain ⟨a, ha⟩ := huse
  refine ⟨a, ?_⟩
  apply (tailEmbD hn idx).strictMono.injective
  rw [tailEmbD_apply_posOfIdxD, tailEmbD_apply_posTailD]
  apply Fin.ext
  simp only
  omega

/-- The window embedding in `R`: `q t = posTailD t`. -/
noncomputable def windowEmbD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) :
    Fin D → Fin (tailCardD hn idx) :=
  fun t => posTailD hn idx t.1 t.2

open Classical in
/-- The `S_r` summand corresponding to `idx`. -/
noncomputable def summandRD {n k D : ℕ} (hD2 : 2 ≤ D) (hn : D ≤ n) (pat : Equiv.Perm (Fin k))
    (idx : Fin k → Fin n) (ρ : Equiv.Perm (Fin (tailCardD hn idx))) : ℚ :=
  if MatchesR pat ρ (posOfIdxD hn idx) then phiDR (D := D) (by omega) (windowEmbD hn idx) ρ else 0

/-- Unfolded `Matches` through standardization (`D` version). -/
theorem matches_stdPermD_iff {n k D : ℕ} (hn : D ≤ n) (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n)
    (σ : Equiv.Perm (Fin n)) :
    Matches pat σ idx ↔
      MatchesR pat (stdPerm (tailEmbD hn idx).toEmbedding σ) (posOfIdxD hn idx) := by
  unfold Matches MatchesR
  have hι : ∀ a : Fin k, (tailEmbD hn idx).toEmbedding (posOfIdxD hn idx a) = idx a := by
    intro a
    exact tailEmbD_apply_posOfIdxD hn idx a
  constructor
  · intro h a b
    rw [stdPerm_lt_iff, hι, hι]
    exact h a b
  · intro h a b
    have h2 := h a b
    rw [stdPerm_lt_iff, hι, hι] at h2
    exact h2

/-- `phiDR` of the standardization is `phiD` (`4 ≤ D` case only; the `D = 2`
case is not needed). -/
theorem phiDR_stdPerm {n k D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n) (idx : Fin k → Fin n)
    (σ : Equiv.Perm (Fin n)) :
    phiDR (by omega : 2 ≤ D) (windowEmbD hn idx) (stdPerm (tailEmbD hn idx).toEmbedding σ) =
      (phiD hD (by omega) hn σ : ℚ) := by
  classical
  have htail : ∀ t : ℕ, ∀ ht : t < D,
      (tailEmbD hn idx).toEmbedding (posTailD hn idx t ht) = ⟨n - D + t, by omega⟩ := by
    intro t ht
    exact tailEmbD_apply_posTailD hn idx t ht
  have hcmp : ∀ t s : ℕ, ∀ ht : t < D, ∀ hs : s < D,
      (stdPerm (tailEmbD hn idx).toEmbedding σ (posTailD hn idx t ht) <
        stdPerm (tailEmbD hn idx).toEmbedding σ (posTailD hn idx s hs)) ↔
        (σ (⟨n - D + t, by omega⟩ : Fin n) < σ ⟨n - D + s, by omega⟩) := by
    intro t s ht hs
    rw [stdPerm_lt_iff, htail, htail]
  unfold phiDR
  rw [phiD_eq_window hD hD4 hn σ]
  push_cast
  -- windowEmbD values are posTailD at the offset.
  have hwe : ∀ o : Fin D, windowEmbD hn idx o = posTailD hn idx o.1 o.2 := fun o => rfl
  rw [hwe ⟨D - 1, by omega⟩, hwe ⟨D - 2, by omega⟩, hwe ⟨0, by omega⟩]
  have c32 : (if stdPerm (tailEmbD hn idx).toEmbedding σ (posTailD hn idx (D - 1) (by omega)) <
        stdPerm (tailEmbD hn idx).toEmbedding σ (posTailD hn idx (D - 2) (by omega)) then (1 : ℕ) else 0) =
      (if σ (⟨n - 1, by omega⟩ : Fin n) < σ ⟨n - 2, by omega⟩ then 1 else 0) := by
    have e1 : (⟨n - 1, by omega⟩ : Fin n) = (⟨n - D + (D - 1), by omega⟩ : Fin n) := by
      apply Fin.ext; simp only; omega
    have e2 : (⟨n - 2, by omega⟩ : Fin n) = (⟨n - D + (D - 2), by omega⟩ : Fin n) := by
      apply Fin.ext; simp only; omega
    rw [e1, e2, if_congr (hcmp (D - 1) (D - 2) _ _).symm rfl rfl]
  rw [c32]
  congr 1
  -- The big window count equals the sum over Fin (D-1) of indicators.
  have hcard : ∀ (P : Finset (Fin (D - 1))), True := fun _ => trivial
  have hsum_e : (∑ o : Fin (D - 1),
        if stdPerm (tailEmbD hn idx).toEmbedding σ
            (windowEmbD hn idx ⟨o.1 + 1, by have := o.2; omega⟩) <
          stdPerm (tailEmbD hn idx).toEmbedding σ (posTailD hn idx 0 (by omega)) then 1 else 0) =
      (Finset.univ.filter (fun j => (⟨n - D, by omega⟩ : Fin n) < j ∧
        σ j < σ ⟨n - D, by omega⟩)).card := by
    have hL : (∑ o : Fin (D - 1),
        if stdPerm (tailEmbD hn idx).toEmbedding σ
            (windowEmbD hn idx ⟨o.1 + 1, by have := o.2; omega⟩) <
          stdPerm (tailEmbD hn idx).toEmbedding σ (posTailD hn idx 0 (by omega)) then 1 else 0) =
      ((Finset.univ.filter (fun o : Fin (D - 1) =>
        stdPerm (tailEmbD hn idx).toEmbedding σ
            (windowEmbD hn idx ⟨o.1 + 1, by have := o.2; omega⟩) <
          stdPerm (tailEmbD hn idx).toEmbedding σ (posTailD hn idx 0 (by omega)))).card) :=
      (Finset.card_filter _ _).symm
    rw [hL]
    apply Finset.card_bij (fun o _ => (⟨n - D + (o.1 + 1), by have := o.2; omega⟩ : Fin n))
    · intro o ho
      rw [Finset.mem_filter] at ho ⊢
      obtain ⟨_, ho2⟩ := ho
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · show (⟨n - D, by omega⟩ : Fin n) < ⟨n - D + (o.1 + 1), by omega⟩
        rw [Fin.lt_def]; simp only [Fin.val_mk]; omega
      · have hc := (hcmp (o.1 + 1) 0 (by have := o.2; omega) (by omega))
        have ho2' : stdPerm (tailEmbD hn idx).toEmbedding σ (posTailD hn idx (o.1 + 1) (by have := o.2; omega)) <
            stdPerm (tailEmbD hn idx).toEmbedding σ (posTailD hn idx 0 (by omega)) := ho2
        have hh := hc.mp ho2'
        have e0 : (⟨n - D, by omega⟩ : Fin n) = ⟨n - D + 0, by omega⟩ := Fin.ext (by simp)
        rw [e0]
        exact hh
    · intro o₁ _ o₂ _ h
      have hv := congrArg Fin.val h
      simp only [Fin.val_mk] at hv
      exact Fin.ext (by omega)
    · intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨-, hj1, hj2⟩ := hj
      have hj1v : n - D < j.1 := hj1
      have hj2v : j.1 < n := j.2
      refine ⟨⟨j.1 + D - n - 1, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hc := (hcmp (j.1 + D - n - 1 + 1) 0 (by omega) (by omega))
        have e1 : (⟨n - D + (j.1 + D - n - 1 + 1), by omega⟩ : Fin n) = j := by
          apply Fin.ext; simp only [Fin.val_mk]; omega
        rw [hwe ⟨j.1 + D - n - 1 + 1, by omega⟩]
        rw [e1] at hc
        have e0 : (⟨n - D, by omega⟩ : Fin n) = ⟨n - D + 0, by omega⟩ := Fin.ext (by simp)
        rw [← e0] at hc
        exact hc.mpr hj2
      · apply Fin.ext
        simp only [Fin.val_mk]
        omega
  rw [hsum_e]

/-- The reduction: `tailCoeffD` equals the `S_r` average (`4 ≤ D`). -/
theorem tailCoeffD_eq_div_sum {n k D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n)
    (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n) :
    tailCoeffD hD (by omega) hn pat idx =
      (∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)), summandRD (by omega : 2 ≤ D) hn pat idx ρ) /
        ((tailCardD hn idx).factorial : ℚ) := by
  classical
  have hn0 : (n.factorial : ℚ) ≠ 0 := by
    have hpos : 0 < n.factorial := Nat.factorial_pos n
    exact_mod_cast hpos.ne'
  unfold tailCoeffD
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (if Matches pat σ idx then (phiD hD (by omega) hn σ : ℚ) else 0) =
        summandRD (by omega : 2 ≤ D) hn pat idx (stdPerm (tailEmbD hn idx).toEmbedding σ) := by
    intro σ
    unfold summandRD
    rw [if_congr (matches_stdPermD_iff hn pat idx σ) rfl rfl]
    rw [phiDR_stdPerm hD hD4 hn idx σ]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  rw [sum_perm_eq_mul_sum_perm (tailEmbD hn idx).toEmbedding (summandRD (by omega : 2 ≤ D) hn pat idx)]
  rw [show ((n.factorial : ℚ) / ((tailCardD hn idx).factorial : ℚ) *
        (∑ ρ, summandRD (by omega : 2 ≤ D) hn pat idx ρ)) =
      (n.factorial : ℚ) * ((∑ ρ, summandRD (by omega : 2 ≤ D) hn pat idx ρ) / ((tailCardD hn idx).factorial : ℚ)) by
      rw [div_mul_eq_mul_div, mul_div_assoc]]
  exact mul_div_cancel_left₀ _ hn0

/-- `posOfIdxD` is injective for strictly monotone `idx`. -/
theorem posOfIdxD_lt_iff {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (h : StrictMono idx)
    (a b : Fin k) :
    posOfIdxD hn idx a < posOfIdxD hn idx b ↔ a < b := by
  have h1 := (tailEmbD hn idx).strictMono.lt_iff_lt (a := posOfIdxD hn idx a)
    (b := posOfIdxD hn idx b)
  rw [tailEmbD_apply_posOfIdxD, tailEmbD_apply_posOfIdxD] at h1
  have h2 : idx a < idx b ↔ a < b := h.lt_iff_lt
  exact (h1.symm).trans h2

theorem posOfIdxD_injective {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (h : StrictMono idx) :
    Function.Injective (posOfIdxD hn idx) := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have := (posOfIdxD_lt_iff hn idx h a b).mpr hlt
    rw [hab] at this
    exact absurd this (lt_irrefl _)
  · exact heq
  · have := (posOfIdxD_lt_iff hn idx h b a).mpr hgt
    rw [hab] at this
    exact absurd this (lt_irrefl _)

theorem posOfIdxD_val_eq_of_usesTailD {n n' k D : ℕ} (hn : D ≤ n) (hn' : D ≤ n')
    (idx : Fin k → Fin n) (idx' : Fin k → Fin n') (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < D, UsesTailD D idx t ↔ UsesTailD D idx' t) (a : Fin k) :
    (posOfIdxD hn idx a).val = (posOfIdxD hn' idx' a).val := by
  obtain ⟨hiff, htail⟩ := idx_type_transferD hn hn' idx idx' h h' ht a
  have hu : nonTailCountD D idx = nonTailCountD D idx' :=
    nonTailCountD_eq_of_usedTailD_eq idx idx' hn hn' h h' ht
  by_cases hnt : (idx a).1 < n - D
  · have hnt' : (idx' a).1 < n' - D := hiff.mp hnt
    rw [posOfIdxD_val_of_nontail hn idx h a hnt, posOfIdxD_val_of_nontail hn' idx' h' a hnt']
  · have hge : n - D ≤ (idx a).1 := by omega
    have hge' : n' - D ≤ (idx' a).1 := by
      have : ¬ (idx' a).1 < n' - D := fun hc => hnt (hiff.mpr hc)
      omega
    have hlt : (idx a).1 < n := (idx a).2
    have hlt' : (idx' a).1 < n' := (idx' a).2
    obtain ⟨s, hsD, hs⟩ : ∃ s < D, (idx a).1 = n - D + s := by
      refine ⟨(idx a).1 + D - n, ?_, ?_⟩
      · have h2 := (idx a).2; omega
      · have h2 := (idx a).2; omega
    have hs' : (idx' a).1 = n' - D + s := htail s hsD hs
    have h1 : idx a = ⟨n - D + s, by omega⟩ := Fin.ext hs
    have h2 : idx' a = ⟨n' - D + s, by omega⟩ := Fin.ext hs'
    rw [posOfIdxD_val_tail hn idx h a s hsD h1, posOfIdxD_val_tail hn' idx' h' a s hsD h2, hu]

theorem posTailD_val_eq_of_usesTailD {n n' k D : ℕ} (hn : D ≤ n) (hn' : D ≤ n')
    (idx : Fin k → Fin n) (idx' : Fin k → Fin n') (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < D, UsesTailD D idx t ↔ UsesTailD D idx' t) (t : ℕ) (htD : t < D) :
    (posTailD hn idx t htD).val = (posTailD hn' idx' t htD).val := by
  rw [posTailD_val_eq hn idx h t htD, posTailD_val_eq hn' idx' h' t htD,
    nonTailCountD_eq_of_usedTailD_eq idx idx' hn hn' h h' ht]

/-- `tailCoeffD_congr`: `tailCoeffD` depends only on the used window set. -/
theorem tailCoeffD_congr {n n' k D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n) (hn' : D ≤ n')
    (pat : Equiv.Perm (Fin k))
    (idx : Fin k → Fin n) (idx' : Fin k → Fin n') (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < D, UsesTailD D idx t ↔ UsesTailD D idx' t) :
    tailCoeffD hD (by omega) hn pat idx = tailCoeffD hD (by omega) hn' pat idx' := by
  classical
  have hr : tailCardD hn idx = tailCardD hn' idx' :=
    tailCardD_eq_of_usesTailD_iff hn hn' idx idx' h h' ht
  rw [tailCoeffD_eq_div_sum hD hD4 hn pat idx, tailCoeffD_eq_div_sum hD hD4 hn' pat idx']
  set hcast : (Fin (tailCardD hn' idx')) ≃ Fin (tailCardD hn idx) :=
    finCongr hr.symm with hcast_def
  set hperm : Equiv.Perm (Fin (tailCardD hn' idx')) ≃ Equiv.Perm (Fin (tailCardD hn idx)) :=
    Equiv.permCongr hcast with hperm_def
  have hcast_val : ∀ x : Fin (tailCardD hn' idx'), (hcast x).val = x.val := by
    intro x
    rw [hcast_def]
    exact finCongr_apply_coe hr.symm x
  have hfactor : ((tailCardD hn idx).factorial : ℚ) = ((tailCardD hn' idx').factorial : ℚ) := by
    rw [hr]
  rw [hfactor]
  congr 1
  rw [← Equiv.sum_comp hperm (fun ρ => summandRD (by omega : 2 ≤ D) hn pat idx ρ)]
  apply Finset.sum_congr rfl
  intro ρ _
  have hpos : ∀ a : Fin k, hcast (posOfIdxD hn' idx' a) = posOfIdxD hn idx a := by
    intro a
    apply Fin.ext
    have h1 : (hcast (posOfIdxD hn' idx' a)).val = (posOfIdxD hn' idx' a).val := hcast_val _
    rw [h1]
    exact (posOfIdxD_val_eq_of_usesTailD hn hn' idx idx' h h' ht a).symm
  have htailpos : ∀ t : ℕ, ∀ htD : t < D,
      hcast (posTailD hn' idx' t htD) = posTailD hn idx t htD := by
    intro t htD
    apply Fin.ext
    have h1 : (hcast (posTailD hn' idx' t htD)).val = (posTailD hn' idx' t htD).val := hcast_val _
    rw [h1]
    exact (posTailD_val_eq_of_usesTailD hn hn' idx idx' h h' ht t htD).symm
  have hρval : ∀ x : Fin (tailCardD hn' idx'),
      (hperm ρ) (hcast x) = hcast (ρ x) := by
    intro x
    rw [hperm_def]
    simp [Equiv.permCongr_apply]
  have hmatch : MatchesR pat ρ (posOfIdxD hn' idx') ↔
      MatchesR pat (hperm ρ) (posOfIdxD hn idx) := by
    constructor
    · intro hm a b
      have ha : (hperm ρ) (posOfIdxD hn idx a) = hcast (ρ (posOfIdxD hn' idx' a)) := by
        rw [← hpos a]
        exact hρval _
      have hb : (hperm ρ) (posOfIdxD hn idx b) = hcast (ρ (posOfIdxD hn' idx' b)) := by
        rw [← hpos b]
        exact hρval _
      rw [ha, hb]
      have h2 := hm a b
      constructor
      · intro hlt
        have h3 : ρ (posOfIdxD hn' idx' a) < ρ (posOfIdxD hn' idx' b) := by
          rw [Fin.lt_def] at hlt ⊢
          simp only [hcast_val] at hlt
          exact hlt
        exact h2.mp h3
      · intro hlt
        have h3 : ρ (posOfIdxD hn' idx' a) < ρ (posOfIdxD hn' idx' b) := h2.mpr hlt
        rw [Fin.lt_def] at h3 ⊢
        simp only [hcast_val]
        exact h3
    · intro hm a b
      have ha : (hperm ρ) (posOfIdxD hn idx a) = hcast (ρ (posOfIdxD hn' idx' a)) := by
        rw [← hpos a]
        exact hρval _
      have hb : (hperm ρ) (posOfIdxD hn idx b) = hcast (ρ (posOfIdxD hn' idx' b)) := by
        rw [← hpos b]
        exact hρval _
      have h2 := hm a b
      rw [ha, hb] at h2
      constructor
      · intro hlt
        have h3 : hcast (ρ (posOfIdxD hn' idx' a)) < hcast (ρ (posOfIdxD hn' idx' b)) := by
          rw [Fin.lt_def] at hlt ⊢
          simp only [hcast_val]
          exact hlt
        exact h2.mp h3
      · intro hlt
        have h3 : hcast (ρ (posOfIdxD hn' idx' a)) < hcast (ρ (posOfIdxD hn' idx' b)) :=
          h2.mpr hlt
        rw [Fin.lt_def] at h3 ⊢
        simp only [hcast_val] at h3
        exact h3
  unfold summandRD
  rw [if_congr hmatch rfl rfl]
  by_cases hm : MatchesR pat (hperm ρ) (posOfIdxD hn idx)
  · rw [if_pos hm, if_pos hm]
    have hc : ∀ t s : ℕ, ∀ htD : t < D, ∀ hsD : s < D,
        ((hperm ρ) (posTailD hn idx t htD) < (hperm ρ) (posTailD hn idx s hsD)) ↔
          (ρ (posTailD hn' idx' t htD) < ρ (posTailD hn' idx' s hsD)) := by
      intro t s htD hsD
      rw [← htailpos t htD, ← htailpos s hsD, hρval, hρval]
      constructor
      · intro hlt
        rw [Fin.lt_def] at hlt ⊢
        simp only [hcast_val] at hlt
        exact hlt
      · intro hlt
        rw [Fin.lt_def] at hlt ⊢
        simp only [hcast_val]
        exact hlt
    unfold phiDR
    have hflt : ∀ x : Fin (tailCardD hn' idx'), ∀ y : Fin (tailCardD hn' idx'),
        (if ρ x < ρ y then (1 : ℕ) else 0) =
          (if (hperm ρ) (hcast x) < (hperm ρ) (hcast y) then 1 else 0) := by
      intro x y
      rw [hρval x, hρval y]
      by_cases hh : ρ x < ρ y
      · rw [if_pos hh, if_pos (by rw [Fin.lt_def] at hh ⊢; simp only [hcast_val]; exact hh)]
      · rw [if_neg hh, if_neg (by
          intro hlt
          rw [Fin.lt_def] at hlt
          simp only [hcast_val] at hlt
          exact hh (Fin.lt_def.mpr hlt))]
    have hsum_eq : (∑ o : Fin (D - 1),
        if (hperm ρ) (windowEmbD hn idx ⟨o.1 + 1, by have := o.2; omega⟩) <
          (hperm ρ) (windowEmbD hn idx ⟨0, by omega⟩) then 1 else 0) =
      (∑ o : Fin (D - 1),
        if ρ (windowEmbD hn' idx' ⟨o.1 + 1, by have := o.2; omega⟩) <
          ρ (windowEmbD hn' idx' ⟨0, by omega⟩) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro o _
      show (if (hperm ρ) (posTailD hn idx (o.1 + 1) (by have := o.2; omega)) <
          (hperm ρ) (posTailD hn idx 0 (by omega)) then (1 : ℕ) else 0) = _
      rw [← htailpos (o.1 + 1) (by have := o.2; omega), ← htailpos 0 (by omega)]
      exact if_congr (by rw [hρval, hρval]; exact Iff.rfl) rfl rfl
    rw [hsum_eq]
    show (-1 : ℚ) ^ ((if (hperm ρ) (posTailD hn idx (D - 1) (by omega)) <
        (hperm ρ) (posTailD hn idx (D - 2) (by omega)) then (1 : ℕ) else 0) + _) = _
    rw [if_congr (hc (D - 1) (D - 2) (by omega) (by omega)) rfl rfl]
    rfl
  · rw [if_neg hm, if_neg hm]

/-! ### Flip under swapping the last two window positions, vanishing, bound -/

/-- `phiDR` flips under right multiplication by the swap of the last two
window positions (`4 ≤ D`; the count term is unchanged because it only
sees `q 0` and the multiset of the last two values). -/
theorem phiDR_swap {r D : ℕ} (hD4 : 4 ≤ D) {q : Fin D → Fin r}
    (hqinj : Function.Injective q) (ρ : Equiv.Perm (Fin r)) :
    phiDR (by omega : 2 ≤ D) q (ρ * Equiv.swap (q ⟨D - 1, by omega⟩) (q ⟨D - 2, by omega⟩)) =
      -phiDR (by omega : 2 ≤ D) q ρ := by
  classical
  set qm1 := q ⟨D - 1, by omega⟩ with hqm1
  set qm2 := q ⟨D - 2, by omega⟩ with hqm2
  have hne : qm1 ≠ qm2 := by
    apply hqinj.ne
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  have hρ : ∀ x : Fin r, x ≠ qm1 → x ≠ qm2 → (ρ * Equiv.swap qm1 qm2) x = ρ x := by
    intro x hx1 hx2
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have hp1 : (ρ * Equiv.swap qm1 qm2) qm1 = ρ qm2 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hp2 : (ρ * Equiv.swap qm1 qm2) qm2 = ρ qm1 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hq0 : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ ∧
      (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 2, by omega⟩ := by
    constructor <;> intro h <;> have hv := congrArg Fin.val h <;> simp only at hv <;> omega
  have hρ0 : (ρ * Equiv.swap qm1 qm2) (q ⟨0, by omega⟩) = ρ (q ⟨0, by omega⟩) :=
    hρ _ (fun h => hq0.1 (hqinj h)) (fun h => hq0.2 (hqinj h))
  unfold phiDR
  rw [hp1, hp2, hρ0]
  -- The count sum is unchanged: its terms at `o = D-2, D-1` swap, others fixed.
  have hsum : (∑ o : Fin (D - 1),
        if (ρ * Equiv.swap qm1 qm2) (q ⟨o.1 + 1, by have := o.2; omega⟩) <
          ρ (q ⟨0, by omega⟩) then (1 : ℕ) else 0) =
      (∑ o : Fin (D - 1),
        if ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0) := by
    have hterm : ∀ o : Fin (D - 1),
        (if (ρ * Equiv.swap qm1 qm2) (q ⟨o.1 + 1, by have := o.2; omega⟩) <
            ρ (q ⟨0, by omega⟩) then (1 : ℕ) else 0) =
          (if ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0) ∨
          (o.1 + 1 = D - 1 ∨ o.1 + 1 = D - 2) := by
      intro o
      by_cases ho1 : o.1 + 1 = D - 1
      · exact Or.inr (Or.inl ho1)
      · by_cases ho2 : o.1 + 1 = D - 2
        · exact Or.inr (Or.inr ho2)
        · left
          have hne1 : q ⟨o.1 + 1, by have := o.2; omega⟩ ≠ qm1 := by
            intro h
            have := hqinj h
            have hv := congrArg Fin.val this
            simp only at hv
            omega
          have hne2 : q ⟨o.1 + 1, by have := o.2; omega⟩ ≠ qm2 := by
            intro h
            have := hqinj h
            have hv := congrArg Fin.val this
            simp only at hv
            omega
          rw [hρ _ hne1 hne2]
    -- Sum over all `o`; the two exceptional terms are equal after swapping summands.
    have hpair : ∀ o : Fin (D - 1), o.1 + 1 < D - 2 →
        (if (ρ * Equiv.swap qm1 qm2) (q ⟨o.1 + 1, by have := o.2; omega⟩) <
            ρ (q ⟨0, by omega⟩) then (1 : ℕ) else 0) =
          (if ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0) := by
      intro o ho
      have hne1 : q ⟨o.1 + 1, by have := o.2; omega⟩ ≠ qm1 := by
        intro h; have := hqinj h; have hv := congrArg Fin.val this; simp only at hv; omega
      have hne2 : q ⟨o.1 + 1, by have := o.2; omega⟩ ≠ qm2 := by
        intro h; have := hqinj h; have hv := congrArg Fin.val this; simp only at hv; omega
      rw [hρ _ hne1 hne2]
    have hlast1 : (if (ρ * Equiv.swap qm1 qm2) (q ⟨D - 1, by omega⟩) <
          ρ (q ⟨0, by omega⟩) then (1 : ℕ) else 0) =
        (if ρ (q ⟨D - 2, by omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0) := by
      have e1 : (⟨D - 1, by omega⟩ : Fin D) = ⟨((D - 2) + 1), by omega⟩ :=
        Fin.ext (by simp only [Fin.val_mk]; omega)
      rw [show q ⟨D - 1, by omega⟩ = qm1 from rfl, hp1]
    have hlast2 : (if (ρ * Equiv.swap qm1 qm2) (q ⟨D - 2, by omega⟩) <
          ρ (q ⟨0, by omega⟩) then (1 : ℕ) else 0) =
        (if ρ (q ⟨D - 1, by omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0) := by
      rw [show q ⟨D - 2, by omega⟩ = qm2 from rfl, hp2]
    -- Split the sum into `o.1 + 1 < D - 2`, `= D - 2`, `= D - 1`.
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun o : Fin (D - 1) => o.1 + 1 < D - 2)
      (fun o => if (ρ * Equiv.swap qm1 qm2) (q ⟨o.1 + 1, by have := o.2; omega⟩) <
          ρ (q ⟨0, by omega⟩) then (1 : ℕ) else 0)
    have hsplit' := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun o : Fin (D - 1) => o.1 + 1 < D - 2)
      (fun o => if ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0)
    rw [← hsplit, ← hsplit']
    have h1 : (∑ o ∈ Finset.univ.filter (fun o : Fin (D - 1) => o.1 + 1 < D - 2),
          if (ρ * Equiv.swap qm1 qm2) (q ⟨o.1 + 1, by have := o.2; omega⟩) <
            ρ (q ⟨0, by omega⟩) then (1 : ℕ) else 0) =
        (∑ o ∈ Finset.univ.filter (fun o : Fin (D - 1) => o.1 + 1 < D - 2),
          if ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro o ho
      rw [Finset.mem_filter] at ho
      exact hpair o ho.2
    have h2 : (∑ o ∈ Finset.univ.filter (fun o : Fin (D - 1) => ¬ o.1 + 1 < D - 2),
          if (ρ * Equiv.swap qm1 qm2) (q ⟨o.1 + 1, by have := o.2; omega⟩) <
            ρ (q ⟨0, by omega⟩) then (1 : ℕ) else 0) =
        (∑ o ∈ Finset.univ.filter (fun o : Fin (D - 1) => ¬ o.1 + 1 < D - 2),
          if ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩) then 1 else 0) := by
      have hset : Finset.univ.filter (fun o : Fin (D - 1) => ¬ o.1 + 1 < D - 2) =
          {⟨D - 3, by omega⟩, ⟨D - 2, by omega⟩} := by
        ext o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        have ho2 : o.1 < D - 1 := o.2
        constructor
        · intro h
          have hval : o.1 = D - 3 ∨ o.1 = D - 2 := by omega
          rcases hval with h1 | h1
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext h1)
        · rintro (h | h)
          · have hv := congrArg Fin.val h; simp only at hv; omega
          · have hv := congrArg Fin.val h; simp only at hv; omega
      rw [hset]
      have hne3 : (⟨D - 3, by omega⟩ : Fin (D - 1)) ≠ ⟨D - 2, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp only at hv; omega
      rw [Finset.sum_insert (by simp [hne3]), Finset.sum_singleton,
        Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
      have e1 : q ⟨(⟨D - 3, by omega⟩ : Fin (D - 1)).1 + 1, by omega⟩ = qm2 := by
        apply congrArg
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
      have e2 : q ⟨(⟨D - 2, by omega⟩ : Fin (D - 1)).1 + 1, by omega⟩ = qm1 := by
        apply congrArg
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
      rw [e1, e2, hp2, hp1, add_comm]
    rw [h1, h2]
  rw [hsum]
  -- Now only the last-two indicator differs, and it flips.
  have hne_ab : ρ qm2 ≠ ρ qm1 := ρ.injective.ne hne.symm
  by_cases h1 : ρ qm1 < ρ qm2
  · have h2 : ¬ ρ qm2 < ρ qm1 := fun h => absurd (lt_trans h h1) (lt_irrefl _)
    have e1 : (if ρ qm1 < ρ qm2 then (1 : ℕ) else 0) = 1 := if_pos h1
    have e2 : (if ρ qm2 < ρ qm1 then (1 : ℕ) else 0) = 0 := if_neg h2
    rw [show (if ρ (q ⟨D - 1, by omega⟩) < ρ (q ⟨D - 2, by omega⟩) then (1 : ℕ) else 0) = 1 from e1,
      show (if ρ qm2 < ρ qm1 then (1 : ℕ) else 0) = 0 from e2, pow_add, pow_add, pow_one]
    simp [mul_assoc]
  · have h2 : ρ qm2 < ρ qm1 := by
      rcases lt_trichotomy (ρ qm2) (ρ qm1) with hlt | heq | hgt
      · exact hlt
      · exact absurd heq hne_ab
      · exact absurd hgt h1
    have e1 : (if ρ qm1 < ρ qm2 then (1 : ℕ) else 0) = 0 := if_neg h1
    have e2 : (if ρ qm2 < ρ qm1 then (1 : ℕ) else 0) = 1 := if_pos h2
    rw [show (if ρ (q ⟨D - 1, by omega⟩) < ρ (q ⟨D - 2, by omega⟩) then (1 : ℕ) else 0) = 0 from e1,
      show (if ρ qm2 < ρ qm1 then (1 : ℕ) else 0) = 1 from e2, pow_add, pow_add, pow_one]
    simp

theorem windowEmbD_injective {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) :
    Function.Injective (windowEmbD hn idx) := by
  intro a b hab
  have h1 : tailEmbD hn idx (windowEmbD hn idx a) = tailEmbD hn idx (windowEmbD hn idx b) := by
    rw [hab]
  unfold windowEmbD at h1
  rw [tailEmbD_apply_posTailD, tailEmbD_apply_posTailD] at h1
  have hv := congrArg Fin.val h1
  simp only at hv
  exact Fin.ext (by omega)

theorem summandRD_swap {n k D : ℕ} (hD4 : 4 ≤ D) (hn : D ≤ n) (pat : Equiv.Perm (Fin k))
    (idx : Fin k → Fin n)
    (h2 : ∀ a : Fin k, posOfIdxD hn idx a ≠ posTailD hn idx (D - 2) (by omega))
    (h3 : ∀ a : Fin k, posOfIdxD hn idx a ≠ posTailD hn idx (D - 1) (by omega))
    (ρ : Equiv.Perm (Fin (tailCardD hn idx))) :
    summandRD (by omega : 2 ≤ D) hn pat idx
        (ρ * Equiv.swap (windowEmbD hn idx ⟨D - 1, by omega⟩)
          (windowEmbD hn idx ⟨D - 2, by omega⟩)) =
      -summandRD (by omega : 2 ≤ D) hn pat idx ρ := by
  classical
  have hmatch : MatchesR pat
        (ρ * Equiv.swap (windowEmbD hn idx ⟨D - 1, by omega⟩)
          (windowEmbD hn idx ⟨D - 2, by omega⟩)) (posOfIdxD hn idx) ↔
      MatchesR pat ρ (posOfIdxD hn idx) := by
    unfold MatchesR
    constructor
    · intro h a b
      have ha : (ρ * Equiv.swap (windowEmbD hn idx ⟨D - 1, by omega⟩)
            (windowEmbD hn idx ⟨D - 2, by omega⟩)) (posOfIdxD hn idx a) =
          ρ (posOfIdxD hn idx a) := by
        have e3 : windowEmbD hn idx ⟨D - 1, by omega⟩ = posTailD hn idx (D - 1) (by omega) := rfl
        have e2 : windowEmbD hn idx ⟨D - 2, by omega⟩ = posTailD hn idx (D - 2) (by omega) := rfl
        rw [e3, e2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h3 a) (h2 a)]
      have hb : (ρ * Equiv.swap (windowEmbD hn idx ⟨D - 1, by omega⟩)
            (windowEmbD hn idx ⟨D - 2, by omega⟩)) (posOfIdxD hn idx b) =
          ρ (posOfIdxD hn idx b) := by
        have e3 : windowEmbD hn idx ⟨D - 1, by omega⟩ = posTailD hn idx (D - 1) (by omega) := rfl
        have e2 : windowEmbD hn idx ⟨D - 2, by omega⟩ = posTailD hn idx (D - 2) (by omega) := rfl
        rw [e3, e2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h3 b) (h2 b)]
      have hab := h a b
      rw [ha, hb] at hab
      exact hab
    · intro h a b
      have ha : (ρ * Equiv.swap (windowEmbD hn idx ⟨D - 1, by omega⟩)
            (windowEmbD hn idx ⟨D - 2, by omega⟩)) (posOfIdxD hn idx a) =
          ρ (posOfIdxD hn idx a) := by
        have e3 : windowEmbD hn idx ⟨D - 1, by omega⟩ = posTailD hn idx (D - 1) (by omega) := rfl
        have e2 : windowEmbD hn idx ⟨D - 2, by omega⟩ = posTailD hn idx (D - 2) (by omega) := rfl
        rw [e3, e2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h3 a) (h2 a)]
      have hb : (ρ * Equiv.swap (windowEmbD hn idx ⟨D - 1, by omega⟩)
            (windowEmbD hn idx ⟨D - 2, by omega⟩)) (posOfIdxD hn idx b) =
          ρ (posOfIdxD hn idx b) := by
        have e3 : windowEmbD hn idx ⟨D - 1, by omega⟩ = posTailD hn idx (D - 1) (by omega) := rfl
        have e2 : windowEmbD hn idx ⟨D - 2, by omega⟩ = posTailD hn idx (D - 2) (by omega) := rfl
        rw [e3, e2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h3 b) (h2 b)]
      rw [ha, hb]
      exact h a b
  unfold summandRD
  rw [if_congr hmatch rfl rfl]
  by_cases hm : MatchesR pat ρ (posOfIdxD hn idx)
  · rw [if_pos hm, if_pos hm]
    exact phiDR_swap hD4 (windowEmbD_injective hn idx) ρ
  · rw [if_neg hm, if_neg hm]
    simp

theorem sum_summandRD_eq_zero_of_not_use {n k D : ℕ} (hD4 : 4 ≤ D) (hn : D ≤ n)
    (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n)
    (h2 : ∀ a : Fin k, posOfIdxD hn idx a ≠ posTailD hn idx (D - 2) (by omega))
    (h3 : ∀ a : Fin k, posOfIdxD hn idx a ≠ posTailD hn idx (D - 1) (by omega)) :
    (∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
      summandRD (by omega : 2 ≤ D) hn pat idx ρ) = 0 := by
  classical
  have hcomp : (∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
        summandRD (by omega : 2 ≤ D) hn pat idx
          (ρ * Equiv.swap (windowEmbD hn idx ⟨D - 1, by omega⟩)
            (windowEmbD hn idx ⟨D - 2, by omega⟩))) =
      ∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
        summandRD (by omega : 2 ≤ D) hn pat idx ρ := by
    have h := Equiv.sum_comp
      (Equiv.mulRight (Equiv.swap (windowEmbD hn idx ⟨D - 1, by omega⟩)
        (windowEmbD hn idx ⟨D - 2, by omega⟩)))
      (fun ρ => summandRD (by omega : 2 ≤ D) hn pat idx ρ)
    exact h
  have hneg : (∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
        summandRD (by omega : 2 ≤ D) hn pat idx ρ) =
      ∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
        summandRD (by omega : 2 ≤ D) hn pat idx
          (ρ * Equiv.swap (windowEmbD hn idx ⟨D - 1, by omega⟩)
            (windowEmbD hn idx ⟨D - 2, by omega⟩)) := by
    rw [hcomp]
  rw [Finset.sum_congr rfl (fun ρ _ => summandRD_swap hD4 hn pat idx h2 h3 ρ)] at hneg
  have hneg2 : (∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
        summandRD (by omega : 2 ≤ D) hn pat idx ρ) =
      -(∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
        summandRD (by omega : 2 ≤ D) hn pat idx ρ) := by
    conv_lhs => rw [hneg]
    exact Finset.sum_neg_distrib _
  have h2' : (2 : ℚ) * (∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
      summandRD (by omega : 2 ≤ D) hn pat idx ρ) = 0 := by linarith [hneg2]
  have : (∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
      summandRD (by omega : 2 ≤ D) hn pat idx ρ) = 0 := by linarith
  exact this

/-- `tailCoeffD_eq_zero_of_not_use` (`D` version of `tailCoeff_eq_zero`):
if `idx` uses neither of the last two window positions, the coefficient
vanishes (the `S_r` swap negates `phiDR`). -/
theorem tailCoeffD_eq_zero_of_not_use {n k D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n)
    (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n) (h : StrictMono idx)
    (h2 : ¬ UsesTailD D idx (D - 2)) (h3 : ¬ UsesTailD D idx (D - 1)) :
    tailCoeffD hD (by omega) hn pat idx = 0 := by
  rw [tailCoeffD_eq_div_sum hD hD4 hn pat idx]
  have hh2 : ∀ a : Fin k, posOfIdxD hn idx a ≠ posTailD hn idx (D - 2) (by omega) :=
    fun a => posOfIdxD_ne_posTailD hn idx (D - 2) (by omega) h2 a
  have hh3 : ∀ a : Fin k, posOfIdxD hn idx a ≠ posTailD hn idx (D - 1) (by omega) :=
    fun a => posOfIdxD_ne_posTailD hn idx (D - 1) (by omega) h3 a
  rw [sum_summandRD_eq_zero_of_not_use hD4 hn pat idx hh2 hh3]
  simp

/-- `phiD` takes only values `±1`. -/
theorem phiD_eq_one_or_neg_one {n D : ℕ} (hD : Even D) (hD2 : 2 ≤ D) (hn : D ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    phiD hD hD2 hn σ = 1 ∨ phiD hD hD2 hn σ = -1 := by
  unfold phiD
  rcases Nat.even_or_odd ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
    (lehmerCodeOf σ ⟨n - D, by omega⟩).1) with h | h
  · left
    obtain ⟨t, ht⟩ := h
    have h2 : ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
        (lehmerCodeOf σ ⟨n - D, by omega⟩).1) = 2 * t := by omega
    rw [h2, pow_mul]
    simp
  · right
    obtain ⟨t, ht⟩ := h
    have h2 : ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
        (lehmerCodeOf σ ⟨n - D, by omega⟩).1) = 2 * t + 1 := by omega
    rw [h2, pow_add, pow_mul]
    simp

/-- `|tailCoeffD| ≤ 1 / k!`: the numerator is a sum of `±1` over the
`r! / k!` matching permutations of `S_r`. -/
theorem abs_tailCoeffD_le {n k D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n)
    (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n) (h : StrictMono idx) :
    |tailCoeffD hD (by omega) hn pat idx| ≤ 1 / (k.factorial : ℚ) := by
  classical
  rw [tailCoeffD_eq_div_sum hD hD4 hn pat idx]
  have hrpos : (0 : ℚ) < ((tailCardD hn idx).factorial : ℚ) := by
    have hpos : 0 < (tailCardD hn idx).factorial := Nat.factorial_pos _
    exact_mod_cast hpos
  have hcard : ((Finset.univ.filter (fun ρ => MatchesR pat ρ (posOfIdxD hn idx))).card : ℚ) =
      ((tailCardD hn idx).factorial : ℚ) / (k.factorial : ℚ) :=
    card_matchesR_rat pat (posOfIdxD hn idx) (posOfIdxD_injective hn idx h)
  have hbound : |(∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
        summandRD (by omega : 2 ≤ D) hn pat idx ρ)| ≤
      ((Finset.univ.filter (fun ρ => MatchesR pat ρ (posOfIdxD hn idx))).card : ℚ) := by
    calc |(∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
          summandRD (by omega : 2 ≤ D) hn pat idx ρ)|
        ≤ ∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
          |summandRD (by omega : 2 ≤ D) hn pat idx ρ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
          (if MatchesR pat ρ (posOfIdxD hn idx) then (1 : ℚ) else 0) := by
          apply Finset.sum_congr rfl
          intro ρ _
          unfold summandRD
          by_cases hm : MatchesR pat ρ (posOfIdxD hn idx)
          · rw [if_pos hm, if_pos hm]
            rcases phiDR_eq_one_or_neg_one (by omega : 2 ≤ D) (windowEmbD hn idx) ρ with hh | hh <;> rw [hh] <;> norm_num
          · rw [if_neg hm, if_neg hm]
            norm_num
      _ = ((Finset.univ.filter (fun ρ => MatchesR pat ρ (posOfIdxD hn idx))).card : ℚ) :=
          (Finset.natCast_card_filter _ _).symm
  rw [hcard] at hbound
  have habs : |(∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
        summandRD (by omega : 2 ≤ D) hn pat idx ρ) /
      ((tailCardD hn idx).factorial : ℚ)| =
      |(∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
        summandRD (by omega : 2 ≤ D) hn pat idx ρ)| /
        ((tailCardD hn idx).factorial : ℚ) := by
    rw [abs_div, abs_of_pos hrpos]
  rw [habs]
  have hle2 : |(∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
        summandRD (by omega : 2 ≤ D) hn pat idx ρ)| /
        ((tailCardD hn idx).factorial : ℚ) ≤
      (((tailCardD hn idx).factorial : ℚ) / (k.factorial : ℚ)) /
        ((tailCardD hn idx).factorial : ℚ) :=
    div_le_div_of_nonneg_right hbound hrpos.le
  have heq : (((tailCardD hn idx).factorial : ℚ) / (k.factorial : ℚ)) /
      ((tailCardD hn idx).factorial : ℚ) = 1 / (k.factorial : ℚ) := by
    have hrne : ((tailCardD hn idx).factorial : ℚ) ≠ 0 := hrpos.ne'
    rw [div_div, mul_comm ((k.factorial : ℚ)) (((tailCardD hn idx).factorial : ℚ)),
      ← div_div, div_self hrne]
  rw [heq] at hle2
  exact hle2

end LehmerHomomesy
