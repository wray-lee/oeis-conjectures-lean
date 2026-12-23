import Proofs.LehmerDen_Poly
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Comparison of coefficients

The background identity does not depend on the order of the cells. Since the lengths of the cells
are arbitrary positive rational numbers with sum one, the coefficients agree.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {k : ℕ}

/-- The exponent vector of a placement. -/
noncomputable def mon (f : Fin k → Pl k) : Fin k ⊕ Fin k →₀ ℕ :=
  ∑ u, Sum.elim (fun x => Finsupp.single x 1) (fun _ => 0) (f u)

lemma eval_mon (f : Fin k → Pl k) (l : Fin k ⊕ Fin k → ℝ) (v : ℂ) :
    MvPolynomial.eval (fun x => (l x : ℂ)) (MvPolynomial.monomial (mon f) v) =
      v * ∏ u, (lenP l (f u) : ℂ) := by
  have h : MvPolynomial.monomial (mon f) v = MvPolynomial.C v *
      ∏ u, Sum.elim (fun x => MvPolynomial.X x) (fun _ => 1) (f u) := by
    unfold mon
    rw [MvPolynomial.monomial_sum_index]
    congr 1
    refine prod_congr rfl fun u _ => ?_
    rcases f u with x | i
    · rfl
    · simp
  rw [h, map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  refine prod_congr rfl fun u _ => ?_
  rcases f u with x | i
  · simp [lenP]
  · simp [lenP]

/-- A level with free labels. -/
lemma exists_lvl (k : ℕ) {yq : ℚ} (h0 : 0 < yq) (h1 : yq < 1) :
    ∃ z : ℕ → ℝ, Lvl z (k + 2) yq k (k + 1) := by
  have h0' : (0 : ℝ) < yq := by exact_mod_cast h0
  have h1' : (yq : ℝ) < 1 := by exact_mod_cast h1
  have hk : (0 : ℝ) < k + 1 := by positivity
  let z : ℕ → ℝ := fun i => if i < k then yq * ((i + 1) / (k + 1)) else yq
  have hz : ∀ i, i < k → 0 < z i ∧ z i < yq := fun i hi => by
    simp only [z, if_pos hi]
    have h2 : ((i : ℝ) + 1) / (k + 1) < 1 := by
      rw [div_lt_one hk]; exact_mod_cast Nat.succ_lt_succ hi
    exact ⟨by positivity, by nlinarith⟩
  have hz' : ∀ i, ¬ i < k → z i = yq := fun i hi => if_neg hi
  refine ⟨z, h0, h1, by omega, by omega, by omega, hz' _ (by omega), hz' _ (by omega), ?_, ?_, ?_⟩
  · intro i _
    by_cases hi : i < k
    · exact (hz i hi).1
    · rw [hz' i hi]; exact h0'
  · intro i _
    by_cases hi : i < k
    · exact (hz i hi).2.trans h1'
    · rw [hz' i hi]; exact h1'
  · intro i hi' j hj' h
    by_cases hi : i < k <;> by_cases hj : j < k
    · left
      simp only [z, if_pos hi, if_pos hj] at h
      have := mul_left_cancel₀ h0'.ne' h
      rw [div_left_inj' hk.ne', add_left_inj] at this
      exact_mod_cast this
    · rw [hz' j hj] at h; exact absurd h (hz i hi).2.ne
    · rw [hz' i hi] at h; exact absurd h.symm (hz j hj).2.ne
    · exact Or.inr ⟨hz' i hi, by omega, by omega⟩

/-- The lengths scale by the number of cells in a placement. -/
lemma cf_scale (P : Lay k) (c : Equiv.Perm (Fin k) → ℂ) {p q : Fin k} (hpq : p ≠ q)
    (f : Fin k → Pl k) (l : Fin k ⊕ Fin k → ℝ) (r : ℝ) :
    P.cf c p q f * ∏ u, (lenP (fun x => r * l x) (f u) : ℂ) =
      (r : ℂ) ^ (univ \ {p, q} : Finset (Fin k)).card * (P.cf c p q f * ∏ u, (lenP l (f u) : ℂ)) := by
  by_cases h0 : ∏ u, (sgn p q u (f u) : ℂ) = 0
  · simp [Lay.cf, h0]
  obtain ⟨h1, h2, h3⟩ := sgn_ne hpq h0
  have hq : ∀ l : Fin k ⊕ Fin k → ℝ, (lenP l (f q) : ℂ) = 1 := fun l => by
    rcases h2 with h2 | h2 <;> rw [h2] <;> simp [lenP]
  have hp : ∀ l : Fin k ⊕ Fin k → ℝ, (lenP l (f p) : ℂ) = 1 := fun l => by rw [h1]; simp [lenP]
  rw [prod_two hpq, prod_two hpq fun u => (lenP l (f u) : ℂ), hp, hq, hp, hq]
  have e : ∏ u ∈ univ \ {p, q}, (lenP (fun x => r * l x) (f u) : ℂ) =
      ∏ u ∈ univ \ {p, q}, ((r : ℂ) * (lenP l (f u) : ℂ)) := by
    refine prod_congr rfl fun u hu => ?_
    simp only [Finset.mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hu
    obtain ⟨x, hx⟩ := h3 u hu.1 hu.2
    rw [hx]; simp [lenP]
  rw [e, prod_mul_distrib, prod_const]
  ring

/-- The polynomial of a layout. -/
noncomputable def Lay.pol (P : Lay k) (c : Equiv.Perm (Fin k) → ℂ) :
    MvPolynomial (Fin k ⊕ Fin k) ℂ :=
  ∑ q, ∑ p ∈ univ \ {q}, ∑ f : Fin k → Pl k, MvPolynomial.monomial (mon f) (P.cf c p q f)

lemma eval_pol (P : Lay k) (c : Equiv.Perm (Fin k) → ℂ) (l : Fin k ⊕ Fin k → ℝ) :
    MvPolynomial.eval (fun x => (l x : ℂ)) (P.pol c) =
      ∑ q, ∑ p ∈ univ \ {q}, ∑ f : Fin k → Pl k, P.cf c p q f * ∏ u, (lenP l (f u) : ℂ) := by
  unfold Lay.pol
  simp only [map_sum, eval_mon]

lemma eval_pol_scale (P : Lay k) (c : Equiv.Perm (Fin k) → ℂ) (l : Fin k ⊕ Fin k → ℝ) (r : ℝ) :
    MvPolynomial.eval (fun x => ((r * l x : ℝ) : ℂ)) (P.pol c) =
      (r : ℂ) ^ (k - 2) * MvPolynomial.eval (fun x => (l x : ℂ)) (P.pol c) := by
  rw [eval_pol P c fun x => r * l x, eval_pol, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hpq : p ≠ q := by simpa using hp
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [cf_scale P c hpq]
  have : (univ \ {p, q} : Finset (Fin k)).card = k - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_pair hpq, card_univ, Fintype.card_fin]
  rw [this]

/-- The polynomial does not depend on the order of the cells. -/
theorem pol_eq {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) (P P' : Lay k) (h1 : P.rw = P'.rw)
    (h3 : P.s = P'.s) : P.pol c = P'.pol c := by
  have hinf : (Set.range fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ)).Infinite :=
    Set.infinite_range_of_injective fun n m h => by
      have h' : (n : ℝ) + 1 = m + 1 := Complex.ofReal_injective h
      exact_mod_cast add_right_cancel h'
  refine MvPolynomial.funext_set (fun _ => Set.range fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ))
    (fun _ => hinf) fun x hx => ?_
  choose n hn using fun i => hx i (Set.mem_univ i)
  let Q : ℚ := ∑ i, ((n i : ℚ) + 1)
  have hQ : 0 < Q := sum_pos (fun i _ => by positivity) ⟨Sum.inl P.s, mem_univ _⟩
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  let l : Fin k ⊕ Fin k → ℝ := fun i => ((((n i : ℚ) + 1) / Q : ℚ) : ℝ)
  let yq : ℚ := ∑ j, ((n (Sum.inr j) : ℚ) + 1) / Q
  have hl : Lens l yq := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have : (0 : ℚ) < ((n i : ℚ) + 1) / Q := by positivity
      simp only [l]
      exact Rat.cast_pos.mpr this
    · have : ∑ i, ((n i : ℚ) + 1) / Q = 1 := by rw [← sum_div]; exact div_self hQ.ne'
      simp only [l]
      exact_mod_cast this
    · simp only [l, yq]; push_cast; rfl
  have hy0 : 0 < yq := by exact_mod_cast hl.ypos P
  have hy1 : yq < 1 := by
    have h2 : (∑ j, l (Sum.inl j)) + yq = 1 := by
      rw [← hl.sum, Fintype.sum_sum_type, hl.lev]
    have h4 : 0 < ∑ j, l (Sum.inl j) := sum_pos (fun j _ => hl.pos _) ⟨P.s, mem_univ _⟩
    have : (yq : ℝ) < 1 := by linarith
    exact_mod_cast this
  obtain ⟨z, hz⟩ := exists_lvl k hy0 hy1
  have key : ∀ R : Lay k, NO c z (k + 2) yq k (k + 1) (R.den l yq R.s) (fun _ => none) =
      (k.factorial : ℂ) * MvPolynomial.eval (fun x => (l x : ℂ)) (R.pol c) := fun R => by
    rw [eval_pol]
    exact bg_poly R hc (lbl := fun i => (i : ℕ)) Fin.val_injective (fun i => by omega)
      (fun i => by omega) (fun i => by omega) hz hl
  have hden : P.den l yq P.s = P'.den l yq P'.s := by
    unfold Lay.den Lay.W; rw [h1, h3]
  have h4 := key P
  rw [hden, key P'] at h4
  have h5 := mul_left_cancel₀ (by exact_mod_cast k.factorial_ne_zero) h4
  have hxl : x = fun i => ((((Q : ℚ) : ℝ) * l i : ℝ) : ℂ) := by
    funext i
    rw [← hn i]
    simp only [l]
    push_cast
    have : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    field_simp
  rw [hxl, eval_pol_scale, eval_pol_scale, h5]

/-- The coefficients agree. -/
theorem coef_eq {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) (P P' : Lay k) (h1 : P.rw = P'.rw)
    (h3 : P.s = P'.s) (m : Fin k ⊕ Fin k →₀ ℕ) :
    ∑ q, ∑ p ∈ univ \ {q}, ∑ f : Fin k → Pl k, (if mon f = m then P.cf c p q f else 0) =
      ∑ q, ∑ p ∈ univ \ {q}, ∑ f : Fin k → Pl k, if mon f = m then P'.cf c p q f else 0 := by
  have h := congrArg (fun p => p.coeff m) (pol_eq hc P P' h1 h3)
  unfold Lay.pol at h
  simpa only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] using h

end LehmerLim
