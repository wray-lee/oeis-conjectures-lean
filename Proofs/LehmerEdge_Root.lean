import Proofs.LehmerChar_Parity

/-!
The equation forced by homomesy, with the last mask bit recorded.

The proof is that of `root_equation_even`; the conclusion also states that the
parameter `y` is the last bit of the adjacency mask.
-/

namespace LehmerHomomesy

open Finset

theorem root_equation_y {n k : ℕ} (hk : 4 ≤ k) (hn : k + 1 ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧ adj ⟨k - 3, by omega⟩ = false ∧
      adj ⟨k - 2, by omega⟩ = true))
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    (∃ b y : ℕ, ∃ s t q : ℤ, 2 ≤ b ∧ b + 2 ≤ k ∧ y ≤ 1 ∧ (y = 1 ↔ adj ⟨k - 2, by omega⟩ = true) ∧
      blocksBefore (maskOf adj) k + y = b + 2 ∧ (s = 1 ∨ s = -1) ∧
      |t| ≤ (2 + (y : ℤ)) * ((k : ℤ) + 1) ∧ Even q ∧
      (b : ℤ) * ((b : ℤ) - 1) * (s * (((k : ℤ) + 1) * ((k : ℤ) + 2))) +
        (b : ℤ) * (((k : ℤ) + 2) * t) * ((n - k : ℕ) : ℤ) +
        q * (((n - k : ℕ) : ℤ) * (((n - k : ℕ) : ℤ) - 1)) = 0) ∨
    (∃ b y : ℕ, ∃ s t : ℤ, 1 ≤ b ∧ b + 3 ≤ k ∧ y ≤ 1 ∧ (y = 1 ↔ adj ⟨k - 2, by omega⟩ = true) ∧
      blocksBefore (maskOf adj) k + y = b + 2 ∧ (s = 1 ∨ s = -1) ∧
      (b : ℤ) * (s * ((k : ℤ) + 1)) + t * ((n - k : ℕ) : ℤ) = 0) ∨
    (blocksBefore (maskOf adj) k = 3 ∧ adj ⟨k - 2, by omega⟩ = false ∧
      n - k ≤ 2 * ((k + 1) * (k + 2)) + 1) := by
  have hkn : k ≤ n := by omega
  have hm : 1 ≤ n - k := by omega
  have hz := sum_tailCoeff_eq_zero_of_homomesic (by omega : 4 ≤ n) pat adj hhom
  obtain ⟨s, hs, c0⟩ := coeffInt_full_eq hk pat
  obtain ⟨t2, e2, l2⟩ := coeffInt_eq_mul hk pat {0, 2, 3} (by decide) (by decide)
  obtain ⟨t3, e3, l3⟩ := coeffInt_eq_mul hk pat {1, 2, 3} (by decide) (by decide)
  obtain ⟨t4, e4, l4⟩ := coeffInt_eq_mul hk pat {0, 1, 2} (by decide) (by decide)
  have f1 := scaled_coeffInt hk pat {0, 1, 2, 3} (by decide) (by decide)
  have f2 := scaled_coeffInt hk pat {0, 2, 3} (by decide) (by decide)
  have f3 := scaled_coeffInt hk pat {1, 2, 3} (by decide) (by decide)
  have f4 := scaled_coeffInt hk pat {0, 1, 2} (by decide) (by decide)
  have f5 := scaled_coeffInt hk pat {2, 3} (by decide) (by decide)
  have f6 := scaled_coeffInt hk pat {1, 2} (by decide) (by decide)
  have ev23 : Even (coeffInt pat {2, 3}) :=
    coeffInt_two_even hk pat {2, 3} (by decide) (by decide)
  have ev12 : Even (coeffInt pat {1, 2}) :=
    coeffInt_two_even hk pat {1, 2} (by decide) (by decide)
  have hbs1 : blocksBefore (maskOf adj) (k - 2) = blocksBefore (maskOf adj) (k - 3) +
      (if adj ⟨k - 4, by omega⟩ = false then 1 else 0) := by
    have h := blocksBefore_succ (maskOf adj) (j := k - 3) (by omega)
    rw [show k - 3 + 1 = k - 2 by omega, show k - 3 - 1 = k - 4 by omega,
      maskOf_apply adj (by omega)] at h
    exact h
  have hbs2 : blocksBefore (maskOf adj) k = blocksBefore (maskOf adj) (k - 2) +
      (if adj ⟨k - 3, by omega⟩ = false then 1 else 0) +
      (if adj ⟨k - 2, by omega⟩ = false then 1 else 0) := by
    have h := blocksBefore_add_step (maskOf adj) (j := k - 2) (by omega)
    rw [show k - 2 + 2 = k by omega, show k - 2 - 1 = k - 3 by omega,
      maskOf_apply adj (by omega), maskOf_apply adj (by omega)] at h
    exact h
  have hbk := blocksBefore_le (m := maskOf adj) (j := k - 2) (by omega)
  have hbk' := blocksBefore_le (m := maskOf adj) (j := k - 3) (by omega)
  have hbp : 1 ≤ blocksBefore (maskOf adj) (k - 2) := blocksBefore_pos (by omega)
  have hbp' : 1 ≤ blocksBefore (maskOf adj) (k - 3) := blocksBefore_pos (by omega)
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> rfl
  have hst : |s * ((k : ℤ) + 1)| ≤ (k : ℤ) + 1 := by
    rw [abs_mul, hs1, one_mul, abs_of_nonneg (by omega)]
  obtain ⟨a1, a1'⟩ := abs_le.mp hst
  obtain ⟨a2, a2'⟩ := abs_le.mp l2
  obtain ⟨a3, a3'⟩ := abs_le.mp l3
  obtain ⟨a4, a4'⟩ := abs_le.mp l4
  have hk2 : ((k : ℤ) + 2) ≠ 0 := by omega
  cases hx : adj ⟨k - 3, by omega⟩ with
  | true =>
    cases hw : adj ⟨k - 4, by omega⟩ with
    | true =>
      exfalso
      by_cases hy : adj ⟨k - 2, by omega⟩ = true
      · refine endBlock4_single_not_homomesic hk hkn pat adj ?_ hhom
        intro i hi
        have hi1 : i.1 = k - 4 ∨ i.1 = k - 3 ∨ i.1 = k - 2 := by omega
        rcases hi1 with h | h | h
        · rw [show i = ⟨k - 4, by omega⟩ from Fin.ext h]; exact hw
        · rw [show i = ⟨k - 3, by omega⟩ from Fin.ext h]; exact hx
        · rw [show i = ⟨k - 2, by omega⟩ from Fin.ext h]; exact hy
      · rw [sum_eq_xw_true (by omega) hk hkn pat adj hx hw, if_neg hy, add_zero] at hz
        refine mul_ne_zero ?_ (patCoeff_full_ne_zero hk pat) hz
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
    | false =>
      right; left
      rw [sum_eq_x_true_w_false (by omega) hk hkn pat adj hx hw] at hz
      rw [hw] at hbs1
      rw [hx] at hbs2
      simp only [if_true, reduceCtorEq, if_false, add_zero] at hbs1 hbs2
      by_cases hy : adj ⟨k - 2, by omega⟩ = true
      · rw [hy] at hbs2
        simp only [reduceCtorEq, if_false, add_zero] at hbs2
        rw [if_pos hy, mul_one] at hz
        have h := eq_lin (T := coeffInt pat {1, 2, 3} + coeffInt pat {0, 1, 2})
          (q := patCoeff pat {1, 2, 3} + patCoeff pat {0, 1, 2}) hbp' f1
          (by rw [mul_add, f3, f4]; push_cast; ring) (by linear_combination hz)
        rw [c0, e3, e4] at h
        refine ⟨blocksBefore (maskOf adj) (k - 3), 1, s, t3 + t4, hbp', by omega, le_rfl,
          by simp [hy], by omega, hs, ?_⟩
        have h2 : ((k : ℤ) + 2) * ((blocksBefore (maskOf adj) (k - 3) : ℤ) * (s * ((k : ℤ) + 1)) +
            (t3 + t4) * ((n - k : ℕ) : ℤ)) = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left hk2
      · have hyf := Bool.eq_false_of_not_eq_true hy
        rw [hyf] at hbs2
        simp only [if_true] at hbs2
        rw [if_neg hy, mul_zero, mul_zero, add_zero] at hz
        have h := eq_lin hbp' f1 f3 hz
        rw [c0, e3] at h
        refine ⟨blocksBefore (maskOf adj) (k - 3), 0, s, t3, hbp', by omega, by omega,
          by simp [hyf], by omega, hs, ?_⟩
        have h2 : ((k : ℤ) + 2) * ((blocksBefore (maskOf adj) (k - 3) : ℤ) * (s * ((k : ℤ) + 1)) +
            t3 * ((n - k : ℕ) : ℤ)) = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left hk2
  | false =>
    rw [hx] at hbs2
    simp only [if_true] at hbs2
    by_cases hb1 : blocksBefore (maskOf adj) (k - 2) = 1
    · right; right
      have hall := adj_true_of_blocks_one hk adj hb1
      have hy : adj ⟨k - 2, by omega⟩ = false := by
        by_contra hne
        rw [Bool.not_eq_false] at hne
        exact hadj ⟨hall, hx, hne⟩
      have h := root_bound_b1 hk hkn pat adj hx (hall ⟨k - 4, by omega⟩ (by simp only; omega)) hy
        hb1 hhom
      rw [hy] at hbs2
      simp only [if_true] at hbs2
      refine ⟨by omega, hy, ?_⟩
      unfold scaleD at h
      exact_mod_cast h
    · left
      have hb : 2 ≤ blocksBefore (maskOf adj) (k - 2) := by omega
      have hpas : ((n - k + blocksBefore (maskOf adj) (k - 2) - 1).choose
          (blocksBefore (maskOf adj) (k - 2) - 1) : ℚ) =
          ((n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose
            (blocksBefore (maskOf adj) (k - 2) - 2) : ℚ) +
          ((n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose
            (blocksBefore (maskOf adj) (k - 2) - 1) : ℚ) := by
        generalize blocksBefore (maskOf adj) (k - 2) = b at hb
        obtain ⟨t, rfl⟩ : ∃ t, b = t + 2 := ⟨b - 2, by omega⟩
        rw [show n - k + (t + 2) - 1 = (n - k + t) + 1 by omega,
          show n - k + (t + 2) - 2 = n - k + t by omega, show t + 2 - 1 = t + 1 by omega,
          show t + 2 - 2 = t by omega]
        exact_mod_cast Nat.choose_succ_succ (n - k + t) t
      cases hy : adj ⟨k - 2, by omega⟩ with
      | true =>
        have hyt : (if adj ⟨k - 2, by omega⟩ = true then (1 : ℚ) else 0) = 1 := if_pos hy
        rw [hy] at hbs2
        simp only [reduceCtorEq, if_false, add_zero] at hbs2
        cases hw : adj ⟨k - 4, by omega⟩ with
        | true =>
          rw [sum_eq_x_false_w_true (by omega) hk hkn pat adj hx hw hb, hpas, if_pos hm] at hz
          simp only [hyt, mul_one] at hz
          have h := eq_quad hb
            (q := patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3} + patCoeff pat {0, 1, 2})
            (r := patCoeff pat {2, 3} + patCoeff pat {1, 2})
            (T := coeffInt pat {0, 1, 2, 3} + coeffInt pat {0, 2, 3} + coeffInt pat {0, 1, 2})
            (Q := coeffInt pat {2, 3} + coeffInt pat {1, 2}) f1
            (by rw [mul_add, mul_add, f1, f2, f4]; push_cast; ring)
            (by rw [mul_add, f5, f6]; push_cast; ring) (by linear_combination hz)
          rw [c0, e2, e4] at h
          refine ⟨blocksBefore (maskOf adj) (k - 2), 1, s, s * ((k : ℤ) + 1) + t2 + t4, coeffInt pat {2, 3} + ((1 : ℕ) : ℤ) * coeffInt pat {1, 2}, hb,
            by omega, le_rfl, by simp, by omega, hs, ?_, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hq1 : (coeffInt pat {2, 3} + ((1 : ℕ) : ℤ) * coeffInt pat {1, 2}) =
                coeffInt pat {2, 3} + coeffInt pat {1, 2} := by simp
            rw [hq1]
            exact (ev23.add ev12)
          · push_cast
            linear_combination h
        | false =>
          rw [sum_eq_x_false_w_false (by omega) hk hkn pat adj hx hw hb] at hz
          simp only [hyt, mul_one] at hz
          have h := eq_quad hb
            (q := patCoeff pat {1, 2, 3} + patCoeff pat {0, 2, 3} + patCoeff pat {0, 1, 2})
            (r := patCoeff pat {2, 3} + patCoeff pat {1, 2})
            (T := coeffInt pat {1, 2, 3} + coeffInt pat {0, 2, 3} + coeffInt pat {0, 1, 2})
            (Q := coeffInt pat {2, 3} + coeffInt pat {1, 2}) f1
            (by rw [mul_add, mul_add, f3, f2, f4]; push_cast; ring)
            (by rw [mul_add, f5, f6]; push_cast; ring) (by linear_combination hz)
          rw [c0, e2, e3, e4] at h
          refine ⟨blocksBefore (maskOf adj) (k - 2), 1, s, t3 + t2 + t4, coeffInt pat {2, 3} + ((1 : ℕ) : ℤ) * coeffInt pat {1, 2}, hb,
            by omega, le_rfl, by simp, by omega, hs, ?_, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hq1 : (coeffInt pat {2, 3} + ((1 : ℕ) : ℤ) * coeffInt pat {1, 2}) =
                coeffInt pat {2, 3} + coeffInt pat {1, 2} := by simp
            rw [hq1]
            exact (ev23.add ev12)
          · push_cast
            linear_combination h
      | false =>
        have hyf : (if adj ⟨k - 2, by omega⟩ = true then (1 : ℚ) else 0) = 0 :=
          if_neg (by rw [hy]; decide)
        rw [hy] at hbs2
        simp only [if_true] at hbs2
        cases hw : adj ⟨k - 4, by omega⟩ with
        | true =>
          rw [sum_eq_x_false_w_true (by omega) hk hkn pat adj hx hw hb, hpas, if_pos hm] at hz
          simp only [hyf, mul_zero, add_zero] at hz
          have h := eq_quad hb (q := patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3})
            (T := coeffInt pat {0, 1, 2, 3} + coeffInt pat {0, 2, 3}) f1
            (by rw [mul_add, f1, f2]; push_cast; ring) f5 (by linear_combination hz)
          rw [c0, e2] at h
          refine ⟨blocksBefore (maskOf adj) (k - 2), 0, s, s * ((k : ℤ) + 1) + t2, coeffInt pat {2, 3} + ((0 : ℕ) : ℤ) * coeffInt pat {1, 2}, hb,
            by omega, by omega, by simp, by omega, hs, ?_, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hq0 : (coeffInt pat {2, 3} + ((0 : ℕ) : ℤ) * coeffInt pat {1, 2}) =
                coeffInt pat {2, 3} := by simp
            rw [hq0]
            exact ev23
          · push_cast
            linear_combination h
        | false =>
          rw [sum_eq_x_false_w_false (by omega) hk hkn pat adj hx hw hb] at hz
          simp only [hyf, mul_zero, add_zero] at hz
          have h := eq_quad hb (q := patCoeff pat {1, 2, 3} + patCoeff pat {0, 2, 3})
            (T := coeffInt pat {1, 2, 3} + coeffInt pat {0, 2, 3}) f1
            (by rw [mul_add, f3, f2]; push_cast; ring) f5 (by linear_combination hz)
          rw [c0, e2, e3] at h
          refine ⟨blocksBefore (maskOf adj) (k - 2), 0, s, t3 + t2, coeffInt pat {2, 3} + ((0 : ℕ) : ℤ) * coeffInt pat {1, 2}, hb,
            by omega, by omega, by simp, by omega, hs, ?_, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hq0 : (coeffInt pat {2, 3} + ((0 : ℕ) : ℤ) * coeffInt pat {1, 2}) =
                coeffInt pat {2, 3} := by simp
            rw [hq0]
            exact ev23
          · push_cast
            linear_combination h

end LehmerHomomesy
