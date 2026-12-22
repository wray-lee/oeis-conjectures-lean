import Proofs.LehmerChar_RootBound

/-!
The integer equation behind the root bound. If a single vincular pattern of length `k ≥ 4` whose
mask is not `1…101` is homomesic in `S_n` and `m = n - k ≥ 1`, then `m` solves an explicit equation
of degree at most two. Its constant term is `± (k + 1) * (k + 2)` up to a block factor, and its
linear coefficient is a multiple of `k + 2`.
-/

namespace LehmerHomomesy

/-- For `|S| ≥ 3` the integer `coeffInt pat S` is a multiple of `k + 2`. -/
lemma coeffInt_eq_mul {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) (S : Finset ℕ)
    (hS4 : ∀ t ∈ S, t < 4) (hS3 : 3 ≤ S.card) :
    ∃ t : ℤ, coeffInt pat S = ((k : ℤ) + 2) * t ∧ |t| ≤ (k : ℤ) + 1 := by
  classical
  have hcard4 : S.card ≤ 4 := by
    have hsub : S ⊆ Finset.range 4 := fun t ht => Finset.mem_range.mpr (hS4 t ht)
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_range] at hcard
  obtain ⟨idx0, hmono0, hpat0⟩ :=
    exists_idx_pattern_ref (k := k) S hS4 (by omega) (by omega : 0 < S.card)
  have htail : tailCoeff (show 4 ≤ k + 4 by omega) pat idx0 = patCoeff pat S :=
    tailCoeff_eq_patCoeff (show 4 ≤ k + 4 by omega) pat S hS4 (by omega) (by omega) idx0 hmono0 hpat0
  have hrform : tailCard (show 4 ≤ k + 4 by omega) idx0 = k + 4 - S.card := by
    rw [tailCard_eq_add _ _ hmono0]
    congr 1
    apply Finset.card_bij (fun t _ => t)
    · intro t ht
      have ht4 : t < 4 := lt_four_of_mem_usedTail idx0 t ht
      rw [mem_usedTail idx0 t ht4] at ht
      exact (hpat0 t ht4).mp ht
    · intro t₁ _ t₂ _ h
      exact h
    · intro t ht
      have ht4 : t < 4 := hS4 t ht
      exact ⟨t, (mem_usedTail idx0 t ht4).mpr ((hpat0 t ht4).mpr ht), rfl⟩
  have hdvd : (tailCard (show 4 ≤ k + 4 by omega) idx0).factorial ∣ (k + 1).factorial :=
    Nat.factorial_dvd_factorial (by omega)
  obtain ⟨c, hc⟩ := hdvd
  have hsum : (∑ ρ : Equiv.Perm (Fin (tailCard (show 4 ≤ k + 4 by omega) idx0)),
        summandR (show 4 ≤ k + 4 by omega) pat idx0 ρ) =
      (matchSum pat (posOfIdx (show 4 ≤ k + 4 by omega) idx0)
        (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)) : ℚ) := by
    rw [matchSum_cast]
    apply Finset.sum_congr rfl
    intro ρ _
    unfold summandR
    split_ifs <;> simp_all
  have hval := tailCoeff_eq_div_sum (show 4 ≤ k + 4 by omega) pat idx0
  rw [htail, hsum] at hval
  have hscaled := scaled_coeffInt hk pat S hS4 (by omega)
  generalize matchSum pat (posOfIdx (show 4 ≤ k + 4 by omega) idx0)
        (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)) = M at hval
  have hr0 : ((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  generalize (tailCard (show 4 ≤ k + 4 by omega) idx0).factorial = R at hval hr0 hc
  have hcq : ((k : ℚ) + 1) * (k.factorial : ℚ) = (R : ℚ) * c := by
    rw [Nat.factorial_succ] at hc
    exact_mod_cast hc
  have heq : (coeffInt pat S : ℚ) = ((k : ℚ) + 2) * ((c : ℚ) * M) := by
    have hD : (scaleD k : ℚ) = ((k : ℚ) + 1) * ((k : ℚ) + 2) := by unfold scaleD; push_cast; ring
    rw [← hscaled, hD, hval]
    rw [show (k.factorial : ℚ) * (((k : ℚ) + 1) * ((k : ℚ) + 2)) * ((M : ℚ) / R) =
      ((k : ℚ) + 2) * M * (((k : ℚ) + 1) * k.factorial) / R by ring, hcq]
    field_simp
  have heqz : coeffInt pat S = ((k : ℤ) + 2) * ((c : ℤ) * M) := by exact_mod_cast heq
  refine ⟨(c : ℤ) * M, heqz, ?_⟩
  have hle := abs_coeffInt_le hk pat S hS4 (by omega)
  have hDz : (scaleD k : ℤ) = ((k : ℤ) + 2) * ((k : ℤ) + 1) := by unfold scaleD; push_cast; ring
  have hk2 : (0 : ℤ) < (k : ℤ) + 2 := by omega
  rw [heqz, abs_mul, abs_of_pos hk2, hDz] at hle
  exact le_of_mul_le_mul_left hle hk2

/-- The coefficient of the full tail class is `± (k + 1) * (k + 2)`. -/
lemma coeffInt_full_eq {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ coeffInt pat {0, 1, 2, 3} = s * (((k : ℤ) + 1) * ((k : ℤ) + 2)) := by
  have h := scaled_coeffInt hk pat {0, 1, 2, 3} (by decide) (by decide)
  have hF : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hD : (scaleD k : ℚ) = ((k : ℚ) + 1) * ((k : ℚ) + 2) := by unfold scaleD; push_cast; ring
  have ha := abs_patCoeff_full hk pat
  have hpos : (0 : ℚ) ≤ 1 / (k.factorial : ℚ) := by positivity
  rcases (abs_eq hpos).mp ha with h1 | h1
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [h1, hD] at h
    have h2 : (coeffInt pat {0, 1, 2, 3} : ℚ) = 1 * (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
      rw [← h]; field_simp
    exact_mod_cast h2
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [h1, hD] at h
    have h2 : (coeffInt pat {0, 1, 2, 3} : ℚ) = -1 * (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
      rw [← h]; field_simp
    exact_mod_cast h2

/-- The quadratic shape: `b` blocks before the gap, `y` the last mask bit. -/
def QuadShape {k : ℕ} (pat : Equiv.Perm (Fin k)) (m B : ℕ) : Prop :=
  ∃ b y : ℕ, ∃ s t : ℤ, 2 ≤ b ∧ b + 2 ≤ k ∧ y ≤ 1 ∧ B + y = b + 2 ∧ (s = 1 ∨ s = -1) ∧
    |t| ≤ (2 + (y : ℤ)) * ((k : ℤ) + 1) ∧
    (b : ℤ) * ((b : ℤ) - 1) * (s * (((k : ℤ) + 1) * ((k : ℤ) + 2))) +
      (b : ℤ) * (((k : ℤ) + 2) * t) * (m : ℤ) +
      (coeffInt pat {2, 3} + y * coeffInt pat {1, 2}) * ((m : ℤ) * ((m : ℤ) - 1)) = 0

/-- The affine shape. -/
def LinShape (k m B : ℕ) : Prop :=
  ∃ b y : ℕ, ∃ s t : ℤ, 1 ≤ b ∧ b + 3 ≤ k ∧ y ≤ 1 ∧ B + y = b + 2 ∧ (s = 1 ∨ s = -1) ∧
    (b : ℤ) * (s * ((k : ℤ) + 1)) + t * (m : ℤ) = 0

/-- The equation forced by homomesy for `n > k`. -/
theorem root_equation {n k : ℕ} (hk : 4 ≤ k) (hn : k + 1 ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧ adj ⟨k - 3, by omega⟩ = false ∧
      adj ⟨k - 2, by omega⟩ = true))
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    QuadShape pat (n - k) (blocksBefore (maskOf adj) k) ∨
    LinShape k (n - k) (blocksBefore (maskOf adj) k) ∨
    (blocksBefore (maskOf adj) k = 3 ∧ n - k ≤ 2 * ((k + 1) * (k + 2)) + 1) := by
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
          by omega, hs, ?_⟩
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
          by omega, hs, ?_⟩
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
      refine ⟨by omega, ?_⟩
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
          refine ⟨blocksBefore (maskOf adj) (k - 2), 1, s, s * ((k : ℤ) + 1) + t2 + t4, hb,
            by omega, le_rfl, by omega, hs, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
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
          refine ⟨blocksBefore (maskOf adj) (k - 2), 1, s, t3 + t2 + t4, hb,
            by omega, le_rfl, by omega, hs, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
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
          refine ⟨blocksBefore (maskOf adj) (k - 2), 0, s, s * ((k : ℤ) + 1) + t2, hb,
            by omega, by omega, by omega, hs, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · push_cast
            linear_combination h
        | false =>
          rw [sum_eq_x_false_w_false (by omega) hk hkn pat adj hx hw hb] at hz
          simp only [hyf, mul_zero, add_zero] at hz
          have h := eq_quad hb (q := patCoeff pat {1, 2, 3} + patCoeff pat {0, 2, 3})
            (T := coeffInt pat {1, 2, 3} + coeffInt pat {0, 2, 3}) f1
            (by rw [mul_add, f3, f2]; push_cast; ring) f5 (by linear_combination hz)
          rw [c0, e2, e3] at h
          refine ⟨blocksBefore (maskOf adj) (k - 2), 0, s, t3 + t2, hb,
            by omega, by omega, by omega, hs, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · push_cast
            linear_combination h

end LehmerHomomesy
