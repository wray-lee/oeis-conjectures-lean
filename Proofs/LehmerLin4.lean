import Proofs.LehmerLin4_Data
import Proofs.LehmerDigitPattern

/-!
Linear combinations of classical patterns under Lehmer code rotation.

For every length `k` and every `n`, a combination `∑ c α · [α]` is homomesic if the coefficient
`c α` is a sum of functions of the single Lehmer digits of the pattern `α`.
For `k = 4` and `n ≥ 8` these are the only homomesic combinations.
-/

namespace LehmerLin4

open LehmerHomomesy Finset

/-! ### Sufficiency, for every length -/

/-- If the coefficient is a sum of functions of single Lehmer digits of the pattern, the
combination is homomesic. -/
theorem homomesic_of_digit_sum {n k : ℕ} (g : Fin k → ℕ → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ pat : Equiv.Perm (Fin k), (∑ j, g j (lehmerCodeOf pat j).1) * (occClassical pat σ : ℤ)) := by
  refine isHomomesicZ_congr (fun σ => ?_) (isHomomesicZ_sum (univ : Finset (Fin k))
    (fun j σ => ∑ v ∈ range k, g j v *
      ∑ pat ∈ univ.filter (fun pat : Equiv.Perm (Fin k) => (lehmerCodeOf pat j).1 = v),
        (occClassical pat σ : ℤ)) fun j _ => isHomomesicZ_sum _ _ fun v _ =>
          isHomomesicZ_smul (digit_pattern_sum_homomesic j v) (g j v))
  symm
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Equiv.Perm (Fin k))))]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range k)
    (g := fun pat : Equiv.Perm (Fin k) => (lehmerCodeOf pat j).1)
    (fun pat _ => mem_range.mpr (lt_of_lt_of_le (lehmerCodeOf pat j).2 (Nat.sub_le _ _)))]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun pat hp => ?_
  rw [(mem_filter.mp hp).2]

/-! ### Length-three counts through length-four counts -/

theorem patIdx4_mod {a b c d : ℕ} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    WitnessData.patIdx4 a b c d % 6 = WitnessData.patIdx3 b c d ∧
      WitnessData.patIdx4 a b c d < 24 := by
  unfold WitnessData.patIdx4 WitnessData.patIdx3
  split_ifs <;> omega

/-- The four counts obtained by moving the first letter, as one sum over an extra position. -/
theorem slots_occ {n : ℕ} (τ : Equiv.Perm (Fin n)) (q : Fin 24) :
    slots (fun r => (occClassical (pat4 r) τ : ℤ)) q =
      ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n,
        if (b < c ∧ c < d) ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧
          WitnessData.patIdx4 (τ a).1 (τ b).1 (τ c).1 (τ d).1 = q.1 then (1 : ℤ) else 0 := by
  have hstart : (∑ x : Fin (n + 1), ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      if (b < c ∧ c < d) ∧
        WitnessData.patIdx4 x.1 (x.succAbove (τ b)).1 (x.succAbove (τ c)).1
          (x.succAbove (τ d)).1 = q.1 then (1 : ℤ) else 0) =
      (∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n,
        if (b < c ∧ c < d) ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧
          WitnessData.patIdx4 (τ a).1 (τ b).1 (τ c).1 (τ d).1 = q.1 then (1 : ℤ) else 0) +
      occClassical (pat3 (del4 q)) τ := by
    rw [occClassical3_sum, ← Finset.sum_add_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    by_cases h : b < c ∧ c < d
    · simp only [h, true_and]
      exact sum_x_quad τ q (ne_of_lt h.1) (ne_of_lt (lt_trans h.1 h.2)) (ne_of_lt h.2)
    · simp only [h, false_and, ite_false, Finset.sum_const_zero, add_zero]
  have h := sum_insertFirst_occClassical4 q τ
  rw [Finset.sum_congr rfl fun x _ => (occClassical4_sum q (insertFirst x τ)).trans
    (quad_insertFirst τ q x), Finset.sum_add_distrib, hstart, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← occClassical4_sum] at h
  push_cast at h
  unfold slots
  linarith

/-- `n - 3` times a length-three count, as a combination of length-four counts. -/
theorem expand3 {n : ℕ} (τ : Equiv.Perm (Fin n)) (q : Fin 24) :
    ((n : ℤ) - 3) * occClassical (pat3 (del4 q)) τ =
      slots3 (fun r => (occClassical (pat4 r) τ : ℤ)) q := by
  have e : ∀ r : Fin 24, (if del4 r = del4 q then
      slots (fun r => (occClassical (pat4 r) τ : ℤ)) r else 0) =
      ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, if del4 r = del4 q ∧
        (b < c ∧ c < d) ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧
          WitnessData.patIdx4 (τ a).1 (τ b).1 (τ c).1 (τ d).1 = r.1 then (1 : ℤ) else 0 := by
    intro r
    rw [slots_occ]
    by_cases h : del4 r = del4 q
    · simp only [h, true_and, ite_true]
    · simp only [h, false_and, ite_false, sum_const_zero]
  unfold slots3
  rw [sum_congr rfl fun r _ => e r, occClassical3_sum, mul_sum, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  by_cases h : b < c ∧ c < d
  · have hbc := ne_of_lt h.1
    have hcd := ne_of_lt h.2
    have hbd := ne_of_lt (h.1.trans h.2)
    have hin : ∀ a : Fin n, (∑ r : Fin 24, if del4 r = del4 q ∧
        (b < c ∧ c < d) ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧
          WitnessData.patIdx4 (τ a).1 (τ b).1 (τ c).1 (τ d).1 = r.1 then (1 : ℤ) else 0) =
        if a ∈ ({b, c, d} : Finset (Fin n)) then 0 else
          if WitnessData.patIdx3 (τ b).1 (τ c).1 (τ d).1 = (del4 q).1 then 1 else 0 := by
      intro a
      obtain ⟨hm, hlt⟩ := patIdx4_mod (a := (τ a).1) (perm_val_ne τ hbc) (perm_val_ne τ hbd)
        (perm_val_ne τ hcd)
      by_cases ha : a ∈ ({b, c, d} : Finset (Fin n))
      · rw [ite_eq_left ha]
        refine sum_eq_zero fun r _ => ite_eq_right fun hh => ?_
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with ha | ha | ha
        · exact hh.2.2.1.1 ha
        · exact hh.2.2.1.2.1 ha
        · exact hh.2.2.1.2.2 ha
      · rw [ite_eq_right ha]
        simp only [mem_insert, mem_singleton, not_or] at ha
        rw [sum_eq_single (⟨_, hlt⟩ : Fin 24)]
        · refine if_congr ?_ rfl rfl
          constructor
          · intro hh
            rw [← hm]
            exact congrArg Fin.val hh.1
          · intro hh
            exact ⟨Fin.ext (hm.trans hh), h, ha, rfl⟩
        · intro r _ hr
          exact ite_eq_right fun hh => hr (Fin.ext hh.2.2.2.symm)
        · exact fun hh => absurd (mem_univ _) hh
    rw [sum_congr rfl fun a _ => hin a]
    have hcard : (({b, c, d} : Finset (Fin n)).card) = 3 := card_eq_three.mpr
      ⟨b, c, d, hbc, hbd, hcd, rfl⟩
    have hcomp := card_compl_add_card ({b, c, d} : Finset (Fin n))
    rw [hcard, Fintype.card_fin] at hcomp
    rw [← sum_compl_add_sum ({b, c, d} : Finset (Fin n)),
      sum_eq_zero (s := ({b, c, d} : Finset (Fin n))) (fun a ha => ite_eq_left ha), add_zero,
      sum_congr rfl (fun a ha => ite_eq_right (mem_compl.mp ha)), sum_const, nsmul_eq_mul]
    simp only [h, true_and]
    have hz : ((({b, c, d} : Finset (Fin n))ᶜ.card : ℕ) : ℤ) = (n : ℤ) - 3 := by
      have := congrArg (Nat.cast : ℕ → ℤ) hcomp
      push_cast at this
      linarith
    rw [hz]
  · simp only [h, false_and, and_false, ite_false, sum_const_zero, mul_zero]

/-! ### One-letter insertion as an operator on coefficient vectors -/

/-- The combination with coefficient vector `c`. -/
noncomputable def lin (c : Fin 24 → ℤ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ q, c q * (occClassical (pat4 q) σ : ℤ)

def step (n : ℤ) (u : Fin 24 → ℤ) (q : Fin 24) : ℤ :=
  (n - 3) * ((n + 1) * u q + slots u q) + slots3 u q

def delta (p : Fin 24) : Fin 24 → ℤ := fun r => if r = p then 1 else 0

theorem slots_linear (u : Fin 24 → ℤ) (q : Fin 24) :
    slots u q = ∑ p, u p * slots (delta p) q := by
  simp only [slots, delta, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true]

theorem step_linear (n : ℤ) (u : Fin 24 → ℤ) (q : Fin 24) :
    step n u q = ∑ p, u p * step n (delta p) q := by
  have h3 : slots3 u q = ∑ p, u p * slots3 (delta p) q := by
    unfold slots3
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    by_cases h : del4 r = del4 q
    · simp only [h, ite_true]
      exact slots_linear u r
    · simp only [h, ite_false, mul_zero, sum_const_zero]
  have h0 : u q = ∑ p, u p * delta p q := by
    simp only [delta, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  have e : ∀ p, u p * step n (delta p) q = (n - 3) * ((n + 1) * (u p * delta p q) +
      u p * slots (delta p) q) + u p * slots3 (delta p) q := fun p => by unfold step; ring
  rw [sum_congr rfl fun p _ => e p, sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum,
    ← h0, ← slots_linear, ← h3]
  rfl

/-- Transported coefficient vector. -/
def tr (n : ℤ) (c : Fin 24 → ℤ) (p : Fin 24) : ℤ := ∑ q, c q * step n (delta p) q

theorem pair_tr (n : ℤ) (c u : Fin 24 → ℤ) :
    ∑ p, tr n c p * u p = ∑ q, c q * step n u q := by
  unfold tr
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [step_linear n u q, mul_sum]
  exact sum_congr rfl fun p _ => by ring

theorem lin_insert {n : ℕ} (c : Fin 24 → ℤ) (τ : Equiv.Perm (Fin n)) :
    ((n : ℤ) - 3) * ∑ x : Fin (n + 1), lin c (insertFirst x τ) = lin (tr n c) τ := by
  unfold lin
  rw [pair_tr n c fun r => (occClassical (pat4 r) τ : ℤ), sum_comm, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sum, sum_insertFirst_occClassical4]
  unfold step
  rw [← expand3]
  unfold slots
  ring

/-- Homomesy on `S_{n+1}` passes to sums over the first Lehmer digit on `S_n`. -/
theorem homomesic_insert {n : ℕ} {f : Equiv.Perm (Fin (n + 1)) → ℤ} (hf : IsHomomesicZ f) :
    IsHomomesicZ (fun τ : Equiv.Perm (Fin n) => ∑ x : Fin (n + 1), f (insertFirst x τ)) := by
  rw [isHomomesicZ_iff_sum_eq]
  intro σ τ
  have h := homomesic_preimage_sum_eq (Nat.le_succ n) f hf σ τ
  have e := fun S => sum_projPreimage_succ (le_refl n) S f
  simp only [projPreimage_refl] at e
  rw [e, e, sum_orbitFinset_eq_sum_range, sum_orbitFinset_eq_sum_range] at h
  exact h

/-! ### The functionals vanish -/

theorem base8 {c : Fin 24 → ℤ} (h : IsHomomesicZ (lin c (n := 8))) (j : Fin 17) :
    ∑ q, c q * dd j q = 0 := by
  have hv : ∀ i, (∑ k ∈ range (orbitPeriod 8),
      lin c ((lehmerRot ^ k) ((lehmerEquiv 8).symm (code8 i)))) =
      ∑ q : Fin 24, c q * ((packed i / (2 ^ 22) ^ q.1 % 2 ^ 22 : ℕ) : ℤ) := by
    intro i
    unfold lin
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, ← orbit_count (code8 i) (orb8 i) q, (by decide : orbitPeriod 8 = 840), Nat.cast_sum]
  have hc : ∀ i, (∑ q : Fin 24, c q * ((packed i / (2 ^ 22) ^ q.1 % 2 ^ 22 : ℕ) : ℤ)) =
      ∑ q : Fin 24, c q * ((packed 0 / (2 ^ 22) ^ q.1 % 2 ^ 22 : ℕ) : ℤ) := fun i => by
    rw [← hv, ← hv]
    exact (isHomomesicZ_iff_sum_eq _).mp h _ _
  have hm : mu j * ∑ q, c q * dd j q = 0 := by
    calc mu j * ∑ q, c q * dd j q
        = ∑ q, c q * (mu j * dd j q) := by
          rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
      _ = ∑ q : Fin 24, ∑ i, lam j i *
            (c q * ((packed i / (2 ^ 22) ^ q.1 % 2 ^ 22 : ℕ) : ℤ)) := by
          refine sum_congr rfl fun q _ => ?_
          rw [dd_eq, mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ = 0 := by
          rw [sum_comm]
          simp only [← mul_sum, hc]
          rw [← sum_mul, lam_sum, zero_mul]
  exact (mul_eq_zero.mp hm).resolve_left (mu_ne j)

theorem step_dd (n : ℤ) (j : Fin 17) (q : Fin 24) :
    step n (dd j) q = ((n - 3) * (n + 1 + eb j) + el j) * dd j q + ∑ i, ee j i * dd i q := by
  unfold step
  rw [slots_dd, slots3_dd]
  ring

theorem vanish {n : ℕ} (hn : 8 ≤ n) : ∀ {c : Fin 24 → ℤ}, IsHomomesicZ (lin c (n := n)) →
    ∀ j, ∑ q, c q * dd j q = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact fun h => base8 h
  | succ n hn ih =>
    intro c h
    have h1 : IsHomomesicZ (lin (tr n c) (n := n)) :=
      isHomomesicZ_congr (fun τ => lin_insert c τ)
        (isHomomesicZ_smul (homomesic_insert h) ((n : ℤ) - 3))
    have h2 : ∀ j, (((n : ℤ) - 3) * (n + 1 + eb j) + el j) * (∑ q, c q * dd j q) +
        ∑ i, ee j i * ∑ q, c q * dd i q = 0 := by
      intro j
      have h3 := ih h1 j
      rw [pair_tr] at h3
      rw [← h3]
      simp only [step_dd, mul_add, sum_add_distrib, mul_sum]
      congr 1
      · exact sum_congr rfl fun q _ => by ring
      · rw [sum_comm]
        exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => by ring
    have hpos : ∀ j, ((n : ℤ) - 3) * (n + 1 + eb j) + el j ≠ 0 := by
      intro j
      have h4 := eb_nonneg j
      have h5 := el_nonneg j
      have h6 : (8 : ℤ) ≤ n := by exact_mod_cast hn
      have : 0 < ((n : ℤ) - 3) * (n + 1 + eb j) := mul_pos (by linarith) (by linarith)
      linarith
    have finish : ∀ j, (∑ i, ee j i * ∑ q, c q * dd i q) = 0 → ∑ q, c q * dd j q = 0 := by
      intro j hj
      have := h2 j
      rw [hj, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (hpos j)
    have low : ∀ j : Fin 17, j.1 < 15 → ∑ q, c q * dd j q = 0 := by
      intro j hj
      refine finish j (sum_eq_zero fun i _ => ?_)
      have : ee j i = 0 := by
        by_contra hne
        exact absurd (ee_support j i hne).2 (not_le.mpr hj)
      rw [this, zero_mul]
    intro j
    refine finish j (sum_eq_zero fun i _ => ?_)
    by_cases hne : ee j i = 0
    · rw [hne, zero_mul]
    · rw [low i (ee_support j i hne).1, mul_zero]

/-! ### The classification -/

theorem code_pat4 : ∀ q : Fin 24, (lehmerCodeOf (pat4 q) 0).1 = q.1 / 6 ∧
    (lehmerCodeOf (pat4 q) 1).1 = q.1 % 6 / 2 ∧ (lehmerCodeOf (pat4 q) 2).1 = q.1 % 2 ∧
      (lehmerCodeOf (pat4 q) 3).1 = 0 := by decide +kernel

theorem coeff_eq {c : Fin 24 → ℤ} (h : ∀ j, ∑ q, c q * dd j q = 0) (q : Fin 24) :
    c q = c ⟨6 * (q.1 / 6), by omega⟩ + c ⟨2 * (q.1 % 6 / 2), by omega⟩ + c ⟨q.1 % 2, by omega⟩ -
      2 * c 0 := by
  have h1 : nu q * (c q - c ⟨6 * (q.1 / 6), by omega⟩ - c ⟨2 * (q.1 % 6 / 2), by omega⟩ -
      c ⟨q.1 % 2, by omega⟩ + 2 * c 0) = 0 := by
    have pick : ∀ r : Fin 24, ∑ p : Fin 24, c p * (if p.1 = r.1 then (1 : ℤ) else 0) = c r := by
      intro r
      simp only [← Fin.ext_iff, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    calc _ = ∑ p, c p * ∑ j, gg q j * dd j p := by
          simp only [gg_eq]
          rw [← pick q, ← pick ⟨6 * (q.1 / 6), by omega⟩, ← pick ⟨2 * (q.1 % 6 / 2), by omega⟩,
            ← pick ⟨q.1 % 2, by omega⟩, ← pick 0]
          simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Fin.ext_iff]
          exact sum_congr rfl fun p _ => by simp only [Fin.val_zero]; ring
      _ = ∑ j, gg q j * ∑ p, c p * dd j p := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
      _ = 0 := sum_eq_zero fun j _ => by rw [h j, mul_zero]
  have h2 := (mul_eq_zero.mp h1).resolve_left (nu_ne q)
  linarith

/-- For `n ≥ 8`, a linear combination of the 24 classical patterns of length four is homomesic
under Lehmer code rotation if and only if its coefficients are sums of functions of the single
Lehmer digits of the pattern. -/
theorem classical4_combination_homomesic_iff {n : ℕ} (hn : 8 ≤ n)
    (c : Equiv.Perm (Fin 4) → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ pat : Equiv.Perm (Fin 4), c pat * (occClassical pat σ : ℤ)) ↔
    ∃ g : Fin 4 → ℕ → ℤ, ∀ pat, c pat = ∑ j, g j (lehmerCodeOf pat j).1 := by
  constructor
  · intro h
    let e : Fin 24 ≃ Equiv.Perm (Fin 4) :=
      Equiv.ofBijective pat4 ⟨pat4_injective, pat4_surjective⟩
    have h1 : IsHomomesicZ (lin (fun q => c (pat4 q)) (n := n)) :=
      isHomomesicZ_congr (fun σ => (Equiv.sum_comp e fun pat =>
        c pat * (occClassical pat σ : ℤ)).symm) h
    have h2 := coeff_eq (vanish hn h1)
    let C : ℕ → ℤ := fun i => if hi : i < 24 then c (pat4 ⟨i, hi⟩) else 0
    refine ⟨![fun a => C (6 * a), fun b => C (2 * b), fun e => C e, fun _ => -2 * C 0], ?_⟩
    intro pat
    obtain ⟨q, rfl⟩ := pat4_surjective pat
    obtain ⟨c0, c1, c2, c3⟩ := code_pat4 q
    have hC : ∀ i (hi : i < 24), C i = c (pat4 ⟨i, hi⟩) := fun i hi => dite_eq_left hi
    rw [Fin.sum_univ_four, c0, c1, c2, c3]
    simp only [Matrix.cons_val]
    rw [hC _ (by omega : 6 * (q.1 / 6) < 24), hC _ (by omega : 2 * (q.1 % 6 / 2) < 24),
      hC _ (by omega : q.1 % 2 < 24), hC 0 (by omega)]
    have h3 := h2 q
    rw [h3]
    change _ = _ + _ + _ + -2 * c (pat4 0)
    ring
  · rintro ⟨g, hg⟩
    exact isHomomesicZ_congr (fun σ => sum_congr rfl fun pat _ => by rw [hg])
      (homomesic_of_digit_sum g)

end LehmerLin4
