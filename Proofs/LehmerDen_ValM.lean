import Proofs.LehmerDen_Vals

/-!
# The value of the merged letters of a placement, and the expansion of the background
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {k : ℕ}

lemma prod_two {p q : Fin k} (hpq : p ≠ q) (F : Fin k → ℂ) :
    ∏ u, F u = F p * F q * ∏ u ∈ univ \ {p, q}, F u := by
  rw [← prod_pair hpq, mul_comm, prod_sdiff (subset_univ _)]

lemma eq_iff_of_lt {α β : Type*} [LinearOrder α] [LinearOrder β] {x x' : α} {w w' : β}
    (h : x < x' ↔ w < w') (h' : x' < x ↔ w' < w) : x = x' ↔ w = w' := by
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, ← not_lt, h, h']

/-- The order of merged letters depends only on comparisons. -/
lemma ordAdj_congr {p q : Fin k} {τ : ℤ} {w w' : Fin k → ℝ}
    (h : ∀ i j, i ≠ q → j ≠ q → (w i < w j ↔ w' i < w' j)) (hpq : p ≠ q) :
    ordAdj p q τ w = ordAdj p q τ w' := by
  have key : ∀ i j, i ≠ q → j ≠ q → ∀ s s' : ℤ,
      (toLex (w i, s) < toLex (w j, s') ↔ toLex (w' i, s) < toLex (w' j, s')) := by
    intro i j hi hj s s'
    rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    simp only [h i j hi hj, eq_iff_of_lt (h i j hi hj) (h j i hj hi)]
  refine ordOf_eq_of_lt_iff fun i j => ?_
  by_cases hi : i = q <;> by_cases hj : j = q <;> simp only [hi, hj, if_true, if_false]
  · exact key p p hpq hpq _ _
  · exact key p j hpq hj _ _
  · exact key i p hi hpq _ _
  · exact key i j hi hj _ _

variable (P : Lay k) {l : Fin k ⊕ Fin k → ℝ} {y : ℝ}

/-- The merged value of a placement. -/
theorem M_place (h : Lens l y) (c : Equiv.Perm (Fin k) → ℂ) {p q : Fin k} (hpq : p ≠ q)
    {f : Fin k → Pl k} (hp : P.wlab (f p) = P.s) (hf : ∀ u, u ≠ p → u ≠ q → ∃ x, f u = Sum.inl x) :
    ∫ w in cube k, (Dc c p q w * P.den l y P.s (w p)) *
        ∏ u, P.pX l y p q u (f u) (w (if u = q then p else u)) =
      mO c p q fun u => P.rw (P.wlab (f u)) := by
  classical
  let T : Fin k → Set ℝ := fun u => if u = q then Set.Icc 0 1 else P.W l y (P.wlab (f u))
  let L : Fin k → ℝ := fun u => if u = q then 1 else wl l y (P.wlab (f u))
  let Ψ : Fin k → ℝ → ℝ := fun u => if u = q then id else cph P.rw (wl l y) (P.wlab (f u))
  have hwp := h.wpos P
  have hLpos : ∀ u, 0 < L u := fun u => by
    simp only [L]; split_ifs
    · exact one_pos
    · exact hwp _
  have hLne : (∏ u, (L u : ℂ)) ≠ 0 := prod_ne_zero_iff.mpr fun u _ => by
    exact_mod_cast (hLpos u).ne'
  have key := pi_cov (ν := volume.restrict (Set.Icc (0 : ℝ) 1)) (l := volume.restrict (Set.Icc 0 1))
    (S := T) (fun u => by
      simp only [T]; split_ifs
      · exact measurableSet_Icc
      · exact measurableSet_cell _) (L := L) (fun u => (hLpos u).le) (Φ := Ψ) (fun u => by
      simp only [Ψ]; split_ifs
      · exact measurable_id
      · exact measurable_cph _) (fun u => by
      simp only [T, L, Ψ]; split_ifs
      · rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_self, Measure.map_id,
          ENNReal.ofReal_one, one_smul]
      · refine restrict_cell hwp _ ?_
        rw [Measure.restrict_restrict (measurableSet_cell _),
          show cell P.rw (wl l y) (P.wlab (f u)) ∩ Set.Icc 0 1 = cell P.rw (wl l y) (P.wlab (f u))
            from Set.inter_eq_left.mpr ((W_sub P h _).trans Set.Ico_subset_Icc_self)])
    (F := Dc c p q) (BM_Dc c p q).1
  rw [← cube_measure] at key
  have e1 : ∫ w in cube k, (Dc c p q w * P.den l y P.s (w p)) *
        ∏ u, P.pX l y p q u (f u) (w (if u = q then p else u)) =
      (∏ u, (L u : ℂ))⁻¹ * ∫ w in cube k, (∏ u, (T u).indicator (fun _ => (1 : ℂ)) (w u)) *
        Dc c p q w := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((ae_restrict_mem (measurableSet_cube k)).mono fun w hw => ?_)
    have hwq : (T q).indicator (fun _ => (1 : ℂ)) (w q) = 1 := by
      simp only [T, if_true]; exact Set.indicator_of_mem (mem_cube.mp hw q) _
    simp only
    rw [prod_two hpq, prod_two hpq fun u => (T u).indicator (fun _ => (1 : ℂ)) (w u),
      prod_two hpq fun u => (L u : ℂ), hwq]
    have r1 : ∏ u ∈ univ \ {p, q}, P.pX l y p q u (f u) (w (if u = q then p else u)) =
        (∏ u ∈ univ \ {p, q}, (L u : ℂ))⁻¹ *
          ∏ u ∈ univ \ {p, q}, (T u).indicator (fun _ => (1 : ℂ)) (w u) := by
      rw [← prod_inv_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun u hu => ?_
      simp only [Finset.mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hu
      obtain ⟨x, hx⟩ := hf u hu.1 hu.2
      simp only [Lay.pX, hu.1, hu.2, or_self, if_false, hx, Sum.elim_inl, L, T, Lay.wlab, Lay.den,
        Set.indicator_apply]
      split_ifs <;> simp
    have r2 : (L q : ℂ) = 1 := by simp [L]
    rw [r1, r2]
    simp only [Lay.pX, hpq, if_false, true_or, or_true, if_true, T, L, hp, Lay.den,
      Set.indicator_apply]
    split_ifs
    · rw [mul_one, mul_inv]; ring
    · simp
  rw [e1, key, ← mul_assoc, inv_mul_cancel₀ hLne, one_mul]
  unfold mO
  refine integral_congr_ae (cube_ae.mono fun t ht => ?_)
  have hcmp : ∀ i j, i ≠ q → j ≠ q → (Ψ i (t i) < Ψ j (t j) ↔
      (P.rw (P.wlab (f i)) : ℝ) + t i < P.rw (P.wlab (f j)) + t j) := by
    intro i j hi hj
    simp only [Ψ, hi, hj, if_false]
    exact cph_lt P.hrw hwp (ht i) (ht j)
  simp only [Dc]
  rw [ordAdj_congr hcmp hpq, ordAdj_congr hcmp hpq]

/-- The coefficient of a placement. -/
noncomputable def Lay.cf (P : Lay k) (c : Equiv.Perm (Fin k) → ℂ) (p q : Fin k) (f : Fin k → Pl k) :
    ℂ :=
  (∏ u, (sgn p q u (f u) : ℂ)) * vO (fun u => P.rr (f u)) * mO c p q fun u => P.rw (P.wlab (f u))

lemma VV_smul (ν : Measure ℝ) (pos : ℝ → ℝ) (Y : ℝ) (b : Fin k → ℂ) (a : Fin k → ℝ → ℂ)
    (σ : Equiv.Perm (Fin k)) :
    VV ν pos Y (fun u x => b u * a u x) σ = (∏ u, b u) * VV ν pos Y a σ := by
  classical
  unfold VV
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [Set.indicator_apply]
  split_ifs
  · exact prod_mul_distrib
  · simp

/-- What a nonzero sign means. -/
lemma sgn_ne {p q : Fin k} (hpq : p ≠ q) {f : Fin k → Pl k}
    (h : ∏ u, (sgn p q u (f u) : ℂ) ≠ 0) : f p = Sum.inr 0 ∧
      (f q = Sum.inr 1 ∨ f q = Sum.inr 2) ∧ ∀ u, u ≠ p → u ≠ q → ∃ x, f u = Sum.inl x := by
  have h' : ∀ u, sgn p q u (f u) ≠ 0 := fun u hu =>
    h (prod_eq_zero (mem_univ u) (by rw [hu]; simp))
  refine ⟨?_, ?_, fun u hp hq => ?_⟩
  · have := h' p
    rcases hf : f p with x | i
    · rw [hf] at this; simp [sgn] at this
    · fin_cases i
      · rfl
      · rw [hf] at this; simp [sgn] at this
      · rw [hf] at this; simp [sgn] at this
  · have := h' q
    rcases hf : f q with x | i
    · rw [hf] at this; simp [sgn] at this
    · fin_cases i
      · rw [hf] at this; simp [sgn, hpq.symm] at this
      · exact Or.inl rfl
      · exact Or.inr rfl
  · have := h' u
    rcases hf : f u with x | i
    · exact ⟨x, rfl⟩
    · rw [hf] at this
      fin_cases i <;> simp [sgn, hp, hq] at this

variable {z : ℕ → ℝ} {a b N : ℕ}

/-- The contribution of a placement. -/
theorem place_val (h : Lens l y) (hy1 : y < 1) (hza : z a = y) (hab : a ≠ b) (haN : a < N)
    (hbN : b < N) (c : Equiv.Perm (Fin k) → ℂ) {p q : Fin k} (hpq : p ≠ q) (f : Fin k → Pl k) :
    VV (nu N) (posJ z y b) 2 (fun u => P.pA l a b p q u (f u)) 1 *
      ∫ w in cube k, (Dc c p q w * P.den l y P.s (w p)) *
        ∏ u, P.pX l y p q u (f u) (w (if u = q then p else u)) =
      P.cf c p q f * ∏ u, (lenP l (f u) : ℂ) := by
  have e : VV (nu N) (posJ z y b) 2 (fun u => P.pA l a b p q u (f u)) 1 =
      (∏ u, ((sgn p q u (f u) : ℂ) * P.nrm l (f u))) *
        VV (nu N) (posJ z y b) 2 (fun u => (P.pS l a b (f u)).indicator fun _ => 1) 1 :=
    VV_smul _ _ _ _ _ _
  rw [e, prod_mul_distrib]
  by_cases h0 : ∏ u, (sgn p q u (f u) : ℂ) = 0
  · simp [Lay.cf, h0]
  obtain ⟨h1, h2, h3⟩ := sgn_ne hpq h0
  have hA : ∀ u, f u = Sum.inr 0 → u = p := fun u hu => by
    by_contra hp
    by_cases hq : u = q
    · subst hq; rw [hu] at h2; simp at h2
    · obtain ⟨x, hx⟩ := h3 u hp hq; rw [hx] at hu; simp at hu
  have hB : ∀ u, f u = Sum.inr 1 → u = q := fun u hu => by
    by_contra hq
    by_cases hp : u = p
    · subst hp; rw [h1] at hu; simp at hu
    · obtain ⟨x, hx⟩ := h3 u hp hq; rw [hx] at hu; simp at hu
  rw [VV_place P h hy1 hza hab haN hbN f
    (fun i j hij hh => hij ((hA i hh.1).trans (hA j hh.2).symm))
    (fun i j hij hh => hij ((hB i hh.1).trans (hB j hh.2).symm)),
    M_place P h c hpq (by rw [h1]; rfl) h3]
  have e2 : (∏ u, P.nrm l (f u)) * ∏ u, (P.pL l (f u) : ℂ) = ∏ u, (lenP l (f u) : ℂ) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun u _ => ?_
    rcases f u with x | i
    · simp [Lay.nrm, Lay.pL]
    · fin_cases i
      · simp [Lay.nrm, Lay.pL]
      · simp [Lay.nrm, Lay.pL]
      · have : ((l (Sum.inr P.s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h.pos _).ne'
        simp [Lay.nrm, Lay.pL, lenP, this]
  rw [← e2]
  unfold Lay.cf
  ring

end LehmerLim
