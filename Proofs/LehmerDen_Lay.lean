import Proofs.LehmerDen_Seg

/-!
# Block backgrounds

The positions are divided into cells: `inr j` below the level and `inl j` above it. A letter in a
cell has a uniform value in the window of the cell. The windows have the lengths of the cells below
the level, so that the values are uniform below the level. The corrections `cor` satisfy the
hypotheses of `NO_background`.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

/-- The combinatorial data of a background: ranks of the cells and of the windows, the windows of
the cells above the level, and the distinguished window `s`, which no cell above the level uses. -/
structure Lay (k : ℕ) where
  rp : Fin k ⊕ Fin k → ℕ
  rw : Fin k → ℕ
  win : Fin k → Fin k
  s : Fin k
  M : ℕ
  hrp : Function.Injective rp
  hrw : Function.Injective rw
  hwin : ∀ j, win j ≠ s
  hR : ∀ j, rp (Sum.inr j) < M
  hL : ∀ j, M + 2 ≤ rp (Sum.inl j)

/-- The lengths of the cells for the level `y`. -/
structure Lens {k : ℕ} (l : Fin k ⊕ Fin k → ℝ) (y : ℝ) : Prop where
  pos : ∀ x, 0 < l x
  sum : ∑ x, l x = 1
  lev : ∑ j, l (Sum.inr j) = y

variable {k : ℕ} (P : Lay k) (l : Fin k ⊕ Fin k → ℝ) (y : ℝ)

/-- The window of a cell. -/
def Lay.wn : Fin k ⊕ Fin k → Fin k := Sum.elim P.win id

/-- The lengths of the windows. -/
noncomputable def wl (j : Fin k) : ℝ := l (Sum.inr j) / y

/-- The window `j`. -/
noncomputable def Lay.W (j : Fin k) : Set ℝ := cell P.rw (wl l y) j

/-- The uniform density of the window `j`. -/
noncomputable def Lay.den (j : Fin k) (t : ℝ) : ℂ :=
  (P.W l y j).indicator (fun _ => ((wl l y j : ℝ) : ℂ)⁻¹) t

/-- The position function of a cell. -/
noncomputable def Lay.ind (x : Fin k ⊕ Fin k) (t : ℝ) : ℂ := (cell P.rp l x).indicator (fun _ => 1) t

/-- The correction of a cell. -/
noncomputable def Lay.cor (x : Fin k ⊕ Fin k) : Lett :=
  (fun t => P.ind l x t - Sum.elim (fun _ => 0) (fun j => ((wl l y j : ℝ) : ℂ)) x *
    (Set.Ioo 0 y).indicator (fun _ => 1) t, fun t => P.den l y (P.wn x) t - 1)

variable {P l y}

lemma Lens.ypos (h : Lens l y) (P : Lay k) : 0 < y := by
  rw [← h.lev]
  exact sum_pos (fun j _ => h.pos _) ⟨P.s, mem_univ _⟩

lemma Lens.wpos (h : Lens l y) (P : Lay k) (j : Fin k) : 0 < wl l y j :=
  div_pos (h.pos _) (h.ypos P)

lemma Lens.wsum (h : Lens l y) (P : Lay k) : ∑ j, wl l y j = 1 := by
  unfold wl
  rw [← sum_div, h.lev, div_self (h.ypos P).ne']

lemma Lens.y_le (h : Lens l y) : y ≤ 1 := by
  rw [← h.sum, ← h.lev, Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (sum_nonneg fun j _ => (h.pos _).le)

lemma Lens.lev' (h : Lens l y) :
    ∑ x ∈ (univ : Finset (Fin k)).map Function.Embedding.inr, l x = y := by
  rw [sum_map]; exact h.lev

lemma cell_inr (P : Lay k) (h : Lens l y) (j : Fin k) {x : ℝ} (hx : x ∈ cell P.rp l (Sum.inr j)) :
    0 ≤ x ∧ x < y := by
  refine ⟨(stt_nonneg h.pos _).trans hx.1, hx.2.trans_le ?_⟩
  rw [← h.lev']
  refine stt_add_le P.hrp h.pos fun i hi => ?_
  rcases i with i | i
  · have h1 := P.hR j; have h2 := P.hL i; omega
  · exact mem_map_of_mem _ (mem_univ i)

lemma cell_inl (P : Lay k) (h : Lens l y) (j : Fin k) {x : ℝ} (hx : x ∈ cell P.rp l (Sum.inl j)) :
    y ≤ x ∧ x < 1 := by
  refine ⟨le_trans ?_ hx.1, hx.2.trans_le ?_⟩
  · rw [← h.lev']
    refine le_stt h.pos fun i hi => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
    have h1 := P.hR i; have h2 := P.hL j
    simp only [Function.Embedding.inr_apply]; omega
  · rw [← h.sum]
    exact stt_add_le P.hrp h.pos fun i _ => mem_univ i

lemma cell_sub (P : Lay k) (h : Lens l y) (x : Fin k ⊕ Fin k) : cell P.rp l x ⊆ Set.Ico 0 1 := by
  intro t ht
  rcases x with j | j
  · have := cell_inl P h j ht; exact ⟨(h.ypos P).le.trans this.1, this.2⟩
  · have := cell_inr P h j ht; exact ⟨this.1, this.2.trans_le h.y_le⟩

lemma W_sub (P : Lay k) (h : Lens l y) (j : Fin k) : P.W l y j ⊆ Set.Ico 0 1 := by
  intro t ht
  refine ⟨(stt_nonneg (h.wpos P) _).trans ht.1, ht.2.trans_le ?_⟩
  rw [← h.wsum P]
  exact stt_add_le P.hrw (h.wpos P) fun i _ => mem_univ i

lemma lam_ge (i : ℕ) : 2 ≤ lam i := by
  unfold lam; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

lemma ind_lam (P : Lay k) (h : Lens l y) (x : Fin k ⊕ Fin k) (i : ℕ) : P.ind l x (lam i) = 0 :=
  Set.indicator_of_notMem (fun h' => by linarith [(cell_sub P h x h').2, lam_ge i]) _

lemma BP_indicator {T : Set ℝ} (hT : MeasurableSet T) (v : ℂ) : BP (T.indicator fun _ => v) :=
  ⟨measurable_const.indicator hT, ‖v‖, fun x => (norm_indicator_le_norm_self _ _)⟩

lemma BP_den (P : Lay k) (j : Fin k) : BP (P.den l y j) :=
  BP_indicator (measurableSet_cell j) _

/-- The integral of a constant on a cell. -/
lemma integral_ind {S : Type} [Fintype S] {rk : S → ℕ} {l : S → ℝ} (hl : ∀ i, 0 < l i) (j : S)
    (v : ℂ) {T : Set ℝ} (hT : cell rk l j ⊆ T) :
    ∫ t in T, (cell rk l j).indicator (fun _ => v) t = l j * v := by
  rw [setIntegral_indicator (measurableSet_cell j), Set.inter_eq_right.mpr hT, setIntegral_const,
    cell, Real.volume_real_Ico_of_le (by linarith [hl j]), add_sub_cancel_left, Complex.real_smul]

lemma integral_den (P : Lay k) (h : Lens l y) (j : Fin k) :
    ∫ t in Set.Icc (0 : ℝ) 1, P.den l y j t = 1 := by
  have h1 : ((wl l y j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h.wpos P j).ne'
  exact (integral_ind (h.wpos P) j _ ((W_sub P h j).trans Set.Ico_subset_Icc_self)).trans
    (mul_inv_cancel₀ h1)

/-- The corrections satisfy the hypotheses of the vanishing theorem. -/
theorem cor_good (P : Lay k) (h : Lens l y) (x : Fin k ⊕ Fin k) :
    GenP y (P.cor l y x).1 ∧ BD (P.cor l y x).2 ∧
      ∫ t in Set.Icc (0 : ℝ) 1, (P.cor l y x).2 t = 0 := by
  have hy := h.ypos P
  have b1 : BP (P.ind l x) := BP_indicator (measurableSet_cell x) _
  have b2 : BP fun t => Sum.elim (fun _ => 0) (fun j => ((wl l y j : ℝ) : ℂ)) x *
      (Set.Ioo 0 y).indicator (fun _ => 1) t :=
    (BP_const _).mul (BP_indicator measurableSet_Ioo _)
  refine ⟨⟨BP.sub b1 b2, fun i => ?_, ?_⟩, (BD.of_BP (BP_den P _)).sub_const 1, ?_⟩
  · have : lam i ∉ Set.Ioo 0 y := fun h' => by linarith [h'.2, lam_ge i, h.y_le]
    simp only [Lay.cor, ind_lam P h, Set.indicator_of_notMem this, mul_zero, sub_zero]
  · simp only [Lay.cor]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo 0 y)) := ⟨by simp⟩
    rw [integral_sub (b1.integrable _) (b2.integrable _), integral_const_mul]
    have e1 : ∫ t in Set.Ioo 0 y, (Set.Ioo 0 y).indicator (fun _ => (1 : ℂ)) t = y := by
      rw [setIntegral_indicator measurableSet_Ioo, Set.inter_self, setIntegral_const,
        Real.volume_real_Ioo_of_le hy.le]
      simp
    rw [e1]
    rcases x with j | j
    · have e2 : ∫ t in Set.Ioo 0 y, P.ind l (Sum.inl j) t = 0 := by
        rw [setIntegral_congr_fun (g := fun _ => (0 : ℂ)) measurableSet_Ioo fun t ht =>
          show P.ind l (Sum.inl j) t = 0 from
            Set.indicator_of_notMem (fun h' => absurd (cell_inl P h j h').1 (not_le.mpr ht.2)) _]
        simp
      rw [e2]; simp
    · have e2 : ∫ t in Set.Ioo 0 y, P.ind l (Sum.inr j) t = l (Sum.inr j) := by
        rw [← integral_Ico_eq_integral_Ioo]
        refine (integral_ind h.pos _ _ fun t ht => ?_).trans (mul_one _)
        exact cell_inr P h j ht
      rw [e2]
      simp only [Sum.elim_inr, wl]
      have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      push_cast
      field_simp
      ring
  · simp only [Lay.cor]
    rw [integral_sub (BD.of_BP (BP_den P _)).integrableOn
      (BD.of_continuous continuous_const).integrableOn, integral_den P h]
    simp

/-- The background density. -/
noncomputable def Lay.sg (P : Lay k) (l : Fin k ⊕ Fin k → ℝ) (y x t : ℝ) : ℂ :=
  ∑ i, P.ind l i x * P.den l y (P.wn i) t

lemma sg_eq (P : Lay k) (h : Lens l y) {x t : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    1 + ∑ i, (P.cor l y i).1 x * (P.cor l y i).2 t = P.sg l y x t := by
  classical
  have h1 : ∑ i, P.ind l i x = 1 := by
    obtain ⟨j, _, hj⟩ := sum_cell P.hrp h.pos hx.1 (by rw [h.sum]; exact hx.2) fun _ => (1 : ℂ)
    exact hj
  have h2 : ∑ j, (wl l y j : ℂ) * P.den l y j t = 1 := by
    obtain ⟨j, _, hj⟩ := sum_cell P.hrw (h.wpos P) ht.1 (by rw [h.wsum P]; exact ht.2)
      fun _ => (1 : ℂ)
    rw [← hj]
    refine sum_congr rfl fun i _ => ?_
    have h3 : ((wl l y i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h.wpos P i).ne'
    unfold Lay.den Lay.W
    simp only [Set.indicator_apply]
    split_ifs
    · exact mul_inv_cancel₀ h3
    · exact mul_zero _
  have h3 : ∑ j, (wl l y j : ℂ) = 1 := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (h.wsum P)
  have h4 : ∀ i, (P.cor l y i).1 x * (P.cor l y i).2 t =
      P.ind l i x * P.den l y (P.wn i) t - P.ind l i x -
        (Set.Ioo 0 y).indicator (fun _ => 1) x *
          (Sum.elim (fun _ => 0) (fun j => ((wl l y j : ℝ) : ℂ)) i * P.den l y (P.wn i) t -
            Sum.elim (fun _ => 0) (fun j => ((wl l y j : ℝ) : ℂ)) i) := fun i => by
    simp only [Lay.cor]; ring
  simp only [h4]
  have h5 : ∑ i, Sum.elim (fun _ => 0) (fun j => ((wl l y j : ℝ) : ℂ)) i *
      P.den l y (P.wn i) t = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, zero_add, Lay.wn, id, h2]
  have h6 : ∑ i, Sum.elim (fun _ : Fin k => 0) (fun j => ((wl l y j : ℝ) : ℂ)) i = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add, h3]
  rw [sum_sub_distrib, sum_sub_distrib, h1, ← mul_sum, sum_sub_distrib, h5, h6]
  unfold Lay.sg
  ring

lemma sg_cell (P : Lay k) (h : Lens l y) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (t : ℝ) :
    ∃ i, x ∈ cell P.rp l i ∧ P.sg l y x t = P.den l y (P.wn i) t := by
  classical
  obtain ⟨j, hj, h1⟩ := sum_cell P.hrp h.pos hx.1 (by rw [h.sum]; exact hx.2)
    fun i => P.den l y (P.wn i) t
  refine ⟨j, hj, ?_⟩
  rw [← h1]
  refine sum_congr rfl fun i _ => ?_
  unfold Lay.ind
  simp only [Set.indicator_apply]
  split_ifs <;> simp

end LehmerLim
