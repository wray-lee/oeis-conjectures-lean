import Proofs.LehmerDen_Exp

/-!
# The value of a placement in cells

A placement contributes the product of the lengths of its cells times a number that depends only on
the ranks of the cells and of their windows.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {k : ℕ}

/-- The difference of `c` for the two orders of the merged letters. -/
noncomputable def Dc (c : Equiv.Perm (Fin k) → ℂ) (p q : Fin k) (w : Fin k → ℝ) : ℂ :=
  c (ordAdj p q (-1) w) - c (ordAdj p q 1 w)

lemma BM_Dc (c : Equiv.Perm (Fin k) → ℂ) (p q : Fin k) : BM (Dc c p q) :=
  (BM_ordAdj c p q (-1)).sub (BM_ordAdj c p q 1)

/-- The rank of a place. -/
def Lay.rr (P : Lay k) : Pl k → ℕ
  | Sum.inl x => P.rp x
  | Sum.inr 0 => P.M + 1
  | Sum.inr 1 => P.M
  | Sum.inr 2 => P.rp (Sum.inr P.s)

/-- The window of a place. -/
def Lay.wlab (P : Lay k) : Pl k → Fin k := Sum.elim P.wn fun _ => P.s

/-- The mass of the slot order for given ranks. -/
noncomputable def vO (r : Fin k → ℕ) : ℂ :=
  open Classical in ∫ t in cube k, if ∀ i j, i < j → (r j : ℝ) + t j < r i + t i then 1 else 0

/-- The value of the merged letters for given ranks of the windows. -/
noncomputable def mO (c : Equiv.Perm (Fin k) → ℂ) (p q : Fin k) (r : Fin k → ℕ) : ℂ :=
  ∫ t in cube k, Dc c p q fun u => (r u : ℝ) + t u

/-- The length attached to a place. -/
def lenP (l : Fin k ⊕ Fin k → ℝ) : Pl k → ℝ := Sum.elim l fun _ => 1

/-- The coordinate of a place. -/
noncomputable def Lay.phi (P : Lay k) (l : Fin k ⊕ Fin k → ℝ) (a b : ℕ) : Pl k → ℝ → ℝ
  | Sum.inl x => cph P.rp l x
  | Sum.inr 0 => fun _ => lam a
  | Sum.inr 1 => fun _ => lam b
  | Sum.inr 2 => cph P.rp l (Sum.inr P.s)

/-- The mass of a place. -/
def Lay.pL (P : Lay k) (l : Fin k ⊕ Fin k → ℝ) : Pl k → ℝ
  | Sum.inr 2 => l (Sum.inr P.s)
  | i => lenP l i

lemma pl_cases (P : Lay k) (l : Fin k ⊕ Fin k → ℝ) (a b : ℕ) (i : Pl k) :
    (∃ x, P.phi l a b i = cph P.rp l x ∧ P.rr i = P.rp x) ∨ i = Sum.inr 0 ∨ i = Sum.inr 1 := by
  rcases i with x | i
  · exact Or.inl ⟨x, rfl, rfl⟩
  · fin_cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨Sum.inr P.s, rfl, rfl⟩

lemma cube_ae {k : ℕ} : ∀ᵐ t ∂((volume : Measure (Fin k → ℝ)).restrict (cube k)), ∀ u,
    t u ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [cube_measure]
  refine ae_pi_all ?_
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Set.Icc 0 1), x ≠ 1 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Set.Icc 0 1), x ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  filter_upwards [h0, h1, ae_restrict_mem measurableSet_Icc] with x hx hx' hx2
  exact ⟨lt_of_le_of_ne hx2.1 hx.symm, lt_of_le_of_ne hx2.2 hx'⟩

variable (P : Lay k) {l : Fin k ⊕ Fin k → ℝ} {y : ℝ} {z : ℕ → ℝ} {a b N : ℕ}

lemma phi_mem {S : Type} [Fintype S] {rk : S → ℕ} {l : S → ℝ} (hl : ∀ i, 0 < l i) (j : S) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : cph rk l j t ∈ cell rk l j :=
  ⟨(cph_mem hl j ht).1.le, (cph_mem hl j ht).2⟩

lemma posJ_cph (h : Lens l y) (x : Fin k ⊕ Fin k) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ j, x = Sum.inr j ∧ posJ z y b (cph P.rp l x t) = cph P.rp l x t ∧ cph P.rp l x t < y) ∨
    (∃ j, x = Sum.inl j ∧ posJ z y b (cph P.rp l x t) = cph P.rp l x t + 1 ∧
      y < cph P.rp l x t ∧ cph P.rp l x t < 1) := by
  have hm := phi_mem (rk := P.rp) h.pos x ht
  have hb : cph P.rp l x t ≠ lam b := fun h' => cell_lam P h x b (h' ▸ hm)
  have hm' : cph P.rp l x t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(stt_nonneg h.pos x).trans_lt (cph_mem h.pos x ht).1, (cell_sub P h x hm).2⟩
  rcases x with j | j
  · refine Or.inr ⟨j, rfl, ?_⟩
    have h1 := cph_mem (rk := P.rp) h.pos (Sum.inl j) ht
    have h2 : y ≤ stt P.rp l (Sum.inl j) :=
      (cell_inl P h j (x := stt P.rp l (Sum.inl j)) ⟨le_rfl, by linarith [h.pos (Sum.inl j)]⟩).1
    refine ⟨?_, h2.trans_lt h1.1, hm'.2⟩
    rw [posJ, if_neg hb, posz_of_mem _ hm', if_neg (not_lt.mpr (h2.trans h1.1.le))]
  · refine Or.inl ⟨j, rfl, ?_, (cell_inr P h j hm).2⟩
    rw [posJ, if_neg hb, posz_of_mem _ hm', if_pos (cell_inr P h j hm).2]

/-- Comparisons of positions are comparisons of ranks and coordinates. -/
lemma posJ_lt (h : Lens l y) (hza : z a = y) (hab : a ≠ b) {i j : Pl k}
    (h0 : ¬ (i = Sum.inr 0 ∧ j = Sum.inr 0)) (h1 : ¬ (i = Sum.inr 1 ∧ j = Sum.inr 1)) {t u : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    posJ z y b (P.phi l a b i t) < posJ z y b (P.phi l a b j u) ↔
      (P.rr i : ℝ) + t < P.rr j + u := by
  have pa : posJ z y b (P.phi l a b (Sum.inr 0) t) = y + 1 := by
    simp only [Lay.phi, posJ, if_neg fun h => hab (lam_injective h), posz_lam, hza, lt_irrefl,
      if_false]
  have pa' : posJ z y b (P.phi l a b (Sum.inr 0) u) = y + 1 := pa
  have pb : posJ z y b (P.phi l a b (Sum.inr 1) t) = y := by simp [Lay.phi, posJ]
  have pb' : posJ z y b (P.phi l a b (Sum.inr 1) u) = y := pb
  have ra : (P.rr (Sum.inr 0) : ℝ) = P.M + 1 := by simp [Lay.rr]
  have rb : (P.rr (Sum.inr 1) : ℝ) = P.M := by simp [Lay.rr]
  have hR : ∀ j, (P.rp (Sum.inr j) : ℝ) + 1 ≤ P.M := fun j => by exact_mod_cast P.hR j
  have hL : ∀ j, (P.M : ℝ) + 2 ≤ P.rp (Sum.inl j) := fun j => by exact_mod_cast P.hL j
  have iffT : ∀ {A B : Prop}, A → B → (A ↔ B) := fun a b => ⟨fun _ => b, fun _ => a⟩
  have iffF : ∀ {A B : Prop}, ¬ A → ¬ B → (A ↔ B) := fun a b =>
    ⟨fun h => absurd h a, fun h => absurd h b⟩
  obtain ⟨t0, t1⟩ := ht
  obtain ⟨u0, u1⟩ := hu
  rcases pl_cases P l a b i with ⟨x, hx, hx'⟩ | rfl | rfl <;>
    rcases pl_cases P l a b j with ⟨x', hy, hy'⟩ | rfl | rfl
  · rw [hx, hx', hy, hy']
    have hc := cph_lt P.hrp h.pos (i := x) (j := x') ⟨t0, t1⟩ ⟨u0, u1⟩
    rcases posJ_cph P (z := z) (b := b) h x ⟨t0, t1⟩ with ⟨m, rfl, e, e1⟩ | ⟨m, rfl, e, e1, e2⟩ <;>
      rcases posJ_cph P (z := z) (b := b) h x' ⟨u0, u1⟩ with ⟨n, rfl, f, f1⟩ | ⟨n, rfl, f, f1, f2⟩
    · rw [e, f, hc]
    · rw [e, f]
      exact iffT (by linarith) (by linarith [hR m, hL n])
    · rw [e, f]
      exact iffF (by linarith) (by linarith [hR n, hL m])
    · rw [e, f, add_lt_add_iff_right, hc]
  · rw [hx, hx', pa', ra]
    rcases posJ_cph P (z := z) (b := b) h x ⟨t0, t1⟩ with ⟨m, rfl, e, e1⟩ | ⟨m, rfl, e, e1, e2⟩
    · rw [e]; exact iffT (by linarith) (by linarith [hR m])
    · rw [e]; exact iffF (by linarith) (by linarith [hL m])
  · rw [hx, hx', pb', rb]
    rcases posJ_cph P (z := z) (b := b) h x ⟨t0, t1⟩ with ⟨m, rfl, e, e1⟩ | ⟨m, rfl, e, e1, e2⟩
    · rw [e]; exact iffT (by linarith) (by linarith [hR m])
    · rw [e]; exact iffF (by linarith) (by linarith [hL m])
  · rw [hy, hy', pa, ra]
    rcases posJ_cph P (z := z) (b := b) h x' ⟨u0, u1⟩ with ⟨n, rfl, f, f1⟩ | ⟨n, rfl, f, f1, f2⟩
    · rw [f]; exact iffF (by linarith) (by linarith [hR n])
    · rw [f]; exact iffT (by linarith) (by linarith [hL n])
  · exact absurd ⟨rfl, rfl⟩ h0
  · rw [pa, pb', ra, rb]; exact iffF (by linarith) (by linarith)
  · rw [hy, hy', pb, rb]
    rcases posJ_cph P (z := z) (b := b) h x' ⟨u0, u1⟩ with ⟨n, rfl, f, f1⟩ | ⟨n, rfl, f, f1, f2⟩
    · rw [f]; exact iffF (by linarith) (by linarith [hR n])
    · rw [f]; exact iffT (by linarith) (by linarith [hL n])
  · rw [pb, pa', ra, rb]; exact iffT (by linarith) (by linarith)
  · exact absurd ⟨rfl, rfl⟩ h1

lemma posJ_lt_two (h : Lens l y) (hy1 : y < 1) (hza : z a = y) (hab : a ≠ b) (i : Pl k) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : posJ z y b (P.phi l a b i t) < 2 := by
  rcases pl_cases P l a b i with ⟨x, hx, _⟩ | rfl | rfl
  · rw [hx]
    rcases posJ_cph P (z := z) (b := b) h x ht with ⟨m, _, e, e1⟩ | ⟨m, _, e, e1, e2⟩ <;>
      rw [e] <;> linarith
  · simp only [Lay.phi, posJ, if_neg fun h => hab (lam_injective h), posz_lam, hza, lt_irrefl,
      if_false]
    linarith
  · simp only [Lay.phi, posJ, if_true]
    linarith

instance : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := ⟨by simp⟩

/-- The mass of a placement. -/
theorem VV_place (h : Lens l y) (hy1 : y < 1) (hza : z a = y) (hab : a ≠ b) (haN : a < N)
    (hbN : b < N) (f : Fin k → Pl k)
    (h0 : ∀ i j, i ≠ j → ¬ (f i = Sum.inr 0 ∧ f j = Sum.inr 0))
    (h1 : ∀ i j, i ≠ j → ¬ (f i = Sum.inr 1 ∧ f j = Sum.inr 1)) :
    VV (nu N) (posJ z y b) 2 (fun u => (P.pS l a b (f u)).indicator fun _ => 1) 1 =
      (∏ u, (P.pL l (f u) : ℂ)) * vO fun u => P.rr (f u) := by
  classical
  have hF : Measurable fun ζ : Fin k → ℝ =>
      (ordSet (posJ z y b) 2 (1 : Equiv.Perm (Fin k))).indicator (fun _ => (1 : ℂ)) ζ :=
    measurable_const.indicator (measurableSet_ordSet (measurable_posJ z y b) _ _)
  have hcell : ∀ x, (nu N).restrict (cell P.rp l x) =
      ENNReal.ofReal (l x) • Measure.map (cph P.rp l x) (volume.restrict (Set.Icc 0 1)) := fun x =>
    restrict_cell h.pos x (nu_restrict (measurableSet_cell x) (cell_sub P h x))
  have key := pi_cov (ν := nu N) (l := volume.restrict (Set.Icc 0 1))
    (S := fun u => P.pS l a b (f u)) (fun u => by
      rcases f u with x | i
      · exact measurableSet_cell x
      · fin_cases i
        · exact measurableSet_singleton _
        · exact measurableSet_singleton _
        · exact measurableSet_cell _) (L := fun u => P.pL l (f u)) (fun u => by
      rcases f u with x | i
      · exact (h.pos x).le
      · fin_cases i
        · exact zero_le_one
        · exact zero_le_one
        · exact (h.pos _).le) (Φ := fun u => P.phi l a b (f u)) (fun u => by
      rcases f u with x | i
      · exact measurable_cph x
      · fin_cases i
        · exact measurable_const
        · exact measurable_const
        · exact measurable_cph _) (fun u => by
      rcases f u with x | i
      · exact hcell x
      · fin_cases i
        · exact nu_atom haN
        · exact nu_atom hbN
        · exact hcell _) hF
  unfold VV vO
  rw [← cube_measure] at key
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ζ => ?_)) (key.trans ?_)
  · simp only [Set.indicator_apply]; split_ifs <;> simp
  · congr 1
    refine integral_congr_ae (cube_ae.mono fun t ht => ?_)
    simp only [Set.indicator_apply]
    refine if_congr ?_ rfl rfl
    rw [mem_ordSet]
    simp only [Equiv.Perm.one_apply]
    constructor
    · rintro ⟨h2, _⟩ i j hij
      exact (posJ_lt P h hza hab (h0 j i hij.ne') (h1 j i hij.ne') (ht j) (ht i)).mp (h2 i j hij)
    · exact fun h2 => ⟨fun i j hij => (posJ_lt P h hza hab (h0 j i hij.ne') (h1 j i hij.ne')
        (ht j) (ht i)).mpr (h2 i j hij), fun u => posJ_lt_two P h hy1 hza hab _ (ht u)⟩

end LehmerLim
