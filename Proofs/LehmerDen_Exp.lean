import Proofs.LehmerDen_Lay

/-!
# The background expanded into cells

On a block background only the two atoms and the distinguished cell remain in the slots of the
jump. This gives a second expansion of the background, with one uniform cell in each slot.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {k : ℕ}

/-- A place for a letter: a cell, the upper atom, the lower atom, or the distinguished cell. -/
abbrev Pl (k : ℕ) : Type := (Fin k ⊕ Fin k) ⊕ Fin 3

/-- The set of positions of a place. -/
noncomputable def Lay.pS (P : Lay k) (l : Fin k ⊕ Fin k → ℝ) (a b : ℕ) : Pl k → Set ℝ
  | Sum.inl x => cell P.rp l x
  | Sum.inr 0 => {lam a}
  | Sum.inr 1 => {lam b}
  | Sum.inr 2 => cell P.rp l (Sum.inr P.s)

/-- The sign of a place in the slot `u` for the jump slots `p`, `q`. -/
def sgn (p q u : Fin k) : Pl k → ℤ
  | Sum.inl _ => if u = p ∨ u = q then 0 else 1
  | Sum.inr 0 => if u = p then -1 else 0
  | Sum.inr 1 => if u = q ∧ u ≠ p then -1 else 0
  | Sum.inr 2 => if u = q ∧ u ≠ p then 1 else 0

/-- The normalisation of a place. -/
noncomputable def Lay.nrm (P : Lay k) (l : Fin k ⊕ Fin k → ℝ) : Pl k → ℂ
  | Sum.inr 2 => ((l (Sum.inr P.s) : ℝ) : ℂ)⁻¹
  | _ => 1

/-- The position function of a place. -/
noncomputable def Lay.pA (P : Lay k) (l : Fin k ⊕ Fin k → ℝ) (a b : ℕ) (p q u : Fin k) (i : Pl k)
    (x : ℝ) : ℂ :=
  (sgn p q u i * P.nrm l i) * (P.pS l a b i).indicator (fun _ => 1) x

/-- The density of a place. -/
noncomputable def Lay.pX (P : Lay k) (l : Fin k ⊕ Fin k → ℝ) (y : ℝ) (p q u : Fin k) (i : Pl k) :
    ℝ → ℂ :=
  if u = p ∨ u = q then (P.W l y P.s).indicator (fun _ => 1) else
    Sum.elim (fun x => P.den l y (P.wn x)) (fun _ _ => 1) i

section Pointwise

variable {z : ℕ → ℝ} {a b : ℕ} {y : ℝ}

lemma aR_one (z : ℕ → ℝ) (i : ℕ) (x : ℝ) : aR z [i] x =
    (z i : ℂ)⁻¹ * (if posz z x < z i then aR z [] x else 0) - if x = lam i then 1 else 0 := by
  simp only [aR, true_and]

lemma topA_some (z : ℕ → ℝ) (y : ℝ) (a : ℕ) (g : Lett) (x : ℝ) :
    topA z y a (some g) x = -(y : ℂ)⁻¹ * (if posz z x < y then 0 else g.1 x) := rfl

lemma botA_some (z : ℕ → ℝ) (y : ℝ) (b : ℕ) (g : Lett) (x : ℝ) :
    botA z y b (some g) x = (y : ℂ)⁻¹ * (if posz z x < y then g.1 x else 0) := rfl

lemma stdA_some (g : Lett) (x : ℝ) : stdA (some g) x = g.1 x := rfl

lemma aR_nil_lam (z : ℕ → ℝ) (i : ℕ) : aR z [] (lam i) = 0 := if_neg (lam_notMem i)

lemma topA_none_mem (hy : 0 < y) (hza : z a = y) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    topA z y a none x = -(y : ℂ)⁻¹ * (if x < y then 0 else 1) := by
  have h1 : x ≠ lam a := fun h => lam_notMem a (h ▸ hx)
  have h2 : aR z [] x = 1 := if_pos hx
  have h3 : aR z [a] x = (y : ℂ)⁻¹ * (if x < y then 1 else 0) := by
    rw [aR_one, h2, posz_of_mem _ hx, hza]; simp [h1]
  simp only [topA, aTop, aM, if_true, h2, h3]
  split_ifs <;> ring

lemma topA_none_lam (hza : z a = y) (i : ℕ) :
    topA z y a none (lam i) = -(if i = a then 1 else 0) := by
  have h3 : aR z [a] (lam i) = -(if i = a then 1 else 0) := by
    rw [aR_one, aR_nil_lam]; simp [lam_injective.eq_iff]
  simp only [topA, aTop, aM, if_true, h3, aR_nil_lam]
  ring

lemma botA_none_mem (hzb : z b = y) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    botA z y b none x = (y : ℂ)⁻¹ * (if x < y then 1 else 0) := by
  have h1 : x ≠ lam b := fun h => lam_notMem b (h ▸ hx)
  have h2 : aR z [] x = 1 := if_pos hx
  simp only [botA, aM, if_true]
  rw [aR_one, h2, posz_of_mem _ hx, hzb]; simp [h1]

lemma botA_none_lam (i : ℕ) : botA z y b none (lam i) = -(if i = b then 1 else 0) := by
  simp only [botA, aM, if_true]
  rw [aR_one, aR_nil_lam]; simp [lam_injective.eq_iff]

end Pointwise

variable (P : Lay k) {l : Fin k ⊕ Fin k → ℝ} {y : ℝ} {z : ℕ → ℝ} {a b N : ℕ}

lemma cor_lam (h : Lens l y) (x : Fin k ⊕ Fin k) (i : ℕ) : (P.cor l y x).1 (lam i) = 0 :=
  (cor_good P h x).1.2.1 i

lemma cell_lam (h : Lens l y) (x : Fin k ⊕ Fin k) (i : ℕ) : lam i ∉ cell P.rp l x := fun h' => by
  linarith [(cell_sub P h x h').2, lam_ge i]

/-- The sum over the places in the upper slot. -/
lemma sum_pl_top (p q : Fin k) (x : ℝ) (F : Pl k → ℂ) :
    ∑ i, P.pA l a b p q p i x * F i = -({lam a} : Set ℝ).indicator (fun _ => 1) x * F (Sum.inr 0) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three, sum_eq_zero]
  · simp [Lay.pA, sgn, Lay.nrm, Lay.pS]
  · intro i _; simp [Lay.pA, sgn]

/-- The sum over the places in the lower slot. -/
lemma sum_pl_bot {p q : Fin k} (hpq : p ≠ q) (x : ℝ) (F : Pl k → ℂ) :
    ∑ i, P.pA l a b p q q i x * F i = -({lam b} : Set ℝ).indicator (fun _ => 1) x * F (Sum.inr 1) +
      ((l (Sum.inr P.s) : ℝ) : ℂ)⁻¹ * (cell P.rp l (Sum.inr P.s)).indicator (fun _ => 1) x *
        F (Sum.inr 2) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three, sum_eq_zero]
  · simp [Lay.pA, sgn, Lay.nrm, Lay.pS, hpq.symm]
  · intro i _; simp [Lay.pA, sgn]

/-- The sum over the places in the other slots. -/
lemma sum_pl_std {p q u : Fin k} (hp : u ≠ p) (hq : u ≠ q) (x : ℝ) (F : Pl k → ℂ) :
    ∑ i, P.pA l a b p q u i x * F i = ∑ i, P.ind l i x * F (Sum.inl i) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  simp [Lay.pA, sgn, Lay.nrm, Lay.pS, hp, hq, Lay.ind]

/-- The densities in the first expansion; the jump slots carry the indicator of the window. -/
noncomputable def Lay.oX (P : Lay k) (l : Fin k ⊕ Fin k → ℝ) (y : ℝ) (p q u : Fin k)
    (o : Option (Fin k ⊕ Fin k)) (t : ℝ) : ℂ :=
  chiO (o.map (P.cor l y)) t * if u = p ∨ u = q then (P.W l y P.s).indicator (fun _ => 1) t else 1

/-- The position functions in the first expansion. -/
noncomputable def Lay.oA (P : Lay k) (l : Fin k ⊕ Fin k → ℝ) (z : ℕ → ℝ) (y : ℝ) (a b : ℕ)
    (p q u : Fin k) (o : Option (Fin k ⊕ Fin k)) : ℝ → ℂ :=
  if u = q then botA z y b (o.map (P.cor l y)) else
    if u = p then topA z y a (o.map (P.cor l y)) else stdA (o.map (P.cor l y))

lemma den_off (h : Lens l y) {i j : Fin k} (hij : i ≠ j) {t : ℝ} (ht : t ∈ P.W l y j) :
    P.den l y i t = 0 :=
  Set.indicator_of_notMem (fun h' => hij (cell_disj P.hrw (h.wpos P) h' ht)) _

/-- The two expansions agree in every slot. -/
theorem expand (h : Lens l y) (hza : z a = y) (hzb : z b = y) {p q : Fin k} (hpq : p ≠ q)
    (u : Fin k) : ∀ᵐ x ∂(nu N), ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ∑ o, P.oA l z y a b p q u o x * P.oX l y p q u o t =
        ∑ i, P.pA l a b p q u i x * P.pX l y p q u i t := by
  classical
  have hy := h.ypos P
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  filter_upwards [ae_nu N] with x hx t ht
  rw [Fintype.sum_option]
  rcases hx with hx | ⟨i, _, rfl⟩
  · -- a point of the interval
    have hx' : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hsg := sg_eq P h hx' ht
    obtain ⟨j, hj, hj'⟩ := sg_cell P h hx' t
    have hxa : ∀ i, x ∉ ({lam i} : Set ℝ) := fun i h' => lam_notMem i (by rw [← h']; exact hx)
    rcases eq_or_ne u q with rfl | hq
    · simp only [Lay.oA, if_true, Lay.oX, or_true]
      rw [sum_pl_bot P hpq, Set.indicator_of_notMem (hxa b)]
      simp only [Option.map_none, Option.map_some, botA_none_mem hzb hx, botA_some, posz_of_mem _ hx,
        chiO, Lay.pX, or_true, if_true]
      by_cases hW : t ∈ P.W l y P.s
      swap
      · simp [Set.indicator_of_notMem hW]
      simp only [Set.indicator_of_mem hW, mul_one, neg_zero, zero_add]
      by_cases hxy : x < y
      · simp only [if_pos hxy, mul_one, mul_assoc]
        rw [← mul_sum]
        have e : (y : ℂ)⁻¹ + (y : ℂ)⁻¹ * ∑ i, (P.cor l y i).1 x * (P.cor l y i).2 t =
            (y : ℂ)⁻¹ * P.sg l y x t := by rw [← hsg]; ring
        rw [e, hj']
        rcases j with j | j
        · exact absurd (cell_inl P h j hj).1 (not_le.mpr hxy)
        · by_cases hjs : j = P.s
          · subst hjs
            rw [Set.indicator_of_mem hj]
            simp only [Lay.wn, Sum.elim_inr, id, Lay.den, Set.indicator_of_mem hW, wl]
            have : ((l (Sum.inr P.s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h.pos _).ne'
            push_cast
            field_simp
          · rw [Set.indicator_of_notMem fun h' => hjs (Sum.inr_injective
              (cell_disj P.hrp h.pos hj h'))]
            simp only [Lay.wn, Sum.elim_inr, id, den_off P h hjs hW, mul_zero]
      · rw [Set.indicator_of_notMem fun h' => hxy (cell_inr P h _ h').2]
        simp [hxy]
    rcases eq_or_ne u p with rfl | hp
    · simp only [Lay.oA, if_true, if_neg hq, Lay.oX, true_or]
      rw [sum_pl_top P, Set.indicator_of_notMem (hxa a)]
      simp only [Option.map_none, Option.map_some, topA_none_mem hy hza hx, topA_some, posz_of_mem _ hx,
        chiO, neg_zero, zero_mul]
      by_cases hW : t ∈ P.W l y P.s
      swap
      · simp [Set.indicator_of_notMem hW]
      simp only [Set.indicator_of_mem hW, mul_one]
      by_cases hxy : x < y
      · simp [hxy]
      · simp only [if_neg hxy, mul_one, mul_assoc]
        rw [← mul_sum]
        have e : -(y : ℂ)⁻¹ + -(y : ℂ)⁻¹ * ∑ i, (P.cor l y i).1 x * (P.cor l y i).2 t =
            -(y : ℂ)⁻¹ * P.sg l y x t := by rw [← hsg]; ring
        rw [e, hj']
        rcases j with j | j
        · simp only [Lay.wn, Sum.elim_inl, den_off P h (P.hwin j) hW, mul_zero]
        · exact absurd (cell_inr P h j hj).2 hxy
    · simp only [Lay.oA, if_neg hq, if_neg hp, Lay.oX, hp, hq, or_self, if_false, mul_one]
      rw [sum_pl_std P hp hq]
      have e0 : stdA none x = 1 := if_pos hx
      simp only [Option.map_none, Option.map_some, e0, stdA_some, chiO, mul_one, Lay.pX, hp, hq,
        or_self, if_false, Sum.elim_inl]
      exact hsg
  · -- an atom
    have hc : ∀ j, (P.cor l y j).1 (lam i) = 0 := fun j => cor_lam P h j i
    rcases eq_or_ne u q with rfl | hq
    · simp only [Lay.oA, if_true]
      rw [sum_pl_bot P hpq, Set.indicator_of_notMem (cell_lam P h _ i)]
      simp only [Option.map_none, Option.map_some, botA_none_lam, botA_some, hc, ite_self, mul_zero,
        zero_mul, sum_const_zero, add_zero, Lay.oX, Lay.pX, or_true, if_true, chiO, one_mul]
      simp [Set.indicator_apply, lam_injective.eq_iff]
    rcases eq_or_ne u p with rfl | hp
    · simp only [Lay.oA, if_true, if_neg hq]
      rw [sum_pl_top P]
      simp only [Option.map_none, Option.map_some, topA_none_lam hza, topA_some, hc, ite_self, mul_zero,
        zero_mul, sum_const_zero, add_zero, Lay.oX, Lay.pX, true_or, if_true, chiO, one_mul]
      simp [Set.indicator_apply, lam_injective.eq_iff]
    · simp only [Lay.oA, if_neg hq, if_neg hp]
      rw [sum_pl_std P hp hq]
      have e0 : stdA none (lam i) = 0 := if_neg (lam_notMem i)
      simp only [Option.map_none, Option.map_some, e0, stdA_some, hc, ind_lam P h, zero_mul,
        sum_const_zero, add_zero]

end LehmerLim
