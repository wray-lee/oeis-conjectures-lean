import Proofs.LehmerDen_ValM

/-!
# The background identity

For a coefficient vector in the limit space, a homogeneous polynomial in the lengths of the cells
has a value that depends only on the level and on the window `s`.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {k : ℕ} (P : Lay k) {l : Fin k ⊕ Fin k → ℝ} {y : ℝ} {z : ℕ → ℝ} {a b N : ℕ}

lemma NS_form (c : Equiv.Perm (Fin k) → ℂ) {p q : Fin k} (hpq : p ≠ q)
    (f : Fin k → Option (Fin k ⊕ Fin k)) :
    NS c z N y a b (P.den l y P.s) (fun u => (f u).map (P.cor l y)) p q =
      VV (nu N) (posJ z y b) 2 (fun u => P.oA l z y a b p q u (f u)) 1 *
        ∫ w in cube k, (Dc c p q w * P.den l y P.s (w p)) *
          ∏ u, P.oX l y p q u (f u) (w (if u = q then p else u)) := by
  classical
  unfold NS Mg
  congr 1
  · congr 1
    funext u
    unfold slotA Lay.oA
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · rfl
  · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [prod_two hpq]
    have r : ∏ u ∈ univ \ {p, q}, P.oX l y p q u (f u) (w (if u = q then p else u)) =
        ∏ u ∈ univ \ {p, q}, chiO ((f u).map (P.cor l y)) (w u) := by
      refine prod_congr rfl fun u hu => ?_
      simp only [Finset.mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hu
      simp only [Lay.oX, hu.1, hu.2, or_self, if_false, mul_one]
    rw [r]
    simp only [Lay.oX, hpq, if_false, true_or, or_true, if_true, Lay.den, Set.indicator_apply, Dc]
    split_ifs
    · ring
    · simp

lemma BP_oA (h : Lens l y) (p q u : Fin k) (o : Option (Fin k ⊕ Fin k)) :
    BP (P.oA l z y a b p q u o) := by
  have h1 : BP (stdA (o.map (P.cor l y))) := by
    cases o with
    | none => exact BP_unifA
    | some x => exact (cor_good P h x).1.1
  unfold Lay.oA
  split_ifs
  · exact BP_botA z y b h1
  · exact BP_topA z y a h1
  · exact h1

lemma BD_oX (h : Lens l y) (p q u : Fin k) (o : Option (Fin k ⊕ Fin k)) :
    BD (P.oX l y p q u o) := by
  have h1 : BD (chiO (o.map (P.cor l y))) := by
    cases o with
    | none => exact BD.of_continuous continuous_const
    | some x => exact (cor_good P h x).2.1
  refine h1.mul ?_
  split_ifs
  · exact BD.of_BP (BP_indicator (measurableSet_cell _) _)
  · exact BD.of_continuous continuous_const

lemma BP_pA (p q u : Fin k) (i : Pl k) : BP (P.pA l a b p q u i) := by
  refine (BP_const _).mul (BP_indicator ?_ _)
  rcases i with x | i
  · exact measurableSet_cell x
  · fin_cases i
    · exact measurableSet_singleton _
    · exact measurableSet_singleton _
    · exact measurableSet_cell _

lemma BD_pX (p q u : Fin k) (i : Pl k) : BD (P.pX l y p q u i) := by
  unfold Lay.pX
  split_ifs
  · exact BD.of_BP (BP_indicator (measurableSet_cell _) _)
  · rcases i with x | i
    · exact BD.of_BP (BP_den P _)
    · exact BD.of_continuous continuous_const

/-- The value of the background as a polynomial in the lengths of the cells. -/
theorem bg_poly {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) {yq : ℚ}
    {lbl : Fin k → ℕ} (hlbl : Function.Injective lbl) (hN : ∀ i, lbl i < N) (ha : ∀ i, lbl i ≠ a)
    (hb : ∀ i, lbl i ≠ b) (hv : Lvl z N yq a b) (h : Lens l yq) :
    NO c z N yq a b (P.den l yq P.s) (fun _ => none) =
      (k.factorial : ℂ) * ∑ q, ∑ p ∈ univ \ {q}, ∑ f : Fin k → Pl k,
        P.cf c p q f * ∏ u, (lenP l (f u) : ℂ) := by
  have hy1 : (yq : ℝ) < 1 := by exact_mod_cast hv.hy1
  rw [← NO_background hc hlbl hN ha hb hv (BD.of_BP (BP_den P P.s)) (cor_good P h), sum_NO_eq]
  congr 1
  refine sum_congr rfl fun q _ => sum_congr rfl fun p hp => ?_
  have hpq : p ≠ q := by simpa using hp
  simp only [NS_form P c hpq]
  have hK : BM fun w : Fin k → ℝ => Dc c p q w * P.den l yq P.s (w p) :=
    (BM_Dc c p q).mul (BM.comp_eval (BD.of_BP (BP_den P P.s)) p)
  rw [rep_congr (nu N) (measurable_posJ z yq b) 2 1 hK (fun u => if u = q then p else u)
    (fun u o => BP_oA P h p q u o) (fun u o => BD_oX P h p q u o)
    (a' := fun u i => P.pA l a b p q u i) (χ' := fun u i => P.pX l yq p q u i)
    (fun u i => BP_pA P p q u i) (fun u i => BD_pX P p q u i)
    (expand P h hv.hza hv.hzb hpq)]
  exact sum_congr rfl fun f _ => place_val P h hy1 hv.hza hv.hab hv.haN hv.hbN c hpq f

end LehmerLim
