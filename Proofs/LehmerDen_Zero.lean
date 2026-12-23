import Proofs.LehmerDen_JumpW
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# The jump functional vanishes on the limit space

If the limit functional vanishes at all resonant points, the jump functional `NN`, summed over all
assignments of the elements, vanishes at rational positions with a nonzero total frequency.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

/-- The coefficient vectors whose limit functionals vanish at the resonant points. -/
def InLim (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) : Prop :=
  ∀ r, 1 ≤ r → ∀ (η : Fin r → ℤ) (w : Fin r → ℚ), Resonant η w →
    limM k c (List.ofFn fun i => (η i, (w i : ℝ))) = 0

/-- Vanishing for lists. -/
lemma InLim.list {k : ℕ} {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) {l : List ℕ} (hl : l ≠ [])
    {ξ : ℕ → ℤ} {z : ℕ → ℝ} {w : ℕ → ℚ} {N : ℕ} (hz : ∀ i ∈ l, z i = w i) (h : Adm z ξ N l)
    (hs : (l.map fun i => (ξ i : ℚ) / w i).sum = 0) :
    limM k c (l.map fun i => (ξ i, z i)) = 0 := by
  have h1 : (l.map fun i => (ξ i, z i)) =
      List.ofFn fun i : Fin l.length => (ξ (l.get i), (w (l.get i) : ℝ)) := by
    rw [show (List.ofFn fun i : Fin l.length => (ξ (l.get i), (w (l.get i) : ℝ))) =
      (List.ofFn l.get).map fun i => (ξ i, (w i : ℝ)) by rw [List.map_ofFn]; rfl, List.ofFn_get]
    exact List.map_congr_left fun i hi => by rw [hz i hi]
  have hm : ∀ i : Fin l.length, l.get i ∈ l := fun i => List.get_mem l i
  rw [h1]
  refine hc l.length (List.length_pos_iff.mpr hl) _ _ ⟨?_, ?_, ?_, fun i => h.ne _ (hm i), ?_⟩
  · intro i j hij
    have := (List.pairwise_iff_get.mp h.anti) i j hij
    rw [hz _ (hm i), hz _ (hm j)] at this
    exact_mod_cast this
  · intro i
    have := h.pos _ (hm i)
    rw [hz _ (hm i)] at this
    exact_mod_cast this
  · intro i
    have := h.lt_one _ (hm i)
    rw [hz _ (hm i)] at this
    exact_mod_cast this
  · rw [← hs, ← List.sum_ofFn]
    congr 1
    rw [show (List.ofFn fun i : Fin l.length => (ξ (l.get i) : ℚ) / w (l.get i)) =
      (List.ofFn l.get).map fun i => (ξ i : ℚ) / w i by rw [List.map_ofFn]; rfl, List.ofFn_get]

/-- The jump functional vanishes at rational positions. -/
theorem NN_sum_zero {k : ℕ} {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) {ξ : ℕ → ℤ}
    {w : ℕ → ℚ} {yq : ℚ} {N a b : ℕ} {a0 : ℤ} {Λ R : List ℕ}
    (hA : Adm (fun i => (w i : ℝ)) ξ N (Λ.reverse ++ R)) (hy : 0 < yq) (hy1 : yq < 1)
    (hab : a ≠ b) (haN : a < N) (hbN : b < N) (hwa : w a = yq) (hwb : w b = yq)
    (haΛ : a ∉ Λ) (hbΛ : b ∉ Λ) (haR : a ∉ R) (hbR : b ∉ R) (hΛ : ∀ j ∈ Λ, yq < w j)
    (hR : ∀ j ∈ R, w j < yq)
    (hne : (a0 : ℚ) + yq * ((Λ.reverse ++ R).map fun i => (ξ i : ℚ) / w i).sum ≠ 0) :
    (sumA k Λ fun JL => sumA k R fun JR =>
      NN c (fun i => (w i : ℝ)) ξ N (yq : ℝ) a b a0 JL JR) = 0 := by
  set C : ℚ := ((Λ.reverse ++ R).map fun i => (ξ i : ℚ) / w i).sum with hC
  set E : ℚ := a0 + yq * C with hE
  obtain ⟨s, hs, hsE⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ E = s * |E| := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; push_cast; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; push_cast; ring⟩
  have hss : (s : ℚ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have he : 0 < |E| := abs_pos.mpr hne
  obtain ⟨m0, hm0⟩ := exists_nat_gt |yq * C|
  have hsD : -|yq * C| ≤ s * (yq * C) := by
    rcases hs with rfl | rfl
    · simpa using neg_abs_le (yq * C)
    · have := le_abs_self (yq * C); push_cast; linarith
  let Q : ℕ → ℚ := fun m => m + m0 + s * (yq * C)
  have hQ : ∀ m, 0 < Q m := fun m => by
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    simp only [Q]; linarith
  let M : ℕ → ℤ := fun m => s * (m + m0)
  let tq : ℕ → ℚ := fun m => yq - yq * |E| / Q m
  have hty : ∀ m, tq m < yq := fun m => by
    have : 0 < yq * |E| / Q m := div_pos (mul_pos hy he) (hQ m)
    simp only [tq]; linarith
  have hQt : Tendsto (fun m => ((Q m : ℚ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + ((m0 : ℝ) + ((s * (yq * C) : ℚ) : ℝ))) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine h1.congr fun m => ?_
    simp only [Q]; push_cast; ring
  have ht : Tendsto (fun m => ((tq m : ℚ) : ℝ)) atTop (𝓝 (yq : ℝ)) := by
    have h1 := (tendsto_const_nhds (x := (yq : ℝ))).sub
      ((tendsto_const_nhds (x := (yq : ℝ) * ((|E| : ℚ) : ℝ))).div_atTop hQt)
    rw [sub_zero] at h1
    refine h1.congr fun m => ?_
    simp only [tq]; push_cast; ring
  have hMabs : ∀ m, |M m| = (m + m0 : ℕ) := fun m => by
    simp only [M]
    rw [abs_mul]
    have : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [this, one_mul]
    push_cast
    exact abs_of_nonneg (by positivity)
  have hM : Tendsto (fun m => |M m|) atTop atTop := by
    simp only [hMabs]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m0)
  have hyR : (0 : ℝ) < yq := by exact_mod_cast hy
  have hp := List.pairwise_append.mp hA.anti
  have ev : ∀ᶠ m in atTop, (∀ j ∈ R, (w j : ℝ) < tq m) ∧ (0 : ℝ) < tq m := by
    refine Filter.Eventually.and ?_ (ht.eventually (lt_mem_nhds hyR))
    have : ∀ᶠ m in atTop, ∀ j ∈ R.toFinset, (w j : ℝ) < tq m :=
      (eventually_all_finset _).mpr fun j hj => ht.eventually (lt_mem_nhds (by
        exact_mod_cast hR j (List.mem_toFinset.mp hj)))
    exact this.mono fun m hm j hj => hm j (List.mem_toFinset.mpr hj)
  -- the positions and frequencies of the lists
  have zU_ne : ∀ (m : ℕ) (i : ℕ), i ≠ b → zU (fun i => (w i : ℝ)) b (tq m) i = w i := fun m i hi => by
    rw [zU, Function.update_of_ne hi]
  have neb : ∀ i ∈ Λ.reverse ++ R, i ≠ b ∧ i ≠ a := fun i hi => by
    rcases List.mem_append.mp hi with hi | hi
    · exact ⟨fun he => hbΛ (he ▸ List.mem_reverse.mp hi), fun he => haΛ (he ▸ List.mem_reverse.mp hi)⟩
    · exact ⟨fun he => hbR (he ▸ hi), fun he => haR (he ▸ hi)⟩
  have hAdm : ∀ᶠ m in atTop, Adm (zU (fun i => (w i : ℝ)) b (tq m)) (xU ξ a b a0 (M m)) N
      (Λ.reverse ++ a :: b :: R) := by
    filter_upwards [ev, eventually_ne hM, eventually_ne (tendsto_abs_sub a0 hM)] with m hm hm1 hm2
    have zb : zU (fun i => (w i : ℝ)) b (tq m) b = tq m := by rw [zU, Function.update_self]
    have za : zU (fun i => (w i : ℝ)) b (tq m) a = yq := by rw [zU_ne m a hab, hwa]
    have htm : ((tq m : ℚ) : ℝ) < yq := by exact_mod_cast hty m
    have hy1R : (yq : ℝ) < 1 := by exact_mod_cast hy1
    have hall : ∀ {P : ℕ → Prop}, (∀ i ∈ Λ.reverse ++ R, P i) → P a → P b →
        ∀ i ∈ Λ.reverse ++ a :: b :: R, P i := by
      intro P h1 h2 h3 i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact h1 i (List.mem_append_left _ hi)
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact h2
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact h3
          · exact h1 i (List.mem_append_right _ hi)
    refine ⟨?_, hall hA.lt haN hbN, hall (fun i hi => ?_) (by rw [za]; exact hyR)
      (by rw [zb]; exact hm.2), hall (fun i hi => ?_) (by rw [za]; exact hy1R)
      (by rw [zb]; exact htm.trans hy1R), hall (fun i hi => ?_) (by rw [xU_a hab]; exact hm1)
      (by rw [xU_b]; exact hm2)⟩
    · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · refine hp.1.imp_of_mem fun {i j} hi hj hij => ?_
        rw [zU_ne m i (neb i (List.mem_append_left _ hi)).1,
          zU_ne m j (neb j (List.mem_append_left _ hj)).1]
        exact hij
      · refine List.pairwise_cons.mpr ⟨fun j hj => ?_, List.pairwise_cons.mpr ⟨fun j hj => ?_, ?_⟩⟩
        · rw [za]
          rcases List.mem_cons.mp hj with rfl | hj
          · rw [zb]; exact htm
          · rw [zU_ne m j (neb j (List.mem_append_right _ hj)).1]; exact_mod_cast hR j hj
        · rw [zb, zU_ne m j (neb j (List.mem_append_right _ hj)).1]; exact hm.1 j hj
        · refine hp.2.1.imp_of_mem fun {i j} hi hj hij => ?_
          rw [zU_ne m i (neb i (List.mem_append_right _ hi)).1,
            zU_ne m j (neb j (List.mem_append_right _ hj)).1]
          exact hij
      · intro i hi j hj
        have hi' : (yq : ℝ) < w i := by exact_mod_cast hΛ i (List.mem_reverse.mp hi)
        rw [zU_ne m i (neb i (List.mem_append_left _ hi)).1]
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [za]; exact hi'
        · rcases List.mem_cons.mp hj with rfl | hj
          · rw [zb]; exact htm.trans hi'
          · rw [zU_ne m j (neb j (List.mem_append_right _ hj)).1]
            exact lt_trans (by exact_mod_cast hR j hj) hi'
    · rw [zU_ne m i (neb i hi).1]; exact hA.pos i hi
    · rw [zU_ne m i (neb i hi).1]; exact hA.lt_one i hi
    · rw [xU, Function.update_of_ne (neb i hi).1, Function.update_of_ne (neb i hi).2]
      exact hA.ne i hi
  have hlim := tendsto_jump c (ξ := ξ) (N := N) (a0 := a0) (z := fun i => (w i : ℝ))
    (t := fun m => ((tq m : ℚ) : ℝ)) hyR (by exact_mod_cast hy1) hab (by simp only [hwa])
    (by simp only [hwb]) ht (fun m => by exact_mod_cast hty m) haΛ hbΛ haR hbR
    (fun j hj => by exact_mod_cast hR j hj) hM hAdm
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hAdm, ev] with m hm hev
  have h0 : limM k c ((Λ.reverse ++ a :: b :: R).map fun i =>
      (xU ξ a b a0 (M m) i, zU (fun i => (w i : ℝ)) b (tq m) i)) = 0 := by
    refine hc.list (by simp) (w := Function.update w b (tq m)) (fun i _ => ?_) hm ?_
    · unfold zU
      rcases eq_or_ne i b with rfl | hi
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    · have h1 : ∀ i ∈ Λ.reverse ++ R, ((xU ξ a b a0 (M m) i : ℤ) : ℚ) / Function.update w b (tq m) i
          = (ξ i : ℚ) / w i := fun i hi => by
        rw [xU, Function.update_of_ne (neb i hi).1, Function.update_of_ne (neb i hi).2,
          Function.update_of_ne (neb i hi).1]
      have h2 := List.map_congr_left fun i (hi : i ∈ Λ.reverse) => h1 i (List.mem_append_left _ hi)
      have h3 := List.map_congr_left fun i (hi : i ∈ R) => h1 i (List.mem_append_right _ hi)
      rw [List.map_append, List.map_cons, List.map_cons, h2, h3, List.sum_append, List.sum_cons,
        List.sum_cons, xU_a hab, xU_b, Function.update_of_ne hab, Function.update_self, hwa]
      have h4 : (Λ.reverse.map fun i => (ξ i : ℚ) / w i).sum +
          (R.map fun i => (ξ i : ℚ) / w i).sum = C := by
        rw [hC, List.map_append, List.sum_append]
      have htp : (0 : ℚ) < tq m := by exact_mod_cast hev.2
      have hq := (hQ m).ne'
      have e1 : (a0 : ℚ) = s * |E| - yq * C := by rw [← hsE, hE]; ring
      have e2 : ((M m : ℤ) : ℚ) = s * Q m - yq * C := by
        simp only [M, Q]; push_cast
        linear_combination (-(yq * C)) * hss
      have e3 : tq m * Q m = yq * (Q m - |E|) := by
        simp only [tq]; field_simp
      have e4 : ((a0 - M m : ℤ) : ℚ) / tq m = -(s * Q m / yq) := by
        rw [div_eq_iff htp.ne', Int.cast_sub, e1, e2]
        field_simp
        linear_combination (s : ℚ) * e3
      rw [e4, e2]
      field_simp
      linear_combination yq * h4
  rw [h0, mul_zero, mul_zero]

end LehmerLim
