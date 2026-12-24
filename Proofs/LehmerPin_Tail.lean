import Proofs.LehmerPin_Free

/-!
# Motions of the last letters

`tmot d` moves the last `d` letters of a sequence. A condition on all words of insertions, evaluated
at a sequence of length `d`, is a condition on sequences of full length whose last `d` entries are
given (`tail_words`).
-/

open Finset Module

namespace LehmerLim

/-- Motion of the last `d` letters with frequency `ξ`. -/
noncomputable def tmot (d : ℕ) (ξ : ℤ) : End ℂ Wv where
  toFun v j a := ∑ u : Fin j, if j ≤ u + d then (ξ : ℂ)⁻¹ *
    ((a u : ℂ) * v j a - ((a u + ξ : ℤ) : ℂ) * v j (Function.update a u (a u + ξ))) else 0
  map_add' v w := by
    funext j a
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by split_ifs <;> ring
  map_smul' c v := by
    funext j a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun u _ => by split_ifs <;> ring

lemma tmot_apply (d : ℕ) (ξ : ℤ) (v : Wv) (j : ℕ) (a : Fin j → ℤ) :
    tmot d ξ v j a = ∑ u : Fin j, if j ≤ u + d then (ξ : ℂ)⁻¹ *
      ((a u : ℂ) * v j a - ((a u + ξ : ℤ) : ℂ) * v j (Function.update a u (a u + ξ))) else 0 := rfl

lemma tmot_congr {d : ℕ} {ξ : ℤ} {v v' : Wv} {j : ℕ} (h : ∀ a, v j a = v' j a) (a : Fin j → ℤ) :
    tmot d ξ v j a = tmot d ξ v' j a := by simp only [tmot_apply, h]

lemma tmot_eq_motW (d : ℕ) (ξ : ℤ) (v : Wv) (a : Fin d → ℤ) : tmot d ξ v d a = motW ξ v d a := by
  rw [tmot_apply, motW_apply]
  exact sum_congr rfl fun u _ => if_pos (Nat.le_add_left _ _)

lemma tmot_two (d : ℕ) (ξ ζ : ℤ) (v : Wv) (a : Fin d → ℤ) :
    tmot d ξ (tmot d ζ v) d a = motW ξ (motW ζ v) d a := by
  rw [tmot_congr (tmot_eq_motW d ζ v), tmot_eq_motW]

lemma tmot_ins {d j : ℕ} (hj : d ≤ j) (k : ℕ) (ξ η : ℤ) (v : Wv) (a : Fin j → ℤ) :
    tmot d ξ (insW k η v) j a = insW k η (tmot d ξ v) j a := by
  rw [insW_apply, tmot_apply]
  simp only [insW_apply]
  by_cases h : j < k
  · simp only [if_pos h, tmot_apply]
    rw [Fin.sum_univ_succ, if_neg (by simp only [Fin.val_zero]; omega), zero_add]
    refine sum_congr rfl fun u _ => ?_
    simp only [Fin.cons_succ, ← Fin.cons_update, Fin.val_succ]
    exact if_congr (by omega) rfl rfl
  · simp [h]

lemma insL_snoc (k : ℕ) (v : Wv) (η : ℤ) : ∀ l : List ℤ,
    insL k v (l ++ [η]) = insL k (insW k η v) l
  | [] => rfl
  | _ :: l => by rw [List.cons_append, insL, insL, insL_snoc k v η l]

/-- From words of insertions to sequences of full length. -/
theorem tail_words {k d : ℕ} (ξ ζ : ℤ) (a₀ : Fin d → ℤ) : ∀ (n : ℕ) (v : Wv), d + n ≤ k →
    (∀ l : List ℤ, motW ξ (motW ζ (insL k v l)) d a₀ = 0) →
      ∀ b : Fin (d + n) → ℤ, (∀ i : Fin d, b ⟨n + i, by omega⟩ = a₀ i) →
        tmot d ξ (tmot d ζ v) (d + n) b = 0
  | 0, v, _, H, b, hb => by
    have h1 : b = a₀ := funext fun i => by rw [← hb i]; congr 1; ext; simp
    rw [h1]
    exact (tmot_two d ξ ζ v a₀).trans (H [])
  | n + 1, v, hk, H, b, hb => by
    have ih := tail_words (k := k) ξ ζ a₀ n (insW k (b 0) v) (by omega)
      (fun l => by rw [← insL_snoc]; exact H _) (Fin.tail b) fun i => by
        rw [← hb i, Fin.tail]; congr 1; ext; simp; omega
    have h1 : tmot d ξ (tmot d ζ (insW k (b 0) v)) (d + n) (Fin.tail b) =
        insW k (b 0) (tmot d ξ (tmot d ζ v)) (d + n) (Fin.tail b) := by
      rw [tmot_congr (tmot_ins (Nat.le_add_right d n) k ζ (b 0) v),
        tmot_ins (Nat.le_add_right d n)]
    rw [h1, insW_apply, if_pos (by omega), Fin.cons_self_tail] at ih
    exact ih

/-! ### Densities -/

/-- Motion of the last `d` letters, for functionals of densities. -/
noncomputable def dmt (d : ℕ) (ξ : ℤ) (F : DFun) : DFun := fun j χ =>
  ∑ u : Fin j, if j ≤ u + d then F j (Function.update χ u (opA ξ (χ u))) else 0

lemma SlotLin.dmt {F : DFun} (h : SlotLin F) (d : ℕ) (ξ : ℤ) : SlotLin (LehmerLim.dmt d ξ F) := by
  intro j q χ hχ a b f g hf hg
  unfold LehmerLim.dmt
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  split_ifs
  · rcases eq_or_ne u q with rfl | huq
    · simp only [Function.update_self, Function.update_idem]
      rw [opA_lin ξ a b hf hg]
      exact h j u χ hχ a b _ _ (opA_smooth ξ hf) (opA_smooth ξ hg)
    · simp only [Function.update_of_ne huq]
      rw [Function.update_comm huq.symm, Function.update_comm huq.symm,
        Function.update_comm huq.symm]
      exact h j q _ (smooth_upd hχ u (opA_smooth ξ (hχ u))) a b f g hf hg
  · ring

lemma toW_dmt {F : DFun} (hL : SlotLin F) (d : ℕ) {ξ : ℤ} (hξ : ξ ≠ 0) :
    toW (dmt d ξ F) = tmot d ξ (toW F) := by
  funext j a
  rw [tmot_apply]
  unfold dmt toW
  refine sum_congr rfl fun u _ => if_congr Iff.rfl ?_ rfl
  have e1 : Function.update (fun i => ch (a i)) u (ch (a u)) = fun i => ch (a i) :=
    Function.update_eq_self u _
  have e2 : Function.update (fun i => ch (a i)) u (ch (a u + ξ)) =
      fun i => ch (Function.update a u (a u + ξ) i) := by
    funext i
    rcases eq_or_ne i u with rfl | hi
    · simp
    · simp [hi]
  rw [opA_ch_eq hξ, hL j u _ (fun i => ch_smooth _) _ _ _ _ (ch_smooth _) (ch_smooth _), e1, e2]
  ring

/-- Two motions of the last `d` letters, at characters. -/
lemma toW_dmt_two (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) (d : ℕ) {ξ ζ : ℤ} (hξ : ξ ≠ 0) (hζ : ζ ≠ 0) :
    tmot d ξ (tmot d ζ (fourW k c)) = toW (dmt d ξ (dmt d ζ (dfunOf k c))) := by
  rw [toW_dmt ((slotLin_dfunOf k c).dmt d ζ) d hξ, toW_dmt (slotLin_dfunOf k c) d hζ, fourW]

/-! ### Admissible pairs of frequencies -/

/-- The conditions for two frequencies `l`, `h` of the two low elements: the two leading functionals
at `(f, g)` vanish on all states. -/
def LowZero (k : ℕ) (w : Wv) (f g l h : ℤ) : Prop :=
  ∀ E, AdmE E → motW l (motW h (stE k w E)) 2 ![f, g] = 0 ∧
    motW l (motW h (stE k w E)) 3 ![0, f, g] = 0

lemma cons_zero_two (f g : ℤ) : (Fin.cons 0 ![f, g] : Fin 3 → ℤ) = ![0, f, g] := by
  funext i; fin_cases i <;> rfl

/-- The element that balances `x` has frequency `p`, the element that balances `x'` has frequency
`-g B`; the free elements join the first group. -/
theorem lowZero_x {k : ℕ} (hk : 2 < k) {w : Wv} (hw : BalZero k w) {f g p : ℤ} (hf : f ≠ 0)
    (hg : g ≠ 0) {B : ℕ} (hB : 1 < B) {A : ℚ} (hA : (p : ℚ) = -f * A) (hA1 : 1 < A) :
    (A < B → LowZero k w f g p (-g * B)) ∧ ((B : ℚ) < A → LowZero k w f g (-g * B) p) := by
  have hp : p ≠ 0 := by
    rintro rfl
    have : (f : ℚ) ≠ 0 := by exact_mod_cast hf
    have h2 : -(f : ℚ) * A = 0 := by rw [← hA]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact this (neg_eq_zero.mp h)
    · linarith
  have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have hB0' : (B : ℤ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have hq : -g * (B : ℤ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hg) hB0'
  have hfq : (f : ℚ) ≠ 0 := by exact_mod_cast hf
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hgB : ((-g * (B : ℤ) : ℤ) : ℚ) / ((B : ℕ) : ℚ) + g = 0 := by push_cast; field_simp; ring
  have key : ∀ E, AdmE E → ∃ s : ℕ → ℚ, Filter.Tendsto (fun n => (s n : ℝ)) Filter.atTop (nhds A) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (E.map fun e => (e.1 : ℚ) / (e.2 * n)).sum + (p : ℚ) / s n + f = 0 := by
    intro E _
    set σ : ℚ := (E.map fun e => (e.1 : ℚ) / e.2).sum with hσ
    refine ⟨fun n => -p / (f + σ / n), ?_, ?_⟩
    · have h1 : Filter.Tendsto (fun n : ℕ => ((f : ℝ) + (σ : ℝ) / n)) Filter.atTop (nhds (f : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (f : ℝ))).add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      have h2 := (tendsto_const_nhds (x := -(p : ℝ))).div h1 (by exact_mod_cast hf)
      have h3 : -(p : ℝ) / f = (A : ℝ) := by
        have h4 : -(p : ℚ) / f = A := by rw [hA]; field_simp
        exact_mod_cast h4
      rw [h3] at h2
      refine h2.congr fun n => ?_
      push_cast; rfl
    · have h1 : Filter.Tendsto (fun n : ℕ => ((f : ℝ) + (σ : ℝ) / n)) Filter.atTop (nhds (f : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (f : ℝ))).add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      filter_upwards [h1.eventually_ne (by exact_mod_cast hf : (f : ℝ) ≠ 0)] with n hn
      have hn' : (f : ℚ) + σ / n ≠ 0 := by exact_mod_cast hn
      have h2 : (E.map fun e => (e.1 : ℚ) / (e.2 * n)).sum = σ / n := by
        rw [hσ, div_eq_mul_inv, ← List.sum_map_mul_right]
        congr 1
        refine List.map_congr_left fun e _ => ?_
        rw [div_mul_eq_div_div, div_eq_mul_inv _ (n : ℚ)]
      rw [h2, neg_div, div_neg, div_div_cancel₀ hpq]
      ring
  have hcB : Filter.Tendsto (fun _ : ℕ => (((B : ℚ)) : ℝ)) Filter.atTop (nhds ((B : ℝ))) := by
    simp
  have fin : ∀ (E : List (ℤ × ℚ)) (l h : ℤ),
      motW l (motW h (stE k w E)) 2 ![f, g] = 0 ∧
        insW k 0 (motW l (motW h (stE k w E))) 2 ![f, g] = 0 →
      motW l (motW h (stE k w E)) 2 ![f, g] = 0 ∧ motW l (motW h (stE k w E)) 3 ![0, f, g] = 0 := by
    rintro E l h ⟨h1, h2⟩
    rw [insW_apply, if_pos hk, cons_zero_two] at h2
    exact ⟨h1, h2⟩
  constructor
  · intro hAB E hE
    obtain ⟨s, hs, hsum⟩ := key E hE
    refine fin E _ _ (low_core hw hf hg E hE.1 hE.2.1 hE.2.2 true hp hq false true
      (s := s) (r := fun _ => (B : ℚ)) hs hcB (by exact_mod_cast hA1) (by exact_mod_cast hAB)
      (Filter.Eventually.of_forall fun n => ⟨by simp, fun _ => ⟨B, rfl⟩⟩) ?_ ?_)
    · filter_upwards [hsum] with n hn
      simpa using hn
    · refine Filter.Eventually.of_forall fun n => ?_
      simpa using hgB
  · intro hBA E hE
    obtain ⟨s, hs, hsum⟩ := key E hE
    refine fin E _ _ (low_core hw hf hg E hE.1 hE.2.1 hE.2.2 true hq hp true false
      (s := fun _ => (B : ℚ)) (r := s) hcB hs (by exact_mod_cast hB) (by exact_mod_cast hBA)
      (Filter.Eventually.of_forall fun n => ⟨fun _ => ⟨B, rfl⟩, by simp⟩) ?_ ?_)
    · filter_upwards [hsum] with n hn
      simpa using hn
    · refine Filter.Eventually.of_forall fun n => ?_
      simpa using hgB

end LehmerLim
