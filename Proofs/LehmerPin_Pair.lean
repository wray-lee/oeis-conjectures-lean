import Proofs.LehmerPin_Run

/-!
# Two marked letters at adjacent positions

A step that is applied to the component with `j + 1` letters only and read at a state with `j`
letters inserts a marked letter. Two such steps at the places with `m n` and `m n - 1` ranks put the
last two letters at adjacent positions. `pin_lim` computes the limit of the resulting numbers.
-/

open Finset Filter Topology

namespace LehmerLim

open private agree_stepC tendsto_atTop_of_ratio convF_stepUN eventually_good evF_smul stepC_gr
  SuppLe.gr SuppLe.stepUN GoodF.gr GoodF.smul mulF_smul insG_smul derF_smul convF_zero from Proofs.LehmerFin_Limit

/-- The component of the states with `i` letters. -/
def only (i : ℕ) (F : FFam) : FFam := fun j s g => if j = i then F j s g else 0

/-- The component of the states with `i` letters. -/
def onlyF (i : ℕ) (Φ : Fam) : Fam := fun j s => if j = i then Φ j s else 0

lemma evF_onlyF (i : ℕ) (Φ : Fam) : evF (onlyF i Φ) = only i (evF Φ) := by
  funext j s g
  unfold evF onlyF only
  split_ifs
  · rfl
  · simp [ev]

lemma gr_onlyF (c : ℂ) (i : ℕ) (Φ : Fam) : onlyF i (gr c Φ) = gr c (onlyF i Φ) := by
  funext j s
  change (if j = i then c ^ j • Φ j s else 0) = c ^ j • (if j = i then Φ j s else 0)
  rw [smul_ite, smul_zero]

lemma onlyF_smul (c : ℂ) (i : ℕ) (Φ : Fam) : onlyF i (c • Φ) = c • onlyF i Φ := by
  funext j s
  simp only [onlyF, Pi.smul_apply]
  split_ifs
  · rfl
  · rw [smul_zero]

lemma stepC_smul (ξ : ℤ) (m : ℕ) (c : ℂ) (Φ : Fam) : stepC ξ m (c • Φ) = c • stepC ξ m Φ := by
  have h1 : opIF ξ m (c • Φ) = c • opIF ξ m Φ := by
    funext j s
    change ∑ i, insG i ((zeta ξ m)⁻¹ • mulF (m + 1) _ (c • Φ (j + 1) (i, s))) = c • ∑ i, _
    rw [smul_sum]
    exact sum_congr rfl fun i _ => by rw [mulF_smul, smul_comm, insG_smul]
  have h2 : opDF ξ m (c • Φ) = c • opDF ξ m Φ := by
    funext j s
    simp only [opDF, Pi.smul_apply, derF_smul, mulF_smul, smul_sum]
  rw [stepC, stepC, h1, h2, smul_add, smul_comm]

lemma Agree.only{N : ℕ} {F F' : FFam} (h : Agree N F F') (i : ℕ) :
    Agree N (only i F) (only i F') := fun j t g hg => by
  unfold LehmerLim.only
  split_ifs
  · exact h j t g hg
  · rfl

lemma SuppLe.onlyF {k : ℕ} {Φ : Fam} (h : SuppLe k Φ) (i : ℕ) : SuppLe k (onlyF i Φ) :=
  fun j hj s => by
    unfold LehmerLim.onlyF
    split_ifs
    · exact h j hj s
    · rfl

lemma convF_onlyF {Φ : ℕ → Fam} {Ψ : Fam} (h : ConvF Φ Ψ) (i : ℕ) :
    ConvF (fun n => onlyF i (Φ n)) (onlyF i Ψ) := fun j s => by
  by_cases hj : j = i
  · have h1 : ∀ Φ : Fam, onlyF i Φ j s = Φ j s := fun Φ => if_pos hj
    simp only [h1]
    exact h j s
  · have h1 : ∀ Φ : Fam, onlyF i Φ j s = 0 := fun Φ => if_neg hj
    simp only [h1]
    exact convF_zero j s

/-- With no letters present the value does not depend on the number of unmarked letters. -/
lemma evF_nil (Φ : Fam) (g : Fin (0 + 1) → ℕ) : evF Φ 0 () g = valE Φ := by
  unfold evF ev valE
  refine tsum_congr fun b => ?_
  have h : EB b g = 1 := by
    unfold EB
    have h1 : ∏ i : Fin (0 + 1), (g i + 1).ascFactorial (b i) =
        (∑ i : Fin (0 + 1), (g i + 1)).ascFactorial (∑ i, b i) := by simp
    rw [h1]
    refine div_self ?_
    exact_mod_cast (ascFactorial_pos_of_pos (by simp)).ne'
  rw [h, mul_one]

lemma tendsto_pred_ratio {y : ℝ} (hy : 0 < y) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 y)) :
    Tendsto (fun n => ((m n - 1 : ℕ) : ℝ) / n) atTop (𝓝 y) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 := hm.sub h1
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [(tendsto_atTop_of_ratio hy hm).eventually_ge_atTop 1] with n hn
  rw [Nat.cast_sub hn, sub_div, Nat.cast_one]

lemma opD_eq_zero (ξ : ℤ) {Φ : Fam} {j : ℕ} {s : Slots j} (h : Φ j s = 0) : opD ξ Φ j s = 0 := by
  unfold opD
  refine sum_eq_zero fun i _ => ?_
  rw [h]
  funext e
  simp [mulA, derA]

lemma opU_onlyF (ξ : ℤ) (y : ℝ) (Φ : Fam) (j : ℕ) (s : Slots j) :
    opU ξ y (onlyF (j + 1) Φ) j s = opI ξ Φ j s := by
  have h1 : opD ξ (onlyF (j + 1) Φ) j s = 0 :=
    opD_eq_zero ξ (if_neg (Nat.ne_of_lt (Nat.lt_succ_self j)))
  have h2 : opI ξ (onlyF (j + 1) Φ) j s = opI ξ Φ j s :=
    sum_congr rfl fun i _ => congrArg (fun a => insG i (mulA (chiA ξ (i.1 + 1)) a))
      (if_pos rfl : onlyF (j + 1) Φ (j + 1) (i, s) = Φ (j + 1) (i, s))
  calc opU ξ y (onlyF (j + 1) Φ) j s
      = opI ξ (onlyF (j + 1) Φ) j s + (y : ℂ)⁻¹ • opD ξ (onlyF (j + 1) Φ) j s := rfl
    _ = _ := by rw [h1, h2, smul_zero, add_zero]

/-- The two insertions in the limit. -/
lemma valE_pair (f g : ℤ) (y : ℝ) (Ψ : Fam) :
    valE (opU g y (onlyF 1 (opU f y (onlyF 2 Ψ)))) = valE (opI g (opI f Ψ)) := by
  have h : opU g y (onlyF (0 + 1) (opU f y (onlyF 2 Ψ))) 0 () = opI g (opI f Ψ) 0 () :=
    (opU_onlyF g y _ 0 ()).trans <| sum_congr rfl fun i _ =>
      congrArg (fun a => insG i (mulA (chiA g (i.1 + 1)) a)) (opU_onlyF f y Ψ 1 (i, ()))
  exact tsum_congr fun b => congrFun h b

/-- The number obtained when the last two letters are put at the places with `m` and `m - 1` ranks,
with the characters of frequencies `f` and `g`. -/
noncomputable def pinV (f g : ℤ) (m : ℕ) (F : FFam) : ℂ :=
  avg (m - 1) (fun l => zeta g (m - 1) ^ l)
    (only 1 (avg m (fun l => zeta f m ^ l) (only 2 F))) 0 () fun _ => m - 2

theorem pin_lim {k : ℕ} {y : ℝ} (hy : 0 < y) {f g : ℤ} (hf : f ≠ 0) (hg : g ≠ 0) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 y)) {X : ℕ → Fam} {Ψ : Fam}
    (hs : ∀ n, SuppLe k (X n)) (hX : ConvF X Ψ) {F : ℕ → FFam}
    (hF : ∀ᶠ n : ℕ in atTop, Agree (m n) (F n) (evF (gr (n : ℂ)⁻¹ (X n)))) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ 2 * pinV f g (m n) (F n)) atTop
      (𝓝 (valE (opI g (opI f Ψ)))) := by
  have htop := tendsto_atTop_of_ratio hy hm
  let Y : ℕ → Fam := fun n => onlyF 1 (stepUN f n (m n) (onlyF 2 (X n)))
  have hY : ConvF Y (onlyF 1 (opU f y (onlyF 2 Ψ))) :=
    convF_onlyF (convF_stepUN hf hy hm (convF_onlyF hX 2)) 1
  have hXs : ∀ n, SuppLe k (onlyF 2 (X n)) := fun n => (hs n).onlyF 2
  have hYs : ∀ n, SuppLe k (Y n) := fun n => (SuppLe.stepUN (hXs n) f n (m n)).onlyF 1
  have hZ := convF_stepUN hg hy (tendsto_pred_ratio hy hm) hY
  rw [← valE_pair f g y Ψ]
  refine (tendsto_valE hZ).congr' ?_
  filter_upwards [hF, eventually_good hXs (convF_onlyF hX 2), eventually_good hYs hY,
    eventually_ge_atTop 1, htop.eventually_ge_atTop (64 * (k + 3) * f.natAbs),
    htop.eventually_ge_atTop (64 * (k + 3) * g.natAbs + 1), htop.eventually_ge_atTop 2]
    with n hFn hg1 hg2 hn hb1 hb2 hm2
  obtain ⟨N, hN⟩ : ∃ N, m n = N + 2 := ⟨m n - 2, by omega⟩
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : Agree (N + 1 + 1) (only 2 (F n)) (evF (gr (n : ℂ)⁻¹ (onlyF 2 (X n)))) := by
    rw [← gr_onlyF, evF_onlyF]
    have := hFn.only 2
    rwa [hN] at this
  have h2 := agree_stepC hf (GoodF.gr hg1 (n : ℂ)⁻¹) (SuppLe.gr (hXs n) _) (N := N + 1)
    (by omega) h1
  rw [stepC_gr (by omega)] at h2
  have h3 : Agree (N + 1) (only 1 (avg (N + 1 + 1) (fun l => zeta f (N + 1 + 1) ^ l)
      (only 2 (F n)))) (evF ((n : ℂ)⁻¹ • gr (n : ℂ)⁻¹ (Y n))) := by
    have := h2.only 1
    rw [← evF_onlyF, onlyF_smul, gr_onlyF] at this
    simpa only [Y, hN] using this
  have h4 := agree_stepC hg (GoodF.smul (GoodF.gr hg2 (n : ℂ)⁻¹) (n : ℂ)⁻¹)
    (fun j hj s => by
      have := SuppLe.gr (hYs n) (n : ℂ)⁻¹ j hj s
      rw [Pi.smul_apply, Pi.smul_apply, this, smul_zero]) (N := N) (by omega) h3
  have h5 := h4 0 () (fun _ => N) (by simp)
  have h6 : stepC g (N + 1) ((n : ℂ)⁻¹ • gr (n : ℂ)⁻¹ (Y n)) =
      (n : ℂ)⁻¹ • stepC g (N + 1) (gr (n : ℂ)⁻¹ (Y n)) := stepC_smul _ _ _ _
  have h7 : pinV f g (m n) (F n) = (n : ℂ)⁻¹ * ((n : ℂ)⁻¹ *
      valE (stepUN g n (m n - 1) (Y n))) := by
    have e1 : m n - 1 = N + 1 := by omega
    have e2 : m n - 2 = N := by omega
    unfold pinV
    rw [e1, e2, hN]
    refine h5.trans ?_
    rw [h6, stepC_gr (by omega), evF_smul, evF_smul]
    change (n : ℂ)⁻¹ * ((n : ℂ)⁻¹ * evF (gr (n : ℂ)⁻¹ _) 0 () _) = _
    rw [evF_nil]
    simp [valE, gr]
  rw [h7]
  field_simp

end LehmerLim
