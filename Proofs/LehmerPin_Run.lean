import Proofs.LehmerFin_Limit
import Batteries.Tactic.OpenPrivate

/-!
# The recursion stopped at an intermediate position

`run_fam` is the version of the limit theorem for Fourier coefficients in which the recursion stops
at a position `y` instead of the last place. The state functions at that position converge to the
family `runP k y y₀ l Ψ`.
-/

open Finset Filter Topology

namespace LehmerLim

open private avg_smul agree_stepC agree_runB convF_blockF tendsto_atTop_of_ratio convF_stepUN
  eventually_good_iter evF_smul stepC0_iter_gr stepC_gr SuppLe.gr SuppLe.blockF SuppLe.stepUN
  from Proofs.LehmerFin_Limit

/-- The word of operators for the list of pairs (frequency, position), from `y₀` down to `y`. -/
noncomputable def runP (k : ℕ) (y : ℝ) : ℝ → List (ℤ × ℝ) → Fam → Fam
  | y₀, [], Φ => expI0 k (y₀ - y) Φ
  | y₀, (ξ, z) :: l, Φ => runP k y z l (opU ξ z (expI0 k (y₀ - z) Φ))

lemma runB_add (W : ℕ → ℕ → ℂ) : ∀ (a b N : ℕ) (F : FFam),
    runB W (a + b) N F = runB W b (N - a) (runB W a N F)
  | 0, b, N, F => by rw [Nat.zero_add]; rfl
  | a + 1, b, N, F => by
    rw [Nat.add_right_comm, runB, runB, runB_add W a b, Nat.sub_sub, Nat.add_comm 1 a]

lemma runB_smul (W : ℕ → ℕ → ℂ) (c : ℂ) : ∀ (x N : ℕ) (F : FFam),
    runB W x N (c • F) = c • runB W x N F
  | 0, _, _ => rfl
  | x + 1, N, F => by rw [runB, runB, avg_smul, runB_smul W c x]

lemma runB_congr {W W' : ℕ → ℕ → ℂ} : ∀ (x N : ℕ) (F : FFam),
    (∀ N' ≤ N, W N' = W' N') → runB W x N F = runB W' x N F
  | 0, _, _, _ => rfl
  | x + 1, N, F, h => by
    rw [runB, runB, h N le_rfl]
    exact runB_congr x (N - 1) _ fun N' h1 => h N' (h1.trans (Nat.sub_le N 1))

/-- The recursion from the place with `M n` ranks to the place with `M' n` ranks. -/
theorem run_fam (k : ℕ) {y : ℝ} {M' : ℕ → ℕ}
    (hM' : Tendsto (fun n => (M' n : ℝ) / n) atTop (𝓝 y)) :
    ∀ (r : ℕ) (z : Fin r → ℝ) (ξ : Fin r → ℤ) (m : ℕ → Fin r → ℕ),
    (∀ i, 0 < z i) → (∀ i, ξ i ≠ 0) → (∀ᶠ n in atTop, StrictAnti (m n)) →
    (∀ i, Tendsto (fun n => (m n i : ℝ) / n) atTop (𝓝 (z i))) →
    (∀ᶠ n in atTop, ∀ i, M' n < m n i) →
    ∀ (y₀ : ℝ) (M : ℕ → ℕ), Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 y₀) →
    (∀ᶠ n in atTop, ∀ i, m n i ≤ M n) → (∀ᶠ n in atTop, M' n ≤ M n) →
    ∀ (Φ : ℕ → Fam) (Ψ : Fam), (∀ n, SuppLe k (Φ n)) → ConvF Φ Ψ →
    ∀ F : ℕ → FFam, (∀ᶠ n in atTop, Agree (M n) (F n) (evF (gr (n : ℂ)⁻¹ (Φ n)))) →
    ∃ X : ℕ → Fam, (∀ n, SuppLe k (X n)) ∧
      ConvF X (runP k y y₀ (List.ofFn fun i => (ξ i, z i)) Ψ) ∧
      ∀ᶠ n : ℕ in atTop, Agree (M' n)
        ((n : ℂ) ^ r • runB (Wt (m n) ξ) (M n - M' n) (M n) (F n)) (evF (gr (n : ℂ)⁻¹ (X n))) := by
  intro r
  induction r with
  | zero =>
    intro z ξ m _ _ _ _ _ y₀ M hM _ hMM Φ Ψ hs hΦ F hF
    rw [List.ofFn_zero, runP]
    have hdiff : Tendsto (fun n => ((M n - M' n : ℕ) : ℝ) / n) atTop (𝓝 (y₀ - y)) := by
      refine (hM.sub hM').congr' ?_
      filter_upwards [hMM] with n hn
      rw [Nat.cast_sub hn, sub_div]
    refine ⟨fun n => blockF k (n : ℂ)⁻¹ (M n - M' n) (Φ n), fun n => SuppLe.blockF (hs n) _ _,
      convF_blockF hdiff hΦ, ?_⟩
    filter_upwards [hF, eventually_good_iter hs hΦ, hMM] with n hFn hg hn
    have hW : ∀ N, Wt (m n) ξ N = fun _ => 1 := fun N => by funext l; simp [Wt]
    have hMx : M' n + (M n - M' n) = M n := by omega
    have h := agree_runB (W := Wt (m n) ξ) (M' n) (M n - M' n) (F n) _ hg (fun N _ _ => hW N)
      (by rw [hMx]; exact hFn)
    rw [hMx, stepC0_iter_gr (hs n)] at h
    rw [pow_zero, one_smul]
    exact h
  | succ r ih =>
    intro z ξ m hz hξ hanti hm hlow y₀ M hM hle hMM Φ Ψ hs hΦ F hF
    rw [List.ofFn_succ, runP]
    have htop : Tendsto (fun n => m n 0) atTop atTop := tendsto_atTop_of_ratio (hz 0) (hm 0)
    let X : ℕ → Fam := fun n => blockF k (n : ℂ)⁻¹ (M n - m n 0) (Φ n)
    have hdiff : Tendsto (fun n => ((M n - m n 0 : ℕ) : ℝ) / n) atTop (𝓝 (y₀ - z 0)) := by
      refine (hM.sub (hm 0)).congr' ?_
      filter_upwards [hle] with n hn
      rw [Nat.cast_sub (hn 0), sub_div]
    have hX : ConvF X (expI0 k (y₀ - z 0) Ψ) := convF_blockF hdiff hΦ
    have hXs : ∀ n, SuppLe k (X n) := fun n => SuppLe.blockF (hs n) _ _
    let G : ℕ → FFam := fun n => runB (Wt (m n) ξ) (M n - m n 0) (M n) (F n)
    let F' : ℕ → FFam := fun n => (n : ℂ) • avg (m n 0) (Wt (m n) ξ (m n 0)) (G n)
    have hN : Tendsto (fun n => ((m n 0 - 1 : ℕ) : ℝ) / n) atTop (𝓝 (z 0)) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 := (hm 0).sub h1
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [htop.eventually_ge_atTop 1] with n hn
      rw [Nat.cast_sub hn, sub_div, Nat.cast_one]
    have hW0 : ∀ n, StrictAnti (m n) → Wt (m n) ξ (m n 0) = fun l => zeta (ξ 0) (m n 0) ^ l := by
      intro n ha
      funext l
      rw [Wt, Fin.prod_univ_succ, if_pos rfl, prod_eq_one, mul_one]
      intro i _
      exact if_neg (ha (Fin.succ_pos i)).ne'
    have hF' : ∀ᶠ n in atTop, Agree (m n 0 - 1) (F' n)
        (evF (gr (n : ℂ)⁻¹ (stepUN (ξ 0) n (m n 0) (X n)))) := by
      filter_upwards [hF, eventually_good_iter hs hΦ, hanti, hle, eventually_ge_atTop 1,
        htop.eventually_ge_atTop (64 * (k + 3) * (ξ 0).natAbs), htop.eventually_ge_atTop 1]
        with n hFn hg ha hl hn hbig hm1
      have hMx : m n 0 + (M n - m n 0) = M n := by have := hl 0; omega
      have hG : Agree (m n 0) (G n) (evF (gr (n : ℂ)⁻¹ (X n))) := by
        have h := agree_runB (W := Wt (m n) ξ) (m n 0) (M n - m n 0) (F n) _ hg
          (fun N h1 _ => ?_) (by rw [hMx]; exact hFn)
        · rw [hMx, stepC0_iter_gr (hs n)] at h; exact h
        · funext l
          refine prod_eq_one fun i _ => if_neg ?_
          have := ha.antitone (Fin.zero_le i); omega
      have hgX : GoodF (gr (n : ℂ)⁻¹ (X n)) := by
        have := hg (M n - m n 0); rwa [stepC0_iter_gr (hs n)] at this
      obtain ⟨N, hN⟩ : ∃ N, m n 0 = N + 1 := ⟨m n 0 - 1, by omega⟩
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have h := agree_stepC (hξ 0) hgX (SuppLe.gr (hXs n) _) (N := N) (by rw [← hN]; exact hbig)
        (by rw [← hN]; exact hG)
      rw [← hN, stepC_gr (by omega), evF_smul] at h
      have hN' : m n 0 - 1 = N := by omega
      rw [hN']
      intro j t g hgg
      have h3 := h j t g hgg
      change (n : ℂ) * avg (m n 0) (Wt (m n) ξ (m n 0)) (G n) j t g = _
      rw [hW0 n ha, h3]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hn0]
    obtain ⟨Y, hYs, hY, hYa⟩ := ih (fun i => z i.succ) (fun i => ξ i.succ) (fun n i => m n i.succ)
      (fun i => hz _) (fun i => hξ _)
      (hanti.mono fun n ha i j hij => ha (Fin.succ_lt_succ_iff.mpr hij)) (fun i => hm _)
      (hlow.mono fun n h i => h _)
      (z 0) (fun n => m n 0 - 1) hN
      (hanti.mono fun n ha i => by have := ha (Fin.succ_pos i); omega)
      (hlow.mono fun n h => by have := h 0; omega)
      (fun n => stepUN (ξ 0) n (m n 0) (X n)) (opU (ξ 0) (z 0) (expI0 k (y₀ - z 0) Ψ))
      (fun n => SuppLe.stepUN (hXs n) _ _ _) (convF_stepUN (hξ 0) (hz 0) (hm 0) hX) F' hF'
    refine ⟨Y, hYs, hY, ?_⟩
    filter_upwards [hYa, hle, hlow, htop.eventually_ge_atTop 1] with n hYn hl hlo hm1
    have h1 : runB (Wt (m n) ξ) (M n - M' n) (M n) (F n) = runB (Wt (m n) ξ) (m n 0 - 1 - M' n)
        (m n 0 - 1) (avg (m n 0) (Wt (m n) ξ (m n 0)) (G n)) := by
      have := hl 0
      have := hlo 0
      have e1 : M n - M' n = (M n - m n 0) + ((m n 0 - 1 - M' n) + 1) := by omega
      have e2 : M n - (M n - m n 0) = m n 0 := by omega
      rw [e1, runB_add, e2, runB]
    have h2 : runB (Wt (fun i : Fin r => m n i.succ) fun i => ξ i.succ) (m n 0 - 1 - M' n)
        (m n 0 - 1) (F' n) = runB (Wt (m n) ξ) (m n 0 - 1 - M' n) (m n 0 - 1) (F' n) := by
      refine runB_congr _ _ _ fun N' h4 => ?_
      funext l
      rw [Wt, Wt, Fin.prod_univ_succ, if_neg (by omega), one_mul]
    rw [h1]
    rw [h2] at hYn
    simp only [F', runB_smul, smul_smul, ← pow_succ] at hYn
    exact hYn

end LehmerLim
