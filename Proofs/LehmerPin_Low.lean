import Proofs.LehmerPin_Pair

/-!
# Bounds for two adjacent marked letters

`pairT W n M F` is the contribution of the last two letters at the places with `M` and `M - 1`
ranks. `pair_le` bounds it by the values at the states with two letters, and `block_le` bounds these
values uniformly over the places to the right of all characters. The weights of `r + 2` characters
whose last two places are adjacent are computed at the end.
-/

open Finset Filter Topology

namespace LehmerLim

open private convF_iter avg_smul from Proofs.LehmerFin_Limit
open private summable_pow_sum from Proofs.LehmerFin_Conv

/-- The contribution of the last two letters at the places with `M` and `M - 1` ranks. -/
noncomputable def pairT (W : ℕ → ℕ → ℂ) (n M : ℕ) (F : FFam) : ℂ :=
  avg (M - 1) (W (M - 1)) (only 1 (avg M (W M) (only 2 (runB W (n - M) n F)))) 0 () fun _ => M - 2

/-- Inserting a marked letter does not increase the bound. -/
lemma norm_ins_le {N j : ℕ} {w : ℕ → ℂ} (hw : ∀ l, ‖w l‖ ≤ 1) {F : FFam} {s : Slots j} {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ i g, ∑ l, (g l + 1) = N + 1 → ‖F (j + 1) (i, s) g‖ ≤ C)
    {g : Fin (j + 1) → ℕ} (hg : ∑ l, (g l + 1) = N) : ‖avg N w (only (j + 1) F) j s g‖ ≤ C := by
  have h1 : ∀ l ∈ range N, ‖w l * stepOne l (only (j + 1) F) j s g‖ ≤ C := by
    intro l hl
    have hl' : l < ∑ i, (g i + 1) := by rw [hg]; exact mem_range.mp hl
    have h2 := stepOne_eq_gapIdxT l (only (j + 1) F) s g hl'
    have h3 := gapIdxT_spec g l hl'
    have e1 : ∀ g', only (j + 1) F j s g' = 0 := fun g' => if_neg (by omega)
    have e2 : ∀ i g', only (j + 1) F (j + 1) (i, s) g' = F (j + 1) (i, s) g' := fun i g' =>
      if_pos rfl
    rw [h2, e1, e2, zero_add, norm_mul]
    refine (mul_le_mul (hw l) (hF _ _ ?_) (norm_nonneg _) zero_le_one).trans (one_mul C).le
    rw [sum_split_add_one _ _ _ _ (by omega), hg]
  unfold avg
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h4 := norm_sum_le_of_le _ h1
  rw [sum_const, card_range, nsmul_eq_mul] at h4
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0; simpa using hC
  · have h5 : (0 : ℝ) < N := by exact_mod_cast h0
    calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * (N * C) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = C := inv_mul_cancel_left₀ h5.ne' C

lemma pair_le {M : ℕ} (hM : 2 ≤ M) {w w' : ℕ → ℂ} (hw : ∀ l, ‖w l‖ ≤ 1) (hw' : ∀ l, ‖w' l‖ ≤ 1)
    {G : FFam} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ s g, ∑ l, (g l + 1) = M + 1 → ‖G 2 s g‖ ≤ C) :
    ‖avg (M - 1) w' (only 1 (avg M w (only 2 G))) 0 () fun _ => M - 2‖ ≤ C := by
  refine norm_ins_le (j := 0) (s := ()) hw' hC (fun i g hg => ?_) ?_
  · have e : M - 1 + 1 = M := by omega
    rw [e] at hg
    exact norm_ins_le (j := 1) (s := (i, ())) hw hC (fun i' g' hg' => hG _ g' hg') hg
  · simp; omega

/-- The sum of the geometric weights. -/
noncomputable def geoS (j : ℕ) : ℝ := ∑' b : Fin (j + 1) → ℕ, ((2 : ℝ)⁻¹) ^ (∑ i, b i)

lemma norm_ev_le {j : ℕ} {a : Arr j} {K : ℝ} (h : ∀ b, ‖a b‖ ≤ K * ((2 : ℝ)⁻¹) ^ (∑ i, b i))
    (g : Fin (j + 1) → ℕ) : ‖ev a g‖ ≤ K * geoS j := by
  have hs : Summable fun b : Fin (j + 1) → ℕ => ((2 : ℝ)⁻¹) ^ (∑ i, b i) :=
    summable_pow_sum (by norm_num) (by norm_num)
  refine tsum_of_norm_bounded (hs.hasSum.mul_left K) fun b => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_EB_le_one b g)).trans (h b)

/-- The values at the states with two letters are bounded, uniformly in the number of places without
a character. -/
lemma block_le (k : ℕ) {X : ℕ → Fam} {Ψ : Fam} (hX : ConvF X Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ x ≤ n, ∀ (s : Slots 2) g,
      ‖evF (gr (n : ℂ)⁻¹ (blockF k (n : ℂ)⁻¹ x (X n))) 2 s g‖ ≤ ((n : ℝ)⁻¹) ^ 2 * C := by
  have h1 : ∀ (i : ℕ) (s : Slots 2), ∃ K : ℝ, ∀ᶠ n in atTop, ∀ b,
      ‖opI0^[i] (X n) 2 s b‖ ≤ K * ((2 : ℝ)⁻¹) ^ (∑ l, b l) := fun i s =>
    (convF_iter hX i 2 s).2 2 (by norm_num)
  choose K hK using h1
  let D : Slots 2 → ℝ := fun s => |(∑ i ∈ range (k + 1), K i s) * geoS 2|
  refine ⟨∑ s, D s, sum_nonneg fun s _ => abs_nonneg _, ?_⟩
  have h2 : ∀ᶠ n in atTop, ∀ i ∈ range (k + 1), ∀ s b,
      ‖opI0^[i] (X n) 2 s b‖ ≤ K i s * ((2 : ℝ)⁻¹) ^ (∑ l, b l) := by
    rw [eventually_all_finset]
    intro i _
    rw [eventually_all]
    exact fun s => hK i s
  filter_upwards [h2, eventually_ge_atTop 1] with n hn hn1 x hx s g
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hc : ∀ i, ‖((x.choose i : ℕ) : ℂ) * ((n : ℂ)⁻¹) ^ i‖ ≤ 1 := by
    intro i
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, Complex.norm_natCast, inv_pow,
      ← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast (Nat.choose_le_pow x i).trans (Nat.pow_le_pow_left hx i)
  have h3 : ∀ b, ‖blockF k (n : ℂ)⁻¹ x (X n) 2 s b‖ ≤
      (∑ i ∈ range (k + 1), K i s) * ((2 : ℝ)⁻¹) ^ (∑ l, b l) := by
    intro b
    have e : blockF k (n : ℂ)⁻¹ x (X n) 2 s b =
        ∑ i ∈ range (k + 1), ((x.choose i : ℂ) * ((n : ℂ)⁻¹) ^ i) * opI0^[i] (X n) 2 s b := by
      unfold blockF
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [e, sum_mul]
    refine norm_sum_le_of_le _ fun i hi => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (hn i hi s b)
  have h4 : evF (gr (n : ℂ)⁻¹ (blockF k (n : ℂ)⁻¹ x (X n))) 2 s g =
      ((n : ℂ)⁻¹) ^ 2 * ev (blockF k (n : ℂ)⁻¹ x (X n) 2 s) g := by
    simp only [evF, ev, gr, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  rw [h4, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact ((norm_ev_le h3 g).trans (le_abs_self _)).trans
    (single_le_sum (f := D) (fun s _ => abs_nonneg _) (mem_univ s))

/-! ## The weights -/

lemma norm_zeta (ξ : ℤ) (m : ℕ) : ‖zeta ξ m‖ = 1 := by
  have h : -(2 * Real.pi * Complex.I * ξ) / m = ((-(2 * Real.pi * ξ) / m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [zeta, h, Complex.norm_exp_ofReal_mul_I]

lemma norm_Wt_le {r : ℕ} (m : Fin r → ℕ) (ξ : Fin r → ℤ) (N l : ℕ) : ‖Wt m ξ N l‖ ≤ 1 := by
  rw [Wt, norm_prod]
  refine (prod_eq_one fun i _ => ?_).le
  split_ifs
  · rw [norm_pow, norm_zeta, one_pow]
  · rw [norm_one]

lemma Wt_snoc {r : ℕ} (m : Fin r → ℕ) (ξ : Fin r → ℤ) (q : ℕ) (f : ℤ) (N l : ℕ) :
    Wt (Fin.snoc m q : Fin (r + 1) → ℕ) (Fin.snoc ξ f : Fin (r + 1) → ℤ) N l =
      Wt m ξ N l * if N = q then zeta f q ^ l else 1 := by
  simp only [Wt, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

lemma Wt_one {r : ℕ} {m : Fin r → ℕ} (ξ : Fin r → ℤ) {N : ℕ} (h : ∀ i, N ≠ m i) (l : ℕ) :
    Wt m ξ N l = 1 := prod_eq_one fun i _ => if_neg (h i)

lemma sum_zeta {ξ : ℤ} (hξ : ξ ≠ 0) {m : ℕ} (hm : ξ.natAbs < m) :
    ∑ l ∈ range m, zeta ξ m ^ l = 0 := by
  have h := mul_neg_geom_sum (zeta ξ m) m
  rw [zeta_pow_self_eq (by omega), sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (zeta_ne_one hξ hm).symm)

lemma strictAnti_snoc {r : ℕ} {m : Fin r → ℕ} (h : StrictAnti m) {q : ℕ} (hq : ∀ i, q < m i) :
    StrictAnti (Fin.snoc m q : Fin (r + 1) → ℕ) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (lt_irrefl _)
    | cast i => rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hq i
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact h (Fin.castSucc_lt_castSucc_iff.mp hij)

/-! ## Linearity -/

lemma only_smul (i : ℕ) (c : ℂ) (F : FFam) : only i (c • F) = c • only i F := by
  funext j s g
  change (if j = i then c * F j s g else 0) = c * if j = i then F j s g else 0
  rw [mul_ite, mul_zero]

lemma pairT_smul (W : ℕ → ℕ → ℂ) (n M : ℕ) (c : ℂ) (F : FFam) :
    pairT W n M (c • F) = c * pairT W n M F := by
  unfold pairT
  rw [runB_smul, only_smul, avg_smul, only_smul, avg_smul]
  rfl

end LehmerLim
