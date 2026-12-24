import Proofs.LehmerPin_First

/-!
# The recursion stopped at a fixed place

The recursion with characters at places that grow with `n` is stopped at a fixed place `L`. There it
is, after scaling, a convergent sequence of families, and the remaining finitely many steps are
continuous. This gives the limits of the sums with additional characters at places up to `L`.
-/

open Finset Filter Topology

namespace LehmerLim

open private avg_congr avg_smul tendsto_atTop_of_ratio from Proofs.LehmerFin_Limit
open private summable_pow_sum from Proofs.LehmerFin_Conv

/-! ### Convergence of functions of the state -/

/-- Pointwise convergence on the states with at least `p` letters. -/
def TL (p : ℕ) (F : ℕ → FFam) (G : FFam) : Prop :=
  ∀ j, p ≤ j → ∀ s g, Tendsto (fun n => F n j s g) atTop (𝓝 (G j s g))

lemma TL.only {p i : ℕ} (hi : p ≤ i) {F : ℕ → FFam} {G : FFam} (h : TL p F G) :
    TL 0 (fun n => only i (F n)) (only i G) := by
  intro j _ s g
  unfold LehmerLim.only
  by_cases hj : j = i
  · simp only [if_pos hj]; exact h j (by omega) s g
  · simp only [if_neg hj]; exact tendsto_const_nhds

lemma TL.avg {p : ℕ} {F : ℕ → FFam} {G : FFam} (h : TL p F G) (N : ℕ) (w : ℕ → ℂ) :
    TL p (fun n => avg N w (F n)) (avg N w G) := by
  intro j hj s g
  unfold LehmerLim.avg stepOne
  refine (tendsto_finsetSum _ fun l _ => (tendsto_finsetSum _ fun i _ => ?_).const_mul _).const_mul _
  split_ifs
  · exact (h j hj s _).add (h (j + 1) (by omega) _ _)
  · exact tendsto_const_nhds

lemma TL.runB {p : ℕ} (W : ℕ → ℕ → ℂ) : ∀ (x N : ℕ) {F : ℕ → FFam} {G : FFam}, TL p F G →
    TL p (fun n => runB W x N (F n)) (runB W x N G)
  | 0, _, _, _, h => h
  | x + 1, N, _, _, h => TL.runB W x (N - 1) (h.avg N (W N))

lemma agree_run (W : ℕ → ℕ → ℂ) (m : ℕ) : ∀ (x : ℕ) {F F' : FFam}, Agree (m + x) F F' →
    Agree m (runB W x (m + x) F) (runB W x (m + x) F')
  | 0, _, _, h => h
  | x + 1, _, _, h => agree_run W m x (avg_congr (N := m + x) _ h)

lemma avg_agree {N : ℕ} (hN : 1 ≤ N) (w : ℕ → ℂ) {F F' : FFam} (h : Agree N F F') :
    Agree (N - 1) (avg N w F) (avg N w F') := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  exact avg_congr w h

lemma Agree.smul {N : ℕ} {F F' : FFam} (h : Agree N F F') (c : ℂ) :
    Agree N (c • F) (c • F') := fun j t g hg => by
  change c * F j t g = c * F' j t g
  rw [h j t g hg]

/-- Convergent arrays have convergent values. -/
lemma tendsto_ev {j : ℕ} {A : ℕ → Arr j} {a : Arr j} (h : Conv A a) (g : Fin (j + 1) → ℕ) :
    Tendsto (fun n => ev (A n) g) atTop (𝓝 (ev a g)) := by
  obtain ⟨K, hK⟩ := h.2 2 (by norm_num)
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun b => K * ((2 : ℝ)⁻¹) ^ (∑ i, b i)) ?_ (fun b => (h.1 b).mul_const _) ?_
  · exact (summable_pow_sum (by norm_num) (by norm_num)).mul_left K
  · filter_upwards [hK] with n hn b
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_EB_le_one b g)).trans (hn b)

/-- The scaled values on the states with at least `p` letters. -/
lemma TL_gr {X : ℕ → Fam} {Ψ : Fam} (h : ConvF X Ψ) (p : ℕ) :
    TL p (fun n : ℕ => (n : ℂ) ^ p • evF (gr (n : ℂ)⁻¹ (X n))) (only p (evF Ψ)) := by
  intro j hj s g
  have e : ∀ n : ℕ, ((n : ℂ) ^ p • evF (gr (n : ℂ)⁻¹ (X n))) j s g =
      (n : ℂ) ^ p * ((n : ℂ)⁻¹) ^ j * ev (X n j s) g := by
    intro n
    change (n : ℂ) ^ p * ev (((n : ℂ)⁻¹) ^ j • X n j s) g = _
    rw [mul_assoc]
    congr 1
    simp only [ev, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  simp only [e]
  have h1 := tendsto_ev (h j s) g
  unfold LehmerLim.only
  by_cases hjp : j = p
  · subst hjp
    rw [if_pos rfl]
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [← mul_pow, mul_inv_cancel₀ hn0, one_pow, one_mul]
  · rw [if_neg hjp]
    obtain ⟨d, rfl⟩ : ∃ d, j = p + (d + 1) := ⟨j - p - 1, by omega⟩
    have h2 : Tendsto (fun n : ℕ => ((n : ℂ)⁻¹) ^ (d + 1)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow (d + 1)
      rwa [zero_pow (by omega)] at this
    have h3 := h2.mul h1
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [pow_add (n : ℂ)⁻¹ p, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn0, one_pow, one_mul]

/-- The steps from the place `L` to the last two letters at the place `M`. -/
noncomputable def pairs (w : ℕ → ℕ → ℂ) (L M : ℕ) (F : FFam) : ℂ :=
  avg (M - 1) (w (M - 1)) (only 1 (avg M (w M) (only 2 (runB w (L - M) L F)))) 0 () fun _ => M - 2

lemma TL.pairs {F : ℕ → FFam} {G : FFam} (h : TL 2 F G) (w : ℕ → ℕ → ℂ) (L M : ℕ) :
    Tendsto (fun n => LehmerLim.pairs w L M (F n)) atTop (𝓝 (LehmerLim.pairs w L M G)) :=
  ((((TL.runB w (L - M) L h).only (le_refl 2)).avg M (w M)).only (Nat.zero_le 1)).avg
    (M - 1) (w (M - 1)) 0 le_rfl () fun _ => M - 2

lemma pairT_stop {n L M : ℕ} (hM : 2 ≤ M) (hML : M ≤ L) (hn : L ≤ n) {W W' w : ℕ → ℕ → ℂ}
    {I F : FFam} {a : ℂ} (hA : Agree L (a • LehmerLim.runB W' (n - L) n I) F)
    (h1 : ∀ N, L < N → N ≤ n → W N = W' N) (h2 : ∀ N, N ≤ L → W N = w N) :
    a * pairT W n M I = pairs w L M F := by
  have e1 : n - M = (n - L) + (L - M) := by omega
  have e2 : n - (n - L) = L := by omega
  have e3 : M + (L - M) = L := by omega
  have h3 := agree_run w M (L - M) (by rw [e3]; exact hA)
  rw [e3, runB_smul] at h3
  have h4 := avg_agree (N := M - 1) (by omega) (w (M - 1))
    ((avg_agree (N := M) (by omega) (w M) (h3.only 2)).only 1) 0 () (fun _ => M - 2)
    (by simp; omega)
  rw [← pairT_smul]
  unfold pairT pairs
  rw [h2 M hML, h2 (M - 1) (by omega), e1, runB_add, e2,
    runB_congr_lt (n - L) n _ fun N h3 h4 => h1 N (by omega) h3,
    runB_congr (L - M) L _ fun N h3 => h2 N h3, runB_smul, runB_smul]
  exact h4

/-! ### The recursion stopped at a fixed place -/

section
variable {k r : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {z : Fin r → ℝ} {ξ : Fin r → ℤ}
  {m : ℕ → Fin r → ℕ}

lemma PosH.gt (H : PosH z ξ m) (L : ℕ) : ∀ᶠ n in atTop, ∀ i, L < m n i :=
  eventually_all.mpr fun i => (tendsto_atTop_of_ratio (H.pos i) (H.lim i)).eventually_gt_atTop L

/-- The scaled functions of the state at the place `L`. -/
lemma exists_stop (H : PosH z ξ m) (L p : ℕ) :
    ∃ F : ℕ → FFam, TL p F (only p (evF (runP k 0 1 (List.ofFn fun i => (ξ i, z i)) (famOf k c)))) ∧
      ∀ᶠ n : ℕ in atTop, Agree L
        ((n : ℂ) ^ (r + p) • runB (Wt (m n) ξ) (n - L) n (iniF k c n)) (F n) := by
  have h0 : Tendsto (fun n : ℕ => ((L : ℕ) : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨X, _, hX, hA⟩ := exists_run c H (M' := fun _ => L) h0 (H.gt L) (eventually_ge_atTop L)
  refine ⟨_, TL_gr hX p, hA.mono fun n h => ?_⟩
  have h1 := h.smul ((n : ℂ) ^ p)
  rwa [smul_smul, ← pow_add, add_comm p r] at h1

/-- The limit of the values at one letter, with the fixed weights `w` at the places up to `L`. -/
theorem tendsto_end (H : PosH z ξ m) {L : ℕ} (hL : 1 ≤ L) (w : ℕ → ℕ → ℂ) {W : ℕ → ℕ → ℕ → ℂ}
    (h1 : ∀ᶠ n in atTop, ∀ N, L < N → N ≤ n → W n N = Wt (m n) ξ N)
    (h2 : ∀ᶠ n in atTop, ∀ N, N ≤ L → W n N = w N) (s : Slots 1) (g : Fin (1 + 1) → ℕ)
    (hg : ∑ i, (g i + 1) = 2) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ (r + 1) * runB (W n) (n - 1) n (iniF k c n) 1 s g) atTop
      (𝓝 (runB w (L - 1) L
        (only 1 (evF (runP k 0 1 (List.ofFn fun i => (ξ i, z i)) (famOf k c)))) 1 s g)) := by
  obtain ⟨F, hF, hA⟩ := exists_stop c H L 1
  refine (TL.runB w (L - 1) L hF 1 le_rfl s g).congr' ?_
  filter_upwards [hA, h1, h2, eventually_ge_atTop L] with n hA h1 h2 hn
  have e1 : n - 1 = (n - L) + (L - 1) := by omega
  have e2 : n - (n - L) = L := by omega
  have e3 : 1 + (L - 1) = L := by omega
  rw [e1, runB_add, e2, runB_congr_lt (n - L) n _ fun N h3 h4 => h1 N (by omega) h3,
    runB_congr (L - 1) L _ fun N h3 => h2 N h3]
  have h3 := agree_run w 1 (L - 1) (by rw [e3]; exact hA) 1 s g hg
  rw [e3, runB_smul] at h3
  exact h3.symm

/-- The limit of one term of `pinSum`. -/
lemma tendsto_pairT (H : PosH z ξ m) {L M : ℕ} (hM : 2 ≤ M) (hML : M ≤ L) (w : ℕ → ℕ → ℂ)
    {W : ℕ → ℕ → ℕ → ℂ} (h1 : ∀ᶠ n in atTop, ∀ N, L < N → N ≤ n → W n N = Wt (m n) ξ N)
    (h2 : ∀ᶠ n in atTop, ∀ N, N ≤ L → W n N = w N) :
    ∃ v : ℂ, Tendsto (fun n : ℕ => (n : ℂ) ^ (r + 2) * pairT (W n) n M (iniF k c n)) atTop (𝓝 v) := by
  obtain ⟨F, hF, hA⟩ := exists_stop c H L 2
  generalize only 2 (evF (runP k 0 1 (List.ofFn fun i => (ξ i, z i)) (famOf k c))) = G at hF
  refine ⟨_, (hF.pairs w L M).congr' ?_⟩
  filter_upwards [hA, h1, h2, eventually_ge_atTop L] with n hA h1 h2 hn
  exact (pairT_stop hM hML hn hA h1 h2).symm

/-- If the characters up to the place `L` include a nontrivial one at the place `2`, the sum over
the place of the last two letters is of lower order. -/
theorem tendsto_pinSum_win (H : PosH z ξ m) {L : ℕ} (hL : 3 ≤ L) (w : ℕ → ℕ → ℂ)
    (hw : ∑ l ∈ range 2, w 2 l = 0) {W : ℕ → ℕ → ℕ → ℂ}
    (h1 : ∀ᶠ n in atTop, ∀ N, L < N → N ≤ n → W n N = Wt (m n) ξ N)
    (h2 : ∀ᶠ n in atTop, ∀ N, N ≤ L → W n N = w N) :
    ∃ v : ℂ, Tendsto (fun n : ℕ => (n : ℂ) ^ (r + 2) * pinSum (W n) n (iniF k c n)) atTop (𝓝 v) := by
  obtain ⟨v2, hv2⟩ := tendsto_pairT c H (M := 2) le_rfl (by omega) w h1 h2
  obtain ⟨v3, hv3⟩ := tendsto_pairT c H (M := 3) (by omega) hL w h1 h2
  refine ⟨v2 + w 1 0 * v3, (hv2.add (hv3.const_mul (w 1 0))).congr' ?_⟩
  filter_upwards [h2, eventually_ge_atTop 3] with n h2 hn
  have h3 : ∀ M ∈ Icc 2 n, M ∉ ({2, 3} : Finset ℕ) →
      (∏ N ∈ Icc 1 (M - 2), (N : ℂ)⁻¹ * ∑ l ∈ range N, W n N l) *
        pairT (W n) n M (iniF k c n) = 0 := by
    intro M hM hM'
    have hM4 : 4 ≤ M := by
      have := (mem_Icc.mp hM).1
      simp only [mem_insert, mem_singleton] at hM'
      omega
    rw [prod_eq_zero (i := 2) (mem_Icc.mpr ⟨by omega, by omega⟩), zero_mul]
    rw [h2 2 (by omega), hw, mul_zero]
  rw [pinSum, ← sum_subset (s₁ := {2, 3}) (fun M hM => by
    simp only [mem_insert, mem_singleton] at hM
    exact mem_Icc.mpr ⟨by omega, by omega⟩) h3, sum_pair (by norm_num)]
  have e2 : (∏ N ∈ Icc (1 : ℕ) (2 - 2), (N : ℂ)⁻¹ * ∑ l ∈ range N, W n N l) = 1 := by simp
  have e3 : (∏ N ∈ Icc (1 : ℕ) (3 - 2), (N : ℂ)⁻¹ * ∑ l ∈ range N, W n N l) = w 1 0 := by
    simp [h2 1 (by omega)]
  rw [e2, e3]
  ring

end

/-! ### All characters at places that grow -/

/-- Without characters at fixed places, the sum over the place of the last two letters is of its
natural order. -/
theorem pinSum_macro {k r : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {z : Fin (r + 1) → ℝ}
    {ξ : Fin (r + 1) → ℤ} {m : ℕ → Fin (r + 1) → ℕ} (H : PosH z ξ m) (hz : StrictAnti z)
    (hz1 : ∀ i, z i < 1) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖(n : ℂ) ^ (r + 2) * pinSum (Wt (m n) ξ) n (iniF k c n)‖ ≤ C := by
  let q : ℕ → ℕ := fun n => m n (Fin.last r)
  have hy : 0 < z (Fin.last r) := H.pos _
  have hq : Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 (z (Fin.last r))) := H.lim _
  have hq1 := tendsto_pred_ratio hy hq
  have hq2 : Tendsto (fun n => ((q n + 1 : ℕ) : ℝ) / n) atTop (𝓝 (z (Fin.last r))) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := hq.add h1
    rw [add_zero] at h2
    refine h2.congr fun n => ?_
    push_cast; rw [add_div]
  have H' : PosH (fun i : Fin r => z i.castSucc) (fun i => ξ i.castSucc)
      (fun n i => m n i.castSucc) :=
    ⟨fun i => H.pos _, fun i => H.ne _,
      H.anti.mono fun n h i j hij => h (Fin.castSucc_lt_castSucc_iff.mpr hij), fun i => H.lim _,
      H.le.mono fun n h i => h _⟩
  have hlow2 : ∀ᶠ n in atTop, ∀ i : Fin r, q n + 1 < m n i.castSucc := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [hq2.eventually_lt (H.lim i.castSucc) (hz (Fin.castSucc_lt_last i)),
      eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    exact_mod_cast (div_lt_div_iff_of_pos_right hn0).mp hn
  have hgt := H.gt ((ξ (Fin.last r)).natAbs + 4)
  have hlow1 : ∀ᶠ n in atTop, ∀ i, q n - 1 < m n i := by
    filter_upwards [H.anti, hgt] with n h1 h2 i
    have h3 : m n (Fin.last r) ≤ m n i := h1.antitone (Fin.le_last i)
    have h4 := h2 (Fin.last r)
    simp only [q]; omega
  have hlen : ∀ᶠ n in atTop, q n + 1 ≤ n := by
    filter_upwards [hq2.eventually (gt_mem_nhds (hz1 _)), eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    exact_mod_cast ((div_lt_one hn0).mp hn).le
  obtain ⟨C1, hC1, hb1⟩ := pairT_low c H hq1 hlow1 (H.le.mono fun n h => (Nat.sub_le _ _).trans (h _))
  obtain ⟨C2, hC2, hb2⟩ := pairT_low c H' hq2 hlow2 hlen
  refine ⟨C2 + (C2 + C1), ?_⟩
  filter_upwards [hb1, hb2, hgt, hlow2, hlow1, hlen, eventually_ge_atTop 1] with n hb1 hb2 hgt hl2 hl1
    hle hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hgq := hgt (Fin.last r)
  have hqd : q n = m n (Fin.last r) := rfl
  rw [← hqd] at hgq
  have hW : ∀ N l, ‖Wt (m n) ξ N l‖ ≤ 1 := fun N l => norm_Wt_le _ _ N l
  have hW1 : ∀ N < q n, ∀ l, Wt (m n) ξ N l = 1 := fun N hN l =>
    Wt_one ξ (fun i => by have := hl1 i; omega) l
  have hWq : ∀ l, Wt (m n) ξ (q n) l = zeta (ξ (Fin.last r)) (q n) ^ l := fun l => by
    rw [Wt, Fin.prod_univ_castSucc, if_pos rfl, prod_eq_one fun i _ => if_neg ?_, one_mul]
    have := hl2 i; omega
  have hW' : ∀ N, q n < N → Wt (m n) ξ N = Wt (fun i : Fin r => m n i.castSucc)
      (fun i => ξ i.castSucc) N := fun N hN => by
    funext l
    rw [Wt, Fin.prod_univ_castSucc, if_neg (by omega), mul_one]
    rfl
  have h1 : ∀ M ∈ Icc 2 n, (∏ N ∈ Icc 1 (M - 2), (N : ℂ)⁻¹ * ∑ l ∈ range N, Wt (m n) ξ N l) *
      pairT (Wt (m n) ξ) n M (iniF k c n) =
        if M ≤ q n + 1 then pairT (Wt (m n) ξ) n M (iniF k c n) else 0 := by
    intro M hM
    have hM2 := (mem_Icc.mp hM).1
    split_ifs with h
    · rw [prod_eq_one, one_mul]
      intro N hN
      obtain ⟨hN1, hN2⟩ := mem_Icc.mp hN
      rw [sum_congr rfl fun l _ => hW1 N (by omega) l, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast (by omega : N ≠ 0))
    · rw [prod_eq_zero (i := q n) (mem_Icc.mpr ⟨by omega, by omega⟩), zero_mul]
      rw [sum_congr rfl fun l _ => hWq l, sum_zeta (H.ne _) (by omega), mul_zero]
  have h3 : (Icc 2 n).filter (· ≤ q n + 1) = insert (q n + 1) (insert (q n) (Icc 2 (q n - 1))) := by
    ext M
    simp only [mem_filter, mem_Icc, mem_insert]
    omega
  rw [pinSum, sum_congr rfl h1, ← sum_filter, h3, sum_insert (by
    simp only [mem_insert, mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega)]
  have b2 : ∀ M, q n ≤ M → M ≤ q n + 1 →
      ‖(n : ℂ) ^ (r + 2) * pairT (Wt (m n) ξ) n M (iniF k c n)‖ ≤ C2 := by
    intro M h4 h5
    have h6 := hb2 M (by omega) h5 (Wt (m n) ξ) hW fun N h7 _ => hW' N (by omega)
    rw [show (n : ℂ) ^ (r + 2) = n ^ 2 * (n : ℂ) ^ r by ring, mul_assoc, norm_mul, norm_pow,
      Complex.norm_natCast]
    calc (n : ℝ) ^ 2 * _ ≤ (n : ℝ) ^ 2 * (((n : ℝ)⁻¹) ^ 2 * C2) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = C2 := by field_simp
  have b1 : ∀ M ∈ Icc 2 (q n - 1),
      ‖(n : ℂ) ^ (r + 2) * pairT (Wt (m n) ξ) n M (iniF k c n)‖ ≤ (n : ℝ)⁻¹ * C1 := by
    intro M hM
    obtain ⟨h4, h5⟩ := mem_Icc.mp hM
    have h6 := hb1 M h4 h5 (Wt (m n) ξ) hW fun N _ _ => rfl
    rw [show (n : ℂ) ^ (r + 2) = n * (n : ℂ) ^ (r + 1) by ring, mul_assoc, norm_mul,
      Complex.norm_natCast]
    calc (n : ℝ) * _ ≤ (n : ℝ) * (((n : ℝ)⁻¹) ^ 2 * C1) := mul_le_mul_of_nonneg_left h6 hn0.le
      _ = (n : ℝ)⁻¹ * C1 := by field_simp
  rw [mul_add, mul_add, mul_sum]
  refine (norm_add_le _ _).trans (add_le_add (b2 _ (by omega) le_rfl)
    ((norm_add_le _ _).trans (add_le_add (b2 _ le_rfl (by omega)) ?_)))
  refine (norm_sum_le_of_le _ b1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h5 : ((Icc 2 (q n - 1)).card : ℝ) ≤ n := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : q n - 1 + 1 - 2 ≤ n)
  calc _ ≤ (n : ℝ) * ((n : ℝ)⁻¹ * C1) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = C1 := by field_simp

end LehmerLim
