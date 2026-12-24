import Proofs.LehmerPin_Low

/-!
# The first-order term for patterns that end in an adjacent pair

The sum over the place `M` of the last two letters is dominated by the term in which these letters
carry the last two characters. For larger `M` a full character sum vanishes, and for smaller `M` the
terms are of lower order. `pin_first` computes the limit of the normalized sum.
-/

open Finset Filter Topology

namespace LehmerLim

open private avg_smul evF_smul ffamOf_eq_evF dec_famOf stepC0_iter_gr agree_runB
  eventually_good_iter from Proofs.LehmerFin_Limit

/-- Decreasing places of characters with nonzero frequencies and positive limits. -/
structure PosH {r : ℕ} (z : Fin r → ℝ) (ξ : Fin r → ℤ) (m : ℕ → Fin r → ℕ) : Prop where
  pos : ∀ i, 0 < z i
  ne : ∀ i, ξ i ≠ 0
  anti : ∀ᶠ n in atTop, StrictAnti (m n)
  lim : ∀ i, Tendsto (fun n => (m n i : ℝ) / n) atTop (𝓝 (z i))
  le : ∀ᶠ n in atTop, ∀ i, m n i ≤ n

lemma PosH.snoc {r : ℕ} {z : Fin r → ℝ} {ξ : Fin r → ℤ} {m : ℕ → Fin r → ℕ} (H : PosH z ξ m)
    {y : ℝ} (hy : 0 < y) {f : ℤ} (hf : f ≠ 0) {q : ℕ → ℕ}
    (hq : Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 y)) (hlow : ∀ᶠ n in atTop, ∀ i, q n < m n i)
    (hle : ∀ᶠ n in atTop, q n ≤ n) :
    PosH (Fin.snoc z y : Fin (r + 1) → ℝ) (Fin.snoc ξ f : Fin (r + 1) → ℤ)
      (fun n => (Fin.snoc (m n) (q n) : Fin (r + 1) → ℕ)) where
  pos i := by
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hy
    | cast i => rw [Fin.snoc_castSucc]; exact H.pos i
  ne i := by
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hf
    | cast i => rw [Fin.snoc_castSucc]; exact H.ne i
  anti := by
    filter_upwards [H.anti, hlow] with n h1 h2
    exact strictAnti_snoc h1 h2
  lim i := by
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact hq
    | cast i => simp only [Fin.snoc_castSucc]; exact H.lim i
  le := by
    filter_upwards [H.le, hle] with n h1 h2 i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact h2
    | cast i => rw [Fin.snoc_castSucc]; exact h1 i

/-- The scaled initial function. -/
noncomputable def iniF (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) (n : ℕ) : FFam :=
  evF (gr (n : ℂ)⁻¹ (famOf k c))

lemma iniF_eq (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) (n : ℕ) :
    iniF k c n = ((n : ℂ)⁻¹) ^ k • ffamOf k c := by
  have hgr : gr (n : ℂ)⁻¹ (famOf k c) = ((n : ℂ)⁻¹) ^ k • famOf k c := by
    funext j s
    by_cases hj : j = k
    · subst hj; rfl
    · have : famOf k c j s = 0 := by funext b; simp [famOf, hj]
      simp only [gr, Pi.smul_apply, this, smul_zero]
  rw [iniF, hgr, evF_smul, ffamOf_eq_evF]

lemma exists_run {k r : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {z : Fin r → ℝ} {ξ : Fin r → ℤ}
    {m : ℕ → Fin r → ℕ} (H : PosH z ξ m) {y : ℝ} {M' : ℕ → ℕ}
    (hM' : Tendsto (fun n => (M' n : ℝ) / n) atTop (𝓝 y))
    (hlow : ∀ᶠ n in atTop, ∀ i, M' n < m n i) (hle : ∀ᶠ n in atTop, M' n ≤ n) :
    ∃ X : ℕ → Fam, (∀ n, SuppLe k (X n)) ∧
      ConvF X (runP k y 1 (List.ofFn fun i => (ξ i, z i)) (famOf k c)) ∧
      ∀ᶠ n : ℕ in atTop, Agree (M' n)
        ((n : ℂ) ^ r • runB (Wt (m n) ξ) (n - M' n) n (iniF k c n)) (evF (gr (n : ℂ)⁻¹ (X n))) := by
  have hs : SuppLe k (famOf k c) := fun j hj s => by
    funext b; exact dif_neg (by omega)
  exact run_fam k hM' r z ξ m H.pos H.ne H.anti H.lim hlow 1 (fun n => n)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (div_self (by exact_mod_cast (by omega : n ≠ 0))).symm))
    H.le hle (fun _ => famOf k c) (famOf k c) (fun _ => hs) (convF_const (dec_famOf c))
    (iniF k c) (Eventually.of_forall fun n j t g _ => rfl)

/-- The operators only depend on the weights at the places that they use. -/
lemma runB_congr_lt {W W' : ℕ → ℕ → ℂ} : ∀ (x N : ℕ) (F : FFam),
    (∀ N' ≤ N, N < N' + x → W N' = W' N') → runB W x N F = runB W' x N F
  | 0, _, _, _ => rfl
  | x + 1, N, F, h => by
    rw [runB, runB, h N le_rfl (by omega)]
    exact runB_congr_lt x (N - 1) _ fun N' h1 h2 => h N' (h1.trans (Nat.sub_le N 1)) (by omega)

lemma pairT_congr {W W' : ℕ → ℕ → ℂ} {n M : ℕ} (hM : 1 ≤ M) (hn : M ≤ n) (F : FFam)
    (h : ∀ N ≤ n, M - 1 ≤ N → W N = W' N) : pairT W n M F = pairT W' n M F := by
  unfold pairT
  rw [h M hn (by omega), h (M - 1) (by omega) le_rfl,
    runB_congr_lt (n - M) n F fun N h1 h2 => h N h1 (by omega)]

/-- The terms to the right of all characters are of lower order, uniformly in the place. -/
lemma pairT_low {k r : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {z : Fin r → ℝ} {ξ : Fin r → ℤ}
    {m : ℕ → Fin r → ℕ} (H : PosH z ξ m) {y : ℝ} {M' : ℕ → ℕ}
    (hM' : Tendsto (fun n => (M' n : ℝ) / n) atTop (𝓝 y))
    (hlow : ∀ᶠ n in atTop, ∀ i, M' n < m n i) (hle : ∀ᶠ n in atTop, M' n ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ M, 2 ≤ M → M ≤ M' n → ∀ W : ℕ → ℕ → ℂ,
      (∀ N l, ‖W N l‖ ≤ 1) → (∀ N, M < N → N ≤ n → W N = Wt (m n) ξ N) →
      ‖(n : ℂ) ^ r * pairT W n M (iniF k c n)‖ ≤ ((n : ℝ)⁻¹) ^ 2 * C := by
  obtain ⟨X, hs, hX, hA⟩ := exists_run c H hM' hlow hle
  obtain ⟨C, hC, hb⟩ := block_le k hX
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, hA, eventually_good_iter hs hX, hlow, hle] with n hb hA hg hlow hle M hM hMM
    W hW hWm
  have e1 : M + (M' n - M) = M' n := by omega
  have h := agree_runB (W := Wt (m n) ξ) M (M' n - M)
    ((n : ℂ) ^ r • runB (Wt (m n) ξ) (n - M' n) n (iniF k c n)) _ hg
    (fun N h1 h2 => by funext l; exact Wt_one ξ (fun i => by have := hlow i; omega) l)
    (by rw [e1]; exact hA)
  have e2 : n - M = (n - M' n) + (M' n - M) := by omega
  have e3 : n - (n - M' n) = M' n := by omega
  have h2 := runB_add (Wt (m n) ξ) (n - M' n) (M' n - M) n (iniF k c n)
  rw [← e2, e3] at h2
  rw [e1, stepC0_iter_gr (hs n), runB_smul, ← h2,
    ← runB_congr_lt (n - M) n _ fun N h3 h4 => hWm N (by omega) h3] at h
  rw [← pairT_smul]
  unfold pairT
  rw [runB_smul]
  refine pair_le hM (hW M) (hW (M - 1)) (by positivity) fun s g hgM => ?_
  rw [h 2 s g hgM]
  exact hb _ (by omega) s g

lemma pinV_smul (f g : ℤ) (m : ℕ) (a : ℂ) (F : FFam) : pinV f g m (a • F) = a * pinV f g m F := by
  unfold pinV
  rw [only_smul, avg_smul, only_smul, avg_smul]
  rfl

/-- The sum over the place of the last two letters. -/
noncomputable def pinSum (W : ℕ → ℕ → ℂ) (n : ℕ) (F : FFam) : ℂ :=
  ∑ M ∈ Icc 2 n, (∏ N ∈ Icc 1 (M - 2), (N : ℂ)⁻¹ * ∑ l ∈ range N, W N l) * pairT W n M F

/-- The frequencies and places with the two last characters added. -/
noncomputable def addW {r : ℕ} (m : Fin r → ℕ) (ξ : Fin r → ℤ) (q : ℕ) (f g : ℤ) : ℕ → ℕ → ℂ :=
  Wt (Fin.snoc (Fin.snoc m q : Fin (r + 1) → ℕ) (q - 1) : Fin (r + 1 + 1) → ℕ)
    (Fin.snoc (Fin.snoc ξ f : Fin (r + 1) → ℤ) g : Fin (r + 1 + 1) → ℤ)

lemma addW_eq {r : ℕ} (m : Fin r → ℕ) (ξ : Fin r → ℤ) (q : ℕ) (f g : ℤ) (N l : ℕ) :
    addW m ξ q f g N l = Wt m ξ N l * (if N = q then zeta f q ^ l else 1) *
      if N = q - 1 then zeta g (q - 1) ^ l else 1 := by
  rw [addW, Wt_snoc, Wt_snoc]

/-- Only the places up to `q` contribute, and there the weights to the right are `1`. -/
lemma pinSum_split {r n q : ℕ} (m : Fin r → ℕ) (ξ : Fin r → ℤ) {f g : ℤ} (hg : g ≠ 0)
    (hq : 4 ≤ q) (hgq : g.natAbs < q - 1) (hqn : q ≤ n) (hm : ∀ i, q < m i) (F : FFam) :
    pinSum (addW m ξ q f g) n F = pairT (addW m ξ q f g) n q F +
      (pairT (addW m ξ q f g) n (q - 1) F +
        ∑ M ∈ Icc 2 (q - 2), pairT (addW m ξ q f g) n M F) := by
  have h1 : ∀ M ∈ Icc 2 n, (∏ N ∈ Icc 1 (M - 2), (N : ℂ)⁻¹ * ∑ l ∈ range N, addW m ξ q f g N l) *
      pairT (addW m ξ q f g) n M F = if M ≤ q then pairT (addW m ξ q f g) n M F else 0 := by
    intro M hM
    have hM2 := (mem_Icc.mp hM).1
    split_ifs with h
    · rw [prod_eq_one, one_mul]
      intro N hN
      obtain ⟨hN1, hN2⟩ := mem_Icc.mp hN
      have h2 : ∀ l ∈ range N, addW m ξ q f g N l = 1 := fun l _ => by
        rw [addW_eq, Wt_one ξ (fun i => by have := hm i; omega), if_neg (by omega),
          if_neg (by omega)]
        ring
      rw [sum_congr rfl h2, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast (by omega : N ≠ 0))
    · rw [prod_eq_zero (i := q - 1) (mem_Icc.mpr ⟨by omega, by omega⟩), zero_mul]
      have h2 : ∀ l ∈ range (q - 1), addW m ξ q f g (q - 1) l = zeta g (q - 1) ^ l := fun l _ => by
        rw [addW_eq, Wt_one ξ (fun i => by have := hm i; omega), if_neg (by omega), if_pos rfl]
        ring
      rw [sum_congr rfl h2, sum_zeta hg hgq, mul_zero]
  have h3 : (Icc 2 n).filter (· ≤ q) = insert q (insert (q - 1) (Icc 2 (q - 2))) := by
    ext M
    simp only [mem_filter, mem_Icc, mem_insert]
    omega
  rw [pinSum, sum_congr rfl h1, ← sum_filter, h3, sum_insert, sum_insert]
  · simp only [mem_Icc]; omega
  · simp only [mem_insert, mem_Icc]; omega

/-- The limit of the normalized sum. -/
theorem pin_first {k r : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {z : Fin r → ℝ} {ξ : Fin r → ℤ}
    {m : ℕ → Fin r → ℕ} (H : PosH z ξ m) {y : ℝ} (hy : 0 < y) {f g : ℤ} (hf : f ≠ 0) (hg : g ≠ 0)
    {q : ℕ → ℕ} (hq : Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 y))
    (hlow : ∀ᶠ n in atTop, ∀ i, q n < m n i) (hle : ∀ᶠ n in atTop, q n ≤ n) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ (r + 2) *
        pinSum (addW (m n) ξ (q n) f g) n (iniF k c n)) atTop
      (𝓝 (valE (opI g (opI f (runP k y 1 (List.ofFn fun i => (ξ i, z i)) (famOf k c)))))) := by
  have htop : Tendsto q atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine (hq.pos_mul_atTop hy tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hq1 := tendsto_pred_ratio hy hq
  have hq2 := tendsto_pred_ratio hy hq1
  -- the main term
  obtain ⟨X, hs, hX, hA⟩ := exists_run c H hq hlow hle
  have hmain := pin_lim hy hf hg hq hs hX hA
  -- the other terms
  have hbig := htop.eventually_ge_atTop (g.natAbs + 4)
  have H1 := H.snoc hy hf hq hlow hle
  have hl1 : ∀ᶠ n in atTop, ∀ i, q n - 1 < (Fin.snoc (m n) (q n) : Fin (r + 1) → ℕ) i := by
    filter_upwards [hlow, hbig] with n h1 h2 i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; omega
    | cast i => rw [Fin.snoc_castSucc]; have := h1 i; omega
  have hle1 : ∀ᶠ n in atTop, q n - 1 ≤ n := hle.mono fun n h => by omega
  have H2 := H1.snoc hy hg hq1 hl1 hle1
  have hl2 : ∀ᶠ n in atTop, ∀ i, q n - 1 - 1 <
      (Fin.snoc (Fin.snoc (m n) (q n) : Fin (r + 1) → ℕ) (q n - 1) : Fin (r + 1 + 1) → ℕ) i := by
    filter_upwards [hl1, hbig] with n h1 h2 i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; omega
    | cast i => rw [Fin.snoc_castSucc]; have := h1 i; omega
  obtain ⟨C1, hC1, hb1⟩ := pairT_low c H1 hq1 hl1 hle1
  obtain ⟨C2, hC2, hb2⟩ := pairT_low c H2 hq2 hl2 (hle.mono fun n h => by omega)
  have herr : Tendsto (fun n : ℕ => (n : ℂ) ^ (r + 2) *
      (pairT (addW (m n) ξ (q n) f g) n (q n - 1) (iniF k c n) +
        ∑ M ∈ Icc 2 (q n - 2), pairT (addW (m n) ξ (q n) f g) n M (iniF k c n)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (C1 + C2)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const
        (C1 + C2)
      rwa [zero_mul] at this
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hb1, hb2, hbig, hle, eventually_ge_atTop 1] with n hb1 hb2 hbig hle hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hW : ∀ N l, ‖addW (m n) ξ (q n) f g N l‖ ≤ 1 := fun N l => norm_Wt_le _ _ N l
    have h1 := hb1 (q n - 1) (by omega) le_rfl (addW (m n) ξ (q n) f g) hW fun N h1 h2 => by
      funext l
      rw [addW, Wt_snoc, if_neg (by omega), mul_one]
    have h2 : ∀ M ∈ Icc 2 (q n - 2),
        ‖(n : ℂ) ^ (r + 2) * pairT (addW (m n) ξ (q n) f g) n M (iniF k c n)‖ ≤
          ((n : ℝ)⁻¹) ^ 2 * C2 := fun M hM => by
      obtain ⟨h3, h4⟩ := mem_Icc.mp hM
      exact hb2 M h3 (by omega) (addW (m n) ξ (q n) f g) hW fun N _ _ => rfl
    rw [mul_add, mul_sum]
    refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [show (n : ℂ) ^ (r + 2) = n * (n : ℂ) ^ (r + 1) by ring, mul_assoc, norm_mul,
        Complex.norm_natCast]
      calc (n : ℝ) * _ ≤ n * (((n : ℝ)⁻¹) ^ 2 * C1) := mul_le_mul_of_nonneg_left h1 hn0.le
        _ = (n : ℝ)⁻¹ * C1 := by field_simp
    · refine (norm_sum_le_of_le _ h2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have h5 : ((Icc 2 (q n - 2)).card : ℝ) ≤ n := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : q n - 2 + 1 - 2 ≤ n)
      calc _ ≤ (n : ℝ) * (((n : ℝ)⁻¹) ^ 2 * C2) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = (n : ℝ)⁻¹ * C2 := by field_simp
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hbig, hle, hlow] with n hbig hle hlow
  rw [pinSum_split (m n) ξ hg (by omega) (by omega) hle hlow, mul_add ((n : ℂ) ^ (r + 2)),
    pinV_smul]
  congr 1
  have hW1 : addW (m n) ξ (q n) f g (q n) = fun l => zeta f (q n) ^ l := by
    funext l
    rw [addW_eq, Wt_one ξ (fun i => (hlow i).ne), if_pos rfl, if_neg (by omega)]
    ring
  have hW2 : addW (m n) ξ (q n) f g (q n - 1) = fun l => zeta g (q n - 1) ^ l := by
    funext l
    rw [addW_eq, Wt_one ξ (fun i => by have := hlow i; omega), if_neg (by omega), if_pos rfl]
    ring
  have hW3 : runB (addW (m n) ξ (q n) f g) (n - q n) n (iniF k c n) =
      runB (Wt (m n) ξ) (n - q n) n (iniF k c n) :=
    runB_congr_lt _ _ _ fun N h1 h2 => by
      funext l
      rw [addW_eq, if_neg (by omega), if_neg (by omega)]
      ring
  unfold pairT pinV
  rw [hW1, hW2, hW3]
  ring

end LehmerLim
