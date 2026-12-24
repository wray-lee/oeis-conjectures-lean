import Proofs.LehmerPin_Order

/-!
# The dimension for patterns whose last two letters are adjacent

For `k ≥ 3` and large `n` the space of homomesic combinations of the patterns of length `k` whose
last two letters are adjacent has dimension `k` (`finrank_homSpaceV_eventually`).
-/

open Finset Filter Topology Module

namespace LehmerLim

/-! ### The part that ignores the last letter -/

lemma sum_snoc₂ {r : ℕ} (a : Fin r → ℤ) (p : Fin r → ℕ) (x y : ℤ) (u v : ℕ) :
    ∑ i, ((Fin.snoc (Fin.snoc a x : Fin (r + 1) → ℤ) y : Fin (r + 1 + 1) → ℤ) i : ℚ) /
      ((Fin.snoc (Fin.snoc p u : Fin (r + 1) → ℕ) v : Fin (r + 1 + 1) → ℕ) i : ℚ) =
      ∑ i, (a i : ℚ) / (p i : ℚ) + x / u + y / v := by
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- In a limit the part that ignores the last letter ignores the last two letters. -/
theorem Ll_eq_Rl {m : ℕ} (hm : 1 ≤ m) {u : ℕ → ℕ} {c : ℕ → Equiv.Perm (Fin (m + 2)) → ℂ}
    {t : ℂ} {β β' : Equiv.Perm (Fin (m + 1)) → ℂ} (hu : Tendsto u atTop atTop)
    (hc : ∀ n, c n ∈ homV (m + 2) (u n))
    (hv : Tendsto c atTop (𝓝 (t • cmp2 + Rl m β + Ll m β'))) : Ll m β' = Rl m β' := by
  obtain ⟨g, hg, hgl⟩ := exists_homC (sum_mem_limSpace hm hu hc hv)
  have key : ∀ E, AdmE E → (E.map fun q => (q.1 : ℚ) / q.2).sum = 0 →
      dRunB (m + 1) 0 1 (E.map fun q => (q.1, (q.2 : ℝ))) (dfunOf (m + 1) β') 1
        (fun _ => winH) = 0 := by
    intro E hE hsE
    let ξ : Fin E.length → ℤ := fun i => (E.get i).1
    let y : Fin E.length → ℚ := fun i => (E.get i).2
    have h : Resonant ξ y := by
      refine ⟨fun i j hij => List.pairwise_iff_get.mp hE.2.1 i j hij,
        fun i => (hE.2.2 _ (List.get_mem _ _)).1, fun i => (hE.2.2 _ (List.get_mem _ _)).2,
        fun i => hE.1 _ (List.get_mem _ _), ?_⟩
      rw [← hsE, ← List.sum_ofFn]
      congr 1
      conv_rhs => rw [← List.ofFn_get E, List.map_ofFn]
      rfl
    have hl : (E.map fun q => (q.1, (q.2 : ℝ))) = List.ofFn fun i => (ξ i, (y i : ℝ)) := by
      conv_lhs => rw [← List.ofFn_get E, List.map_ofFn]
      rfl
    rw [hl]
    obtain ⟨p, hp, hsum, hinf⟩ := exists_pos h
    have H := hp.toH h
    have hG : ∀ᶠ n in atTop, GoodP n (pW (p n)) (xW ξ) := by
      filter_upwards [H.rangeW, hp.lt, eventually_gt_atTop 4] with n h1 h2 h3
      refine ⟨h1.1, h1.2.1, h1.2.2.1, fun i => ?_, ?_, Fin.last _, ?_, ?_⟩
      · unfold pW
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last]; omega
        · rw [Fin.snoc_castSucc]
          refine Fin.lastCases ?_ (fun i => ?_) i
          · rw [Fin.snoc_last]; omega
          · rw [Fin.snoc_castSucc]; exact h2 i
      · unfold pW xW
        rw [sum_snoc₂, hsum n]
        norm_num
      · unfold xW; rw [Fin.snoc_last]; norm_num
      · unfold xW pW; rw [Fin.snoc_last, Fin.snoc_last]; norm_num
    choose f hf using fun w : Equiv.Perm (Fin (m + 2)) → ℂ =>
      tendsto_nV_win H (by omega : 2 ≤ m + 2) w
    choose f' hf' using fun w : Equiv.Perm (Fin (m + 1)) → ℂ =>
      tendsto_nV_win H (by omega : 2 ≤ m + 1) w
    -- the limit value vanishes
    have h0 : f (t • cmp2 + Rl m β + Ll m β') = 0 := by
      refine tendsto_nhds_unique (tendsto_apply'
        (lam := fun n => nV (m + 2) (u n) (pW (p (u n))) (xW ξ) (E.length + 2))
        (fun w => (hf w).comp hu) hv) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hu.eventually hG] with n hn
      exact (hn.nV_zero _ (hc n)).symm
    -- the approximating sequence
    have hw : Tendsto (fun n => t • cmp2 + Rl m (g n - β') + Ll m β') atTop
        (𝓝 (t • cmp2 + Rl m β + Ll m β')) := by
      have h1 : Continuous (Rl m) := (Rl m).continuous_of_finiteDimensional
      have h2 := (h1.tendsto _).comp (hgl.sub_const β')
      rw [add_sub_cancel_right] at h2
      exact (h2.const_add _).add_const _
    have h1 := tendsto_apply' (lam := fun n => nV (m + 2) n (pW (p n)) (xW ξ) (E.length + 2)) hf hw
    rw [h0] at h1
    have hs : ∀ {x : ℕ → Equiv.Perm (Fin (m + 1)) → ℂ} {v}, Tendsto x atTop (𝓝 v) →
        Tendsto (fun n => nV (m + 1) n (pW (p n)) (xW ξ) (E.length + 1) (x n)) atTop (𝓝 0) := by
      intro x v hx
      have h2 := tendsto_apply'
        (lam := fun n => nV (m + 1) n (pW (p n)) (xW ξ) (E.length + 2)) hf' hx
      obtain ⟨C, hC⟩ := bdd_of_tendsto h2
      refine (tendsto_inv_mul hC).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (nV_succ hn _ _ _ _).symm
    have h2 := (h1.add (hs (hgl.sub_const β'))).neg
    rw [add_zero, neg_zero] at h2
    refine tendsto_nhds_unique (tendsto_nE_win H β') (h2.congr' ?_)
    filter_upwards [hG] with n hn
    have h3 := hn.nF_zero (E.length + 1) (hg n)
    rw [nV_parts hm hn, map_sub (nF _ _ _ _ _), h3]
    ring
  funext π
  change β' (ordOf _) = β' (ordOf _)
  have hcast : ∀ f : Fin (m + 1) → Fin (m + 2), ordOf f = ordOf fun i => ((f i : ℕ) : ℝ) :=
    fun f => ordOf_eq_of_lt_iff fun i j => by rw [Nat.cast_lt, Fin.lt_def]
  have hinj : ∀ q : Fin (m + 2), Function.Injective fun i => ((π (q.succAbove i) : ℕ) : ℝ) :=
    fun q i j h => Fin.succAbove_right_injective (π.injective (Fin.ext (Nat.cast_injective h)))
  rw [hcast, hcast]
  refine edge_indep key (hinj _) (hinj _) fun i => ?_
  rw [Fin.succAbove_last, Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]

/-! ### Functionals at common places -/

namespace PinData

variable (e : PinData)

/-- The frequencies with those of the pair added. -/
def ξ2 : Fin (e.r + 1 + 1) → ℤ := Fin.snoc (Fin.snoc e.ξ e.f : Fin (e.r + 1) → ℤ) e.g

theorem exists_places2 : ∃ (p : ℕ → Fin (e.r + 1 + 1) → ℕ) (z : Fin (e.r + 1 + 1) → ℝ),
    PosH z e.ξ2 p ∧ PosSeq z p ∧ (∀ᶠ n in atTop, GoodP n (p n) e.ξ2) ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ c : Equiv.Perm (Fin k) → ℂ,
        Tendsto (fun n => nV k n (p n) e.ξ2 (e.r + 2) c) atTop (𝓝 (e.val k c)) := by
  obtain ⟨q, m, hq, H, hlow, hle, hres⟩ := e.bal.exists_places e.hy e.hy1 e.lt_one
  let m2 : ℕ → Fin (e.r + 1 + 1) → ℕ := fun n =>
    Fin.snoc (Fin.snoc (m n) (q n) : Fin (e.r + 1) → ℕ) (q n - 1)
  let z : Fin (e.r + 1 + 1) → ℝ :=
    Fin.snoc (Fin.snoc (fun i => (e.ρ i : ℝ) * e.y) e.y : Fin (e.r + 1) → ℝ) e.y
  have htop : Tendsto q atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine (hq.pos_mul_atTop e.hy tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hbig := htop.eventually_ge_atTop (e.g.natAbs + 4)
  have hz0 : ∀ i, 0 < z i ∧ z i < 1 := by
    intro i
    simp only [z]
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨e.hy, e.hy1⟩
    | cast i =>
      rw [Fin.snoc_castSucc]
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨e.hy, e.hy1⟩
      | cast i => rw [Fin.snoc_castSucc]; exact ⟨H.pos i, e.lt_one i⟩
  have hq1 : Tendsto (fun n => ((q n - 1 : ℕ) : ℝ) / n) atTop (𝓝 e.y) := by
    have h1 := hq.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hbig] with n hn
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div, one_div]
  have hlim : ∀ i, Tendsto (fun n => (m2 n i : ℝ) / n) atTop (𝓝 (z i)) := by
    intro i
    simp only [z, m2]
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hq1
    | cast i =>
      simp only [Fin.snoc_castSucc]
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hq
      | cast i => simpa only [Fin.snoc_castSucc] using H.lim i
  have hlt : ∀ᶠ n in atTop, ∀ i, m2 n i < n := by
    rw [eventually_all]
    intro i
    filter_upwards [(hlim i).eventually_lt_const (hz0 i).2, eventually_ge_atTop 1] with n h1 h2
    have h3 : (0 : ℝ) < n := by exact_mod_cast h2
    rw [div_lt_one h3] at h1
    exact_mod_cast h1
  have hanti : ∀ᶠ n in atTop, StrictAnti (m2 n) := by
    filter_upwards [hbig, hlow, H.anti] with n h1 h2 h3
    refine strictAnti_snoc (strictAnti_snoc h3 h2) fun i => ?_
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; omega
    | cast i => rw [Fin.snoc_castSucc]; have := h2 i; omega
  have hpos : ∀ᶠ n in atTop, ∀ i, 1 ≤ m2 n i := by
    filter_upwards [hbig, hlow] with n h1 h2 i
    simp only [m2]
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; omega
    | cast i =>
      rw [Fin.snoc_castSucc]
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; omega
      | cast i => rw [Fin.snoc_castSucc]; have := h2 i; omega
  have hne : ∀ i, e.ξ2 i ≠ 0 := by
    intro i
    unfold ξ2
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact e.hg
    | cast i =>
      rw [Fin.snoc_castSucc]
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact e.hf
      | cast i => rw [Fin.snoc_castSucc]; exact H.ne i
  refine ⟨m2, z, ⟨fun i => (hz0 i).1, hne, hanti, hlim, hlt.mono fun _ h i => (h i).le⟩,
    ⟨hanti, hpos, hlt, hlim⟩, ?_, fun k hk c => ?_⟩
  · filter_upwards [hanti, hpos, hlt, hres, hbig, eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 h6
    refine ⟨h6, h1, h2, h3, ?_, Fin.last _, hne _, ?_⟩
    · simp only [m2, ξ2]
      rw [sum_snoc₂]
      exact h4
    · simp only [ξ2, m2, Fin.snoc_last]; omega
  · have h := pin_first c H e.hy e.hf e.hg hq hlow hle
    rw [← e.val_eq k c]
    refine h.congr' ?_
    filter_upwards [hpos, hlt] with n h1 h2
    exact (nV_eq hk _ h1 (fun i => (h2 i).le) c).symm

end PinData

/-- In a limit without the part that ignores the last letter, the other part splits. -/
theorem split_of_limit {m : ℕ} {u : ℕ → ℕ} {c : ℕ → Equiv.Perm (Fin (m + 3)) → ℂ}
    {t : ℂ} {γ : Equiv.Perm (Fin (m + 2)) → ℂ} (hu : Tendsto u atTop atTop)
    (hc : ∀ n, c n ∈ homV (m + 3) (u n)) (hγ : γ ∈ limSpace (m + 2))
    (hv : Tendsto c atTop (𝓝 (t • cmp2 + Rl (m + 1) γ))) : LehmerLast.Split γ := by
  obtain ⟨g, hg, hgl⟩ := exists_homC hγ
  have hm : 1 ≤ m + 1 := by omega
  have hk : 2 ≤ m + 3 := by omega
  have hK : 2 ≤ m + 2 := by omega
  choose p z H hp hG hT using PinData.exists_places2
  have hw : Tendsto (fun n => t • cmp2 + Rl (m + 1) (g n)) atTop
      (𝓝 (t • cmp2 + Rl (m + 1) γ)) :=
    (((Rl (m + 1)).continuous_of_finiteDimensional.tendsto _).comp hgl).const_add _
  have hpow : ∀ (e : PinData) (n : ℕ) (v : Equiv.Perm (Fin (m + 3)) → ℂ),
      (n : ℂ) * nV (m + 3) n (p e n) e.ξ2 (e.r + 2) v =
        nV (m + 3) n (p e n) e.ξ2 (e.r + 2 + 1) v := fun e n v => by
    rw [nV_apply, nV_apply, pow_succ]; ring
  obtain ⟨ρ, hρ⟩ := exists_second_order (E := PinData)
    (lam := fun n e => nV (m + 3) n (p e n) e.ξ2 (e.r + 2)) (lim := fun e => e.lim (m + 3) hk)
    (fun e v => hT e (m + 3) hk v) (fun e v hvK => by
      obtain ⟨s, β, β', hd⟩ := exists_decomp hm (balZero_of_limPin hk (c := v) hvK)
      have hd' : v = s • cmp2 + Rl (m + 1) β + Ll (m + 1) β' := funext hd
      have hF : ∀ w : Equiv.Perm (Fin (m + 2)) → ℂ, ∃ x, Tendsto
          (fun n => nF (m + 2) n (p e n) e.ξ2 (e.r + 2) w) atTop (𝓝 x) := fun w =>
        ⟨_, (hasLim_limM w _ (H e).pos _ (H e).ne _ (hp e)).congr' <| by
          filter_upwards [eventually_ge_atTop 1] with n hn
          exact (nF_eq hn w).symm⟩
      have hE : ∃ x, Tendsto (fun n => nE n (p e n) e.ξ2 (e.r + 2) β') atTop (𝓝 x) := by
        obtain ⟨x, hx⟩ := tendsto_nE (H e) β'
        obtain ⟨C, hC⟩ := bdd_of_tendsto hx
        refine ⟨0, (tendsto_inv_mul hC).congr' ?_⟩
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact (nE_succ hn _ _ _ _).symm
      obtain ⟨x1, h1⟩ := hF β
      obtain ⟨x2, h2⟩ := hF β'
      obtain ⟨x3, h3⟩ := hE
      refine bdd_of_tendsto (((h1.sub (hT e (m + 2) hK β)).add (h2.sub h3)).congr' ?_)
      filter_upwards [hG e] with n hn
      rw [hpow, hd', nV_parts hm hn])
    hu hv (fun e => by
      filter_upwards [hu.eventually (hG e)] with n hn
      exact hn.nV_zero _ (hc n))
    hw (mu := fun e => -e.val (m + 2) γ) (fun e => by
      refine (tendsto_apply' (lam := fun n => nV (m + 2) n (p e n) e.ξ2 (e.r + 2))
        (hT e (m + 2) hK) hgl).neg.congr' ?_
      filter_upwards [hG e] with n hn
      have h1 := nV_parts hm hn (e.r + 2) t (g n) 0
      rw [map_zero, add_zero, hn.nF_zero _ (hg n), map_zero] at h1
      have h2 : nE n (p e n) e.ξ2 (e.r + 2) (0 : Equiv.Perm (Fin (m + 1 + 1)) → ℂ) = 0 := by
        simp [nE, FhatE]
      rw [hpow, h1, h2]
      ring)
  have hval : ∀ e : PinData, e.val (m + 3) ρ = e.val (m + 2) γ := fun e =>
    (neg_add_eq_zero.mp (hρ e)).symm
  obtain ⟨h1, h2⟩ := jin_of_mrg fun e he b q q' hq hq' hb =>
    (mrg_zero (k := m + 3) (k' := m + 2) (by omega) hK (by omega) (balZero_of_val hval) he 1).2
      b q q' hq hq' hb
  exact split_of_jin h1 h2

/-! ### The dimension -/

/-- The vectors that span the limits. -/
noncomputable def limGen (m : ℕ) :
    Option (Option (Fin (m + 1))) → Equiv.Perm (Fin (m + 3)) → ℂ
  | none => cmp2
  | some none => Rl (m + 1) fun _ => 1
  | some (some i) => Rl (m + 1) fun π => (LehmerLast.digit i π : ℂ)

theorem limit_mem {m : ℕ} {u : ℕ → ℕ} {c : ℕ → Equiv.Perm (Fin (m + 3)) → ℂ}
    {v : Equiv.Perm (Fin (m + 3)) → ℂ} (hu : Tendsto u atTop atTop)
    (hc : ∀ n, c n ∈ homV (m + 3) (u n)) (hv : Tendsto c atTop (𝓝 v)) :
    v ∈ Submodule.span ℂ (Set.range (limGen m)) := by
  have hm : 1 ≤ m + 1 := by omega
  obtain ⟨t, β, β', hd⟩ := exists_decomp hm
    (balZero_of_limPin (by omega) (mem_limPin_of_limit (by omega) hu hc hv))
  have hd' : v = t • cmp2 + Rl (m + 1) β + Ll (m + 1) β' := funext hd
  rw [hd'] at hv
  have hγ := sum_mem_limSpace hm hu hc hv
  have h1 : v = t • cmp2 + Rl (m + 1) (β + β') := by
    rw [hd', Ll_eq_Rl hm hu hc hv, map_add, add_assoc]
  rw [Ll_eq_Rl hm hu hc hv, add_assoc, ← map_add] at hv
  obtain ⟨a, nu, h2⟩ := LehmerLast.mem_span_digits (swapCond_of_inLim (mem_limSpace.mp hγ))
    (split_of_limit hu hc hγ hv)
  have h3 : v = t • limGen m none + (a • limGen m (some none) +
      ∑ i, nu i • limGen m (some (some i))) := by
    rw [h1]
    congr 1
    funext π
    have := h2 (delP (Fin.last (m + 1)).castSucc π)
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    refine this.trans ?_
    congr 1
    exact (mul_one a).symm
  rw [h3]
  have hs : ∀ o, limGen m o ∈ Submodule.span ℂ (Set.range (limGen m)) := fun o =>
    Submodule.subset_span ⟨o, rfl⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hs _)) (Submodule.add_mem _
    (Submodule.smul_mem _ _ (hs _)) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs _)))

/-- For `k ≥ 3` and large `n` the space of homomesic combinations of the patterns of length `k`
whose last two letters are adjacent has dimension `k`. -/
theorem finrank_homSpaceV_eventually {k : ℕ} (hk : 3 ≤ k) : ∃ n₀, ∀ n ≥ n₀,
    finrank ℚ (LehmerAdj.homSpaceV (LehmerAdj.lastAdj k) n) = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := eventually_finrank_le_of_limits (fun n => homV (m + 3) n)
    (Submodule.span ℂ (Set.range (limGen m))) fun u c v hu hc hv => limit_mem hu hc hv
  have h2 : finrank ℂ (Submodule.span ℂ (Set.range (limGen m))) ≤ m + 3 :=
    (finrank_range_le_card (R := ℂ) (limGen m)).trans (by simp)
  obtain ⟨n₁, h₁⟩ := eventually_atTop.mp h
  exact ⟨max n₁ (m + 3), fun n hn => le_antisymm
    ((finrank_le_spanC _).trans ((h₁ n ((le_max_left _ _).trans hn)).trans h2))
    (LehmerAdj.le_finrank_homSpaceV hk ((le_max_right _ _).trans hn))⟩

end LehmerLim
