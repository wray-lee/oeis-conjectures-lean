import Proofs.PermSC_MultQ
import Proofs.PermSC_Suffix
import Proofs.PermSC_ZLower

/-!
# PermSC M7：乘底律（`GroupSC_MultC` 的非交换版）

成员前缀的商由行为集决定，非成员前缀与某个成员前缀的商相等。
`Acc ⊕ B0 ≃ B` 给出 `sc (LP (m b) (b r + d0)) = sc (LP m r) + accP`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PermSC

open EJC28P12

variable {σ : Type*} [Finite σ]

omit [Finite σ] in
lemma mem_qT_wordOfLen (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (m r N ℓ e : ℕ) (hb : 2 ≤ b) (he : e < b ^ ℓ) :
    wordOfLen hb ℓ e ∈ qT b δ c0 F m r N ↔ inTP b δ c0 F m r (N * b ^ ℓ + e) := by
  change inTP b δ c0 F m r (N * b ^ (wordOfLen hb ℓ e).length + val b (wordOfLen hb ℓ e)) ↔ _
  rw [wordOfLen_length hb he, val_wordOfLen]

lemma lt_mul_base (b m r d0 : ℕ) (hr : r < m) (hd0 : d0 < b) : b * r + d0 < m * b :=
  calc b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 (b * r)
    _ = (r + 1) * b := by ring
    _ ≤ m * b := Nat.mul_le_mul_right b (by omega)

lemma div_lt_base (b m r d0 : ℕ) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    (b * r + d0) / m < b := by
  apply (Nat.div_lt_iff_lt_mul hm).2
  calc b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 (b * r)
    _ = b * (r + 1) := by ring
    _ ≤ b * m := Nat.mul_le_mul_left b (by omega)

lemma mem_prefix_mod (b m r d0 N : ℕ) (hN : N % (m * b) = b * r + d0) :
    N % m = (b * r + d0) % m := by
  have h := Nat.mod_mod_of_dvd N (dvd_mul_right m b)
  rw [hN] at h
  exact h.symm

lemma mem_prefix_div (b m r d0 N : ℕ) (hm : 0 < m) (hN : N % (m * b) = b * r + d0) :
    N / m = b * (N / (m * b)) + (b * r + d0) / m := by
  have hNd : N = (b * r + d0) + m * (b * (N / (m * b))) := by
    have h := Nat.div_add_mod N (m * b)
    rw [hN] at h
    linarith
  calc N / m = ((b * r + d0) + m * (b * (N / (m * b)))) / m :=
        congrArg (fun n : ℕ => n / m) hNd
    _ = (b * r + d0) / m + b * (N / (m * b)) := Nat.add_mul_div_left _ _ hm
    _ = _ := Nat.add_comm _ _

/-- 成员前缀的商状态：`run (N / (m b)) c0` 再读固定数字 `q`。 -/
lemma run_div_member {b : ℕ} {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (m r d0 N : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (hN : N % (m * b) = b * r + d0) :
    run b δ (N / m) c0 = δ ((b * r + d0) / m) (run b δ (N / (m * b)) c0) := by
  have hq : (b * r + d0) / m < b := div_lt_base b m r d0 hm hr hd0
  rw [mem_prefix_div b m r d0 N hm hN]
  exact run_digit hb hδ0 (N / (m * b)) ((b * r + d0) / m) hq c0

/-- `N % m = N' % m` 时，左商相等当且仅当两个读出状态的行为相同。 -/
lemma qT_eq_iff {b : ℕ} {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r N N' : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (h1 : N % m = N' % m) :
    qT b δ c0 F m r N = qT b δ c0 F m r N' ↔
      beh b δ F (run b δ (N / m) c0) = beh b δ F (run b δ (N' / m) c0) := by
  refine ⟨fun hq => ?_, fun hb' => qT_eq_of_beh hb hδ0 c0 F m r N N' hm h1 hb'⟩
  by_contra hne
  obtain ⟨ℓ0, hℓ0⟩ := exists_suffix_sep hb hδ0 F m r (N % m) hm hr hne
  obtain ⟨e, he, hmod, hsep⟩ := hℓ0 ℓ0 le_rfl
  have hmem : ∀ n, wordOfLen hb ℓ0 e ∈ qT b δ c0 F m r n ↔
      ((n % m) * b ^ ℓ0 + e) % m = r ∧
        run b δ (((n % m) * b ^ ℓ0 + e) / m) (run b δ (n / m) c0) ∈ F := fun n => by
    rw [mem_qT_wordOfLen b δ c0 F m r n ℓ0 e hb he,
      inTP_prefix hb hδ0 c0 F m r n ℓ0 e hm he]
  by_cases hA : run b δ (((N % m) * b ^ ℓ0 + e) / m) (run b δ (N / m) c0) ∈ F
  · have h2 := (hmem N).2 ⟨hmod, hA⟩
    rw [hq] at h2
    have h3 := ((hmem N').1 h2).2
    rw [← h1] at h3
    exact hsep.mp hA h3
  · have hB : run b δ (((N % m) * b ^ ℓ0 + e) / m) (run b δ (N' / m) c0) ∈ F := by
      tauto
    have hB' : run b δ (((N' % m) * b ^ ℓ0 + e) / m) (run b δ (N' / m) c0) ∈ F := by
      simpa only [← h1] using hB
    have h2 := (hmem N').2 ⟨by simpa only [← h1] using hmod, hB'⟩
    rw [← hq] at h2
    exact hA ((hmem N).1 h2).2

/-- 单个数字的 `run` 就是对应置换。 -/
lemma run_digit_of_lt {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (d : ℕ) (hd : d < b) (s : σ) : run b δ d s = δ d s := by
  by_cases hz : d = 0
  · subst d
    simp [run, hδ0]
  · unfold run
    rw [Nat.digits_of_lt b d hz hd]
    simp

/-- 行为相同的状态读同一个数字后仍相同（`beh_congr` 的字母形式）。 -/
lemma beh_congr_digit {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (F : Set σ) {s s' : σ} (h : beh b δ F s = beh b δ F s') (d : ℕ) (hd : d < b) :
    beh b δ F (δ d s) = beh b δ F (δ d s') := by
  simpa only [run_digit_of_lt hb hδ0 d hd] using beh_congr hb hδ0 F h d

/-- 成员前缀上的固定长度后缀判据。 -/
lemma mem_qT_member_of_mod {b : ℕ} {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r d0 M ℓ e : ℕ) (hb : 2 ≤ b) (hm : 0 < m)
    (hr : r < m) (hd0 : d0 < b) (he : e < b ^ ℓ) (hM : M % (m * b) = b * r + d0)
    (hmod : ((b * r + d0) * b ^ ℓ + e) % m = r) :
    wordOfLen hb ℓ e ∈ qT b δ c0 F m r M ↔
      run b δ (((b * r + d0) * b ^ ℓ + e) / m) (run b δ (M / (m * b)) c0) ∈ F := by
  rw [mem_qT_wordOfLen b δ c0 F m r M ℓ e hb he]
  have hrp : b * r + d0 < m * b := lt_mul_base b m r d0 hr hd0
  have hD : (b * r + d0) * b ^ ℓ + e < m * b ^ (ℓ + 1) := by
    calc
      (b * r + d0) * b ^ ℓ + e < (m * b) * b ^ ℓ := by
        have hpow : 0 < b ^ ℓ := pow_pos (by omega) _
        have hlt : (b * r + d0) * b ^ ℓ < m * b * b ^ ℓ :=
          Nat.mul_lt_mul_of_pos_right hrp hpow
        calc
          (b * r + d0) * b ^ ℓ + e < (b * r + d0) * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
          _ = (b * r + d0 + 1) * b ^ ℓ := by ring
          _ ≤ (m * b) * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
      _ = m * b ^ (ℓ + 1) := by rw [pow_succ]; ring
  have hsplit : M * b ^ ℓ + e = m * ((M / (m * b)) * b ^ (ℓ + 1)) +
      ((b * r + d0) * b ^ ℓ + e) := by
    have hdecomp := Nat.div_add_mod M (m * b)
    rw [hM] at hdecomp
    have hmul := congrArg (fun x : ℕ => x * b ^ ℓ) hdecomp
    rw [Nat.add_mul] at hmul
    rw [pow_succ]
    nlinarith [hmul]
  change inTP b δ c0 F m r (M * b ^ ℓ + e) ↔ _
  rw [hsplit, inTP_split hb hδ0 c0 F m r (M / (m * b)) (ℓ + 1) _ hm hD]
  exact and_iff_right hmod

/-- 成员前缀的商相同，当且仅当对应的行为类相同。 -/
lemma qT_eq_iff_mem {b : ℕ} {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r d0 N N' : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) (hN : N % (m * b) = b * r + d0) (hN' : N' % (m * b) = b * r + d0) :
    qT b δ c0 F m r N = qT b δ c0 F m r N' ↔
      beh b δ F (run b δ (N / (m * b)) c0) = beh b δ F (run b δ (N' / (m * b)) c0) := by
  have hmod := (mem_prefix_mod b m r d0 N hN).trans (mem_prefix_mod b m r d0 N' hN').symm
  constructor
  · intro hq
    have h := (qT_eq_iff hδ0 c0 F m r N N' hb hm hr hmod).1 hq
    rw [run_div_member hδ0 c0 m r d0 N hb hm hr hd0 hN,
      run_div_member hδ0 c0 m r d0 N' hb hm hr hd0 hN'] at h
    have hp : (δ ((b * r + d0) / m))⁻¹ ∈ Pgrp b δ := by
      have hmem : δ ((b * r + d0) / m) ∈ Pgrp b δ :=
        Subgroup.subset_closure ⟨_, div_lt_base b m r d0 hm hr hd0, rfl⟩
      exact (Pgrp b δ).inv_mem hmem
    obtain ⟨E, hE⟩ := exists_Phi_eq b δ hb hδ0 _ hp
    have hc := beh_congr hb hδ0 F h E
    have hc' := hc
    simp only [run_eq_Phi, hE] at hc'
    have hc'' : beh b δ F (run b δ (N / (m * b)) c0) =
        beh b δ F (run b δ (N' / (m * b)) c0) := by
      rw [run_eq_Phi b δ (N / (m * b)) c0, run_eq_Phi b δ (N' / (m * b)) c0]
      simpa using hc'
    exact hc''
  · intro hβ
    apply (qT_eq_iff hδ0 c0 F m r N N' hb hm hr hmod).2
    rw [run_div_member hδ0 c0 m r d0 N hb hm hr hd0 hN,
      run_div_member hδ0 c0 m r d0 N' hb hm hr hd0 hN']
    exact beh_congr_digit hb hδ0 F hβ ((b * r + d0) / m)
      (div_lt_base b m r d0 hm hr hd0)

/-- 每个接受类都有成员前缀 `r' + m b E`，且读出的行为集是该类。 -/
lemma exists_member_prefix {b : ℕ} {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r d0 : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (x : Acc b δ c0 F) :
    ∃ N, inTP b δ c0 F (m * b) (b * r + d0) N ∧
      beh b δ F (run b δ (N / (m * b)) c0) = x.1 := by
  obtain ⟨u, hu, hF⟩ := mem_Acc_iff.1 x.2
  have hrp : b * r + d0 < m * b := lt_mul_base b m r d0 hr hd0
  have hmul : 0 < m * b := Nat.mul_pos hm (by omega)
  have hmod : (b * r + d0 + m * b * u) % (m * b) = b * r + d0 := by
    rw [Nat.add_comm (b * r + d0), Nat.mul_add_mod, Nat.mod_eq_of_lt hrp]
  have hdiv : (b * r + d0 + m * b * u) / (m * b) = u := by
    rw [Nat.add_comm (b * r + d0), Nat.mul_add_div hmul, Nat.div_eq_of_lt hrp, add_zero]
  exact ⟨b * r + d0 + m * b * u, ⟨hmod, by rwa [hdiv]⟩, by rwa [hdiv]⟩

/-- 分裂见证：存在非成员前缀，其原左商与 `N` 相同。 -/
lemma exists_bad_prefix {b : ℕ} {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r d0 N : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) (hN : N % m = (b * r + d0) % m) :
    ∃ N0, ¬ N0 % (m * b) = b * r + d0 ∧ qT b δ c0 F m r N0 = qT b δ c0 F m r N := by
  have hq : (b * r + d0) / m < b := div_lt_base b m r d0 hm hr hd0
  have hs : (b * r + d0) % m < m := Nat.mod_lt _ hm
  have hdd : b * r + d0 = m * ((b * r + d0) / m) + (b * r + d0) % m :=
    (Nat.div_add_mod _ _).symm
  obtain ⟨τ, hτ, hτq⟩ : ∃ τ, τ < b ∧ τ ≠ (b * r + d0) / m :=
    ⟨if (b * r + d0) / m = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
  have hp : (Phi b δ τ)⁻¹ * Phi b δ (N / m) ∈ Pgrp b δ :=
    (Pgrp b δ).mul_mem ((Pgrp b δ).inv_mem (Phi_mem_Pgrp b δ τ hb))
      (Phi_mem_Pgrp b δ (N / m) hb)
  obtain ⟨E, hE⟩ := exists_Phi_eq b δ hb hδ0 ((Phi b δ τ)⁻¹ * Phi b δ (N / m)) hp
  have hA : run b δ (E * b ^ 1 + τ) c0 = run b δ (N / m) c0 := by
    calc
      run b δ (E * b ^ 1 + τ) c0 = run b δ τ (run b δ E c0) := by
        rw [← run_add hb hδ0 E τ 1 (by simpa using hτ) c0]
      _ = (Phi b δ τ) (run b δ E c0) := by rw [run_eq_Phi]
      _ = (Phi b δ τ) ((Phi b δ τ)⁻¹ (run b δ (N / m) c0)) := by
        rw [run_eq_Phi, hE, Equiv.Perm.mul_apply, ← run_eq_Phi b δ (N / m) c0]
      _ = run b δ (N / m) c0 := by simp
  let A := E
  have hA' : run b δ (A * b ^ 1 + τ) c0 = run b δ (N / m) c0 := hA
  have hYb : (A * b ^ 1 + τ) % b = τ := by
    rw [pow_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hτ]
  have hss : (m * ((b * r + d0) / m) + (b * r + d0) % m) % m = (b * r + d0) % m := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  refine ⟨m * (A * b ^ 1 + τ) + (b * r + d0) % m, ?_, ?_⟩
  · intro h
    rw [mod_mul_add m _ ((b * r + d0) % m) b (by omega) hs, hYb, hdd, hss] at h
    exact hτq (Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h))
  · apply qT_eq_of_run_eq hb hδ0 c0 F m r _ N hm
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, hN]
    · rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hs, add_zero, pow_one]
      simpa only [pow_one] using hA'

/-! ### 乘底律的计数 -/

/-- 定理 B。`Acc ⊕ B0 ≃ B`：接受态各给一个成员商，其余原商取一个非成员代表。 -/
theorem sc_LP_mul_base (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r d0 : ℕ)
    (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (LP b δ c0 F (m * b) (b * r + d0)) = sc (LP b δ c0 F m r) + accP b δ c0 F := by
  have hmul : 0 < m * b := Nat.mul_pos hm (by omega)
  have hrp : b * r + d0 < m * b := lt_mul_base b m r d0 hr hd0
  classical
  letI := Cmin_finite b δ c0 F
  have hAcc : Finite (Acc b δ c0 F) := Set.Finite.subset (Cmin_finite b δ c0 F)
    (fun β hβ => hβ.1)
  letI := hAcc
  let B := Set.range (qT b δ c0 F (m * b) (b * r + d0))
  let B0 := Set.range (qT b δ c0 F m r)
  have hB : Finite B := qT_finite hb hδ0 c0 F (m * b) (b * r + d0) hmul
  have hB0 : Finite B0 := qT_finite hb hδ0 c0 F m r hm
  have hmem : ∀ x : Acc b δ c0 F, ∃ N, inTP b δ c0 F (m * b) (b * r + d0) N ∧
      beh b δ F (run b δ (N / (m * b)) c0) = x.1 :=
    fun x => exists_member_prefix hδ0 c0 F m r d0 hb hm hr hd0 x
  have hbad : ∀ Q : B0, ∃ N, qT b δ c0 F m r N = Q.1 ∧
      ¬ inTP b δ c0 F (m * b) (b * r + d0) N := by
    rintro ⟨_, N0, rfl⟩
    by_cases h : inTP b δ c0 F (m * b) (b * r + d0) N0
    · obtain ⟨N, hN, hq⟩ := exists_bad_prefix hδ0 c0 F m r d0 N0 hb hm hr hd0
        (mem_prefix_mod b m r d0 N0 h.1)
      exact ⟨N, hq, fun h' => hN h'.1⟩
    · exact ⟨N0, rfl, h⟩
  choose Nl hNl1 hNl2 using hmem
  choose nc hnc1 hnc2 using hbad
  let f : Acc b δ c0 F ⊕ B0 → B :=
    Sum.elim (fun x => ⟨_, Nl x, rfl⟩) (fun Q => ⟨_, nc Q, rfl⟩)
  have hinj : Function.Injective f := by
    intro i j hij
    rcases i with x | Q <;> rcases j with x' | Q'
    · have heq : qT b δ c0 F (m * b) (b * r + d0) (Nl x) =
          qT b δ c0 F (m * b) (b * r + d0) (Nl x') := congrArg Subtype.val hij
      have h1 := ((qT_lift_iff b δ c0 F m r d0 _ _ hm hr hd0).1 heq).1
      have h2 := (qT_eq_iff_mem hδ0 c0 F m r d0 _ _ hb hm hr hd0
        (hNl1 x).1 (hNl1 x').1).1 h1
      rw [hNl2 x, hNl2 x'] at h2
      exact congrArg Sum.inl (Subtype.ext h2)
    · have heq : qT b δ c0 F (m * b) (b * r + d0) (Nl x) =
          qT b δ c0 F (m * b) (b * r + d0) (nc Q') := congrArg Subtype.val hij
      have ht := ((qT_lift_iff b δ c0 F m r d0 _ _ hm hr hd0).1 heq).2
      exact absurd (ht.mp (hNl1 x)) (hnc2 Q')
    · have heq : qT b δ c0 F (m * b) (b * r + d0) (nc Q) =
          qT b δ c0 F (m * b) (b * r + d0) (Nl x') := congrArg Subtype.val hij
      have ht := ((qT_lift_iff b δ c0 F m r d0 _ _ hm hr hd0).1 heq).2
      exact absurd (ht.mpr (hNl1 x')) (hnc2 Q)
    · have heq : qT b δ c0 F (m * b) (b * r + d0) (nc Q) =
          qT b δ c0 F (m * b) (b * r + d0) (nc Q') := congrArg Subtype.val hij
      have h1 := ((qT_lift_iff b δ c0 F m r d0 _ _ hm hr hd0).1 heq).1
      rw [hnc1 Q, hnc1 Q'] at h1
      exact congrArg Sum.inr (Subtype.ext h1)
  have hsurj : Function.Surjective f := by
    rintro ⟨_, N, rfl⟩
    by_cases hN : inTP b δ c0 F (m * b) (b * r + d0) N
    · let x : Acc b δ c0 F := ⟨beh b δ F (run b δ (N / (m * b)) c0),
        ⟨N / (m * b), rfl⟩, by simpa only [mem_beh, run_zero] using hN.2⟩
      refine ⟨Sum.inl x, Subtype.ext ((qT_lift_iff b δ c0 F m r d0 _ _ hm hr hd0).2 ⟨?_, ?_⟩)⟩
      · exact (qT_eq_iff_mem hδ0 c0 F m r d0 _ _ hb hm hr hd0 (hNl1 x).1 hN.1).2 (hNl2 x)
      · exact ⟨fun _ => hN, fun _ => hNl1 x⟩
    · refine ⟨Sum.inr ⟨qT b δ c0 F m r N, N, rfl⟩,
        Subtype.ext ((qT_lift_iff b δ c0 F m r d0 _ _ hm hr hd0).2 ⟨?_, ?_⟩)⟩
      · exact hnc1 _
      · exact ⟨fun h => absurd h (hnc2 _), fun h => absurd h hN⟩
  have hbij : Nat.card (Acc b δ c0 F ⊕ B0) = Nat.card B :=
    Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  rw [Nat.card_sum] at hbij
  have hacc := accP_eq_card_Acc hb hδ0 c0 F
  rw [← hacc] at hbij
  rw [sc_eq_card_qT b δ c0 F (m * b) (b * r + d0) hb hmul hrp,
    sc_eq_card_qT b δ c0 F m r hb hm hr]
  change Nat.card B = Nat.card B0 + accP b δ c0 F
  omega

end PermSC
