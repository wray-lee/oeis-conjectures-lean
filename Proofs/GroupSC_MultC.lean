import Proofs.GroupSC_MultQ
import Proofs.GroupSC_Suffix

/-!
# GroupSC 第二阶段：乘底律（定理 B，一般 t）

对应纸面稿 §4.2 到 §4.4。把已发表 `EJC_28_3_P12_Long_M2` 里的 P1（`qT_eq_of_mem`）、P2（`exists_bad_prefix`）与
`sc_mul_base` 的 `Unit ⊕ B0` 双射计数，改成一般 t 的 `UK ⊕ B0`（`UK = U / K`）。

* `qT_eq_iff`：`N % m = N' % m` 时，`qT N = qT N'` 当且仅当 `κ(N/m) = κ(N'/m)`。
  向左是引理 6（`qT_congr`），向右用 Suffix 的 `exists_suffix_sep`（纸面稿 §4.2 的「t 个商两两不同」，
  这里直接对 `m`（而不是 `m b`）的商写，省去 (4.4) 的换元）。
* `qT_eq_iff_mem`：P1，`T'` 成员前缀 `N, N'` 的 `T`-商相同当且仅当 `κ(N/(m b)) = κ(N'/(m b))`。
* `exists_member_prefix`：每个 `λ ∈ U/K` 都有 `T'` 的成员前缀（§4.2 末尾）。
* `exists_bad_prefix`：P2（§4.3），`N % m = (b r + d0) % m` 时存在不属于 `T'` 且商与 `N` 相同的前缀。
  不需要 `N ∈ T'`，也不需要写出 `y`。
* `sc_LG_mul_base`：定理 B。`UK ⊕ B0 → B` 是双射（单射 + 满射），没有 `U ≠ ∅` 分支。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Finite G]

/-! ### 小引理 -/

omit [Finite G] in
lemma mem_qT_wordOfLen (b : ℕ) (φ : ℕ → G) (S : Set G) (m r N ℓ e : ℕ) (hb : 2 ≤ b)
    (he : e < b ^ ℓ) :
    wordOfLen hb ℓ e ∈ qT b φ S m r N ↔ inTG b φ S m r (N * b ^ ℓ + e) := by
  change inTG b φ S m r (N * b ^ (wordOfLen hb ℓ e).length + val b (wordOfLen hb ℓ e)) ↔ _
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

/-- 成员前缀 `N`（`N % (m b) = b r + d0`）的 `N % m`。 -/
lemma mem_prefix_mod (b m r d0 N : ℕ) (hN : N % (m * b) = b * r + d0) :
    N % m = (b * r + d0) % m := by
  have h := Nat.mod_mod_of_dvd N (dvd_mul_right m b)
  rw [hN] at h
  exact h.symm

/-- 成员前缀 `N` 的 `N / m`：高位 `N / (m b)` 乘 `b` 再加固定的 `(b r + d0) / m`。 -/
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

omit [Finite G] in
/-- 成员前缀的 `Φ(N / m) = Φ(N / (m b)) + Φ(⌊(b r + d0) / m⌋)`（引理 1，`s = 1`）。 -/
lemma Phi_div_member (b : ℕ) (φ : ℕ → G) (m r d0 N : ℕ) (hb : 2 ≤ b) (hφ0 : φ 0 = 0)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) (hN : N % (m * b) = b * r + d0) :
    Phi b φ (N / m) = Phi b φ (N / (m * b)) + Phi b φ ((b * r + d0) / m) := by
  have hq : (b * r + d0) / m < b ^ 1 := by
    rw [pow_one]
    exact div_lt_base b m r d0 hm hr hd0
  rw [mem_prefix_div b m r d0 N hm hN,
    show b * (N / (m * b)) + (b * r + d0) / m = N / (m * b) * b ^ 1 + (b * r + d0) / m by ring]
  exact Phi_add b φ hb hφ0 _ _ 1 hq

/-! ### 商相等的刻画 -/

/-- `N % m = N' % m` 时，`qT N = qT N'` 当且仅当 `κ(N/m) = κ(N'/m)`。 -/
lemma qT_eq_iff (b : ℕ) (φ : ℕ → G) (S : Set G) (m r N N' : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hm : 0 < m) (hr : r < m) (h1 : N % m = N' % m) :
    qT b φ S m r N = qT b φ S m r N' ↔
      kappa b φ S hb (N / m) = kappa b φ S hb (N' / m) := by
  refine ⟨fun hq => ?_, fun hk => ?_⟩
  · by_contra hne
    obtain ⟨ℓ0, hℓ0⟩ := exists_suffix_sep b φ S m r (N % m) (PhiH b φ hb (N / m))
      (PhiH b φ hb (N' / m)) hb hφ0 hm hr hne
    obtain ⟨e, he, hmod, hacc, hrej⟩ := hℓ0 ℓ0 le_rfl
    have hmem : ∀ n, wordOfLen hb ℓ0 e ∈ qT b φ S m r n ↔
        ((n % m) * b ^ ℓ0 + e) % m = r ∧
        Phi b φ (n / m) + Phi b φ (((n % m) * b ^ ℓ0 + e) / m) ∈ Utar b φ S := fun n => by
      rw [mem_qT_wordOfLen b φ S m r n ℓ0 e hb he, inT_prefix b φ S m r n ℓ0 e hb hφ0 hm he]
    have h2 : wordOfLen hb ℓ0 e ∈ qT b φ S m r N := (hmem N).2 ⟨hmod, hacc⟩
    rw [hq] at h2
    obtain ⟨-, h3⟩ := (hmem N').1 h2
    rw [← h1] at h3
    exact hrej h3
  · exact qT_congr b φ S m r N N' hb hφ0 hm h1 ((kappa_eq_iff b φ S hb _ _).1 hk)

/-- 纸面稿 P1（§4.2）：`T'` 的成员前缀 `N, N'` 的 `T`-商相同，当且仅当
`κ(N / (m b)) = κ(N' / (m b))`（即 `λ` 相同）。 -/
lemma qT_eq_iff_mem (b : ℕ) (φ : ℕ → G) (S : Set G) (m r d0 N N' : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (hN : N % (m * b) = b * r + d0) (hN' : N' % (m * b) = b * r + d0) :
    qT b φ S m r N = qT b φ S m r N' ↔
      kappa b φ S hb (N / (m * b)) = kappa b φ S hb (N' / (m * b)) := by
  rw [qT_eq_iff b φ S m r N N' hb hφ0 hm hr
      ((mem_prefix_mod b m r d0 N hN).trans (mem_prefix_mod b m r d0 N' hN').symm),
    kappa_eq_iff b φ S hb (N / m) (N' / m),
    kappa_eq_iff b φ S hb (N / (m * b)) (N' / (m * b)),
    Phi_div_member b φ m r d0 N hb hφ0 hm hr hd0 hN,
    Phi_div_member b φ m r d0 N' hb hφ0 hm hr hd0 hN',
    add_sub_add_right_eq_sub]

/-! ### 成员前缀与坏前缀 -/

/-- 每个 `λ ∈ U / K` 都有 `T'` 的成员前缀 `N`，使 `κ(N / (m b)) = λ`（纸面稿 §4.2 末尾）。 -/
lemma exists_member_prefix (b : ℕ) (φ : ℕ → G) (S : Set G) (m r d0 : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (x : ↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) (hx : x ∈ UK b φ S) :
    ∃ N, inTG b φ S (m * b) (b * r + d0) N ∧ kappa b φ S hb (N / (m * b)) = x := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨E, -, hE⟩ := exists_Phi_eq_lt b φ hb hφ0 (u : G) u.2
  have hrp : b * r + d0 < m * b := lt_mul_base b m r d0 hr hd0
  have hmul : 0 < m * b := Nat.mul_pos hm (by omega)
  have hmod : (b * r + d0 + m * b * E) % (m * b) = b * r + d0 := by
    rw [Nat.add_comm (b * r + d0), Nat.mul_add_mod, Nat.mod_eq_of_lt hrp]
  have hdiv : (b * r + d0 + m * b * E) / (m * b) = E := by
    rw [Nat.add_comm (b * r + d0), Nat.mul_add_div hmul, Nat.div_eq_of_lt hrp, add_zero]
  refine ⟨b * r + d0 + m * b * E, ⟨hmod, ?_⟩, ?_⟩
  · rw [hdiv, hE]
    exact hu.1
  · rw [hdiv]
    exact congrArg QuotientAddGroup.mk (Subtype.ext hE)

/-- 纸面稿 P2（§4.3）：`N % m = (b r + d0) % m` 时，存在 `N0 ∉ T'`（连 `% (m b)` 这一条都不满足）
使 `qT N0 = qT N`。取 `Y = A b + τ`，`Φ(Y) = Φ(N / m)`，`Y % b = τ ≠ ⌊(b r + d0) / m⌋`，
`N0 = m Y + s0`。 -/
lemma exists_bad_prefix (b : ℕ) (φ : ℕ → G) (S : Set G) (m r d0 N : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (hN : N % m = (b * r + d0) % m) :
    ∃ N0, ¬ N0 % (m * b) = b * r + d0 ∧ qT b φ S m r N0 = qT b φ S m r N := by
  obtain ⟨q, hq⟩ : ∃ q, q = (b * r + d0) / m := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (b * r + d0) % m := ⟨_, rfl⟩
  have hqb : q < b := hq ▸ div_lt_base b m r d0 hm hr hd0
  have hsm : s < m := hs ▸ Nat.mod_lt _ hm
  have hdd : b * r + d0 = m * q + s := by
    rw [hq, hs]
    exact (Nat.div_add_mod _ _).symm
  obtain ⟨τ, hτ, hτq⟩ : ∃ τ, τ < b ∧ τ ≠ q :=
    ⟨if q = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
  obtain ⟨A, hA⟩ := exists_pad b φ hb hφ0 1 τ (Phi b φ (N / m)) (by rwa [pow_one])
    (Phi_mem_Hgen b φ _ hb)
  have hYb : (A * b ^ 1 + τ) % b = τ := by
    rw [pow_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hτ]
  refine ⟨m * (A * b ^ 1 + τ) + s, ?_, ?_⟩
  · intro h
    rw [mod_mul_add m _ s b (by omega) hsm, hYb, hdd] at h
    exact hτq (Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h))
  · refine qT_eq_of_Phi_eq b φ S m r _ N hb hφ0 hm ?_ ?_
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsm, hN, hs]
    · rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hsm, add_zero]
      exact hA

/-! ### 定理 B -/

/-- 定理 B（multiplier law）。`U = ∅` 时 `tCnt = 0`，两边都是 1，故不需要 `U ≠ ∅` 假设。 -/
theorem sc_LG_mul_base (b : ℕ) (φ : ℕ → G) (S : Set G) (m r d0 : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (LG b φ S (m * b) (b * r + d0)) = sc (LG b φ S m r) + tCnt b φ S := by
  have hmul : 0 < m * b := Nat.mul_pos hm (by omega)
  have hrp : b * r + d0 < m * b := lt_mul_base b m r d0 hr hd0
  classical
  let B := Set.range (qT b φ S (m * b) (b * r + d0))
  let B0 := Set.range (qT b φ S m r)
  have : Finite B := (qT_finite_card b φ S (m * b) (b * r + d0) hb hφ0 hmul).1
  have : Finite B0 := (qT_finite_card b φ S m r hb hφ0 hm).1
  -- 每个 λ ∈ U/K 选一个成员前缀；每个 B0 的类选一个不属于 T' 的前缀
  have hmem : ∀ x : ↥(UK b φ S), ∃ N, inTG b φ S (m * b) (b * r + d0) N ∧
      kappa b φ S hb (N / (m * b)) = x.1 :=
    fun x => exists_member_prefix b φ S m r d0 hb hφ0 hm hr hd0 x.1 x.2
  have hbad : ∀ Q : B0, ∃ N, qT b φ S m r N = Q.1 ∧
      ¬ inTG b φ S (m * b) (b * r + d0) N := by
    rintro ⟨_, N0, rfl⟩
    by_cases h : inTG b φ S (m * b) (b * r + d0) N0
    · obtain ⟨N, hN, hq⟩ := exists_bad_prefix b φ S m r d0 N0 hb hφ0 hm hr hd0
        (mem_prefix_mod b m r d0 N0 h.1)
      exact ⟨N, hq, fun h' => hN h'.1⟩
    · exact ⟨N0, rfl, h⟩
  choose Nl hNl1 hNl2 using hmem
  choose nc hnc1 hnc2 using hbad
  obtain ⟨f, hf1, hf2⟩ : ∃ f : ↥(UK b φ S) ⊕ B0 → B,
      (∀ x, (f (Sum.inl x)).1 = qT b φ S (m * b) (b * r + d0) (Nl x)) ∧
      (∀ Q, (f (Sum.inr Q)).1 = qT b φ S (m * b) (b * r + d0) (nc Q)) :=
    ⟨Sum.elim (fun x => ⟨_, Nl x, rfl⟩) (fun Q => ⟨_, nc Q, rfl⟩), fun _ => rfl, fun _ => rfl⟩
  have hinj : Function.Injective f := by
    intro i j hij
    rcases i with x | Q <;> rcases j with x' | Q'
    · have heq : qT b φ S (m * b) (b * r + d0) (Nl x) =
          qT b φ S (m * b) (b * r + d0) (Nl x') := by
        rw [← hf1, ← hf1, hij]
      have h1 := ((qT_lift_iff b φ S m r d0 _ _ hm hr hd0).1 heq).1
      have h2 := (qT_eq_iff_mem b φ S m r d0 _ _ hb hφ0 hm hr hd0 (hNl1 x).1 (hNl1 x').1).1
        h1
      rw [hNl2 x, hNl2 x'] at h2
      exact congrArg Sum.inl (Subtype.ext h2)
    · have heq : qT b φ S (m * b) (b * r + d0) (Nl x) =
          qT b φ S (m * b) (b * r + d0) (nc Q') := by
        rw [← hf1, ← hf2, hij]
      have ht := ((qT_lift_iff b φ S m r d0 _ _ hm hr hd0).1 heq).2
      exact absurd (ht.mp (hNl1 x)) (hnc2 Q')
    · have heq : qT b φ S (m * b) (b * r + d0) (nc Q) =
          qT b φ S (m * b) (b * r + d0) (Nl x') := by
        rw [← hf1, ← hf2, hij]
      have ht := ((qT_lift_iff b φ S m r d0 _ _ hm hr hd0).1 heq).2
      exact absurd (ht.mpr (hNl1 x')) (hnc2 Q)
    · have heq : qT b φ S (m * b) (b * r + d0) (nc Q) =
          qT b φ S (m * b) (b * r + d0) (nc Q') := by
        rw [← hf2, ← hf2, hij]
      have h1 := ((qT_lift_iff b φ S m r d0 _ _ hm hr hd0).1 heq).1
      rw [hnc1 Q, hnc1 Q'] at h1
      exact congrArg Sum.inr (Subtype.ext h1)
  have hsurj : Function.Surjective f := by
    rintro ⟨_, N, rfl⟩
    by_cases hN : inTG b φ S (m * b) (b * r + d0) N
    · have hU : Phi b φ (N / (m * b)) ∈ Utar b φ S := ⟨hN.2, Phi_mem_Hgen b φ _ hb⟩
      refine ⟨Sum.inl ⟨kappa b φ S hb (N / (m * b)), kappa_mem_UK b φ S hb hU⟩,
        Subtype.ext ((hf1 _).trans ((qT_lift_iff b φ S m r d0 _ _ hm hr hd0).2 ⟨?_, ?_⟩))⟩
      · exact (qT_eq_iff_mem b φ S m r d0 _ _ hb hφ0 hm hr hd0 (hNl1 _).1 hN.1).2 (hNl2 _)
      · exact ⟨fun _ => hN, fun _ => hNl1 _⟩
    · refine ⟨Sum.inr ⟨qT b φ S m r N, N, rfl⟩,
        Subtype.ext ((hf2 _).trans ((qT_lift_iff b φ S m r d0 _ _ hm hr hd0).2 ⟨?_, ?_⟩))⟩
      · exact hnc1 _
      · exact ⟨fun h => absurd h (hnc2 _), fun h => absurd h hN⟩
  have hbij : Nat.card (↥(UK b φ S) ⊕ B0) = Nat.card B :=
    Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  rw [Nat.card_sum, card_UK_eq_tCnt] at hbij
  rw [sc_eq_card_qT b φ S (m * b) (b * r + d0) hb hmul hrp,
    sc_eq_card_qT b φ S m r hb hm hr]
  change Nat.card B = Nat.card B0 + tCnt b φ S
  omega

end GroupSC
