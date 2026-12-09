import Proofs.GroupSC_Upper

/-!
# GroupSC 第二阶段：左商族 `qT`（纸面稿 §4.1 与引理 6）

对应纸面稿 §4 开头的引理 6 与 §4.1 的精确商恒等式。把已发表 `EJC_28_3_P12_Long_M2` 里的
`inT_shift`、`qT`、`qT_nil`、`mem_qT_snoc`、`qT_mem_cases`、`qT_lift_iff`、
`qT_range_eq_fam`、`sc_eq_card_qT`
从 `chi … % M = R` 改成 `inTG`（`Φ(⌊N/m⌋) ∈ S`）。

新增（一般 `t` 必需）：
* `inT_prefix`：前缀 `N` 之后接长度 `l`、值 `e` 的后缀，接受性只由 `N % m` 与 `Φ(N/m)` 决定。
* `qT_congr`（引理 6）：`N ≡ N' (mod m)` 且 `Φ(N/m) - Φ(N'/m) ∈ K` 时 `qT N = qT N'`。
* `qT_finite_card`：左商族有限，基数 `≤ m * c`（旧版靠 `fam_finite_card`，这里自己给 `(N % m, κ(N/m))` 的单射）。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

/-! ### 精确商恒等式 -/

lemma shift_mod (b m q s d0 : ℕ) (_hm : 0 < m) (hs : s < m) (hd0 : d0 < b) :
    (b * (m * q + s) + d0) % (m * b) = b * s + d0 := by
  have hlt : b * s + d0 < m * b := by
    nlinarith [Nat.mul_le_mul_left b (show s + 1 ≤ m by omega)]
  rw [show b * (m * q + s) + d0 = m * b * q + (b * s + d0) by ring,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma shift_div (b m q s d0 : ℕ) (hm : 0 < m) (hs : s < m) (hd0 : d0 < b) :
    (b * (m * q + s) + d0) / (m * b) = q := by
  have hlt : b * s + d0 < m * b := by
    nlinarith [Nat.mul_le_mul_left b (show s + 1 ≤ m by omega)]
  rw [show b * (m * q + s) + d0 = m * b * q + (b * s + d0) by ring,
    Nat.mul_add_div (Nat.mul_pos hm (by omega)), Nat.div_eq_of_lt hlt, add_zero]

/-- 乘底律的集合层核心：接尾数字与乘底、余数同步提升等价（纸面稿 (4.1) 的算术部分）。 -/
lemma inT_shift (b : ℕ) (φ : ℕ → G) (S : Set G) (m r d0 u : ℕ)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    inTG b φ S (m * b) (b * r + d0) (b * u + d0) ↔ inTG b φ S m r u := by
  unfold inTG
  have hu : u = m * (u / m) + u % m := (Nat.div_add_mod u m).symm
  have hb : 0 < b := by omega
  constructor
  · rintro ⟨hres, hchi⟩
    have hval : b * u + d0 = b * (m * (u / m) + u % m) + d0 :=
      congrArg (fun z : ℕ => b * z + d0) hu
    rw [hval, shift_mod b m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hres
    rw [hval, shift_div b m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hchi
    have hs : u % m = r := Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel hres)
    exact ⟨hs, hchi⟩
  · rintro ⟨hres, hchi⟩
    have hurew : u = m * (u / m) + r := by omega
    constructor
    · rw [hurew, shift_mod b m (u / m) r d0 hm hr hd0]
    · rw [hurew, shift_div b m (u / m) r d0 hm hr hd0]
      exact hchi

/-! ### 左商族 -/

/-- 以前缀值 `N` 参数化的左商；空词对应 `N` 本身。 -/
def qT (b : ℕ) (φ : ℕ → G) (S : Set G) (m r N : ℕ) : Set (List (Fin b)) :=
  {w | inTG b φ S m r (N * b ^ w.length + val b w)}

lemma qT_nil (b : ℕ) (φ : ℕ → G) (S : Set G) (m r N : ℕ) :
    ([] : List (Fin b)) ∈ qT b φ S m r N ↔ inTG b φ S m r N := by
  change inTG b φ S m r (N * b ^ ([] : List (Fin b)).length + val b []) ↔ _
  simp [val]

lemma mem_qT_snoc (b : ℕ) (φ : ℕ → G) (S : Set G) (m r d0 N : ℕ) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) (v : List (Fin b)) :
    v ++ [⟨d0, hd0⟩] ∈ qT b φ S (m * b) (b * r + d0) N ↔
      v ∈ qT b φ S m r N := by
  change inTG b φ S (m * b) (b * r + d0)
      (N * b ^ (v ++ [(⟨d0, hd0⟩ : Fin b)]).length +
        val b (v ++ [(⟨d0, hd0⟩ : Fin b)])) ↔
    inTG b φ S m r (N * b ^ v.length + val b v)
  rw [List.length_append, List.length_singleton, val_append_singleton, pow_succ]
  rw [show N * (b ^ v.length * b) + (val b v * b + (⟨d0, hd0⟩ : Fin b).val) =
      b * (N * b ^ v.length + val b v) + d0 by simp; ring]
  exact inT_shift b φ S m r d0 (N * b ^ v.length + val b v) hm hr hd0

lemma exists_append_singleton {α : Type*} (w : List α) (hw : w ≠ []) :
    ∃ v d, w = v ++ [d] := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases hnil : w = []
    · subst w
      exact ⟨[], a, by simp⟩
    · obtain ⟨v, d, hvd⟩ := ih hnil
      exact ⟨a :: v, d, by simp [hvd]⟩

/-- 纸面稿 (4.2)：`Q'_N` 是（`N ∈ T'` 时的）空词与 `{v[d₀] : v ∈ Q_N}` 的不交并。 -/
lemma qT_mem_cases (b : ℕ) (φ : ℕ → G) (S : Set G) (m r d0 N : ℕ) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) (w : List (Fin b)) :
    w ∈ qT b φ S (m * b) (b * r + d0) N ↔
      (w = [] ∧ inTG b φ S (m * b) (b * r + d0) N) ∨
        ∃ v, w = v ++ [⟨d0, hd0⟩] ∧ v ∈ qT b φ S m r N := by
  constructor
  · intro hw
    by_cases hnil : w = []
    · subst w
      refine Or.inl ⟨rfl, ?_⟩
      exact (qT_nil b φ S (m * b) (b * r + d0) N).1 hw
    · obtain ⟨v, d, rfl⟩ := exists_append_singleton w hnil
      have hmod : (N * b ^ (v ++ [d]).length + val b (v ++ [d])) % (m * b) =
          b * r + d0 := hw.1
      have hlast : d.val = d0 := by
        have hdvd : b ∣ m * b := ⟨m, by ring⟩
        have h := Nat.mod_mod_of_dvd (N * b ^ (v ++ [d]).length + val b (v ++ [d])) hdvd
        rw [hmod] at h
        have hshape : (N * b ^ (v ++ [d]).length + val b (v ++ [d])) % b = d.val := by
          rw [List.length_append, List.length_singleton, val_append_singleton, pow_succ,
            show N * (b ^ v.length * b) + (val b v * b + d.val) =
              b * (N * b ^ v.length + val b v) + d.val by ring]
          rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
        rw [hshape] at h
        simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hd0, eq_comm] using h
      have hdEq : d = ⟨d0, hd0⟩ := Fin.ext hlast
      subst d
      apply Or.inr
      refine ⟨v, rfl, ?_⟩
      exact (mem_qT_snoc b φ S m r d0 N hm hr hd0 v).1 hw
  · rintro (⟨rfl, hN⟩ | ⟨v, rfl, hv⟩)
    · exact (qT_nil b φ S (m * b) (b * r + d0) N).2 hN
    · exact (mem_qT_snoc b φ S m r d0 N hm hr hd0 v).2 hv

lemma qT_lift_iff (b : ℕ) (φ : ℕ → G) (S : Set G) (m r d0 N N' : ℕ) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) :
    qT b φ S (m * b) (b * r + d0) N = qT b φ S (m * b) (b * r + d0) N' ↔
      qT b φ S m r N = qT b φ S m r N' ∧
        (inTG b φ S (m * b) (b * r + d0) N ↔
          inTG b φ S (m * b) (b * r + d0) N') := by
  constructor
  · intro h
    have hempty := eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => [] ∈ S) h)
    have ht : inTG b φ S (m * b) (b * r + d0) N ↔
        inTG b φ S (m * b) (b * r + d0) N' := by
      rw [← qT_nil b φ S (m * b) (b * r + d0) N,
        ← qT_nil b φ S (m * b) (b * r + d0) N']
      exact hempty
    refine ⟨?_, ht⟩
    ext v
    have hsnoc := eq_iff_iff.mp (congrArg
      (fun S : Set (List (Fin b)) => v ++ [⟨d0, hd0⟩] ∈ S) h)
    rw [mem_qT_snoc b φ S m r d0 N hm hr hd0,
      mem_qT_snoc b φ S m r d0 N' hm hr hd0] at hsnoc
    exact hsnoc
  · rintro ⟨hq, ht⟩
    ext w
    rw [qT_mem_cases b φ S m r d0 N hm hr hd0,
      qT_mem_cases b φ S m r d0 N' hm hr hd0, ht]
    have hqv : ∀ v, v ∈ qT b φ S m r N ↔ v ∈ qT b φ S m r N' :=
      fun v => eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => v ∈ S) hq)
    constructor
    · rintro (h | ⟨v, rfl, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, rfl, (hqv v).1 hv⟩
    · rintro (h | ⟨v, rfl, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, rfl, (hqv v).2 hv⟩

/-- `qT` 的值域就是语言 `LG` 的左商族。 -/
lemma qT_range_eq_fam (b : ℕ) (φ : ℕ → G) (S : Set G) (m r : ℕ) (hb : 2 ≤ b) (hm : 0 < m)
    (hr : r < m) :
    Set.range (qT b φ S m r) = Set.range (famOf (LG b φ S m r)) := by
  ext T
  constructor
  · rintro ⟨N, rfl⟩
    refine ⟨wordOfNat hb N, ?_⟩
    ext w
    rw [show w ∈ famOf (LG b φ S m r) (wordOfNat hb N) ↔
      inTG b φ S m r (val b (wordOfNat hb N) * b ^ w.length + val b w) from
        mem_append_iff b φ S m r hm hr _ _, val_wordOfNat]
    rfl
  · rintro ⟨w, rfl⟩
    refine ⟨val b w, ?_⟩
    ext v
    rw [show v ∈ famOf (LG b φ S m r) w ↔
      inTG b φ S m r (val b w * b ^ v.length + val b v) from
        mem_append_iff b φ S m r hm hr _ _]
    rfl

lemma sc_eq_card_qT (b : ℕ) (φ : ℕ → G) (S : Set G) (m r : ℕ) (hb : 2 ≤ b) (hm : 0 < m)
    (hr : r < m) :
    sc (LG b φ S m r) = Nat.card (Set.range (qT b φ S m r)) := by
  rw [sc_eq_card_famOf, qT_range_eq_fam b φ S m r hb hm hr]

/-! ### 引理 6：商只依赖模 `m` 与模 `K` 的数据 -/

/-- 前缀 `N` 之后接长度 `l`、值 `e < b^l` 的后缀：接受性只由 `N % m` 与 `Φ(N / m)` 决定
（纸面稿引理 6 证明的 `D = c b^ℓ + e = m q + d` 一步，右端写成 `∈ Utar`）。 -/
lemma inT_prefix (b : ℕ) (φ : ℕ → G) (S : Set G) (m r N l e : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hm : 0 < m) (he : e < b ^ l) :
    inTG b φ S m r (N * b ^ l + e) ↔
      ((N % m) * b ^ l + e) % m = r ∧
      Phi b φ (N / m) + Phi b φ (((N % m) * b ^ l + e) / m) ∈ Utar b φ S := by
  have hc : N % m < m := Nat.mod_lt _ hm
  have hD : (N % m) * b ^ l + e < m * b ^ l := by
    have h1 : (N % m + 1) * b ^ l ≤ m * b ^ l := Nat.mul_le_mul_right _ hc
    have h2 : (N % m + 1) * b ^ l = N % m * b ^ l + b ^ l := by ring
    omega
  have hN : N * b ^ l + e = m * (N / m * b ^ l) + ((N % m) * b ^ l + e) := by
    have h0 : N * b ^ l = (m * (N / m) + N % m) * b ^ l := by rw [Nat.div_add_mod N m]
    rw [h0]; ring
  rw [hN, inT_split b φ S m r (N / m) l _ hb hφ0 hm hD]
  exact and_congr_right fun _ => (mem_Utar_iff_of_mem_Hgen b φ S
    ((Hgen b φ).add_mem (Phi_mem_Hgen b φ _ hb) (Phi_mem_Hgen b φ _ hb))).symm

/-- 纸面稿引理 6：`N ≡ N' (mod m)` 且 `Φ(⌊N/m⌋) - Φ(⌊N'/m⌋) ∈ K` 时 `Q_N = Q_{N'}`。 -/
lemma qT_congr (b : ℕ) (φ : ℕ → G) (S : Set G) (m r N N' : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hm : 0 < m) (h1 : N % m = N' % m)
    (h2 : Phi b φ (N / m) - Phi b φ (N' / m) ∈ Kstab b φ S) :
    qT b φ S m r N = qT b φ S m r N' := by
  ext w
  change inTG b φ S m r (N * b ^ w.length + val b w) ↔
    inTG b φ S m r (N' * b ^ w.length + val b w)
  have he := val_lt_base_pow_length hb w
  rw [inT_prefix b φ S m r N w.length (val b w) hb hφ0 hm he,
    inT_prefix b φ S m r N' w.length (val b w) hb hφ0 hm he, h1]
  exact and_congr_right fun _ => mem_U_congr b φ S h2

/-- 引理 6 的 `Φ` 相等形式（纸面稿 §4.3 的 `Φ(Y) = Φ(N/m)` 直接用）。 -/
lemma qT_eq_of_Phi_eq (b : ℕ) (φ : ℕ → G) (S : Set G) (m r N N' : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hm : 0 < m) (h1 : N % m = N' % m)
    (h2 : Phi b φ (N / m) = Phi b φ (N' / m)) :
    qT b φ S m r N = qT b φ S m r N' :=
  qT_congr b φ S m r N N' hb hφ0 hm h1 (by rw [h2, sub_self]; exact (Kstab b φ S).zero_mem)

/-! ### 有限性 -/

section Finite

variable [Finite G]

/-- 左商族有限，基数 `≤ m * c`：单射到 `Fin m × (H ⧸ K)`，键为 `(N % m, κ(N / m))`。 -/
lemma qT_finite_card (b : ℕ) (φ : ℕ → G) (S : Set G) (m r : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hm : 0 < m) :
    Finite (Set.range (qT b φ S m r)) ∧
      Nat.card (Set.range (qT b φ S m r)) ≤ m * cIdx b φ S := by
  classical
  let f : Set.range (qT b φ S m r) →
      Fin m × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) :=
    fun T => (⟨Classical.choose T.2 % m, Nat.mod_lt _ hm⟩,
      kappa b φ S hb (Classical.choose T.2 / m))
  have hf : Function.Injective f := by
    intro T T' hTT
    apply Subtype.ext
    have hS : qT b φ S m r (Classical.choose T.2) = T.1 := Classical.choose_spec T.2
    have hS' : qT b φ S m r (Classical.choose T'.2) = T'.1 := Classical.choose_spec T'.2
    rw [← hS, ← hS']
    have h1 : Classical.choose T.2 % m = Classical.choose T'.2 % m :=
      congrArg (fun p => (p.1 : ℕ)) hTT
    have h2 := (kappa_eq_iff b φ S hb _ _).1 (congrArg Prod.snd hTT)
    exact qT_congr b φ S m r _ _ hb hφ0 hm h1 h2
  refine ⟨Finite.of_injective f hf, ?_⟩
  have h := Nat.card_le_card_of_injective f hf
  have hc : cIdx b φ S =
      Nat.card (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) := rfl
  rw [hc]
  simpa [Nat.card_prod] using h

end Finite

end GroupSC
