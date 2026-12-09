import Proofs.GroupSC_Quot

/-!
# GroupSC 第一阶段：上界（t = 1）

对应纸面稿 §2.3、§2.4。左商族的分类器 `cls`：词前缀的值 `N` 要么落在某个短类 `α < z`
（最小的 `α` 使 `P N α`），要么落在键 `(N % k, Φ(N/k) + K)`，后者取值于
`Fin k × (H ⧸ K)`。`t = 1` 时 `U = a₀ + K`，所以短类之后的接受性与 `Φ(Y)` 无关
（`alpha_iff_t1`），分类器给出上界 `z + k * c`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

/-! ### 左商族 -/

/-- 任意语言 `L` 在前缀 `w` 处的左商。`sc L = Nat.card (Set.range (famOf L))` 是 `rfl`。 -/
def famOf {b : ℕ} (L : Set (List (Fin b))) (w : List (Fin b)) : Set (List (Fin b)) :=
  {v | w ++ v ∈ L}

lemma sc_eq_card_famOf {b : ℕ} (L : Set (List (Fin b))) :
    sc L = Nat.card (Set.range (famOf L)) := rfl

variable {G : Type*} [AddCommGroup G]

lemma mem_famOf_LG (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hr : r < k * b ^ z) (w v : List (Fin b)) :
    v ∈ famOf (LG b φ S (k * b ^ z) r) w ↔
      inTG b φ S (k * b ^ z) r (val b w * b ^ v.length + val b v) :=
  mem_append_iff b φ S (k * b ^ z) r (Nat.mul_pos hk (pow_pos (by omega) z)) hr w v

/-! ### `Φ` 在商群 `H ⧸ K` 里的类 -/

/-- `Φ(n)` 作为 `H` 的元素。 -/
def PhiH (b : ℕ) (φ : ℕ → G) (hb : 2 ≤ b) (n : ℕ) : ↥(Hgen b φ) :=
  ⟨Phi b φ n, Phi_mem_Hgen b φ n hb⟩

/-- `κ(n) = Φ(n) + K ∈ H ⧸ K`。 -/
def kappa (b : ℕ) (φ : ℕ → G) (S : Set G) (hb : 2 ≤ b) (n : ℕ) :
    ↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ) :=
  QuotientAddGroup.mk (PhiH b φ hb n)

lemma kappa_eq_iff (b : ℕ) (φ : ℕ → G) (S : Set G) (hb : 2 ≤ b) (n n' : ℕ) :
    kappa b φ S hb n = kappa b φ S hb n' ↔ Phi b φ n - Phi b φ n' ∈ Kstab b φ S := by
  unfold kappa
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have h : ((-PhiH b φ hb n + PhiH b φ hb n' : ↥(Hgen b φ)) : G) =
      -(Phi b φ n - Phi b φ n') := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, PhiH]
    abel
  rw [h, neg_mem_iff]

/-! ### `t = 1`：短类之后的接受性只看固定代表 -/

/-- `t = 1` 时 `U = a₀ + K` 的成员刻画。 -/
lemma mem_Utar_iff_t1 (b : ℕ) (φ : ℕ → G) (S : Set G) (a₀ : G)
    (hU : Utar b φ S = a₀ +ᵥ (Kstab b φ S : Set G)) (x : G) :
    x ∈ Utar b φ S ↔ x - a₀ ∈ Kstab b φ S := by
  rw [hU, Set.mem_vadd_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [vadd_eq_add, add_sub_cancel_left, SetLike.mem_coe] using hy
  · intro hx
    exact ⟨x - a₀, hx, by simp only [vadd_eq_add]; abel⟩

/-- 纸面稿 (2.5) 在 `t = 1` 时的形式：`P n α` 之后，长度 `l ≥ α` 的后缀的接受性
由固定代表 `a₀` 决定，与 `n` 无关。 -/
lemma alpha_iff_t1 (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r n α l e : ℕ) (a₀ : G)
    (hU : Utar b φ S = a₀ +ᵥ (Kstab b φ S : Set G)) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hk : 0 < k) (hr : r < k * b ^ z) (hαz : α ≤ z) (hαl : α ≤ l)
    (he : e < b ^ l) (hP : P b φ S k z r n α) :
    inTG b φ S (k * b ^ z) r (n * b ^ l + e) ↔
      ((r / b ^ α) * b ^ l + e) % (k * b ^ z) = r ∧
      a₀ + Phi b φ (((r / b ^ α) * b ^ l + e) / (k * b ^ z)) ∈ Utar b φ S := by
  rw [alpha_iff b φ S k z r n α l e hb hφ0 hk hr hαz hαl he hP]
  refine and_congr_right fun _ => ?_
  have hY : Phi b φ (Yq b k z r n α) - a₀ ∈ Kstab b φ S :=
    (mem_Utar_iff_t1 b φ S a₀ hU _).1 (Phi_Yq_mem b φ S k z r n α hb hP)
  exact mem_U_congr b φ S hY

/-! ### 分类器 -/

open Classical in
/-- 前缀值的类：使 `P` 成立的最小 `α < z`，否则取键 `(N % k, Φ(N/k) + K)`。 -/
noncomputable def cls (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (N : ℕ) :
    Fin z ⊕ (Fin k × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ))) :=
  if h : ∃ α, α < z ∧ P b φ S k z r N α then Sum.inl ⟨Nat.find h, (Nat.find_spec h).1⟩
  else Sum.inr (⟨N % k, Nat.mod_lt _ hk⟩, kappa b φ S hb (N / k))

/-- 同类的两个前缀对任意后缀的接受性相同（`t = 1`，`U = a₀ + K`）。 -/
lemma inT_eq_of_cls (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ) (a₀ : G)
    (hU : Utar b φ S = a₀ +ᵥ (Kstab b φ S : Set G)) (hb : 2 ≤ b) (hφ0 : φ 0 = 0)
    (hk : 0 < k) (hr : r < k * b ^ z) (N N' : ℕ)
    (hcls : cls b φ S k z r hb hk N = cls b φ S k z r hb hk N') (l e : ℕ) (he : e < b ^ l) :
    inTG b φ S (k * b ^ z) r (N * b ^ l + e) ↔ inTG b φ S (k * b ^ z) r (N' * b ^ l + e) := by
  classical
  unfold cls at hcls
  split_ifs at hcls with h h'
  · have hfind : Nat.find h = Nat.find h' := by
      have := Sum.inl.inj hcls
      exact congrArg Fin.val this
    have hPα := (Nat.find_spec h).2
    have hPα' := (Nat.find_spec h').2
    rw [← hfind] at hPα'
    have hαz := (Nat.find_spec h).1
    by_cases hl : Nat.find h ≤ l
    · rw [alpha_iff_t1 b φ S k z r N _ l e a₀ hU hb hφ0 hk hr hαz.le hl he hPα,
        alpha_iff_t1 b φ S k z r N' _ l e a₀ hU hb hφ0 hk hr hαz.le hl he hPα']
    · push Not at hl
      constructor
      · intro hT
        exact absurd (Nat.find_min' h ⟨by omega, short_P b φ S k z r N l e (by omega) he hT⟩)
          (by omega)
      · intro hT
        exact absurd (Nat.find_min' h' ⟨by omega, short_P b φ S k z r N' l e (by omega) he hT⟩)
          (by omega)
  · have hpair := Sum.inr.inj hcls
    have h1 : N % k = N' % k := congrArg (fun p => (p.1 : ℕ)) hpair
    have h2 : kappa b φ S hb (N / k) = kappa b φ S hb (N' / k) := congrArg Prod.snd hpair
    by_cases hl : z ≤ l
    · exact long_congr b φ S k z r N N' l e hb hφ0 hk hl he h1
        ((kappa_eq_iff b φ S hb _ _).1 h2)
    · push Not at hl
      constructor
      · intro hT; exact absurd ⟨l, hl, short_P b φ S k z r N l e hl.le he hT⟩ h
      · intro hT; exact absurd ⟨l, hl, short_P b φ S k z r N' l e hl.le he hT⟩
          ‹¬∃ α, α < z ∧ P b φ S k z r N' α›

/-! ### 上界 -/

section Upper

variable [Finite G]

/-- 上界：左商族有限，且基数 `≤ z + k * c`（`t = 1`）。 -/
lemma famG_upper (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hk : 0 < k) (hr : r < k * b ^ z) (ht : tCnt b φ S = 1) :
    Finite (Set.range (famOf (LG b φ S (k * b ^ z) r))) ∧
      Nat.card (Set.range (famOf (LG b φ S (k * b ^ z) r))) ≤ z + k * cIdx b φ S := by
  obtain ⟨a₀, hU⟩ := (tCnt_eq_one_iff b φ S).1 ht
  let f : Set.range (famOf (LG b φ S (k * b ^ z) r)) →
      Fin z ⊕ (Fin k × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ))) :=
    fun T => cls b φ S k z r hb hk (val b (Classical.choose T.2))
  have hf : Function.Injective f := by
    intro T T' hTT
    apply Subtype.ext
    have hS : famOf (LG b φ S (k * b ^ z) r) (Classical.choose T.2) = T.1 :=
      Classical.choose_spec T.2
    have hS' : famOf (LG b φ S (k * b ^ z) r) (Classical.choose T'.2) = T'.1 :=
      Classical.choose_spec T'.2
    rw [← hS, ← hS']
    ext v
    rw [mem_famOf_LG b φ S k z r hb hk hr, mem_famOf_LG b φ S k z r hb hk hr]
    exact inT_eq_of_cls b φ S k z r a₀ hU hb hφ0 hk hr _ _ hTT _ _ (val_lt_base_pow_length hb v)
  refine ⟨Finite.of_injective f hf, ?_⟩
  have h := Nat.card_le_card_of_injective f hf
  have hc : cIdx b φ S =
      Nat.card (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) := rfl
  rw [hc]
  simpa [Nat.card_sum, Nat.card_prod] using h

end Upper

end GroupSC
