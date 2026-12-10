import Proofs.PP_Layers

/-!
# r24 pp 阶段 D：计数 N1–N4（标签到商、按层不交并计数、空语言）

`labels`、`nBeta` 与 `layerKey`/`layerLabel` 按冻结稿/阶段 C 定义（全部复用）：
- N1 每层标签数即定义（`nBeta_eq_card_labels`）；
- N2 按层指标 `β : Fin k` 打包键 `layerKey` 的值域恰为各层标签集的 Σ 打包不交并
  （`range_layerKey_eq`）：正向由 `N % m = (N % m / k) * k + (N % m % k)` 落层，
  反向由 `sigma` 满射（`sigma_surjective`，需 `Reachable`）取 `N`；
- N3 求和 `Nat.card (Set.range layerKey) = ∑ β ∈ range k, nBeta …`
  （`card_range_layerKey_eq_sum`）：`card_biUnion` + `card_image_of_injective` +
  `Fin.sum_univ_eq_sum_range`；
- N4 空语言：`XP = ∅ → LP = ∅ → sc = 1`（`sc_LP_empty_count`）。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.openClassical false

namespace PPSpec

open EJC28P12
open PermSC
open Classical

variable {σ : Type*}

/-- 一层的全部标签（冻结稿逐字照搬）。 -/
noncomputable def labels [Finite σ] (b q p s k β : ℕ) (W : Window b (k * q ^ s) β)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) (r : ℕ) :
    Finset ((Fin (W.U - W.L) → σ) × Bool) := by
  classical
  letI := Fintype.ofFinite σ
  exact ((Finset.range (q ^ s)).product Finset.univ).image
    (fun z : ℕ × σ => (psi b q p s k β W z.1 δ z.2,
      acceptBit k r β z.1 F z.2))

/-- 第 `β` 层的标签数（冻结稿逐字照搬，不含未使用的 `c0` 参数）。 -/
noncomputable def nBeta [Finite σ] (b q p s k β : ℕ) (hb : 0 < b)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) (r : ℕ) : ℕ :=
  (labels b q p s k β (window b q s k β hb) δ F r).card

section Count

/-- N1：每层标签数定义即得。 -/
theorem nBeta_eq_card_labels [Finite σ] (b q p s k β r : ℕ) (hb : 0 < b)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) :
    nBeta b q p s k β hb δ F r =
      (labels b q p s k β (window b q s k β hb) δ F r).card := rfl

/-- N2：按层依赖键 `layerKey` 的值域等于各层标签集的 Σ 打包不交并。
第一分量为层指标 `β = N % m % k : Fin k`（`m = k * q^s`），第二分量为第 `β` 层标签，
层内索引 `α = N % m / k`、状态 `t = run b δ (N / m) c0`。 -/
theorem range_layerKey_eq [Finite σ]
    (b q p s k r : ℕ)
    (hb0 : 0 < b) (hk : 0 < k) (hm : 0 < k * q ^ s)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hreach : Reachable b δ c0) :
    Set.range (layerKey b q p s k r hb0 hk δ c0 F) =
      ↑((Finset.univ : Finset (Fin k)).biUnion (fun β =>
        (labels b q p s k β.val (window b q s k β.val hb0) δ F r).image
          (fun l => (⟨β, l⟩ : Σ β' : Fin k,
            (Fin ((window b q s k β'.val hb0).U - (window b q s k β'.val hb0).L) → σ) × Bool)))) := by
  apply Set.Subset.antisymm
  · -- 正向：每个键落入其层指标 β(N) 层；α(N) = N % m / k < q^s
    rintro _ ⟨N, rfl⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨⟨N % (k * q ^ s) % k, Nat.mod_lt _ hk⟩, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_image]
    refine ⟨layerLabel b q p s k (N % (k * q ^ s) % k) r
        (window b q s k (N % (k * q ^ s) % k) hb0) δ F (N % (k * q ^ s) / k)
        (run b δ (N / (k * q ^ s)) c0), ?_, ?_⟩
    · letI := Fintype.ofFinite σ
      unfold labels layerLabel
      rw [Finset.mem_image]
      refine ⟨(N % (k * q ^ s) / k, run b δ (N / (k * q ^ s)) c0), ?_, rfl⟩
      exact Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.div_lt_of_lt_mul (Nat.mod_lt N hm)), Finset.mem_univ _⟩
    · rfl
  · -- 反向：取层标签 (α,t)，由 sigma 满射取 N 使 sigma N = (⟨α*k+β, _⟩, t)
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hx
    obtain ⟨β, l, hl, rfl⟩ := hx
    unfold labels at hl
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true] at hl
    obtain ⟨⟨α, t⟩, hαmem, hlabel⟩ := hl
    have hα : α < q ^ s := Finset.mem_range.1 (Finset.mem_product.1 hαmem).1
    have hcbound : α * k + β.val < k * q ^ s := by
      have hβk : β.val < k := β.isLt
      have h1 : α * k + β.val < (α + 1) * k := by
        rw [add_mul, one_mul]
        omega
      have h2 : (α + 1) * k ≤ q ^ s * k := Nat.mul_le_mul_right k hα
      have h3 : q ^ s * k = k * q ^ s := mul_comm _ _
      omega
    obtain ⟨N, hN⟩ := sigma_surjective b (k * q ^ s) δ c0 hm hreach
      (⟨α * k + β.val, hcbound⟩, t)
    refine ⟨N, ?_⟩
    have hNmod : N % (k * q ^ s) = α * k + β.val :=
      congrArg (fun z : Coord σ (k * q ^ s) => z.1.val) hN
    have hNrun : run b δ (N / (k * q ^ s)) c0 = t := congrArg Prod.snd hN
    have hβN : N % (k * q ^ s) % k = β.val := by
      rw [hNmod, Nat.mul_comm α k, Nat.mul_add_mod, Nat.mod_eq_of_lt β.isLt]
    have hαN : N % (k * q ^ s) / k = α := by
      rw [hNmod, Nat.mul_comm α k, Nat.mul_add_div hk, Nat.div_eq_of_lt β.isLt, add_zero]
    have hfin : (⟨N % (k * q ^ s) % k, Nat.mod_lt _ hk⟩ : Fin k) = β := Fin.ext hβN
    subst hfin
    unfold layerKey
    congr 1
    simp only [layerLabel]
    rw [hαN, hNrun]
    exact hlabel

/-- N3：按层不交并求和。不同层 `β ≠ β'` 首分量不同故两两不交；
`Sigma.mk β` 单射保持基数；`Fin.sum_univ_eq_sum_range` 把 `∑ β : Fin k` 化为 `∑ β ∈ range k`。 -/
theorem card_range_layerKey_eq_sum [Finite σ]
    (b q p s k r : ℕ)
    (hb0 : 0 < b) (hk : 0 < k) (hm : 0 < k * q ^ s)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hreach : Reachable b δ c0) :
    Nat.card (Set.range (layerKey b q p s k r hb0 hk δ c0 F)) =
      ∑ β ∈ Finset.range k, nBeta b q p s k β hb0 δ F r := by
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun β => (labels b q p s k β.val (window b q s k β.val hb0) δ F r).image
        (fun l => (⟨β, l⟩ : Σ β' : Fin k,
          (Fin ((window b q s k β'.val hb0).U - (window b q s k β'.val hb0).L) → σ) × Bool))) := by
    intro β _ β' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro x hx hx'
    rw [Finset.mem_image] at hx hx'
    obtain ⟨l, -, rfl⟩ := hx
    obtain ⟨l', -, h2⟩ := hx'
    exact hne (congrArg Sigma.fst h2).symm
  have hinj : ∀ β : Fin k, Function.Injective
      (fun l => (⟨β, l⟩ : Σ β' : Fin k,
        (Fin ((window b q s k β'.val hb0).U - (window b q s k β'.val hb0).L) → σ) × Bool)) := by
    intro β x y hxy
    have h2 := (Sigma.mk.inj_iff.1 hxy).2
    exact eq_of_heq h2
  rw [range_layerKey_eq b q p s k r hb0 hk hm δ c0 F hreach,
    Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj,
    ← Fin.sum_univ_eq_sum_range
      (fun j => nBeta b q p s k j hb0 δ F r) k]
  apply Finset.sum_congr rfl
  intro β _
  exact Finset.card_image_of_injective _ (hinj β)

/-- N4：空语言分支。`XP = ∅` 时 `LP = ∅`（对一切模数），每个左商都是 `∅`，`sc = 1`。 -/
theorem sc_LP_empty_count (b k s r : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hF : XP b δ c0 F = ∅) :
    sc (LP b δ c0 F (k * b ^ s) r) = 1 := by
  have hLP : LP b δ c0 F (k * b ^ s) r = ∅ := by
    ext w
    simp only [LP, Set.mem_empty_iff_false, iff_false]
    rintro ⟨n, hn, -⟩
    simp [hF] at hn
  rw [hLP]
  unfold sc
  simp

end Count

end PPSpec
