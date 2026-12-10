import Proofs.PPGen_Layers

/-!
# r25 genm 阶段 2A：计数（§3.4 改写清单，对应 r24 `PP_Count` 的 N1–N4）

- N1 每层标签数即定义（`genNBeta_eq_card_genLabels`）；
- N2 按层指标 `β : Fin (K1 m0 b)` 打包键 `genLayerKey` 的值域恰为各层标签集的 Σ 打包
  不交并（`gen_range_layerKey_eq`，参数替换 `q^s ↦ A1`、`k ↦ K1`、`k*q^s ↦ m0`）；
- N3 求和 `Nat.card (Set.range genLayerKey) = ∑ β ∈ range (K1 m0 b), genNBeta …`
  （`gen_card_range_layerKey_eq_sum`），即 `genGW` 的展开；
- N4 空语言：`XP = ∅ → LP = ∅ → sc = 1`（`sc_gen_empty_count`），对任意模数 `m` 成立。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.openClassical false

namespace PPSpec

open EJC28P12
open PermSC
open Classical

variable {σ : Type*}

section GenCount

/-- N1：每层标签数定义即得。 -/
theorem genNBeta_eq_card_genLabels [Finite σ] (b m0 β r : ℕ) (hb : 0 < b)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) :
    genNBeta b m0 β hb δ F r =
      (genLabels b m0 β (genWindow b m0 β hb) δ F r).card := rfl

/-- N2：按层依赖键 `genLayerKey` 的值域等于各层标签集的 Σ 打包不交并。
第一分量为层指标 `β = N % m0 % K1 : Fin (K1 m0 b)`，第二分量为第 `β` 层标签，
层内索引 `α = N % m0 / K1`、状态 `t = run b δ (N / m0) c0`。 -/
theorem gen_range_layerKey_eq [Finite σ]
    (b m0 r : ℕ)
    (hb0 : 0 < b) (hK : 0 < K1 m0 b) (hm0 : 0 < m0)
    (hm_eq : m0 = K1 m0 b * A1 m0 b)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hreach : Reachable b δ c0) :
    Set.range (genLayerKey b m0 r hb0 hK δ c0 F) =
      ↑((Finset.univ : Finset (Fin (K1 m0 b))).biUnion (fun β =>
        (genLabels b m0 β.val (genWindow b m0 β.val hb0) δ F r).image
          (fun l => (⟨β, l⟩ : Σ β' : Fin (K1 m0 b),
            (Fin ((genWindow b m0 β'.val hb0).U - (genWindow b m0 β'.val hb0).L) → σ) × Bool)))) := by
  apply Set.Subset.antisymm
  · -- 正向：每个键落入其层指标 β(N) 层；α(N) = N % m0 / K1 < A1
    rintro _ ⟨N, rfl⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨⟨N % m0 % K1 m0 b, Nat.mod_lt _ hK⟩, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_image]
    refine ⟨genLayerLabel b m0 (N % m0 % K1 m0 b) r
        (genWindow b m0 (N % m0 % K1 m0 b) hb0) δ F (N % m0 / K1 m0 b)
        (run b δ (N / m0) c0), ?_, rfl⟩
    · letI := Fintype.ofFinite σ
      unfold genLabels genLayerLabel
      rw [Finset.mem_image]
      refine ⟨(N % m0 / K1 m0 b, run b δ (N / m0) c0), ?_, rfl⟩
      exact Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.div_lt_of_lt_mul (by
          rw [← hm_eq]
          exact Nat.mod_lt N hm0)), Finset.mem_univ _⟩
  · -- 反向：取层标签 (α,t)，由 sigma 满射取 N 使 sigma N = (⟨α*K1+β, _⟩, t)
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hx
    obtain ⟨β, l, hl, rfl⟩ := hx
    unfold genLabels at hl
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true] at hl
    obtain ⟨⟨α, t⟩, hαmem, hlabel⟩ := hl
    have hα : α < A1 m0 b := Finset.mem_range.1 (Finset.mem_product.1 hαmem).1
    have hcbound : α * K1 m0 b + β.val < K1 m0 b * A1 m0 b := by
      have hβk : β.val < K1 m0 b := β.isLt
      have h1 : α * K1 m0 b + β.val < (α + 1) * K1 m0 b := by
        rw [add_mul, one_mul]
        omega
      have h2 : (α + 1) * K1 m0 b ≤ A1 m0 b * K1 m0 b := Nat.mul_le_mul_right _ hα
      have h3 : A1 m0 b * K1 m0 b = K1 m0 b * A1 m0 b := mul_comm _ _
      omega
    have hcbound' : α * K1 m0 b + β.val < m0 := by
      rw [← hm_eq] at hcbound
      exact hcbound
    obtain ⟨N, hN⟩ := sigma_surjective b m0 δ c0 hm0 hreach
      (⟨α * K1 m0 b + β.val, hcbound'⟩, t)
    refine ⟨N, ?_⟩
    have hNmod : N % m0 = α * K1 m0 b + β.val :=
      congrArg (fun z : Coord σ m0 => z.1.val) hN
    have hNrun : run b δ (N / m0) c0 = t := congrArg Prod.snd hN
    have hβN : N % m0 % K1 m0 b = β.val := by
      rw [hNmod, Nat.mul_comm α (K1 m0 b), Nat.mul_add_mod, Nat.mod_eq_of_lt β.isLt]
    have hαN : N % m0 / K1 m0 b = α := by
      rw [hNmod, Nat.mul_comm α (K1 m0 b), Nat.mul_add_div hK, Nat.div_eq_of_lt β.isLt, add_zero]
    have hfin : (⟨N % m0 % K1 m0 b, Nat.mod_lt _ hK⟩ : Fin (K1 m0 b)) = β := Fin.ext hβN
    subst hfin
    unfold genLayerKey
    congr 1
    simp only [genLayerLabel]
    rw [hαN, hNrun]
    exact hlabel

/-- N3：按层不交并求和。不同层 `β ≠ β'` 首分量不同故两两不交；
`Sigma.mk β` 单射保持基数；`Fin.sum_univ_eq_sum_range` 把
`∑ β : Fin (K1 m0 b)` 化为 `∑ β ∈ range (K1 m0 b)`，即 `genGW` 的求和展开。 -/
theorem gen_card_range_layerKey_eq_sum [Finite σ]
    (b m0 r : ℕ)
    (hb0 : 0 < b) (hK : 0 < K1 m0 b) (hm0 : 0 < m0)
    (hm_eq : m0 = K1 m0 b * A1 m0 b)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hreach : Reachable b δ c0) :
    Nat.card (Set.range (genLayerKey b m0 r hb0 hK δ c0 F)) =
      ∑ β ∈ Finset.range (K1 m0 b), genNBeta b m0 β hb0 δ F r := by
  have hdisj : ((Finset.univ : Finset (Fin (K1 m0 b))) : Set (Fin (K1 m0 b))).PairwiseDisjoint
      (fun β => (genLabels b m0 β.val (genWindow b m0 β.val hb0) δ F r).image
        (fun l => (⟨β, l⟩ : Σ β' : Fin (K1 m0 b),
          (Fin ((genWindow b m0 β'.val hb0).U - (genWindow b m0 β'.val hb0).L) → σ) × Bool))) := by
    intro β _ β' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro x hx hx'
    rw [Finset.mem_image] at hx hx'
    obtain ⟨l, -, rfl⟩ := hx
    obtain ⟨l', -, h2⟩ := hx'
    exact hne (congrArg Sigma.fst h2).symm
  have hinj : ∀ β : Fin (K1 m0 b), Function.Injective
      (fun l => (⟨β, l⟩ : Σ β' : Fin (K1 m0 b),
        (Fin ((genWindow b m0 β'.val hb0).U - (genWindow b m0 β'.val hb0).L) → σ) × Bool)) := by
    intro β x y hxy
    have h2 := (Sigma.mk.inj_iff.1 hxy).2
    exact eq_of_heq h2
  rw [gen_range_layerKey_eq b m0 r hb0 hK hm0 hm_eq δ c0 F hreach,
    Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj,
    ← Fin.sum_univ_eq_sum_range
      (fun j => genNBeta b m0 j hb0 δ F r) (K1 m0 b)]
  apply Finset.sum_congr rfl
  intro β _
  exact Finset.card_image_of_injective _ (hinj β)

/-- N4：空语言分支。`XP = ∅` 时 `LP = ∅`（对任意模数 `m`），每个左商都是 `∅`，`sc = 1`。 -/
theorem sc_gen_empty_count (b m r : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hF : XP b δ c0 F = ∅) :
    sc (LP b δ c0 F m r) = 1 := by
  have hLP : LP b δ c0 F m r = ∅ := by
    ext w
    simp only [LP, Set.mem_empty_iff_false, iff_false]
    rintro ⟨n, hn, -⟩
    simp [hF] at hn
  rw [hLP]
  unfold sc
  simp

end GenCount

#print axioms genNBeta_eq_card_genLabels
#print axioms gen_range_layerKey_eq
#print axioms gen_card_range_layerKey_eq_sum
#print axioms sc_gen_empty_count

end PPSpec
