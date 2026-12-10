import Proofs.PPGenStar_Layers
import Proofs.PPGen_Main

/-!
# r26 genstar 阶段 4：计数与主定理（纸面 §9 `prop:genB` (ii)）

- `genStarLabels`：第 `β*` 层的标签集 `{(Ψ*, a0, (S_ℓ)) : α* < B_b(m0), t ∈ σ}`；
- `genStarGW b m0 … r0 = ∑_{β* < K0} #标签`（纸面 (ii) 右端，不含 `z acc(X)`）；
- `genstar_range_key_eq`、`genstar_card_range_key_eq_sum`：键值域按层不交并与求和；
- `sc_genstar_window`：`X ≠ ∅` 时 `sc(m0 X + r0) = genStarGW`，对一切 `b ≥ 2`、`m0 ≥ 1`、
  `r0 < m0`（不需 `B_b(m0) ∣ b`，也不需 `b ∤ m0`）；
- `sc_genstar_window_mul`：`m = (m / b^t) b^t` 时 `sc(mX + r) = genStarGW(m / b^t, r / b^t) + t acc(X)`；
- 空语言分支即 r25 的 `sc_gen_empty`（对任意 `m` 给出 `1`），此处以 `sc_genstar_empty` 重述。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.openClassical false

namespace PPSpec

open EJC28P12
open PermSC
open Classical

variable {σ : Type*}

section GenStarCount

/-- 第 `β*` 层的全部标签：枚举 `α* < B_b(m0)` 与 `t ∈ σ`。 -/
noncomputable def genStarLabels [Finite σ] (b m0 r β : ℕ) (hb : 0 < b)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) : Finset (GenStarLabelTy σ b m0 β hb) := by
  classical
  letI := Fintype.ofFinite σ
  exact ((Finset.range (genB b m0)).product Finset.univ).image
    (fun z : ℕ × σ => genStarLabel b m0 r β hb δ F z.1 z.2)

/-- 第 `β*` 层的标签数。 -/
noncomputable def genStarNBeta [Finite σ] (b m0 r β : ℕ) (hb : 0 < b)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) : ℕ :=
  (genStarLabels b m0 r β hb δ F).card

/-- 纸面 `prop:genB` (ii) 的右端（不含 `z acc(X)`）：`∑_{β* < K0} #标签`。 -/
noncomputable def genStarGW [Finite σ] (b m0 : ℕ) (hb : 0 < b)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) (r0 : ℕ) : ℕ :=
  ∑ β ∈ Finset.range (genK0 b m0), genStarNBeta b m0 r0 β hb δ F

/-- 键值域等于各层标签集的 Σ 打包不交并。 -/
theorem genstar_range_key_eq [Finite σ]
    (b m0 r : ℕ) (hb : 0 < b) (hK : 0 < genK0 b m0) (hm0 : 0 < m0)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) :
    Set.range (genStarKey b m0 r hb hK δ F) =
      ↑((Finset.univ : Finset (Fin (genK0 b m0))).biUnion (fun β =>
        (genStarLabels b m0 r β.val hb δ F).image
          (fun l => (⟨β, l⟩ : Σ β' : Fin (genK0 b m0), GenStarLabelTy σ b m0 β'.val hb)))) := by
  have hm_eq : m0 = genK0 b m0 * genB b m0 := m0_eq_genK0_mul_genB hm0.ne' hb.ne'
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨⟨c, hc⟩, t⟩, rfl⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨⟨c % genK0 b m0, Nat.mod_lt _ hK⟩, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_image]
    refine ⟨genStarLabel b m0 r (c % genK0 b m0) hb δ F (c / genK0 b m0) t, ?_, rfl⟩
    letI := Fintype.ofFinite σ
    unfold genStarLabels
    rw [Finset.mem_image]
    refine ⟨(c / genK0 b m0, t), ?_, rfl⟩
    have hc' : c < genK0 b m0 * genB b m0 := by rw [← hm_eq]; exact hc
    exact Finset.mem_product.2
      ⟨Finset.mem_range.2 (Nat.div_lt_of_lt_mul hc'), Finset.mem_univ _⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hx
    obtain ⟨β, l, hl, rfl⟩ := hx
    unfold genStarLabels at hl
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true] at hl
    obtain ⟨⟨α, t⟩, hαmem, hlabel⟩ := hl
    have hα : α < genB b m0 := Finset.mem_range.1 (Finset.mem_product.1 hαmem).1
    obtain ⟨c, hcdef⟩ : ∃ c, c = α * genK0 b m0 + β.val := ⟨_, rfl⟩
    have hβk : β.val < genK0 b m0 := β.isLt
    have hcm : c < m0 := by
      have h1 : α * genK0 b m0 + β.val < (α + 1) * genK0 b m0 := by
        rw [add_mul, one_mul]
        omega
      have h2 : (α + 1) * genK0 b m0 ≤ genB b m0 * genK0 b m0 := Nat.mul_le_mul_right _ hα
      have h3 : genB b m0 * genK0 b m0 = genK0 b m0 * genB b m0 := mul_comm _ _
      rw [hm_eq, hcdef]
      omega
    have hβc : c % genK0 b m0 = β.val := by
      rw [hcdef, Nat.mul_comm α (genK0 b m0), Nat.mul_add_mod, Nat.mod_eq_of_lt hβk]
    have hαc : c / genK0 b m0 = α := by
      rw [hcdef, Nat.mul_comm α (genK0 b m0), Nat.mul_add_div hK, Nat.div_eq_of_lt hβk,
        add_zero]
    refine ⟨(⟨c, hcm⟩, t), ?_⟩
    have hfin : (⟨c % genK0 b m0, Nat.mod_lt _ hK⟩ : Fin (genK0 b m0)) = β := Fin.ext hβc
    subst hfin
    refine Sigma.ext rfl (heq_of_eq ?_)
    show genStarLabel b m0 r (c % genK0 b m0) hb δ F (c / genK0 b m0) t = l
    rw [hαc]
    exact hlabel

/-- 按层不交并求和：`Nat.card (range genStarKey) = ∑_{β* < K0} genStarNBeta`。 -/
theorem genstar_card_range_key_eq_sum [Finite σ]
    (b m0 r : ℕ) (hb : 0 < b) (hK : 0 < genK0 b m0) (hm0 : 0 < m0)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) :
    Nat.card (Set.range (genStarKey b m0 r hb hK δ F)) =
      ∑ β ∈ Finset.range (genK0 b m0), genStarNBeta b m0 r β hb δ F := by
  have hdisj : ((Finset.univ : Finset (Fin (genK0 b m0))) :
      Set (Fin (genK0 b m0))).PairwiseDisjoint
      (fun β => (genStarLabels b m0 r β.val hb δ F).image
        (fun l => (⟨β, l⟩ : Σ β' : Fin (genK0 b m0), GenStarLabelTy σ b m0 β'.val hb))) := by
    intro β _ β' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro x hx hx'
    rw [Finset.mem_image] at hx hx'
    obtain ⟨l, -, rfl⟩ := hx
    obtain ⟨l', -, h2⟩ := hx'
    exact hne (congrArg Sigma.fst h2).symm
  have hinj : ∀ β : Fin (genK0 b m0), Function.Injective
      (fun l => (⟨β, l⟩ : Σ β' : Fin (genK0 b m0), GenStarLabelTy σ b m0 β'.val hb)) := by
    intro β x y hxy
    exact eq_of_heq (Sigma.mk.inj_iff.1 hxy).2
  rw [genstar_range_key_eq b m0 r hb hK hm0 δ F,
    Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj,
    ← Fin.sum_univ_eq_sum_range
      (fun j => genStarNBeta b m0 r j hb δ F) (genK0 b m0)]
  apply Finset.sum_congr rfl
  intro β _
  exact Finset.card_image_of_injective _ (hinj β)

end GenStarCount

section GenStarMain

variable [Finite σ]

/-- 纸面 `prop:genB` (ii)，`X = ∅` 分支：`sc(mX + r) = 1`（即 r25 `sc_gen_empty`）。 -/
theorem sc_genstar_empty (b m r : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hF : XP b δ c0 F = ∅) :
    sc (LP b δ c0 F m r) = 1 :=
  sc_gen_empty b m r δ c0 F hF

/-- 纸面 `prop:genB` (ii) 在 `m0` 处（`z = 0`）：`X ≠ ∅` 时
`sc(m0 X + r0) = ∑_{β* < K0} #{(Ψ*, a0, (S_ℓ))}`，对一切 `b ≥ 2`、`m0 ≥ 1`、`r0 < m0`。 -/
theorem sc_genstar_window (b m0 r0 : ℕ)
    (hb2 : 2 ≤ b) (hm0 : 0 < m0) (hr0 : r0 < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty) :
    sc (LP b δ c0 F m0 r0) = genStarGW b m0 (by omega) δ F r0 := by
  have hb : 0 < b := by omega
  have hK : 0 < genK0 b m0 := genK0_pos hm0 hb.ne'
  have hker : ∀ N N', qT b δ c0 F m0 r0 N = qT b δ c0 F m0 r0 N' ↔
      (genStarKey b m0 r0 hb hK δ F ∘ sigma b m0 δ c0 hm0) N =
        (genStarKey b m0 r0 hb hK δ F ∘ sigma b m0 δ c0 hm0) N' := by
    intro N N'
    rw [qT_eq_coordLang b m0 δ c0 F r0 hb2 hδ0 hm0 N,
      qT_eq_coordLang b m0 δ c0 F r0 hb2 hδ0 hm0 N']
    exact genstar_coordLang_eq_iff_key b m0 r0 hb2 hm0 hr0 δ c0 F hδ0 hmin hne hb hK _ _
  rw [sc_eq_card_qT b δ c0 F m0 r0 hb2 hm0 hr0, card_range_eq_of_ker _ _ hker,
    (sigma_surjective b m0 δ c0 hm0 hmin.reachable).range_comp,
    genstar_card_range_key_eq_sum b m0 r0 hb hK hm0 δ F]
  rfl

/-- 纸面 `prop:genB` (ii)，一般 `m`：`m = (m / b^t) b^t` 时
`sc(mX + r) = genStarGW(m / b^t, r / b^t) + t acc(X)`。不需 `B_b(m0) ∣ b` 或 `b ∤ m / b^t`。 -/
theorem sc_genstar_window_mul (b m r : ℕ)
    (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (t : ℕ) (hm_eq : m = (m / b ^ t) * b ^ t) :
    sc (LP b δ c0 F m r) =
      genStarGW b (m / b ^ t) (by omega) δ F (r / b ^ t) + t * accP b δ c0 F := by
  have hbpos : 0 < b := by omega
  have hpowpos : 0 < b ^ t := pow_pos hbpos t
  have hm0 : 0 < m / b ^ t := by
    by_contra hzero
    push_neg at hzero
    have hz : m / b ^ t = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hz, Nat.zero_mul] at hm_eq
    omega
  have hr0 : r / b ^ t < m / b ^ t := by
    rw [Nat.div_lt_iff_lt_mul hpowpos]
    calc r < m := hr
      _ = (m / b ^ t) * b ^ t := hm_eq
  have hmul := sc_LP_mul_pow b δ c0 F (m / b ^ t) t r hb hδ0 hm0 (by
    calc r < m := hr
      _ = (m / b ^ t) * b ^ t := hm_eq)
  rw [← hm_eq] at hmul
  rw [hmul, sc_genstar_window b (m / b ^ t) (r / b ^ t) hb hm0 hr0 δ c0 F hδ0 hmin hne]

end GenStarMain

#print axioms genstar_range_key_eq
#print axioms genstar_card_range_key_eq_sum
#print axioms sc_genstar_empty
#print axioms sc_genstar_window
#print axioms sc_genstar_window_mul

end PPSpec
