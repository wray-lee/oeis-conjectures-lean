import Proofs.PermSC_Defs

/-!
# PermSC M1：块、短块存在性与窗口（`GroupSC_Block` 的非交换版）

对应方案 plan.md 模块表 M1 与纸面证明 §3 引理 3、4：
`exists_list_of_mem_Pgrp`、`Phi_ofDigits`、`exists_short_list`、
`exists_Phi_eq_lt`、`exists_Phi_eq`、`window_Phi`。

与 `GroupSC_Block` 的区别只有非交换方向：
* `Phi_add`（M0 已证）：`Phi (a * b^s + u) = Phi u * Phi a`——低位块在左；
* 窗口取元 `Phi E = p * (Phi A)⁻¹`（群版是 `y - Phi A`）；
* 短块用前缀乘积鸽笼，删中段时用左消去（群版用加法消去，中段和为 0）。

其余结构照抄 `GroupSC_Block`：`closure_toSubmonoid` 的方向是
`Subgroup.closure_toSubmonoid_of_finite`（乘法版），`list_prod_mem`、
`Nat.ofDigits_cons`、鸽笼 `Fintype.exists_ne_map_eq_of_card_lt`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PermSC

open EJC28P12

variable {σ : Type*}

/-! ### 引理 3 步骤 A：子群闭包的元素是字母置换的乘积 -/

/-- 有限群里子群闭包 = 子幺半群闭包，`Pgrp` 的每个元素是若干 `δ d`（`d < b`）的乘积，
乘积顺序与列表顺序一致。 -/
lemma exists_list_of_mem_Pgrp [Finite σ] (b : ℕ) (δ : ℕ → Equiv.Perm σ)
    (p : Equiv.Perm σ) (hp : p ∈ Pgrp b δ) :
    ∃ l : List ℕ, (∀ d ∈ l, d < b) ∧ (l.map δ).prod = p := by
  have hp' : p ∈ Submonoid.closure (δ '' Set.Iio b) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]; exact hp
  clear hp
  induction hp' using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨[d], by simpa using hd, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨l1, h1, e1⟩ := ihx
    obtain ⟨l2, h2, e2⟩ := ihy
    refine ⟨l1 ++ l2, ?_, by simp [e1, e2]⟩
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    exacts [h1 d hd, h2 d hd]

/-- `Phi_ofDigits`：`Nat.ofDigits b l` 的 `Phi` 值恰是列表顺序的乘积
`δ d₁ * δ d₂ * ⋯`（`Nat.ofDigits_cons`：`d + b * x`，最低位在列表头，
乘积顺序恰好是列表顺序，与 `Phi_add` 的低位在左一致）。 -/
lemma Phi_ofDigits (b : ℕ) (δ : ℕ → Equiv.Perm σ) (hb : 2 ≤ b) (hδ0 : δ 0 = 1)
    (l : List ℕ) (hl : ∀ d ∈ l, d < b) :
    Phi b δ (Nat.ofDigits b l) = (l.map δ).prod := by
  induction l with
  | nil => simp [Phi]
  | cons d l ih =>
    have hd : d < b := hl d (by simp)
    have ih' := ih (fun x hx => hl x (by simp [hx]))
    rw [Nat.ofDigits_cons]
    by_cases hz : d = 0 ∧ Nat.ofDigits b l = 0
    · obtain ⟨rfl, hz2⟩ := hz
      rw [hz2] at ih'
      simp [hδ0, hz2, ← ih', Phi]
    · have hz' : d ≠ 0 ∨ Nat.ofDigits b l ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hz hcon
      unfold Phi at ih' ⊢
      rw [Nat.digits_add b (by omega) d _ hd hz', List.map_cons, List.prod_cons, ih']
      simp

/-! ### 引理 3 步骤 B：前缀乘积鸽笼，删去中段后乘积不变 -/

/-- 前缀乘积 `((l.take i).map δ).prod` 落在有限群 `Pgrp` 里；两个前缀乘积相等时，
中段乘积为 1，删去中段后总乘积不变（左消去），长度严格变小。
于是由强归纳得到长度 `< |Pgrp|` 的等乘积列表。 -/
lemma exists_short_list [Finite σ] (b : ℕ) (δ : ℕ → Equiv.Perm σ) :
    ∀ (n : ℕ) (l : List ℕ), l.length = n → (∀ d ∈ l, d < b) →
      ∃ l' : List ℕ, (∀ d ∈ l', d < b) ∧ (l'.map δ).prod = (l.map δ).prod ∧
        l'.length < Nat.card (Pgrp b δ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hn hl
  by_cases hlen : l.length < Nat.card (Pgrp b δ)
  · exact ⟨l, hl, rfl, hlen⟩
  · push Not at hlen
    have : Fintype (Pgrp b δ) := Fintype.ofFinite _
    have hmem : ∀ i, ((l.take i).map δ).prod ∈ Pgrp b δ := fun i =>
      Subgroup.list_prod_mem _ fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
        exact Subgroup.subset_closure ⟨d, hl d (List.mem_of_mem_take hd), rfl⟩
    let f : Fin (l.length + 1) → Pgrp b δ := fun i => ⟨((l.take i).map δ).prod, hmem i⟩
    have hcard : Fintype.card (Pgrp b δ) < Fintype.card (Fin (l.length + 1)) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
    obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hprod : ((l.take i).map δ).prod = ((l.take j).map δ).prod :=
      congrArg Subtype.val hf
    have key : ∀ i j : Fin (l.length + 1), i < j →
        ((l.take i).map δ).prod = ((l.take j).map δ).prod →
        ∃ l' : List ℕ, (∀ d ∈ l', d < b) ∧ (l'.map δ).prod = (l.map δ).prod ∧
          l'.length < Nat.card (Pgrp b δ) := by
      intro i j hlt hs
      have hlen' : (l.take i ++ l.drop j).length < n := by
        simp only [List.length_append, List.length_take, List.length_drop]
        have := i.isLt; have := j.isLt; have : (i : ℕ) < j := hlt; omega
      obtain ⟨l', h1, h2, h3⟩ := ih _ hlen' (l.take i ++ l.drop j) rfl (fun d hd => by
        rcases List.mem_append.1 hd with hd | hd
        exacts [hl d (List.mem_of_mem_take hd), hl d (List.mem_of_mem_drop hd)])
      refine ⟨l', h1, h2.trans ?_, h3⟩
      -- 删中段：`l = take i ++ (take j \ take i) ++ drop j`，`take j = take i ++ 中段`，
      -- 前缀相等给出中段乘积 = 1，左消去后 `take i ++ drop j` 的乘积等于 `l` 的乘积。
      have hsplit : ((l.take j).map δ).prod =
          ((l.take i).map δ).prod * (((l.drop i).take (j - i)).map δ).prod := by
        have h1 : l.take (j : ℕ) = l.take (i : ℕ) ++ (l.drop (i : ℕ)).take ((j : ℕ) - i) := by
          have hjle : (j : ℕ) ≤ l.length := Nat.le_of_lt_succ j.isLt
          have hile : (i : ℕ) ≤ l.length := Nat.le_of_lt_succ i.isLt
          have hlen1 : (l.take (i : ℕ)).length = (i : ℕ) :=
            List.length_take_of_le hile
          have h2 : l.take (j : ℕ) = (l.take (i : ℕ) ++ l.drop (i : ℕ)).take (j : ℕ) := by
            rw [List.take_append_drop]
          rw [h2, List.take_append, hlen1, List.take_of_length_le (by omega)]
        rw [h1, List.map_append, List.prod_append]
      have hmid : (((l.drop (i : ℕ)).take ((j : ℕ) - i)).map δ).prod = 1 := by
        have h := hs.symm
        rw [hsplit] at h
        exact mul_left_cancel (a := ((l.take i).map δ).prod) (by simpa using h)
      have htotal : (l.map δ).prod =
          ((l.take (i : ℕ)).map δ).prod *
            ((((l.drop (i : ℕ)).take ((j : ℕ) - i)).map δ).prod *
              ((l.drop (j : ℕ)).map δ).prod) := by
        have h1 : l = l.take (i : ℕ) ++
            ((l.drop (i : ℕ)).take ((j : ℕ) - i) ++ l.drop (j : ℕ)) := by
          have h3 : (l.drop (i : ℕ)).drop ((j : ℕ) - i) = l.drop (j : ℕ) := by
            rw [List.drop_drop]
            congr 1
            have hlt' : (i : ℕ) < j := hlt
            omega
          have h2 : l.drop (i : ℕ) =
              (l.drop (i : ℕ)).take ((j : ℕ) - i) ++ (l.drop (i : ℕ)).drop ((j : ℕ) - i) :=
            (List.take_append_drop _ _).symm
          have h4 : l = l.take (i : ℕ) ++ l.drop (i : ℕ) :=
            (List.take_append_drop (i : ℕ) l).symm
          calc l = l.take (i : ℕ) ++ l.drop (i : ℕ) := h4
            _ = l.take (i : ℕ) ++
                ((l.drop (i : ℕ)).take ((j : ℕ) - i) ++
                  (l.drop (i : ℕ)).drop ((j : ℕ) - i)) := congrArg _ h2
            _ = l.take (i : ℕ) ++
                ((l.drop (i : ℕ)).take ((j : ℕ) - i) ++ l.drop (j : ℕ)) :=
                congrArg _ (congrArg _ h3)
        conv_lhs => rw [h1]
        rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
      rw [htotal, hmid, one_mul, List.map_append, List.prod_append]
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hprod
    · exact key j i h hprod.symm

/-! ### 引理 3（数值形式）与推论 -/

/-- 引理 3：`p ∈ Pgrp` 时存在 `E < b^(|Pgrp|-1)` 使 `Phi E = p`。 -/
lemma exists_Phi_eq_lt [Finite σ] (b : ℕ) (δ : ℕ → Equiv.Perm σ) (hb : 2 ≤ b)
    (hδ0 : δ 0 = 1) (p : Equiv.Perm σ) (hp : p ∈ Pgrp b δ) :
    ∃ E, E < b ^ (Nat.card (Pgrp b δ) - 1) ∧ Phi b δ E = p := by
  obtain ⟨l, hl, hs⟩ := exists_list_of_mem_Pgrp b δ p hp
  obtain ⟨l', hl', hs', hlen⟩ := exists_short_list b δ _ l rfl hl
  refine ⟨Nat.ofDigits b l', ?_, by rw [Phi_ofDigits b δ hb hδ0 l' hl', hs', hs]⟩
  calc Nat.ofDigits b l' < b ^ l'.length :=
        Nat.ofDigits_lt_base_pow_length (by omega) hl'
    _ ≤ b ^ (Nat.card (Pgrp b δ) - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)

/-- 推论：`p ∈ Pgrp` 时存在 `E`（不限制大小）使 `Phi E = p`。 -/
lemma exists_Phi_eq [Finite σ] (b : ℕ) (δ : ℕ → Equiv.Perm σ) (hb : 2 ≤ b)
    (hδ0 : δ 0 = 1) (p : Equiv.Perm σ) (hp : p ∈ Pgrp b δ) :
    ∃ E, Phi b δ E = p := by
  obtain ⟨E, -, hE⟩ := exists_Phi_eq_lt b δ hb hδ0 p hp
  exact ⟨E, hE⟩

/-! ### 引理 4：窗口 -/

/-- 任意长度为 `2 * b^(|Pgrp|-1)` 的窗口都含有指定的群状态 `Phi` 值。
在窗口里取块 `A * Q + E`，`E` 取 `Phi E = p * (Phi A)⁻¹`，
于是 `Phi (A * Q + E) = Phi E * Phi A = p`（`Phi_add` 的低位在左）。 -/
lemma window_Phi [Finite σ] (b : ℕ) (δ : ℕ → Equiv.Perm σ) (hb : 2 ≤ b)
    (hδ0 : δ 0 = 1) (lo : ℕ) (p : Equiv.Perm σ) (hp : p ∈ Pgrp b δ) :
    ∃ D, lo ≤ D ∧ D < lo + 2 * b ^ (Nat.card (Pgrp b δ) - 1) ∧ Phi b δ D = p := by
  let Q := b ^ (Nat.card (Pgrp b δ) - 1)
  have hQ : 0 < Q := pow_pos (by omega) _
  obtain ⟨A, hA1, hA2⟩ := exists_block lo Q hQ
  have hA1' : lo ≤ A * Q := by rw [Nat.mul_comm]; exact hA1
  have hA2' : A * Q < lo + Q := by rw [Nat.mul_comm]; exact hA2
  obtain ⟨E, hE, hPhiE⟩ := exists_Phi_eq_lt b δ hb hδ0 (p * (Phi b δ A)⁻¹)
    ((Pgrp b δ).mul_mem hp ((Pgrp b δ).inv_mem (Phi_mem_Pgrp b δ A hb)))
  refine ⟨A * Q + E, by omega, ?_, ?_⟩
  · change A * Q + E < lo + 2 * Q
    omega
  · rw [Phi_add hb hδ0 A E _ (by simpa only [Q] using hE), hPhiE]
    group

end PermSC
