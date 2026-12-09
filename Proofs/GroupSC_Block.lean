import Proofs.GroupSC_Defs

/-!
# GroupSC 第一阶段：块可加性、短块存在性与后缀补齐

对应纸面稿 §1 引理 1 到 3，以及后续代表构造所用的 `exists_pad`。
引理 1、2 沿用已编译原型；群元素与 `Phi`、`Hgen` 的定义统一来自 `GroupSC_Defs`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

/-! ### 引理 1：块可加性 -/

lemma Phi_zero (b : ℕ) (φ : ℕ → G) : Phi b φ 0 = 0 := by simp [Phi]

lemma sum_replicate_zero (φ : ℕ → G) (h0 : φ 0 = 0) (k : ℕ) :
    ((List.replicate k 0).map φ).sum = 0 := by
  simp [List.map_replicate, h0]

lemma Phi_mul_pow (b : ℕ) (φ : ℕ → G) (hb : 2 ≤ b) (h0 : φ 0 = 0) (a s : ℕ) (ha : 0 < a) :
    Phi b φ (a * b ^ s) = Phi b φ a := by
  have hd : Nat.digits b (a * b ^ s) = List.replicate s 0 ++ Nat.digits b a := by
    rw [mul_comm a, Nat.digits_base_pow_mul (by omega) ha]
  unfold Phi
  rw [hd, List.map_append, List.sum_append, sum_replicate_zero φ h0, zero_add]

lemma Phi_add (b : ℕ) (φ : ℕ → G) (hb : 2 ≤ b) (h0 : φ 0 = 0) (a u s : ℕ) (hu : u < b ^ s) :
    Phi b φ (a * b ^ s + u) = Phi b φ a + Phi b φ u := by
  have hb1 : 1 < b := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.zero_mul, Nat.zero_add, Phi_zero, zero_add]
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · rw [Nat.add_zero, Phi_mul_pow b φ hb h0 a s ha, Phi_zero, add_zero]
  · have hlen : (Nat.digits b u).length ≤ s := (Nat.digits_length_le_iff hb1 u).mpr hu
    have hd := Nat.digits_append_zeroes_append_digits (b := b)
      (k := s - (Nat.digits b u).length) (m := a) (n := u) hb1 ha
    rw [show (Nat.digits b u).length + (s - (Nat.digits b u).length) = s by omega] at hd
    rw [Nat.add_comm u, mul_comm (b ^ s) a] at hd
    unfold Phi
    rw [← hd, List.map_append, List.map_append, List.sum_append, List.sum_append,
      sum_replicate_zero φ h0, add_zero, add_comm]

/-! ### 引理 2：短块存在性（`|P| ≤ |H| - 1`），不走 Cayley 图 -/

/-- 步骤 A：有限群里子群闭包 = 子幺半群闭包，`H` 的每个元素是若干 `φ d`（`d < b`）之和。 -/
lemma exists_list_of_mem_Hgen [Finite G] (b : ℕ) (φ : ℕ → G) (h : G) (hh : h ∈ Hgen b φ) :
    ∃ l : List ℕ, (∀ d ∈ l, d < b) ∧ (l.map φ).sum = h := by
  have hh' : h ∈ AddSubmonoid.closure (φ '' Set.Iio b) := by
    rw [← AddSubgroup.closure_toAddSubmonoid_of_finite]; exact hh
  clear hh
  induction hh' using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨[d], by simpa using hd, by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨l1, h1, e1⟩ := ihx
    obtain ⟨l2, h2, e2⟩ := ihy
    refine ⟨l1 ++ l2, ?_, by simp [e1, e2]⟩
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    exacts [h1 d hd, h2 d hd]

lemma Phi_ofDigits (b : ℕ) (φ : ℕ → G) (hb : 2 ≤ b) (h0 : φ 0 = 0) (l : List ℕ)
    (hl : ∀ d ∈ l, d < b) : Phi b φ (Nat.ofDigits b l) = (l.map φ).sum := by
  induction l with
  | nil => simp [Phi]
  | cons d l ih =>
    have hd : d < b := hl d (by simp)
    have ih' := ih (fun x hx => hl x (by simp [hx]))
    rw [Nat.ofDigits_cons]
    by_cases hz : d = 0 ∧ Nat.ofDigits b l = 0
    · obtain ⟨rfl, hz2⟩ := hz
      rw [hz2] at ih'
      simp [h0, hz2, ← ih', Phi]
    · have hz' : d ≠ 0 ∨ Nat.ofDigits b l ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hz hcon
      unfold Phi at ih' ⊢
      rw [Nat.digits_add b (by omega) d _ hd hz', List.map_cons, List.sum_cons, ih']
      simp

/-- 步骤 B：前缀和落在有限集 `H` 里，鸽笼删去一段，长度压到 `< |H|`。 -/
lemma exists_short_list [Finite G] (b : ℕ) (φ : ℕ → G) :
    ∀ (n : ℕ) (l : List ℕ), l.length = n → (∀ d ∈ l, d < b) →
      ∃ l' : List ℕ, (∀ d ∈ l', d < b) ∧ (l'.map φ).sum = (l.map φ).sum ∧
        l'.length < Nat.card (Hgen b φ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hn hl
  by_cases hlen : l.length < Nat.card (Hgen b φ)
  · exact ⟨l, hl, rfl, hlen⟩
  · push Not at hlen
    have : Fintype (Hgen b φ) := Fintype.ofFinite _
    have hmem : ∀ i, ((l.take i).map φ).sum ∈ Hgen b φ := fun i =>
      AddSubgroup.list_sum_mem _ fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
        exact AddSubgroup.subset_closure ⟨d, hl d (List.mem_of_mem_take hd), rfl⟩
    let f : Fin (l.length + 1) → Hgen b φ := fun i => ⟨((l.take i).map φ).sum, hmem i⟩
    have hcard : Fintype.card (Hgen b φ) < Fintype.card (Fin (l.length + 1)) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
    obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hsum : ((l.take i).map φ).sum = ((l.take j).map φ).sum := congrArg Subtype.val hf
    have key : ∀ i j : Fin (l.length + 1), i < j →
        ((l.take i).map φ).sum = ((l.take j).map φ).sum →
        ∃ l' : List ℕ, (∀ d ∈ l', d < b) ∧ (l'.map φ).sum = (l.map φ).sum ∧
          l'.length < Nat.card (Hgen b φ) := by
      intro i j hlt hs
      have hlen' : (l.take i ++ l.drop j).length < n := by
        simp only [List.length_append, List.length_take, List.length_drop]
        have := i.isLt; have := j.isLt; have : (i : ℕ) < j := hlt; omega
      obtain ⟨l', h1, h2, h3⟩ := ih _ hlen' (l.take i ++ l.drop j) rfl (fun d hd => by
        rcases List.mem_append.1 hd with hd | hd
        exacts [hl d (List.mem_of_mem_take hd), hl d (List.mem_of_mem_drop hd)])
      refine ⟨l', h1, h2.trans ?_, h3⟩
      rw [List.map_append, List.sum_append, hs, ← List.sum_append, ← List.map_append,
        List.take_append_drop]
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hsum
    · exact key j i h hsum.symm

/-- 引理 2 的数值形式：`h ∈ H` 时存在 `E < b^(|H|-1)` 使 `Φ(E) = h`。 -/
lemma exists_Phi_eq_lt [Finite G] (b : ℕ) (φ : ℕ → G) (hb : 2 ≤ b) (h0 : φ 0 = 0)
    (h : G) (hh : h ∈ Hgen b φ) :
    ∃ E, E < b ^ (Nat.card (Hgen b φ) - 1) ∧ Phi b φ E = h := by
  obtain ⟨l, hl, hs⟩ := exists_list_of_mem_Hgen b φ h hh
  obtain ⟨l', hl', hs', hlen⟩ := exists_short_list b φ _ l rfl hl
  refine ⟨Nat.ofDigits b l', ?_, by rw [Phi_ofDigits b φ hb h0 l' hl', hs', hs]⟩
  calc Nat.ofDigits b l' < b ^ l'.length := Nat.ofDigits_lt_base_pow_length (by omega) hl'
    _ ≤ b ^ (Nat.card (Hgen b φ) - 1) := Nat.pow_le_pow_right (by omega) (by omega)


/-! ### 引理 3：窗口 -/

/-- 任意长度为 `2 * b^(|H|-1)` 的窗口都含有指定群状态的数。 -/
lemma window_Phi [Finite G] (b : ℕ) (φ : ℕ → G) (hb : 2 ≤ b) (h0 : φ 0 = 0)
    (lo : ℕ) (y : G) (hy : y ∈ Hgen b φ) :
    ∃ D, lo ≤ D ∧ D < lo + 2 * b ^ (Nat.card (Hgen b φ) - 1) ∧ Phi b φ D = y := by
  let Q := b ^ (Nat.card (Hgen b φ) - 1)
  have hQ : 0 < Q := pow_pos (by omega) _
  obtain ⟨A, hA1, hA2⟩ := exists_block lo Q hQ
  have hA1' : lo ≤ A * Q := by rw [Nat.mul_comm]; exact hA1
  have hA2' : A * Q < lo + Q := by rw [Nat.mul_comm]; exact hA2
  obtain ⟨E, hE, hPhiE⟩ := exists_Phi_eq_lt b φ hb h0 (y - Phi b φ A)
    ((Hgen b φ).sub_mem hy (Phi_mem_Hgen b φ A hb))
  refine ⟨A * Q + E, by omega, ?_, ?_⟩
  · change A * Q + E < lo + 2 * Q
    omega
  · rw [Phi_add b φ hb h0 A E _ (by simpa only [Q] using hE), hPhiE]
    abel

/-! ### 后缀补齐 -/

/-- 在任意低 `n` 位之后补齐高位，使指定的群状态出现。 -/
lemma exists_pad [Finite G] (b : ℕ) (φ : ℕ → G) (hb : 2 ≤ b) (h0 : φ 0 = 0)
    (n τ : ℕ) (x : G) (hτ : τ < b ^ n) (hx : x ∈ Hgen b φ) :
    ∃ A, Phi b φ (A * b ^ n + τ) = x := by
  obtain ⟨E, hE, hPhiE⟩ := exists_Phi_eq_lt b φ hb h0 (x - Phi b φ τ)
    ((Hgen b φ).sub_mem hx (Phi_mem_Hgen b φ τ hb))
  refine ⟨E, ?_⟩
  rw [Phi_add b φ hb h0 E τ n hτ, hPhiE]
  abel

end GroupSC
