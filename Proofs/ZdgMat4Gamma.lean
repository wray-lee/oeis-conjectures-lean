import Proofs.ZdgMat4Graph
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The clique number of the zero-divisor graph of `M₄(F_q)`

The zero-divisor graph of the ring of `4 × 4` matrices over the field with `q` elements
(nonzero zero-divisors, adjacent when one of the two products vanishes) has clique number
`q ^ 4 + 2 q ^ 3 - 2 q ^ 2 + 3`.
-/

namespace ZdgMat4

open Matrix Finset Module Submodule ZdgInc
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

variable {F : Type*} [Field F] [Fintype F]

local notation "V" => (Fin 4 → F)
local notation "W" => Submodule F (Fin 4 → F)
local notation "d" => Module.finrank F
local notation "q" => Fintype.card F
local notation "Mt" => Matrix (Fin 4) (Fin 4) F

set_option maxHeartbeats 1000000 in
/-- The weighted bound when some member has equal two-dimensional image and kernel. -/
theorem wdiag {M : Finset (W × W)} (hM : IsCl M) (no3 : ∀ x ∈ M, d x.1 ≠ 3) {L0 : W}
    (h0 : (L0, L0) ∈ M) (hL : d L0 = 2) (w : W × W → ℕ) (g r : ℕ) (hr : q = r + 1)
    (hg : w (L0, L0) = g) (wf : ∀ x : W × W, d x.1 = 1 → x.1 ≤ x.2 → w x = r)
    (wa : ∀ x : W × W, x ≠ (L0, L0) → ¬x.1 ≤ x.2 → w x = 1)
    :
    ∑ x ∈ M, w x ≤ g + r * (q + 1) * (q + 1) + 2 * (r * q ^ 2 + 2) := by
  have hq := two_le (F := F)
  have hr1 : 1 ≤ r := by omega
  have h4r : 4 ≤ r * q ^ 2 + 2 := by
    have : 1 * 4 ≤ r * q ^ 2 := Nat.mul_le_mul hr1 (by nlinarith)
    omega
  set T1 := M.filter fun x => d x.1 = 1 with hT1
  set T2 := M.filter fun x => ¬d x.1 = 1 with hT2
  have m1 : ∀ x ∈ T1, x ∈ M ∧ d x.1 = 1 ∧ d x.2 = 3 := by
    intro x hx
    rw [hT1, mem_filter] at hx
    have := (hM.1 x hx.1).1
    exact ⟨hx.1, hx.2, by omega⟩
  have m2 : ∀ x ∈ T2, x ∈ M ∧ d x.1 = 2 ∧ d x.2 = 2 := by
    intro x hx
    rw [hT2, mem_filter] at hx
    have v := hM.1 x hx.1
    have := v.1
    have := v.2.1
    have := v.2.2
    have := no3 x hx.1
    have := hx.2
    exact ⟨hx.1, by omega, by omega⟩
  set ZL := T2.filter fun x => x.1 = L0 ∧ x.2 ≠ L0 with hZL
  set ZR := T2.filter fun x => x.2 = L0 ∧ x.1 ≠ L0 with hZR
  have mZL : ∀ x ∈ ZL, x ∈ M ∧ d x.2 = 2 ∧ x.1 = L0 ∧ x.2 ≠ L0 := fun x hx => by
    rw [hZL, mem_filter] at hx
    exact ⟨(m2 x hx.1).1, (m2 x hx.1).2.2, hx.2⟩
  have mZR : ∀ x ∈ ZR, x ∈ M ∧ d x.1 = 2 ∧ x.2 = L0 ∧ x.1 ≠ L0 := fun x hx => by
    rw [hZR, mem_filter] at hx
    exact ⟨(m2 x hx.1).1, (m2 x hx.1).2.1, hx.2⟩
  have zl1 : ZL.card ≤ 1 := card_le_one.2 fun x hx y hy => by
    have a := mZL x hx
    have b := mZL y hy
    by_contra hne
    rcases hM.2 x a.1 y b.1 hne with h | h
    · rw [a.2.2.1] at h
      exact b.2.2.2 (eqf h (by rw [b.2.1, hL])).symm
    · rw [b.2.2.1] at h
      exact a.2.2.2 (eqf h (by rw [a.2.1, hL])).symm
  have zr1 : ZR.card ≤ 1 := card_le_one.2 fun x hx y hy => by
    have a := mZR x hx
    have b := mZR y hy
    by_contra hne
    rcases hM.2 x a.1 y b.1 hne with h | h
    · rw [b.2.2.1] at h
      exact a.2.2.2 (eqf h (by rw [a.2.1, hL]))
    · rw [a.2.2.1] at h
      exact b.2.2.2 (eqf h (by rw [b.2.1, hL]))
  have adj0 : ∀ x ∈ T1, x.1 ≤ L0 ∨ L0 ≤ x.2 := fun x hx => by
    have a := m1 x hx
    refine hM.2 x a.1 (L0, L0) h0 fun e => ?_
    have := a.2.1
    rw [e] at this
    change d L0 = 1 at this
    omega
  set X := T1.filter fun x => x.1 ≤ L0 ∧ L0 ≤ x.2 with hX
  set U := T1.filter fun x => x.1 ≤ L0 ∧ ¬L0 ≤ x.2 with hU
  set Y := T1.filter fun x => ¬x.1 ≤ L0 ∧ L0 ≤ x.2 with hY
  have cX : X.card ≤ (q + 1) * (q + 1) := by
    have sub : X ⊆ (X.image Prod.fst) ×ˢ (X.image Prod.snd) := fun x hx =>
      mem_product.2 ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
    have a : (X.image Prod.fst).card ≤ q + 1 := by
      refine mid2 (bot_le : ⊥ ≤ L0) (by rw [finrank_bot, hL]) _ fun C hC => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
      rw [hX, mem_filter] at hx
      exact ⟨bot_le, hx.2.1, by rw [finrank_bot, (m1 x hx.1).2.1]⟩
    have b : (X.image Prod.snd).card ≤ q + 1 := by
      refine planes2 hL _ fun C hC => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
      rw [hX, mem_filter] at hx
      exact ⟨(m1 x hx.1).2.2, hx.2.2⟩
    have h1 := card_le_card sub
    rw [card_product] at h1
    exact le_trans h1 (Nat.mul_le_mul a b)
  have mU : ∀ x ∈ U, x ∈ M ∧ d x.1 = 1 ∧ d x.2 = 3 ∧ x.1 ≤ L0 ∧ ¬L0 ≤ x.2 := fun x hx => by
    rw [hU, mem_filter] at hx
    exact ⟨(m1 x hx.1).1, (m1 x hx.1).2.1, (m1 x hx.1).2.2, hx.2⟩
  have mY : ∀ x ∈ Y, x ∈ M ∧ d x.1 = 1 ∧ d x.2 = 3 ∧ ¬x.1 ≤ L0 ∧ L0 ≤ x.2 := fun x hx => by
    rw [hY, mem_filter] at hx
    exact ⟨(m1 x hx.1).1, (m1 x hx.1).2.1, (m1 x hx.1).2.2, hx.2⟩
  have cut : ∀ x ∈ U, d (x.2 ⊓ L0 : W) = 1 := fun x hx => by
    rw [inf_comm]
    exact inf_line_plane hL (mU x hx).2.2.1 (mU x hx).2.2.2.2
  have cU : ∑ x ∈ U, w x + ∑ x ∈ ZL, w x ≤ r * q ^ 2 + 2 := by
    set A0 := U.filter fun x => x.1 ≤ x.2 with hA0
    set AA := U.filter fun x => ¬x.1 ≤ x.2 with hAA
    have s : A0.card + AA.card = U.card := card_filter_add_card_filter_not _
    have mA0 : ∀ x ∈ A0, x ∈ U ∧ x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
    have mAA : ∀ x ∈ AA, x ∈ U ∧ ¬x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
    have self : ∀ x ∈ A0, x.1 = x.2 ⊓ L0 := fun x hx =>
      inf_pt (mU x (mA0 x hx).1).2.1 (cut x (mA0 x hx).1).le (mA0 x hx).2
        (mU x (mA0 x hx).1).2.2.2.1
    have same : ∀ x ∈ A0, ∀ y ∈ A0, x.1 = y.1 := by
      intro x hx y hy
      by_cases e : x = y
      · rw [e]
      have a := mU x (mA0 x hx).1
      have b := mU y (mA0 y hy).1
      rcases hM.2 x a.1 y b.1 e with h | h
      · have := inf_pt a.2.1 (cut y (mA0 y hy).1).le h a.2.2.2.1
        exact this.trans (self y hy).symm
      · have := inf_pt b.2.1 (cut x (mA0 x hx).1).le h b.2.2.2.1
        exact (this.trans (self x hx).symm).symm
    have E := edges AA (fun x => x.1) (fun x => x.2 ⊓ L0)
      (fun x hx h => (mAA x hx).2 (h.le.trans inf_le_left))
      (fun x hx y hy e => by
        have a := mU x (mAA x hx).1
        have b := mU y (mAA y hy).1
        rcases hM.2 x a.1 y b.1 e with h | h
        · exact .inl (inf_pt a.2.1 (cut y (mAA y hy).1).le h a.2.2.2.1)
        · exact .inr (inf_pt b.2.1 (cut x (mAA x hx).1).le h b.2.2.2.1))
    have viaZ : ∀ z ∈ ZL, ∀ x ∈ U, x.1 = z.2 ⊓ L0 := by
      intro z hz x hx
      have c := mZL z hz
      have a := mU x hx
      have dz : d (z.2 ⊓ L0 : W) ≤ 1 := by
        have h3 : d (z.2 ⊓ L0 : W) < d L0 := dlt inf_le_right fun h =>
          c.2.2.2 (eqf (le_trans h inf_le_left) (by rw [c.2.1, hL])).symm
        omega
      have ne : x ≠ z := fun e => by
        have h1 := a.2.1
        rw [e, c.2.2.1, hL] at h1
        omega
      rcases hM.2 x a.1 z c.1 ne with h | h
      · exact inf_pt a.2.1 dz h a.2.2.2.1
      · exact absurd (c.2.2.1 ▸ h) a.2.2.2.2
    have wz : ∑ x ∈ ZL, w x = ZL.card := by
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun x hx => wa x ?_ ?_
      · intro e
        have h := (mZL x hx).2.2
        rw [e] at h
        exact h.2 rfl
      · intro h
        have c := mZL x hx
        exact c.2.2.2 (eqf (c.2.2.1 ▸ h) (by rw [c.2.1, hL])).symm
    have wu : ∑ x ∈ U, w x = r * A0.card + AA.card := by
      rw [← sum_filter_add_sum_filter_not U (fun x => x.1 ≤ x.2)]
      have e1 : ∑ x ∈ A0, w x = r * A0.card := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun x hx => wf x (mU x (mem_filter.1 hx).1).2.1 (mem_filter.1 hx).2
      have e2 : ∑ x ∈ AA, w x = AA.card := by
        rw [card_eq_sum_ones]
        refine sum_congr rfl fun x hx => wa x (fun e => ?_) (mem_filter.1 hx).2
        have h := (mU x (mem_filter.1 hx).1).2.1
        rw [e] at h
        change d L0 = 1 at h
        omega
      exact congrArg₂ (· + ·) e1 e2
    rw [wu, wz]
    rcases A0.eq_empty_or_nonempty with he | ⟨a0, ha0⟩
    · have : A0.card = 0 := by rw [he, card_empty]
      have h1 := E.1
      rw [this, mul_zero]
      omega
    have cA0 : A0.card ≤ q ^ 2 := by
      rw [← card_snd _ same]
      refine planes3 (mU a0 (mA0 a0 ha0).1).2.1 hL (mU a0 (mA0 a0 ha0).1).2.2.2.1 _ fun C hC => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
      have a := mU x (mA0 x hx).1
      exact ⟨a.2.2.1, (same a0 ha0 x hx).le.trans (mA0 x hx).2, a.2.2.2.2⟩
    have star : ∀ x ∈ AA, x.1 = a0.1 ∨ x.2 ⊓ L0 = a0.1 := by
      intro x hx
      have a := mU x (mAA x hx).1
      have b := mU a0 (mA0 a0 ha0).1
      have ne : x ≠ a0 := fun e => (mAA x hx).2 (e ▸ (mA0 a0 ha0).2)
      rcases hM.2 x a.1 a0 b.1 ne with h | h
      · exact .inl ((inf_pt a.2.1 (cut a0 (mA0 a0 ha0).1).le h a.2.2.2.1).trans (self a0 ha0).symm)
      · exact .inr (inf_pt b.2.1 (cut x (mAA x hx).1).le h b.2.2.2.1).symm
    have cAA : AA.card ≤ 2 := by
      have sub : AA ⊆ (AA.filter fun x => x.1 = a0.1) ∪ (AA.filter fun x => x.2 ⊓ L0 = a0.1) := by
        intro x hx
        rcases star x hx with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
      have b1 : (AA.filter fun x => x.1 = a0.1).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        exact E.2.1 x hx.1 y hy.1 (hx.2.trans hy.2.symm)
      have b2 : (AA.filter fun x => x.2 ⊓ L0 = a0.1).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        exact E.2.2 x hx.1 y hy.1 (hx.2.trans hy.2.symm)
      have h1 := card_le_card sub
      have h2 := card_union_le (AA.filter fun x => x.1 = a0.1) (AA.filter fun x => x.2 ⊓ L0 = a0.1)
      omega
    have h5 : r * A0.card ≤ r * q ^ 2 := Nat.mul_le_mul_left _ cA0
    rcases ZL.eq_empty_or_nonempty with hz | ⟨z, hz⟩
    · have : ZL.card = 0 := by rw [hz, card_empty]
      omega
    have : AA.card ≤ 1 := card_le_one.2 fun x hx y hy =>
      E.2.1 x hx y hy ((viaZ z hz x (mAA x hx).1).trans (viaZ z hz y (mAA y hy).1).symm)
    omega
  have join : ∀ x ∈ Y, d (L0 ⊔ x.1 : W) = 3 := fun x hx =>
    sup_line_pt hL (mY x hx).2.1 (mY x hx).2.2.2.1
  have up : ∀ x ∈ Y, ∀ K : W, d K = 3 → L0 ≤ K → x.1 ≤ K → L0 ⊔ x.1 = K := fun x hx K hK a b =>
    eqf (sup_le a b) (by rw [join x hx, hK])
  have cY : ∑ x ∈ Y, w x + ∑ x ∈ ZR, w x ≤ r * q ^ 2 + 2 := by
    set B0 := Y.filter fun x => x.1 ≤ x.2 with hB0
    set BA := Y.filter fun x => ¬x.1 ≤ x.2 with hBA
    have s : B0.card + BA.card = Y.card := card_filter_add_card_filter_not _
    have mB0 : ∀ x ∈ B0, x ∈ Y ∧ x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
    have mBA : ∀ x ∈ BA, x ∈ Y ∧ ¬x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
    have self : ∀ x ∈ B0, L0 ⊔ x.1 = x.2 := fun x hx =>
      up x (mB0 x hx).1 x.2 (mY x (mB0 x hx).1).2.2.1 (mY x (mB0 x hx).1).2.2.2.2 (mB0 x hx).2
    have same : ∀ x ∈ B0, ∀ y ∈ B0, x.2 = y.2 := by
      intro x hx y hy
      by_cases e : x = y
      · rw [e]
      have a := mY x (mB0 x hx).1
      have b := mY y (mB0 y hy).1
      rcases hM.2 x a.1 y b.1 e with h | h
      · exact (self x hx).symm.trans (up x (mB0 x hx).1 y.2 b.2.2.1 b.2.2.2.2 h)
      · exact ((self y hy).symm.trans (up y (mB0 y hy).1 x.2 a.2.2.1 a.2.2.2.2 h)).symm
    have E := edges BA (fun x => L0 ⊔ x.1) (fun x => x.2)
      (fun x hx h => (mBA x hx).2 (le_sup_right.trans h.le))
      (fun x hx y hy e => by
        have a := mY x (mBA x hx).1
        have b := mY y (mBA y hy).1
        rcases hM.2 x a.1 y b.1 e with h | h
        · exact .inl (up x (mBA x hx).1 y.2 b.2.2.1 b.2.2.2.2 h)
        · exact .inr (up y (mBA y hy).1 x.2 a.2.2.1 a.2.2.2.2 h))
    have viaZ : ∀ z ∈ ZR, ∀ x ∈ Y, x.2 = L0 ⊔ z.1 := by
      intro z hz x hx
      have c := mZR z hz
      have a := mY x hx
      have ne : x ≠ z := fun e => by
        have h1 := a.2.1
        rw [e, c.2.1] at h1
        omega
      rcases hM.2 x a.1 z c.1 ne with h | h
      · exact absurd (c.2.2.1 ▸ h) a.2.2.2.1
      · have h3 : d L0 < d (L0 ⊔ z.1 : W) := dlt le_sup_left fun k =>
          c.2.2.2 (eqf (le_trans le_sup_right k) (by rw [c.2.1, hL]))
        exact (eqf (sup_le a.2.2.2.2 h) (by rw [a.2.2.1]; omega)).symm
    have wz : ∑ x ∈ ZR, w x = ZR.card := by
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun x hx => wa x ?_ ?_
      · intro e
        have h := (mZR x hx).2.2
        rw [e] at h
        exact h.2 rfl
      · intro h
        have c := mZR x hx
        exact c.2.2.2 (eqf (c.2.2.1 ▸ h) (by rw [c.2.1, hL]))
    have wu : ∑ x ∈ Y, w x = r * B0.card + BA.card := by
      rw [← sum_filter_add_sum_filter_not Y (fun x => x.1 ≤ x.2)]
      have e1 : ∑ x ∈ B0, w x = r * B0.card := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun x hx => wf x (mY x (mem_filter.1 hx).1).2.1 (mem_filter.1 hx).2
      have e2 : ∑ x ∈ BA, w x = BA.card := by
        rw [card_eq_sum_ones]
        refine sum_congr rfl fun x hx => wa x (fun e => ?_) (mem_filter.1 hx).2
        have h := (mY x (mem_filter.1 hx).1).2.1
        rw [e] at h
        change d L0 = 1 at h
        omega
      exact congrArg₂ (· + ·) e1 e2
    rw [wu, wz]
    rcases B0.eq_empty_or_nonempty with he | ⟨b0, hb0⟩
    · have : B0.card = 0 := by rw [he, card_empty]
      have h1 := E.1
      rw [this, mul_zero]
      omega
    have cB0 : B0.card ≤ q ^ 2 := by
      rw [← card_fst _ same]
      have hb := mY b0 (mB0 b0 hb0).1
      refine off (U := L0) (B := b0.2) hb.2.2.2.2 hL hb.2.2.1 _ fun C hC => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
      have a := mY x (mB0 x hx).1
      exact ⟨(mB0 x hx).2.trans (same x hx b0 hb0).le, a.2.1, a.2.2.2.1⟩
    have star : ∀ x ∈ BA, L0 ⊔ x.1 = b0.2 ∨ x.2 = b0.2 := by
      intro x hx
      have a := mY x (mBA x hx).1
      have b := mY b0 (mB0 b0 hb0).1
      have ne : x ≠ b0 := fun e => (mBA x hx).2 (e ▸ (mB0 b0 hb0).2)
      rcases hM.2 x a.1 b0 b.1 ne with h | h
      · exact .inl (up x (mBA x hx).1 b0.2 b.2.2.1 b.2.2.2.2 h)
      · exact .inr ((up b0 (mB0 b0 hb0).1 x.2 a.2.2.1 a.2.2.2.2 h).symm.trans (self b0 hb0))
    have cBA : BA.card ≤ 2 := by
      have sub : BA ⊆ (BA.filter fun x => L0 ⊔ x.1 = b0.2) ∪ (BA.filter fun x => x.2 = b0.2) := by
        intro x hx
        rcases star x hx with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
      have b1 : (BA.filter fun x => L0 ⊔ x.1 = b0.2).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        exact E.2.1 x hx.1 y hy.1 (hx.2.trans hy.2.symm)
      have b2 : (BA.filter fun x => x.2 = b0.2).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        exact E.2.2 x hx.1 y hy.1 (hx.2.trans hy.2.symm)
      have h1 := card_le_card sub
      have h2 := card_union_le (BA.filter fun x => L0 ⊔ x.1 = b0.2) (BA.filter fun x => x.2 = b0.2)
      omega
    have h5 : r * B0.card ≤ r * q ^ 2 := Nat.mul_le_mul_left _ cB0
    rcases ZR.eq_empty_or_nonempty with hz | ⟨z, hz⟩
    · have : ZR.card = 0 := by rw [hz, card_empty]
      omega
    have : BA.card ≤ 1 := card_le_one.2 fun x hx y hy =>
      E.2.2 x hx y hy ((viaZ z hz x (mBA x hx).1).trans (viaZ z hz y (mBA y hy).1).symm)
    omega
  have su : ∀ s t : Finset (W × W), ∑ x ∈ s ∪ t, w x ≤ ∑ x ∈ s, w x + ∑ x ∈ t, w x :=
    fun s t => by
      rw [← sum_union_inter]
      exact Nat.le_add_right _ _
  have wX : ∑ x ∈ X, w x ≤ r * ((q + 1) * (q + 1)) := by
    have e : ∑ x ∈ X, w x = r * X.card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx => ?_
      rw [hX, mem_filter] at hx
      exact wf x (m1 x hx.1).2.1 (hx.2.1.trans hx.2.2)
    rw [e]
    exact Nat.mul_le_mul_left _ cX
  have s1 : ∑ x ∈ T1, w x ≤ ∑ x ∈ X, w x + ∑ x ∈ U, w x + ∑ x ∈ Y, w x := by
    have sub : T1 ⊆ (X ∪ U) ∪ Y := by
      intro x hx
      by_cases a : x.1 ≤ L0
      · by_cases b : L0 ≤ x.2
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, a, b⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hx, a, (adj0 x hx).resolve_left a⟩)
    have h1 := sum_le_sum_of_subset (f := w) sub
    have h2 := su (X ∪ U) Y
    have h3 := su X U
    omega
  have s2 : ∑ x ∈ T2, w x ≤ g + ∑ x ∈ ZL, w x + ∑ x ∈ ZR, w x := by
    have sub : T2 ⊆ {(L0, L0)} ∪ ZL ∪ ZR := by
      intro x hx
      by_cases e : x = (L0, L0)
      · exact mem_union_left _ (mem_union_left _ (mem_singleton.2 e))
      have a := m2 x hx
      rcases hM.2 x a.1 (L0, L0) h0 e with h | h
      · have e1 : x.1 = L0 := eqf h (by rw [a.2.1, hL])
        exact mem_union_left _ (mem_union_right _
          (mem_filter.2 ⟨hx, e1, fun e2 => e (Prod.ext e1 e2)⟩))
      · have e2 : x.2 = L0 := (eqf h (by rw [a.2.2, hL])).symm
        exact mem_union_right _ (mem_filter.2 ⟨hx, e2, fun e1 => e (Prod.ext e1 e2)⟩)
    have h1 := sum_le_sum_of_subset (f := w) sub
    have h2 := su ({(L0, L0)} ∪ ZL) ZR
    have h3 := su {(L0, L0)} ZL
    rw [sum_singleton, hg] at h3
    omega
  have sT : ∑ x ∈ T1, w x + ∑ x ∈ T2, w x = ∑ x ∈ M, w x := sum_filter_add_sum_filter_not _ _ _
  have : r * (q + 1) * (q + 1) = r * ((q + 1) * (q + 1)) := mul_assoc _ _ _
  omega
/-- The number of matrices with a given image and kernel, when they square to zero. -/
noncomputable def wt (x : W × W) : ℕ :=
  if x.1 ≤ x.2 then ∏ i : Fin (d x.1), (q ^ d x.1 - q ^ (i : ℕ)) else 1

theorem wt1 {x : W × W} (h : d x.1 = 1) (f : x.1 ≤ x.2) : (wt x : ℕ) = q - 1 := by
  rw [wt, if_pos f, h]
  simp

theorem wt2 {x : W × W} (h : d x.1 = 2) (f : x.1 ≤ x.2) :
    (wt x : ℕ) = (q ^ 2 - 1) * (q ^ 2 - q) := by
  rw [wt, if_pos f, h]
  simp [Fin.prod_univ_two]

theorem wmodel (T : Finset (W × W)) (hT : IsCl T) :
    ∑ x ∈ T, wt x + 2 * q ^ 2 ≤ q ^ 4 + 2 * q ^ 3 + 3 := by
  have h2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hr1 : 1 ≤ r := by omega
  have gv : (q ^ 2 - 1) * (q ^ 2 - q) = (r ^ 2 + 2 * r) * (r ^ 2 + r) := by
    have a : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    rw [hr]
    congr 1 <;> omega
  by_cases diag : ∃ x ∈ T, d x.1 = 2 ∧ x.1 = x.2
  · obtain ⟨z, hz, h2z, e⟩ := diag
    have hz' : (z.1, z.1) = z := Prod.ext rfl e
    have no3 : ∀ x ∈ T, d x.1 ≠ 3 := by
      intro x hx h3
      have ne : x ≠ z := fun k => by rw [k] at h3; omega
      have dx : d x.2 = 1 := by have := (hT.1 x hx).1; omega
      have dz : d z.2 = 2 := by rw [← e, h2z]
      rcases hT.2 x hx z hz ne with h | h
      · have := finrank_mono (R := F) h
        omega
      · have := finrank_mono (R := F) h
        omega
    have key := wdiag hT no3 (L0 := z.1) (by rwa [hz']) h2z wt
      ((q ^ 2 - 1) * (q ^ 2 - q)) r hr (wt2 h2z le_rfl)
      (fun x h f => by rw [wt1 h f]; omega) (fun x _ f => if_neg f)
    rw [gv] at key
    have e1 : (r ^ 2 + 2 * r) * (r ^ 2 + r) + r * (q + 1) * (q + 1) + 2 * (r * q ^ 2 + 2)
        + 2 * q ^ 2 = q ^ 4 + 2 * q ^ 3 + 3 := by
      rw [hr]
      ring
    omega
  have le : ∀ x ∈ T, wt x ≤ r := by
    intro x hx
    by_cases f : x.1 ≤ x.2
    · have v := hT.1 x hx
      have := v.1
      have := v.2.1
      have := v.2.2
      have := finrank_mono (R := F) f
      by_cases h1 : d x.1 = 1
      · rw [wt1 h1 f]
        omega
      have h2x : d x.1 = 2 := by omega
      exact absurd ⟨x, hx, h2x, eqf f (by omega)⟩ diag
    · rw [wt, if_neg f]
      exact hr1
  have s : ∑ x ∈ T, wt x ≤ T.card * r := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul T _ r le
  have m := Nat.mul_le_mul_right r (model T hT)
  have e2 : (3 * q ^ 2 + 2 * q + 6) * r + 2 * q ^ 2 ≤ q ^ 4 + 2 * q ^ 3 + 3 := by
    obtain ⟨s', hs⟩ : ∃ s', r = s' + 1 := ⟨r - 1, by omega⟩
    rw [hr, hs]
    nlinarith [Nat.zero_le (s' ^ 3), Nat.zero_le (s' ^ 4), Nat.zero_le (s' ^ 2)]
  omega

/-! ### The graph -/

/-- Nonzero zero-divisors. -/
def IsVertex (x : Mt) : Prop := x ≠ 0 ∧ ∃ y ≠ 0, x * y = 0 ∨ y * x = 0

/-- The zero-divisor graph of `M₄(F)`. -/
def mzdg (F : Type*) [Field F] :
    SimpleGraph {x : Matrix (Fin 4) (Fin 4) F // IsVertex x} :=
  SimpleGraph.fromRel fun x y => x.1 * y.1 = 0

theorem fiber_le (a : W × W) (s : Finset Mt) (hs : ∀ x ∈ s, pr x = a) (f : a.1 ≤ a.2)
    (ha : d a.1 + d a.2 = 4) : s.card ≤ ∏ i : Fin (d a.1), (q ^ d a.1 - q ^ (i : ℕ)) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl a.2
  have dC : d C = d a.1 := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    rw [finrank_fin_fun] at this
    omega
  let b := finBasisOfFinrankEq F C dC
  have mem : ∀ x ∈ s, ∀ v : V, x *ᵥ v ∈ a.1 := fun x hx v => by
    have h : LinearMap.range x.mulVecLin = a.1 := congrArg Prod.fst (hs x hx)
    rw [← h]
    exact ⟨v, rfl⟩
  have ker : ∀ x ∈ s, LinearMap.ker x.mulVecLin = a.2 := fun x hx => congrArg Prod.snd (hs x hx)
  have li : ∀ x : s, LinearIndependent F
      (fun i => (⟨(x : Mt) *ᵥ (b i : V), mem x x.2 _⟩ : a.1)) := by
    intro x
    have dis : Disjoint C (LinearMap.ker (x : Mt).mulVecLin) := by
      rw [ker x x.2]
      exact hC.disjoint.symm
    have h1 : LinearIndependent F (fun i => (b i : V)) :=
      b.linearIndependent.map' C.subtype (ker_subtype C)
    have h2 : LinearIndependent F (fun i => (x : Mt).mulVecLin (b i : V)) := by
      refine h1.map ?_
      refine dis.mono_left (span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact (b i).2
    exact LinearIndependent.of_comp a.1.subtype h2
  let φ : s → {t : Fin (d a.1) → a.1 // LinearIndependent F t} := fun x => ⟨_, li x⟩
  have inj : Function.Injective φ := by
    intro x y e
    have e' : ∀ i, (x : Mt) *ᵥ (b i : V) = (y : Mt) *ᵥ (b i : V) := fun i =>
      congrArg Subtype.val (congrFun (congrArg Subtype.val e) i)
    have onC : ∀ c ∈ C, (x : Mt) *ᵥ c = (y : Mt) *ᵥ c := by
      intro c hc
      have h : (x : Mt).mulVecLin ∘ₗ C.subtype = (y : Mt).mulVecLin ∘ₗ C.subtype :=
        b.ext fun i => e' i
      exact LinearMap.congr_fun h ⟨c, hc⟩
    refine Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
    obtain ⟨k, hk, c, hc, rfl⟩ := mem_sup.1 (show v ∈ a.2 ⊔ C by
      rw [hC.sup_eq_top]; exact mem_top)
    have zx : (x : Mt) *ᵥ k = 0 := by
      have : k ∈ LinearMap.ker (x : Mt).mulVecLin := by rw [ker x x.2]; exact hk
      exact this
    have zy : (y : Mt) *ᵥ k = 0 := by
      have : k ∈ LinearMap.ker (y : Mt).mulVecLin := by rw [ker y y.2]; exact hk
      exact this
    simp only [Matrix.toLin'_apply, mulVec_add, zx, zy, onC c hc]
  have h := Nat.card_le_card_of_injective φ inj
  rw [Nat.card_eq_finsetCard, card_linearIndependent le_rfl] at h
  exact h

/-- The block matrix with lower left block `m`. -/
def bl (m : Fin 2 × Fin 2 → F) : Mt :=
  !![0, 0, 0, 0; 0, 0, 0, 0; m (0, 0), m (0, 1), 0, 0; m (1, 0), m (1, 1), 0, 0]

theorem bl_inj : Function.Injective (bl : (Fin 2 × Fin 2 → F) → Mt) := by
  intro a b e
  funext ⟨i, j⟩
  have h : ∀ k l, bl a k l = bl b k l := fun k l => by rw [e]
  fin_cases i <;> fin_cases j
  · exact h 2 0
  · exact h 2 1
  · exact h 3 0
  · exact h 3 1

theorem bl_zero : (bl 0 : Mt) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bl]

theorem bl_bl (a b : Fin 2 × Fin 2 → F) : bl a * bl b = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bl, Matrix.mul_apply, Fin.sum_univ_four]

theorem bl_vmv (m : Fin 2 × Fin 2 → F) {u h : V} (h0 : u 0 = 0) (h1 : u 1 = 0) :
    bl m * vecMulVec u h = 0 := by
  ext i j
  fin_cases i <;> simp [bl, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_four, h0, h1]

theorem vmv_bl (m : Fin 2 × Fin 2 → F) {u h : V} (h2 : h 2 = 0) (h3 : h 3 = 0) :
    vecMulVec u h * bl m = 0 := by
  ext i j
  fin_cases j <;> simp [bl, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_four, h2, h3]

/-- The flags of `TA` lying outside the block. -/
noncomputable def TA' : Finset Mt :=
  (Fintype.piFinset (![univ, univ, univ.erase 0, {0}] : Fin 4 → Finset F)).image
    fun a => vecMulVec (un 3) a

theorem mem_TA' {x : Mt} (hx : x ∈ (TA' : Finset Mt)) :
    ∃ a : V, a 2 ≠ 0 ∧ a 3 = 0 ∧ x = vecMulVec (un 3) a := by
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
  rw [Fintype.mem_piFinset] at ha
  exact ⟨a, by simpa using ha 2, by simpa using ha 3, rfl⟩

theorem TA'_sub {x : Mt} (hx : x ∈ (TA' : Finset Mt)) : x ∈ (TA ∪ TB ∪ TC : Finset Mt) := by
  obtain ⟨a, h2, h3, rfl⟩ := mem_TA' hx
  refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨a, ?_, rfl⟩))
  rw [mem_erase, Fintype.mem_piFinset]
  refine ⟨fun h => h2 (by rw [h]; rfl), fun i => ?_⟩
  fin_cases i <;> simp [h3]

theorem TC_sub {x : Mt} (hx : x ∈ (TC : Finset Mt)) : x ∈ (TA ∪ TB ∪ TC : Finset Mt) :=
  mem_union_right _ hx

/-- The four antiflags. -/
noncomputable def TN : Finset Mt := univ.image fun i : Fin 4 => vecMulVec (nu i : V) (nh i)

/-- The extremal clique. -/
noncomputable def L : Finset Mt := (univ.erase 0).image bl ∪ TA' ∪ TC ∪ TN

theorem L_card : (L : Finset Mt).card + 2 * q ^ 2 = q ^ 4 + 2 * q ^ 3 + 3 := by
  have h2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have c1 : ((univ.erase 0).image (bl : (Fin 2 × Fin 2 → F) → Mt)).card + 1 = q ^ 4 := by
    rw [card_image_of_injective _ bl_inj, card_erase_add_one (mem_univ _), card_univ,
      Fintype.card_fun]
    simp
  have c2 : (TA' : Finset Mt).card = r * q ^ 2 := by
    rw [TA', card_image_of_injective, Fintype.card_piFinset]
    · simp [Fin.prod_univ_four, hr]
      ring
    · intro a b e
      funext j
      have := congrFun (congrFun e 3) j
      simpa [vecMulVec_apply, un] using this
  have c3 : (TC : Finset Mt).card = r * q ^ 2 := by
    rw [TC, card_image_of_injective, Fintype.card_piFinset]
    · simp [Fin.prod_univ_four, hr]
      ring
    · intro a b e
      funext j
      have := congrFun (congrFun e j) 0
      simpa [vecMulVec_apply, un] using this
  have c4 : (TN : Finset Mt).card = 4 := by
    rw [TN, card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j e
    have e' : (ex (Fin.castLE (by omega) i) : Mt) = ex (Fin.castLE (by omega) j) := by
      have h : ∀ k : Fin 4, (ex (Fin.castLE (by omega) k) : Mt) = vecMulVec (nu k) (nh k) := by
        intro k
        fin_cases k <;> rfl
      rw [h, h]
      exact e
    have := ex_inj (F := F) (Fin.castLE (by omega) i) (Fin.castLE (by omega) j)
      (by rw [← e']; exact (assocSetoid F).iseqv.refl _)
    exact Fin.castLE_injective _ this
  have d12 : Disjoint ((univ.erase 0).image (bl : (Fin 2 × Fin 2 → F) → Mt)) TA' := by
    refine disjoint_left.2 fun x hx hy => ?_
    obtain ⟨m, _, rfl⟩ := mem_image.1 hx
    obtain ⟨a, a2, _, e⟩ := mem_TA' hy
    have := congrFun (congrFun e 3) 2
    simp [bl, vecMulVec_apply, un] at this
    exact a2 this.symm
  have d3 : Disjoint ((univ.erase 0).image (bl : (Fin 2 × Fin 2 → F) → Mt) ∪ TA') TC := by
    refine disjoint_left.2 fun x hx hy => ?_
    obtain ⟨w, _, w1, e⟩ := mem_TC hy
    have row : x 1 0 = 0 := by
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨m, _, rfl⟩ := mem_image.1 hx
        simp [bl]
      · obtain ⟨a, _, _, rfl⟩ := mem_TA' hx
        simp [vecMulVec_apply, un]
    rw [e] at row
    exact w1 (by simpa [vecMulVec_apply, un] using row)
  have d4 : Disjoint ((univ.erase 0).image (bl : (Fin 2 × Fin 2 → F) → Mt) ∪ TA' ∪ TC) TN := by
    refine disjoint_left.2 fun x hx hy => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.1 hy
    refine N_sq (F := F) i ?_
    rcases mem_union.1 hx with hx | hx
    rotate_left
    · exact flags_sq (TC_sub hx)
    rcases mem_union.1 hx with hx | hx
    rotate_left
    · exact flags_sq (TA'_sub hx)
    obtain ⟨m, _, e⟩ := mem_image.1 hx
    rw [← e]
    exact bl_bl m m
  rw [L, card_union_of_disjoint d4, card_union_of_disjoint d3, card_union_of_disjoint d12, c2, c3,
    c4]
  have e : r * q ^ 2 + r * q ^ 2 + 2 * q ^ 2 = 2 * q ^ 3 := by
    rw [hr]
    ring
  omega

theorem bl_N (m : Fin 2 × Fin 2 → F) (i : Fin 4) :
    bl m * vecMulVec (nu i) (nh i) = 0 ∨ vecMulVec (nu i : V) (nh i) * bl m = 0 := by
  fin_cases i
  · exact .inr (vmv_bl m (by simp [nh, un]) (by simp [nh, un]))
  · exact .inl (bl_vmv m (by simp [nu, un]) (by simp [nu, un]))
  · exact .inl (bl_vmv m (by simp [nu, un]) (by simp [nu, un]))
  · exact .inr (vmv_bl m (by simp [nh, un]) (by simp [nh, un]))

theorem L_adj {x y : Mt} (hx : x ∈ (L : Finset Mt)) (hy : y ∈ (L : Finset Mt)) (h : x ≠ y) :
    x * y = 0 ∨ y * x = 0 := by
  have cls : ∀ z ∈ (L : Finset Mt), (∃ m, z = bl m) ∨ (z ∈ (TA' : Finset Mt) ∨
      z ∈ (TC : Finset Mt)) ∨ ∃ i, z = vecMulVec (nu i) (nh i) := by
    intro z hz
    simp only [L, mem_union] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · obtain ⟨m, _, e⟩ := mem_image.1 hz
      exact .inl ⟨m, e.symm⟩
    · exact .inr (.inl (.inl hz))
    · exact .inr (.inl (.inr hz))
    · obtain ⟨i, _, e⟩ := mem_image.1 hz
      exact .inr (.inr ⟨i, e.symm⟩)
  have sub : ∀ z : Mt, z ∈ (TA' : Finset Mt) ∨ z ∈ (TC : Finset Mt) →
      z ∈ (TA ∪ TB ∪ TC : Finset Mt) := fun z hz => hz.elim TA'_sub TC_sub
  have mixed : ∀ (m : Fin 2 × Fin 2 → F) (z : Mt), z ∈ (TA' : Finset Mt) ∨ z ∈ (TC : Finset Mt) →
      bl m * z = 0 ∨ z * bl m = 0 := by
    intro m z hz
    rcases hz with hz | hz
    · obtain ⟨a, _, _, rfl⟩ := mem_TA' hz
      exact .inl (bl_vmv m (by simp [un]) (by simp [un]))
    · obtain ⟨w, _, _, rfl⟩ := mem_TC hz
      exact .inr (vmv_bl m (by simp [un]) (by simp [un]))
  rcases cls x hx with ⟨m, rfl⟩ | hx' | ⟨i, rfl⟩ <;>
    rcases cls y hy with ⟨n, rfl⟩ | hy' | ⟨j, rfl⟩
  · exact .inl (bl_bl m n)
  · exact mixed m y hy'
  · exact bl_N m j
  · exact (mixed n x hx').symm
  · exact flags_adj (sub _ hx') (sub _ hy')
  · exact flags_N j (sub _ hx')
  · exact (bl_N n i).symm
  · exact (flags_N i (sub _ hy')).symm
  · exact N_adj i j fun e => h (by rw [e])

theorem L_ne {x : Mt} (hx : x ∈ (L : Finset Mt)) : x ≠ 0 := by
  simp only [L, mem_union] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
    intro e
    exact (mem_erase.1 hm).1 (bl_inj (e.trans bl_zero.symm))
  · obtain ⟨a, a2, _, rfl⟩ := mem_TA' hx
    exact vmv_ne (un_ne 3) fun e => a2 (by rw [e]; rfl)
  · obtain ⟨w, _, w1, rfl⟩ := mem_TC hx
    exact vmv_ne (fun e => w1 (by rw [e]; rfl)) (un_ne 0)
  · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact vmv_ne (nu_ne i) (nh_ne i)

/-- The clique number of the zero-divisor graph of `M₄(F_q)`. -/
theorem cliqueNum_mzdg :
    (mzdg F).cliqueNum = Fintype.card F ^ 4 + 2 * Fintype.card F ^ 3
      - 2 * Fintype.card F ^ 2 + 3 := by
  have h2 : 2 ≤ q := Fintype.one_lt_card
  have h23 : 2 * q ^ 2 ≤ 2 * q ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have up : (mzdg F).cliqueNum + 2 * q ^ 2 ≤ q ^ 4 + 2 * q ^ 3 + 3 := by
    obtain ⟨s, hs⟩ := (mzdg F).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    set R : Finset Mt := s.image Subtype.val with hR
    have hcard : R.card = s.card := card_image_of_injective _ Subtype.val_injective
    rw [← hcard]
    have vert : ∀ x ∈ R, x ≠ 0 ∧ x.det = 0 := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := mem_image.1 hx
      refine ⟨v.2.1, ?_⟩
      by_contra hd
      obtain ⟨y, hy, h⟩ := v.2.2
      exact hy (eq_zero_of_det hd h)
    have hadj : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → x * y = 0 ∨ y * x = 0 := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
      exact (hs.isClique ha hb fun h => hxy (h ▸ rfl)).2
    set T := R.image pr with hT
    have cl : IsCl T := by
      refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
        exact valid_pr (vert x hx).1 (vert x hx).2
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
        rcases hadj x hx y hy (fun h => hab (h ▸ rfl)) with h | h
        · exact .inr ((mul_iff x y).1 h)
        · exact .inl ((mul_iff y x).1 h)
    have fib : R.card ≤ ∑ a ∈ T, wt a := by
      rw [card_eq_sum_card_image pr R]
      refine sum_le_sum fun a ha => ?_
      have v := cl.1 a ha
      by_cases f : a.1 ≤ a.2
      · rw [wt, if_pos f]
        exact fiber_le a _ (fun x hx => (mem_filter.1 hx).2) f v.1
      rw [wt, if_neg f]
      refine card_le_one.2 fun x hx y hy => ?_
      rw [mem_filter] at hx hy
      by_contra hne
      rcases hadj x hx.1 y hy.1 hne with h | h
      · rw [mul_iff, hx.2, hy.2] at h
        exact f h
      · rw [mul_iff, hx.2, hy.2] at h
        exact f h
    have := wmodel T cl
    omega
  have low : (L : Finset Mt).card ≤ (mzdg F).cliqueNum := by
    have big : 1 < (L : Finset Mt).card := by
      have := L_card (F := F)
      have : 2 * q ^ 2 + 2 ≤ q ^ 4 + 2 * q ^ 3 := by
        have : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left h2 4
        omega
      omega
    have vert : ∀ x ∈ (L : Finset Mt), IsVertex x := by
      intro x hx
      obtain ⟨y, hy, hne⟩ := exists_mem_ne big x
      exact ⟨L_ne hx, y, L_ne hy, L_adj hx hy hne.symm⟩
    have hsub : ((L : Finset Mt).subtype IsVertex).card = (L : Finset Mt).card := by
      rw [card_subtype, filter_true_of_mem vert]
    rw [← hsub]
    refine SimpleGraph.IsClique.card_le_cliqueNum (t := (L : Finset Mt).subtype IsVertex) ?_
    intro v hv w hw hvw
    rw [mem_coe, mem_subtype] at hv hw
    exact ⟨hvw, L_adj hv hw fun h => hvw (Subtype.ext h)⟩
  have := L_card (F := F)
  omega

end ZdgMat4
