import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Counting for patterns whose last two letters are adjacent

An occurrence of length `d + 3` whose last two positions are adjacent is given by the set `S` of its
first `d + 2` positions; the last position is `max S + 1`. For `e ≤ d` we give explicit weights on
the pairs of places such that the weighted number of occurrences through two positions `p < r`
depends only on `p` as soon as `p + 2 ≤ r`.
-/

open Finset

namespace LehmerAdj

/-- The number of elements of `S` below `p`. -/
def rk (S : Finset ℕ) (p : ℕ) : ℕ := (S ∩ range p).card

lemma card_between {M s : ℕ} {W : Finset ℕ} (hW : W ⊆ range M) (h : W.card ≤ s) :
    ((powersetCard s (range M)).filter fun S => W ⊆ S).card =
      (M - W.card).choose (s - W.card) := by
  have h1 : (powersetCard (s - W.card) (range M \ W)).card =
      (M - W.card).choose (s - W.card) := by
    rw [card_powersetCard, card_sdiff_of_subset hW, card_range]
  rw [← h1]
  refine card_nbij' (fun S => S \ W) (fun T => T ∪ W) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hS
    simp only [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hS.1.1 (Subset.refl _), by rw [card_sdiff_of_subset hS.2, hS.1.2]⟩
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    have hd : Disjoint T W := disjoint_left.2 fun x hx => (mem_sdiff.1 (hT.1 hx)).2
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq]
    refine ⟨⟨union_subset (hT.1.trans sdiff_subset) hW, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hT.2]
    omega
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hS
    exact sdiff_union_of_subset hS.2
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    exact union_sdiff_cancel_right (disjoint_left.2 fun x hx => (mem_sdiff.1 (hT.1 hx)).2)

/-- A binomial weight is a sum over marked subsets. -/
lemma mark (P : Finset (Finset ℕ)) (W X : Finset ℕ) (e : ℕ) (h : Finset ℕ → ℚ) :
    ∑ S ∈ P.filter (fun S => W ⊆ S), ((S ∩ X).card.choose e : ℚ) * h S =
      ∑ Z ∈ powersetCard e X, ∑ S ∈ P.filter (fun S => W ∪ Z ⊆ S), h S := by
  have h1 : ∀ S, ((S ∩ X).card.choose e : ℚ) * h S = ∑ _Z ∈ powersetCard e (S ∩ X), h S := by
    intro S
    rw [sum_const, card_powersetCard, nsmul_eq_mul]
  rw [sum_congr rfl fun S _ => h1 S]
  refine sum_comm' fun S Z => ?_
  simp only [mem_filter, mem_powersetCard, subset_inter_iff, union_subset_iff]
  tauto

lemma count_two {M a p r e μ : ℕ} (hpr : p < r) (hr : r < M) (he : e + μ ≤ a) :
    ∑ S ∈ (powersetCard (a + 2) (range M)).filter (fun S => {p, r} ⊆ S),
        ((rk S p).choose e : ℚ) * ((rk S r - 1 - e).choose μ : ℚ) =
      (p.choose e : ℚ) * ((r - 1 - e).choose μ : ℚ) * ((M - 2 - e - μ).choose (a - e - μ) : ℚ) := by
  have h1 := mark (powersetCard (a + 2) (range M)) {p, r} (range p) e
    (fun S => ((rk S r - 1 - e).choose μ : ℚ))
  unfold rk at h1 ⊢
  rw [h1]
  have h2 : ∀ Z ∈ powersetCard e (range p),
      ∑ S ∈ (powersetCard (a + 2) (range M)).filter (fun S => {p, r} ∪ Z ⊆ S),
        (((S ∩ range r).card - 1 - e).choose μ : ℚ) =
      ((r - 1 - e).choose μ : ℚ) * ((M - 2 - e - μ).choose (a - e - μ) : ℚ) := by
    intro Z hZ
    obtain ⟨hZp, hZc⟩ := mem_powersetCard.1 hZ
    have hZlt : ∀ x ∈ Z, x < p := fun x hx => mem_range.1 (hZp hx)
    have hpZ : p ∉ Z := fun h => lt_irrefl _ (hZlt p h)
    have hrZ : r ∉ Z := fun h => by have := hZlt r h; omega
    have hins : insert p Z ⊆ range r := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_range.2 hpr
      · have := hZlt x hx; exact mem_range.2 (by omega)
    have hic : (insert p Z).card = e + 1 := by rw [card_insert_of_notMem hpZ, hZc]
    have h3 : ∀ S ∈ (powersetCard (a + 2) (range M)).filter (fun S => {p, r} ∪ Z ⊆ S),
        (((S ∩ range r).card - 1 - e).choose μ : ℚ) =
          ((S ∩ (range r \ insert p Z)).card.choose μ : ℚ) * 1 := by
      intro S hS
      have hS2 := (mem_filter.1 hS).2
      have h4 : insert p Z ⊆ S ∩ range r := by
        refine subset_inter ?_ hins
        intro x hx
        apply hS2
        rcases mem_insert.1 hx with rfl | hx
        · simp
        · exact mem_union_right _ hx
      have h5 : S ∩ (range r \ insert p Z) = (S ∩ range r) \ insert p Z := by
        ext x; simp only [mem_inter, mem_sdiff]; tauto
      rw [mul_one, h5, card_sdiff_of_subset h4, hic]
      congr 2
      omega
    rw [sum_congr rfl h3, mark]
    have h6 : ∀ Y ∈ powersetCard μ (range r \ insert p Z),
        ∑ S ∈ (powersetCard (a + 2) (range M)).filter (fun S => {p, r} ∪ Z ∪ Y ⊆ S), (1 : ℚ) =
          ((M - 2 - e - μ).choose (a - e - μ) : ℚ) := by
      intro Y hY
      obtain ⟨hY1, hYc⟩ := mem_powersetCard.1 hY
      have hY2 : ∀ x ∈ Y, x < r ∧ x ≠ p ∧ x ∉ Z := by
        intro x hx
        have := mem_sdiff.1 (hY1 hx)
        simp only [mem_range, mem_insert, not_or] at this
        exact ⟨this.1, this.2.1, this.2.2⟩
      have hc : ({p, r} ∪ Z ∪ Y).card = 2 + e + μ := by
        rw [card_union_of_disjoint, card_union_of_disjoint, hZc, hYc, card_pair hpr.ne]
        · rw [disjoint_left]
          intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · exact hpZ
          · rw [mem_singleton.1 hx]; exact hrZ
        · rw [disjoint_right]
          intro x hx
          have := hY2 x hx
          simp only [mem_union, mem_insert, mem_singleton, not_or]
          exact ⟨⟨this.2.1, by omega⟩, this.2.2⟩
      have hsub : {p, r} ∪ Z ∪ Y ⊆ range M := by
        intro x hx
        simp only [mem_union, mem_insert, mem_singleton] at hx
        rw [mem_range]
        rcases hx with ((rfl | rfl) | hx) | hx
        · omega
        · omega
        · have := hZlt x hx; omega
        · have := (hY2 x hx).1; omega
      rw [sum_const, card_between hsub (by omega), hc, nsmul_eq_mul, mul_one]
      congr 2 <;> omega
    rw [sum_congr rfl h6, sum_const, card_powersetCard, card_sdiff_of_subset hins, hic, card_range,
      nsmul_eq_mul]
    congr 3
    omega
  rw [sum_congr rfl h2, sum_const, card_powersetCard, card_range, nsmul_eq_mul, mul_assoc]

/-- The weight of a pair of places whose second place is `ν` places after the marked ones. -/
def gam (N D ν : ℕ) : ℚ :=
  1 - ∑ μ ∈ range (D + 1), (-1) ^ (D - μ) * (ν.choose μ : ℚ) / ((N - μ).choose (D - μ) : ℚ)

lemma alt_sum (R D : ℕ) :
    ∑ μ ∈ range (D + 1), (-1 : ℚ) ^ (D - μ) * ((R + 1).choose μ : ℚ) = (R.choose D : ℚ) := by
  have h := congrArg (Int.cast : ℤ → ℚ) (Int.alternating_sum_range_choose_eq_choose (n := R) (m := D))
  push_cast at h
  have h1 : ∀ μ ∈ range (D + 1), (-1 : ℚ) ^ (D - μ) * ((R + 1).choose μ : ℚ) =
      (-1) ^ D * ((-1) ^ μ * ((R + 1).choose μ : ℚ)) := by
    intro μ hμ
    have hle : μ ≤ D := Nat.lt_succ_iff.1 (mem_range.1 hμ)
    have h2 : (-1 : ℚ) ^ D = (-1) ^ (D - μ) * (-1) ^ μ := by rw [← pow_add, Nat.sub_add_cancel hle]
    have h3 : (-1 : ℚ) ^ μ * (-1) ^ μ = 1 := by rw [← mul_pow]; norm_num
    rw [h2]
    linear_combination (-(-1 : ℚ) ^ (D - μ) * ((R + 1).choose μ : ℚ)) * h3
  have h4 : (-1 : ℚ) ^ D * (-1) ^ D = 1 := by rw [← mul_pow]; norm_num
  rw [sum_congr rfl h1, ← mul_sum, h, ← mul_assoc, h4, one_mul]

/-- The weighted number of sets through `p < r`. -/
lemma count_A {N d e p r : ℕ} (hpr : p < r) (hr : r < N) (he : e ≤ d) (hN : d + 2 ≤ N) :
    ∑ S ∈ (powersetCard (d + 2) (range N)).filter (fun S => {p, r} ⊆ S),
        ((rk S p).choose e : ℚ) * gam (N - 2 - e) (d - e) (rk S r - 1 - e) =
      (p.choose e : ℚ) * (((N - 2 - e).choose (d - e) : ℚ) -
        ∑ μ ∈ range (d - e + 1), (-1) ^ (d - e - μ) * ((r - 1 - e).choose μ : ℚ)) := by
  unfold gam
  simp only [mul_sub, mul_one, sum_sub_distrib, mul_sum]
  congr 1
  · have h := count_two (M := N) (a := d) (e := e) (μ := 0) hpr hr (by omega)
    simpa using h
  · rw [sum_comm]
    refine sum_congr rfl fun μ hμ => ?_
    have hle : μ ≤ d - e := Nat.lt_succ_iff.1 (mem_range.1 hμ)
    have h := count_two (M := N) (a := d) (e := e) (μ := μ) hpr hr (by omega)
    have hc : ((N - 2 - e - μ).choose (d - e - μ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h1 : ∀ S ∈ (powersetCard (d + 2) (range N)).filter (fun S => {p, r} ⊆ S),
        ((rk S p).choose e : ℚ) * ((-1) ^ (d - e - μ) * ((rk S r - 1 - e).choose μ : ℚ) /
          ((N - 2 - e - μ).choose (d - e - μ) : ℚ)) =
        (-1) ^ (d - e - μ) / ((N - 2 - e - μ).choose (d - e - μ) : ℚ) *
          (((rk S p).choose e : ℚ) * ((rk S r - 1 - e).choose μ : ℚ)) := fun S _ => by ring
    rw [sum_congr rfl h1, ← mul_sum, h]
    field_simp

/-- The number of sets with largest element `q` through `p < q`. -/
lemma count_B {N d e p q : ℕ} (hpq : p < q) (hq : q < N) (he : e ≤ d) :
    ∑ S ∈ (powersetCard (d + 2) (range N)).filter (fun S => {p, q} ⊆ S),
        (if rk S q = d + 1 then ((rk S p).choose e : ℚ) else 0) =
      (p.choose e : ℚ) * ((q - 1 - e).choose (d - e) : ℚ) := by
  have h := count_two (M := q + 1) (a := d) (e := e) (μ := 0) hpq (by omega) (by omega)
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero] at h
  rw [show q + 1 - 2 - e = q - 1 - e by omega] at h
  rw [← h, ← sum_filter, filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [mem_filter, mem_powersetCard]
  have hins : ∀ S : Finset ℕ, S ∩ range (q + 1) = S → q ∈ S → S = insert q (S ∩ range q) := by
    intro S h1 h2
    ext x
    have h3 : x ∈ S → x < q + 1 := fun hx => by
      rw [← h1] at hx; exact mem_range.1 (mem_inter.1 hx).2
    simp only [mem_insert, mem_inter, mem_range]
    constructor
    · intro hx; have := h3 hx
      by_cases hxq : x = q
      · exact Or.inl hxq
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (rfl | hx)
      · exact h2
      · exact hx.1
  have hnot : ∀ S : Finset ℕ, q ∉ S ∩ range q := fun S h => by simp at h
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hqS : q ∈ S := h3 (by simp)
    have h5 : insert q (S ∩ range q) = S := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact hqS
        · exact (mem_inter.1 hx).1
      · rw [card_insert_of_notMem (hnot S), h2]
        unfold rk at h4
        omega
    refine ⟨⟨?_, h2⟩, h3⟩
    intro x hx
    rw [← h5] at hx
    rcases mem_insert.1 hx with rfl | hx
    · simp
    · have := mem_range.1 (mem_inter.1 hx).2; exact mem_range.2 (by omega)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hqS : q ∈ S := h3 (by simp)
    refine ⟨⟨fun x hx => ?_, h2⟩, h3, ?_⟩
    · have := mem_range.1 (h1 hx); exact mem_range.2 (by omega)
    · have h5 := congrArg card (hins S (inter_eq_left.2 h1) hqS)
      rw [card_insert_of_notMem (hnot S), h2] at h5
      unfold rk
      omega

/-! ### The total weight -/

lemma sum_gt {N p : ℕ} (f : ℕ → ℚ) :
    ∑ r ∈ range N, (if p < r then f r else 0) = ∑ u ∈ range (N - (p + 1)), f (p + 1 + u) := by
  rw [← sum_filter, ← sum_Ico_eq_sum_range]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_range, mem_Ico]
  omega

lemma tel {M : ℕ} (a b X : ℕ → ℚ) (s : ℚ) (h1 : ∀ u, u + 1 < M → a (u + 1) + b u = s)
    (h2 : ∀ u, u + 1 = M → b u = s) :
    ∑ u ∈ range M, (a u * X u + b u * X (u + 1)) =
      s * ∑ u ∈ range (M + 1), X u + ((if 0 < M then a 0 else 0) - s) * X 0 := by
  cases M with
  | zero => simp
  | succ M =>
    have h3 : ∑ u ∈ range M, a (u + 1) * X (u + 1) + ∑ u ∈ range M, b u * X (u + 1) =
        s * ∑ u ∈ range M, X (u + 1) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [← h1 u (by have := mem_range.1 hu; omega)]
      ring
    rw [sum_add_distrib, sum_range_succ' (fun u => a u * X u), sum_range_succ (fun u => b u * X (u + 1)),
      sum_range_succ' X (M + 1), sum_range_succ (fun u => X (u + 1)), h2 M rfl]
    simp only [Nat.succ_pos, ite_true]
    linear_combination h3

/-- The weighted number of descents of an occurrence with first positions `S`; `X p r` stands for
the indicator of a descent from `p` to `r`. -/
def pairSum (N d e : ℕ) (X : ℕ → ℕ → ℚ) (S : Finset ℕ) : ℚ :=
  ∑ p ∈ S, ∑ r ∈ S, if p < r then
    ((rk S p).choose e : ℚ) * (gam (N - 2 - e) (d - e) (rk S r - 1 - e) * X p r +
      if rk S r = d + 1 then X p (r + 1) else 0) else 0

lemma sum_pairs (N s : ℕ) (F : Finset ℕ → ℕ → ℕ → ℚ) :
    ∑ S ∈ powersetCard s (range N), ∑ p ∈ S, ∑ r ∈ S, F S p r =
      ∑ p ∈ range N, ∑ r ∈ range N,
        ∑ S ∈ (powersetCard s (range N)).filter (fun S => {p, r} ⊆ S), F S p r := by
  have h1 : ∑ S ∈ powersetCard s (range N), ∑ p ∈ S, ∑ r ∈ S, F S p r =
      ∑ p ∈ range N, ∑ S ∈ (powersetCard s (range N)).filter (fun S => p ∈ S), ∑ r ∈ S, F S p r := by
    refine sum_comm' fun S p => ?_
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.1.1 h.2⟩, fun h => ⟨h.1.1, h.1.2⟩⟩
  rw [h1]
  refine sum_congr rfl fun p _ => sum_comm' fun S r => ?_
  simp only [mem_filter, mem_powersetCard, insert_subset_iff, singleton_subset_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.1.2, h.2⟩, h.1.1.1 h.2⟩, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2⟩⟩

/-- **Key identity.** The weighted number of descents over all occurrences is a sum over single
positions and adjacent pairs of positions. -/
theorem sum_pairSum {N d e : ℕ} (he : e ≤ d) (hN : d + 2 ≤ N) :
    ∃ t : ℕ → ℚ, ∀ X : ℕ → ℕ → ℚ,
      ∑ S ∈ powersetCard (d + 2) (range N), pairSum N d e X S =
        ∑ p ∈ range N, ((p.choose e : ℚ) * ((N - 2 - e).choose (d - e) : ℚ) *
          (∑ r ∈ range (N + 1), if p < r then X p r else 0) + t p * X p (p + 1)) := by
  let A : ℕ → ℕ → ℚ := fun p r => (p.choose e : ℚ) * (((N - 2 - e).choose (d - e) : ℚ) -
    ∑ μ ∈ range (d - e + 1), (-1) ^ (d - e - μ) * ((r - 1 - e).choose μ : ℚ))
  let B : ℕ → ℕ → ℚ := fun p q => (p.choose e : ℚ) * ((q - 1 - e).choose (d - e) : ℚ)
  refine ⟨fun p => (if 0 < N - (p + 1) then A p (p + 1 + 0) else 0) -
    (p.choose e : ℚ) * ((N - 2 - e).choose (d - e) : ℚ), fun X => ?_⟩
  unfold pairSum
  rw [sum_pairs]
  refine sum_congr rfl fun p hp => ?_
  have hpN := mem_range.1 hp
  have h1 : ∀ r ∈ range N, ∑ S ∈ (powersetCard (d + 2) (range N)).filter (fun S => {p, r} ⊆ S),
      (if p < r then ((rk S p).choose e : ℚ) * (gam (N - 2 - e) (d - e) (rk S r - 1 - e) * X p r +
        if rk S r = d + 1 then X p (r + 1) else 0) else 0) =
      if p < r then A p r * X p r + B p r * X p (r + 1) else 0 := by
    intro r hr
    have hrN := mem_range.1 hr
    split_ifs with hpr
    · have hA := count_A hpr hrN he hN
      have hB := count_B hpr hrN he
      show _ = (p.choose e : ℚ) * _ * X p r + (p.choose e : ℚ) * _ * X p (r + 1)
      rw [← hA, ← hB, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    · exact sum_const_zero
  rw [sum_congr rfl h1, sum_gt, sum_gt, show N + 1 - (p + 1) = N - (p + 1) + 1 by omega]
  refine (tel (fun u => A p (p + 1 + u)) (fun u => B p (p + 1 + u)) (fun u => X p (p + 1 + u)) _
    ?_ ?_)
  · intro u hu
    show (p.choose e : ℚ) * _ + (p.choose e : ℚ) * _ = _
    rcases lt_or_ge p e with hpe | hpe
    · rw [Nat.choose_eq_zero_of_lt hpe]; simp
    · have h2 := alt_sum (p + u - e) (d - e)
      rw [show p + 1 + (u + 1) - 1 - e = p + u - e + 1 by omega, h2,
        show p + 1 + u - 1 - e = p + u - e by omega]
      ring
  · intro u hu
    show (p.choose e : ℚ) * _ = _
    rw [show p + 1 + u - 1 - e = N - 2 - e by omega]

end LehmerAdj
