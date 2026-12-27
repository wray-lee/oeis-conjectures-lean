import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Counting subsets with a given sum in a cyclic group

The rank is `q + 3`. A `(q + 2)`-subset `S` is *closed* if `c - ∑ S` belongs to `S`.
-/

namespace CH

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n] (f : α ≃ ZMod n) (c : ZMod n)

/-- `c - ∑ S` is (the value of) an element of `S`. -/
def Closed (S : Finset α) : Prop := ∃ x ∈ S, ∑ a ∈ S, f a + f x = c

instance (S : Finset α) : Decidable (Closed f c S) := by unfold Closed; infer_instance

/-- The closed `k`-subsets. -/
def cl (k : ℕ) : Finset (Finset α) := (powersetCard k univ).filter fun S => Closed f c S

/-- The `k`-subsets with sum `c`. -/
def blk (k : ℕ) : Finset (Finset α) := (powersetCard k univ).filter fun A => ∑ a ∈ A, f a = c

theorem card_double (d : ZMod n) : #{x : α | f x + f x = d} ≤ 2 := by
  rcases Finset.eq_empty_or_nonempty (univ.filter fun x : α => f x + f x = d) with h | ⟨x0, h0⟩
  · rw [h]; simp
  · have h0' := (mem_filter.1 h0).2
    have h1 := IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod n) (n := 2) (by norm_num)
    refine le_trans (card_le_card_of_injOn (fun x => f x - f x0) (fun x hx => ?_)
      (fun x _ y _ hxy => f.injective (sub_left_injective hxy))) h1
    have hx' := (mem_filter.1 hx).2
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, two_nsmul]
    calc f x - f x0 + (f x - f x0) = (f x + f x) - (f x0 + f x0) := by abel
      _ = 0 := by rw [hx', h0', sub_self]

theorem card_mem (k : ℕ) (a : α) :
    #((powersetCard (k + 1) (univ : Finset α)).filter fun S => a ∈ S) =
      (Fintype.card α - 1).choose k := by
  have h : #(powersetCard k ((univ : Finset α).erase a)) = (Fintype.card α - 1).choose k := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ a), card_univ]
  rw [← h]
  refine card_nbij' (fun S => S.erase a) (fun T => insert a T) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq, subset_univ, true_and] at hS
    simp only [mem_coe, mem_powersetCard]
    exact ⟨erase_subset_erase a (subset_univ S), by rw [card_erase_of_mem hS.2, hS.1]; rfl⟩
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    have ha : a ∉ T := fun h => (mem_erase.1 (hT.1 h)).1 rfl
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq, subset_univ, true_and]
    exact ⟨by rw [card_insert_of_notMem ha, hT.2], mem_insert_self a T⟩
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq] at hS
    exact insert_erase hS.2
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    exact erase_insert fun h => (mem_erase.1 (hT.1 h)).1 rfl

/-- Every `(k + 1)`-subset through `a` is closed or lies in a block through `a`. -/
theorem count_one (k : ℕ) (a : α) : (Fintype.card α - 1).choose k ≤
    #((cl f c (k + 1)).filter fun S => a ∈ S) +
      (k + 1) * #((blk f c (k + 2)).filter fun A => a ∈ A) := by
  rw [← card_mem k a, ← card_filter_add_card_filter_not (s := (powersetCard (k + 1)
    (univ : Finset α)).filter fun S => a ∈ S) (fun S => Closed f c S)]
  refine Nat.add_le_add (le_of_eq ?_) ?_
  · unfold cl; rw [filter_comm]
  · refine card_le_mul_card_image_of_maps_to
      (f := fun S : Finset α => insert (f.symm (c - ∑ a ∈ S, f a)) S) ?_ (k + 1) ?_
    · intro S hS
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
      obtain ⟨⟨h1, h2⟩, h3⟩ := hS
      have hx : f.symm (c - ∑ a ∈ S, f a) ∉ S := by
        intro h
        exact h3 ⟨_, h, by rw [f.apply_symm_apply]; abel⟩
      simp only [blk, mem_filter, mem_powersetCard, subset_univ, true_and]
      refine ⟨⟨by rw [card_insert_of_notMem hx, h1], ?_⟩, mem_insert_of_mem h2⟩
      rw [sum_insert hx, f.apply_symm_apply]; abel
    · intro A hA
      simp only [blk, mem_filter, mem_powersetCard, subset_univ, true_and] at hA
      have h1 : #(A.erase a) = k + 1 := by rw [card_erase_of_mem hA.2, hA.1.1]; rfl
      rw [← h1]
      refine le_trans (card_le_card fun S hS => ?_) (card_image_le (f := fun y => A.erase y))
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
      obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := hS
      have hx : f.symm (c - ∑ a ∈ S, f a) ∉ S := by
        intro h
        exact h4 ⟨_, h, by rw [f.apply_symm_apply]; abel⟩
      refine mem_image.2 ⟨f.symm (c - ∑ a ∈ S, f a), mem_erase.2 ⟨?_, ?_⟩, ?_⟩
      · intro h; exact hx (h ▸ h3)
      · rw [← h5]; exact mem_insert_self _ _
      · rw [← h5]; exact erase_insert hx

theorem sum_two {S : Finset α} {a y : α} (ha : a ∈ S) (hy : y ∈ S.erase a) :
    ∑ b ∈ S, f b = f a + (f y + ∑ b ∈ (S.erase a).erase y, f b) := by
  rw [add_sum_erase _ _ hy, add_sum_erase _ _ ha]

/-- At most `3 C(n - 1, q)` closed `(q + 2)`-subsets contain `a`. -/
theorem count_two (q : ℕ) (a : α) :
    #((cl f c (q + 2)).filter fun S => a ∈ S) ≤ 3 * (Fintype.card α - 1).choose q := by
  have hT : #(powersetCard q ((univ : Finset α).erase a)) = (Fintype.card α - 1).choose q := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ a), card_univ]
  let P := (powersetCard (q + 2) (univ : Finset α)).filter fun S => a ∈ S
  let S1 := P.filter fun S => ∑ b ∈ S, f b + f a = c
  let S2 := P.filter fun S => ∃ x ∈ S.erase a, ∑ b ∈ S, f b + f x = c
  have hsub : ((cl f c (q + 2)).filter fun S => a ∈ S) ⊆ S1 ∪ S2 := by
    intro S hS
    simp only [cl, mem_filter] at hS
    obtain ⟨⟨h1, x, hx, h2⟩, h3⟩ := hS
    rw [mem_union]
    by_cases hxa : x = a
    · left; subst hxa; exact mem_filter.2 ⟨mem_filter.2 ⟨h1, h3⟩, h2⟩
    · right; exact mem_filter.2 ⟨mem_filter.2 ⟨h1, h3⟩, x, mem_erase.2 ⟨hxa, hx⟩, h2⟩
  have hmap : ∀ S ∈ P, ∀ y ∈ S.erase a,
      (S.erase a).erase y ∈ powersetCard q ((univ : Finset α).erase a) := by
    intro S hS y hy
    simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    rw [mem_powersetCard]
    refine ⟨(erase_subset _ _).trans (erase_subset_erase a (subset_univ S)), ?_⟩
    rw [card_erase_of_mem hy, card_erase_of_mem hS.2, hS.1]; rfl
  have h1 : #S1 ≤ (Fintype.card α - 1).choose q := by
    have hne : ∀ S ∈ S1, ∃ y, y ∈ S.erase a := by
      intro S hS
      have hS' := (mem_filter.1 hS).1
      simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and] at hS'
      exact card_pos.1 (by rw [card_erase_of_mem hS'.2, hS'.1]; omega)
    haveI : Nonempty α := ⟨a⟩
    choose! y hy using hne
    rw [← hT]
    refine card_le_card_of_injOn (fun S => (S.erase a).erase (y S))
      (fun S hS => hmap S (mem_filter.1 hS).1 _ (hy S hS)) ?_
    intro S hS S' hS' h
    dsimp only at h
    have ha : a ∈ S := (mem_filter.1 (mem_filter.1 hS).1).2
    have ha' : a ∈ S' := (mem_filter.1 (mem_filter.1 hS').1).2
    have e1 := (mem_filter.1 hS).2
    have e2 := (mem_filter.1 hS').2
    rw [sum_two f ha (hy S hS)] at e1
    rw [sum_two f ha' (hy S' hS'), ← h] at e2
    have e3 : f (y S) = f (y S') := by
      have := e1.trans e2.symm
      exact add_right_cancel (add_left_cancel (add_right_cancel this))
    have e4 := f.injective e3
    rw [← insert_erase ha, ← insert_erase (hy S hS), h, e4, insert_erase (hy S' hS'),
      insert_erase ha']
  have h2 : #S2 ≤ 2 * (Fintype.card α - 1).choose q := by
    have hne : ∀ S ∈ S2, ∃ x, x ∈ S.erase a ∧ ∑ b ∈ S, f b + f x = c :=
      fun S hS => (mem_filter.1 hS).2
    haveI : Nonempty α := ⟨a⟩
    choose! x hx using hne
    rw [← hT]
    refine card_le_mul_card_image_of_maps_to (f := fun S => (S.erase a).erase (x S))
      (fun S hS => hmap S (mem_filter.1 hS).1 _ (hx S hS).1) 2 ?_
    intro T _
    refine le_trans (card_le_card fun S hS => ?_) ((card_image_le (s := {z : α | f z + f z =
      c - f a - ∑ b ∈ T, f b}) (f := fun z => insert a (insert z T))).trans (card_double f _))
    obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    have ha : a ∈ S := (mem_filter.1 (mem_filter.1 hS1).1).2
    obtain ⟨hx1, hx2⟩ := hx S hS1
    refine mem_image.2 ⟨x S, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [sum_two f ha hx1, hS2] at hx2
      rw [← hx2]; abel
    · rw [← hS2, insert_erase hx1, insert_erase ha]
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- For `n ≥ 3 (q + 3)²` every element lies in more blocks than closed sets. -/
theorem closed_lt_blk {q : ℕ} (hn : 3 * (q + 3) ^ 2 ≤ Fintype.card α) (a : α) :
    #((cl f c (q + 2)).filter fun S => a ∈ S) < #((blk f c (q + 3)).filter fun A => a ∈ A) := by
  by_contra hc
  have h0 : #((blk f c (q + 3)).filter fun A => a ∈ A) ≤
    #((cl f c (q + 2)).filter fun S => a ∈ S) := not_lt.1 hc
  have h1 := count_one f c (q + 1) a
  have h2 := count_two f c q a
  have h3 := Nat.choose_succ_right_eq (Fintype.card α - 1) q
  have hq : q + 1 ≤ 3 * (q + 3) ^ 2 := by nlinarith
  have hpos : 0 < (Fintype.card α - 1).choose q := Nat.choose_pos (by omega)
  simp only [show q + 1 + 1 = q + 2 from rfl, show q + 1 + 2 = q + 3 from rfl] at h1
  generalize #((cl f c (q + 2)).filter fun S => a ∈ S) = s at *
  generalize #((blk f c (q + 3)).filter fun A => a ∈ A) = m at *
  generalize (Fintype.card α - 1).choose (q + 1) = C1 at *
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card α = 3 * (q + 3) ^ 2 + d := ⟨_, (Nat.add_sub_cancel' hn).symm⟩
  have h4 : 3 * (q + 3) * (q + 1) < Fintype.card α - 1 - q := by
    rw [hd]
    have : 3 * (q + 3) * (q + 1) + q + 1 < 3 * (q + 3) ^ 2 := by nlinarith
    omega
  generalize (Fintype.card α - 1).choose q = C0 at *
  have h5 : C1 ≤ 3 * (q + 3) * C0 := by nlinarith
  have h6 : C1 * (q + 1) ≤ 3 * (q + 3) * (q + 1) * C0 := by nlinarith
  rw [h3, Nat.mul_comm C0] at h6
  exact absurd h6 (not_le.2 (Nat.mul_lt_mul_of_pos_right h4 hpos))

/-- For some `c` there are at most `C(n - 1, k)` closed `(k + 1)`-subsets. -/
theorem exists_few (k : ℕ) : ∃ c, #(cl f c (k + 1)) ≤ (Fintype.card α - 1).choose k := by
  have hcard : Fintype.card α = n := by rw [Fintype.card_congr f, ZMod.card]
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h : ∑ c : ZMod n, #(cl f c (k + 1)) ≤
      ∑ _c : ZMod n, (Fintype.card α - 1).choose k := by
    have h1 : ∑ c : ZMod n, #(cl f c (k + 1)) =
        ∑ S ∈ powersetCard (k + 1) (univ : Finset α), #{c : ZMod n | Closed f c S} := by
      unfold cl
      exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun c S => Closed f c S
    rw [h1]
    calc _ ≤ ∑ S ∈ powersetCard (k + 1) (univ : Finset α), (k + 1) := by
          refine sum_le_sum fun S hS => ?_
          rw [← (mem_powersetCard.1 hS).2]
          refine le_trans (card_le_card fun c hc => ?_)
            (card_image_le (s := S) (f := fun x => ∑ a ∈ S, f a + f x))
          obtain ⟨x, hx, hxc⟩ := (mem_filter.1 hc).2
          exact mem_image.2 ⟨x, hx, hxc⟩
      _ = _ := by
          rw [sum_const, card_powersetCard, card_univ, sum_const, card_univ, ZMod.card, hcard,
            smul_eq_mul, smul_eq_mul]
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          exact (Nat.add_one_mul_choose_eq m k).symm
  obtain ⟨c, -, hc⟩ := exists_le_of_sum_le (univ_nonempty) h
  exact ⟨c, hc⟩

end CH
