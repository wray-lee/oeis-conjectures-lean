import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Contacts of lattice paths between two boundaries

A lattice path with `m` steps is the set `P ⊆ range m` of the positions of its north steps; all
other steps are east steps. `ht P i` is the height after `i` steps. Two paths share step `i` if
they have the same height before this step and the step has the same direction.

This file contains the weighted recursion for the paths between two boundaries and the
corank-nullity formula for the pair (bottom contacts, left contacts).
-/

namespace Contacts

open Finset

/-- The height after `i` steps. -/
def ht (S : Finset ℕ) (i : ℕ) : ℕ := (S ∩ range i).card

/-- The paths with `m` steps from the origin to the end of `T` that stay weakly below `T` and
weakly above `B`. -/
def Paths (m : ℕ) (T B : Finset ℕ) : Finset (Finset ℕ) :=
  (range m).powerset.filter fun P =>
    P.card = T.card ∧ ∀ i < m + 1, ht B i ≤ ht P i ∧ ht P i ≤ ht T i

/-- The number of common east steps of two paths. -/
def ec (m : ℕ) (P Q : Finset ℕ) : ℕ :=
  ((range m).filter fun i => i ∉ P ∧ i ∉ Q ∧ ht P i = ht Q i).card

/-- The number of common north steps of two paths. -/
def nc (m : ℕ) (P Q : Finset ℕ) : ℕ :=
  ((range m).filter fun i => i ∈ P ∧ i ∈ Q ∧ ht P i = ht Q i).card

/-- `T` and `B` are paths with `m` steps and the same end, and `T` is strictly above `B` except at
the two ends. -/
structure Region (m : ℕ) (T B : Finset ℕ) : Prop where
  subT : T ⊆ range m
  subB : B ⊆ range m
  card : T.card = B.card
  lt : ∀ i, 0 < i → i < m → ht B i < ht T i

/-! ### Heights -/

@[simp] lemma ht_zero (S : Finset ℕ) : ht S 0 = 0 := by simp [ht]

lemma ht_succ_mem {S : Finset ℕ} {i : ℕ} (h : i ∈ S) : ht S (i + 1) = ht S i + 1 := by
  have : S ∩ range (i + 1) = insert i (S ∩ range i) := by
    ext x; simp only [mem_inter, mem_range, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | h3
      · exact Or.inr ⟨h1, h3⟩
      · exact Or.inl h3
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨h1, by omega⟩
  rw [ht, this, card_insert_of_notMem (by simp), ht]

lemma ht_succ_notMem {S : Finset ℕ} {i : ℕ} (h : i ∉ S) : ht S (i + 1) = ht S i := by
  have : S ∩ range (i + 1) = S ∩ range i := by
    ext x; simp only [mem_inter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | rfl
      · exact h3
      · exact absurd h1 h
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  rw [ht, this, ht]

lemma ht_step (S : Finset ℕ) (i : ℕ) : ht S i ≤ ht S (i + 1) ∧ ht S (i + 1) ≤ ht S i + 1 := by
  by_cases h : i ∈ S
  · rw [ht_succ_mem h]; omega
  · rw [ht_succ_notMem h]; omega

lemma mem_iff_ht {S : Finset ℕ} {i : ℕ} : i ∈ S ↔ ht S (i + 1) = ht S i + 1 := by
  by_cases h : i ∈ S
  · simp [h, ht_succ_mem h]
  · simp [h, ht_succ_notMem h]

lemma ht_eq_card {S : Finset ℕ} {i : ℕ} (h : S ⊆ range i) : ht S i = S.card := by
  rw [ht, inter_eq_left.2 h]

lemma ht_insert_of_le {S : Finset ℕ} {i j : ℕ} (h : j ≤ i) : ht (insert i S) j = ht S j := by
  have : insert i S ∩ range j = S ∩ range j := by
    ext x; simp only [mem_inter, mem_insert, mem_range]
    constructor
    · rintro ⟨rfl | h1, h2⟩
      · omega
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
  rw [ht, this, ht]

lemma ht_mono (S : Finset ℕ) {i j : ℕ} (h : i ≤ j) : ht S i ≤ ht S j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (ht_step S j).1

lemma ht_lip (S : Finset ℕ) {i j : ℕ} (h : i ≤ j) : ht S j ≤ ht S i + (j - i) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih => have := (ht_step S j).2; omega

/-! ### Partial paths -/

/-- The point with height `h` after `i` steps is between the boundaries. -/
def Reg (T B : Finset ℕ) (i h : ℕ) : Prop := ht B i ≤ h ∧ h ≤ ht T i

instance (T B : Finset ℕ) (i h : ℕ) : Decidable (Reg T B i h) := by unfold Reg; infer_instance

/-- Paths between the boundaries from the origin to height `h` after `i` steps. -/
def PP (T B : Finset ℕ) (i h : ℕ) : Finset (Finset ℕ) :=
  (range i).powerset.filter fun P => P.card = h ∧ ∀ j < i + 1, Reg T B j (ht P j)

variable {T B : Finset ℕ}

lemma mem_PP {i h : ℕ} {P : Finset ℕ} : P ∈ PP T B i h ↔
    P ⊆ range i ∧ P.card = h ∧ ∀ j ≤ i, Reg T B j (ht P j) := by
  simp [PP, Nat.lt_succ_iff]

lemma Paths_eq (m : ℕ) : Paths m T B = PP T B m T.card := rfl

lemma reg_of_mem {i h : ℕ} {P : Finset ℕ} (hP : P ∈ PP T B i h) : Reg T B i h := by
  obtain ⟨h1, rfl, h3⟩ := mem_PP.1 hP
  have := h3 i le_rfl
  rwa [ht_eq_card h1] at this

lemma PP_empty {i h : ℕ} (hr : ¬ Reg T B i h) : PP T B i h = ∅ :=
  eq_empty_of_forall_notMem fun _ hP => hr (reg_of_mem hP)

lemma PP_zero : PP T B 0 0 = {∅} := by
  ext P
  rw [mem_PP, mem_singleton]
  constructor
  · rintro ⟨h1, -, -⟩; simpa using h1
  · rintro rfl
    refine ⟨by simp, by simp, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simp [Reg]

lemma notMem_of_mem_PP {i h : ℕ} {P : Finset ℕ} (hP : P ∈ PP T B i h) : i ∉ P := fun h1 => by
  simpa using (mem_PP.1 hP).1 h1

lemma mem_PP_succ_east {i h : ℕ} {P : Finset ℕ} (hi : i ∉ P) :
    P ∈ PP T B (i + 1) h ↔ P ∈ PP T B i h ∧ Reg T B (i + 1) h := by
  constructor
  · intro hP
    refine ⟨?_, reg_of_mem hP⟩
    obtain ⟨h1, h2, h3⟩ := mem_PP.1 hP
    refine mem_PP.2 ⟨fun x hx => ?_, h2, fun j hj => h3 j (by omega)⟩
    have h4 := mem_range.1 (h1 hx)
    have h5 : x ≠ i := by rintro rfl; exact hi hx
    exact mem_range.2 (by omega)
  · rintro ⟨hP, hr⟩
    obtain ⟨h1, h2, h3⟩ := mem_PP.1 hP
    refine mem_PP.2 ⟨h1.trans (range_subset_range.2 (by omega)), h2, fun j hj => ?_⟩
    rcases Nat.lt_or_ge i j with h4 | h4
    · obtain rfl : j = i + 1 := by omega
      rw [ht_succ_notMem hi, ht_eq_card h1, h2]
      exact hr
    · exact h3 j h4

lemma mem_PP_succ_north {i h : ℕ} {P : Finset ℕ} (hi : i ∉ P) :
    insert i P ∈ PP T B (i + 1) (h + 1) ↔ P ∈ PP T B i h ∧ Reg T B (i + 1) (h + 1) := by
  constructor
  · intro hP
    refine ⟨?_, reg_of_mem hP⟩
    obtain ⟨h1, h2, h3⟩ := mem_PP.1 hP
    rw [card_insert_of_notMem hi] at h2
    refine mem_PP.2 ⟨fun x hx => ?_, by omega, fun j hj => ?_⟩
    · have h4 := mem_range.1 (h1 (mem_insert_of_mem hx))
      have h5 : x ≠ i := by rintro rfl; exact hi hx
      exact mem_range.2 (by omega)
    · have := h3 j (by omega)
      rwa [ht_insert_of_le hj] at this
  · rintro ⟨hP, hr⟩
    obtain ⟨h1, h2, h3⟩ := mem_PP.1 hP
    refine mem_PP.2 ⟨?_, by rw [card_insert_of_notMem hi, h2], fun j hj => ?_⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simp
      · exact mem_range.2 (by have := mem_range.1 (h1 hx); omega)
    · rcases Nat.lt_or_ge i j with h4 | h4
      · obtain rfl : j = i + 1 := by omega
        rw [ht_succ_mem (mem_insert_self i P), ht_insert_of_le le_rfl, ht_eq_card h1, h2]
        exact hr
      · rw [ht_insert_of_le h4]
        exact h3 j h4

/-! ### Weighted sums over paths -/

section weights

variable {R : Type*} [CommRing R]

/-- The product of the weights of the steps: `e j g` and `v j g` are the weights of an east step
and of a north step with number `j` from height `g`. -/
def wt (e v : ℕ → ℕ → R) (i : ℕ) (P : Finset ℕ) : R :=
  ∏ j ∈ range i, if j ∈ P then v j (ht P j) else e j (ht P j)

/-- The sum of the weights of all partial paths to a point. -/
def W (T B : Finset ℕ) (e v : ℕ → ℕ → R) (i h : ℕ) : R := ∑ P ∈ PP T B i h, wt e v i P

variable (e v : ℕ → ℕ → R)

lemma wt_east {i h : ℕ} {P : Finset ℕ} (hP : P ∈ PP T B i h) :
    wt e v (i + 1) P = wt e v i P * e i h := by
  rw [wt, prod_range_succ, if_neg (notMem_of_mem_PP hP), ht_eq_card (mem_PP.1 hP).1,
    (mem_PP.1 hP).2.1, wt]

lemma wt_north {i h : ℕ} {P : Finset ℕ} (hP : P ∈ PP T B i h) :
    wt e v (i + 1) (insert i P) = wt e v i P * v i h := by
  rw [wt, prod_range_succ, if_pos (mem_insert_self i P), ht_insert_of_le le_rfl,
    ht_eq_card (mem_PP.1 hP).1, (mem_PP.1 hP).2.1, wt]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [ht_insert_of_le hj.le]
  simp [mem_insert, hj.ne]

lemma W_zero : W T B e v 0 0 = 1 := by simp [W, PP_zero, wt]

lemma W_of_not_reg {i h : ℕ} (hr : ¬ Reg T B i h) : W T B e v i h = 0 := by
  rw [W, PP_empty hr, sum_empty]

lemma W_succ_zero {i : ℕ} (hr : Reg T B (i + 1) 0) :
    W T B e v (i + 1) 0 = W T B e v i 0 * e i 0 := by
  rw [W, W, sum_mul]
  have : PP T B (i + 1) 0 = PP T B i 0 := by
    ext P
    by_cases hi : i ∈ P
    · constructor
      · intro h; have := (mem_PP.1 h).2.1; rw [card_eq_zero] at this; simp [this] at hi
      · intro h; exact absurd hi (notMem_of_mem_PP h)
    · rw [mem_PP_succ_east hi]; simp [hr]
  rw [this]
  exact sum_congr rfl fun P hP => wt_east e v hP

lemma W_succ_succ {i h : ℕ} (hr : Reg T B (i + 1) (h + 1)) :
    W T B e v (i + 1) (h + 1) = W T B e v i (h + 1) * e i (h + 1) + W T B e v i h * v i h := by
  have h1 : PP T B (i + 1) (h + 1) = PP T B i (h + 1) ∪ (PP T B i h).image (insert i) := by
    ext P
    rw [mem_union, mem_image]
    by_cases hi : i ∈ P
    · constructor
      · intro h2
        refine Or.inr ⟨P.erase i, ?_, insert_erase hi⟩
        have h3 := (mem_PP_succ_north (T := T) (B := B) (h := h) (notMem_erase i P)).1
          (by rwa [insert_erase hi])
        exact h3.1
      · rintro (h2 | ⟨P', h2, rfl⟩)
        · exact absurd hi (notMem_of_mem_PP h2)
        · exact (mem_PP_succ_north (notMem_of_mem_PP h2)).2 ⟨h2, hr⟩
    · rw [mem_PP_succ_east hi]
      constructor
      · rintro ⟨h2, -⟩; exact Or.inl h2
      · rintro (h2 | ⟨P', h2, rfl⟩)
        · exact ⟨h2, hr⟩
        · exact absurd (mem_insert_self i P') hi
  have h2 : Disjoint (PP T B i (h + 1)) ((PP T B i h).image (insert i)) := by
    rw [disjoint_left]
    intro P hP hP'
    obtain ⟨P', -, rfl⟩ := mem_image.1 hP'
    exact notMem_of_mem_PP hP (mem_insert_self i P')
  have h3 : Set.InjOn (insert i) (PP T B i h : Set (Finset ℕ)) := by
    intro P hP Q hQ hPQ
    have h4 : (insert i P).erase i = (insert i Q).erase i := congrArg (Finset.erase · i) hPQ
    rwa [erase_insert (notMem_of_mem_PP (mem_coe.1 hP)),
      erase_insert (notMem_of_mem_PP (mem_coe.1 hQ))] at h4
  rw [W, h1, sum_union h2, sum_image h3, W, W, sum_mul, sum_mul]
  congr 1
  · exact sum_congr rfl fun P hP => wt_east e v hP
  · exact sum_congr rfl fun P hP => wt_north e v hP

end weights

/-! ### The rank function -/

/-- The recursion for the maximum of `|P ∩ A|` over the partial paths `P` to a point. -/
def Rk (T B : Finset ℕ) : ℕ → ℕ → Finset ℕ → ℕ
  | 0, _, _ => 0
  | i + 1, h, A =>
    if i ∈ A then (if 1 ≤ h ∧ Reg T B i (h - 1) then Rk T B i (h - 1) A + 1 else Rk T B i h A)
    else (if Reg T B i h then Rk T B i h A else Rk T B i (h - 1) A)

lemma Rk_congr {A A' : Finset ℕ} : ∀ (i h : ℕ), (∀ j < i, (j ∈ A ↔ j ∈ A')) →
    Rk T B i h A = Rk T B i h A' := by
  intro i
  induction i with
  | zero => intros; rfl
  | succ i ih =>
    intro h hA
    have h1 := fun h => ih h fun j hj => hA j (by omega)
    simp only [Rk, h1, hA i (by omega)]

/-- The boundaries are in the right order. -/
def Ord (T B : Finset ℕ) : Prop := ∀ i, ht B i ≤ ht T i

lemma reg_pred (hO : Ord T B) {i h : ℕ} (hr : Reg T B (i + 1) h) :
    Reg T B i h ∨ (1 ≤ h ∧ Reg T B i (h - 1) ∧ h = ht T i + 1 ∧ i ∈ T) := by
  obtain ⟨h1, h2⟩ := hr
  have h3 := ht_step B i
  have h4 := ht_step T i
  have h5 := hO i
  by_cases h6 : h ≤ ht T i
  · exact Or.inl ⟨by omega, h6⟩
  · exact Or.inr ⟨by omega, ⟨by omega, by omega⟩, by omega, mem_iff_ht.2 (by omega)⟩

lemma Rk_exchange (hO : Ord T B) (A : Finset ℕ) : ∀ i h, Reg T B i h → Reg T B i (h + 1) →
    Rk T B i h A ≤ Rk T B i (h + 1) A ∧ Rk T B i (h + 1) A ≤ Rk T B i h A + 1 := by
  intro i
  induction i with
  | zero => intros; simp [Rk]
  | succ i ih =>
    intro h h1 h2
    have h3 := reg_pred hO h1
    have h4 := reg_pred hO h2
    have h5 := ih h
    have h6 := ih (h - 1)
    simp only [Rk, Nat.add_sub_cancel]
    unfold Reg at *
    rcases h with _ | h
    · simp only [Nat.zero_sub] at *
      split_ifs <;> first | omega | (have := h5 (by omega) (by omega); omega)
    · simp only [Nat.add_sub_cancel] at *
      split_ifs <;> first
        | omega
        | (have := h5 (by omega) (by omega); omega)
        | (have := h6 (by omega) (by omega); omega)
        | (have := h5 (by omega) (by omega); have := h6 (by omega) (by omega); omega)

lemma Rk_le (hO : Ord T B) (A : Finset ℕ) : ∀ i h, Reg T B i h →
    Rk T B i h A ≤ h ∧ Rk T B i h A ≤ (A ∩ range i).card := by
  intro i
  induction i with
  | zero => intros; simp [Rk]
  | succ i ih =>
    intro h h1
    have h3 := reg_pred hO h1
    have h4 := ht_step A i
    have h5 : i ∈ A → ht A (i + 1) = ht A i + 1 := ht_succ_mem
    simp only [ht] at h4 h5
    have h6 := ih h
    have h7 := ih (h - 1)
    simp only [Rk]
    split_ifs with h8 h9 h9
    · have := h7 h9.2; have := h5 h8; omega
    · have := h6 (by tauto); omega
    · have := h6 h9; omega
    · have := h7 (by tauto); omega

lemma card_le_Rk (hO : Ord T B) (A : Finset ℕ) : ∀ i h, ∀ P ∈ PP T B i h,
    (P ∩ A).card ≤ Rk T B i h A := by
  intro i
  induction i with
  | zero =>
    intro h P hP
    have := (mem_PP.1 hP).1
    simp only [range_zero, subset_empty] at this
    simp [this]
  | succ i ih =>
    intro h P hP
    have hr := reg_of_mem hP
    by_cases hi : i ∈ P
    · obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero ?_
        rintro rfl
        have := (mem_PP.1 hP).2.1
        rw [card_eq_zero] at this
        simp [this] at hi
      have h1 := (mem_PP_succ_north (T := T) (B := B) (h := h) (notMem_erase i P)).1
          (by rwa [insert_erase hi])
      have h2 := reg_of_mem h1.1
      have h3 := ih h _ h1.1
      have h4 : (P ∩ A).card = (P.erase i ∩ A).card + if i ∈ A then 1 else 0 := by
        conv_lhs => rw [← insert_erase hi]
        split_ifs with h5
        · rw [insert_inter_of_mem h5, card_insert_of_notMem (by simp)]
        · rw [insert_inter_of_notMem h5, add_zero]
      rw [h4]
      simp only [Rk, Nat.add_sub_cancel]
      by_cases h5 : i ∈ A
      · rw [if_pos h5, if_pos h5, if_pos ⟨by omega, h2⟩]; omega
      · rw [if_neg h5, if_neg h5]
        split_ifs with h6
        · have := (Rk_exchange hO A i h h2 h6).1; omega
        · omega
    · have h1 := (mem_PP_succ_east hi).1 hP
      have h2 := reg_of_mem h1.1
      have h3 := ih h _ h1.1
      simp only [Rk]
      split_ifs with h5 h6
      · obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
        have := (Rk_exchange hO A i h h6.2 h2).2
        simp only [Nat.add_sub_cancel]; omega
      · exact h3
      · exact h3

lemma exists_Rk (hO : Ord T B) (A : Finset ℕ) : ∀ i h, Reg T B i h →
    ∃ P ∈ PP T B i h, (P ∩ A).card = Rk T B i h A := by
  intro i
  induction i with
  | zero =>
    intro h hr
    obtain rfl : h = 0 := by have := hr.2; simpa using this
    exact ⟨∅, by simp [PP_zero], by simp [Rk]⟩
  | succ i ih =>
    intro h hr
    have h3 := reg_pred hO hr
    have east : Reg T B i h → ∃ P ∈ PP T B (i + 1) h, (P ∩ A).card = Rk T B i h A := by
      intro h1
      obtain ⟨P, h4, h5⟩ := ih h h1
      exact ⟨P, (mem_PP_succ_east (notMem_of_mem_PP h4)).2 ⟨h4, hr⟩, h5⟩
    have north : 1 ≤ h → Reg T B i (h - 1) → ∃ P ∈ PP T B (i + 1) h,
        (P ∩ A).card = Rk T B i (h - 1) A + if i ∈ A then 1 else 0 := by
      intro h0 h1
      obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      obtain ⟨P, h4, h5⟩ := ih h h1
      have h6 := notMem_of_mem_PP h4
      refine ⟨insert i P, (mem_PP_succ_north h6).2 ⟨h4, hr⟩, ?_⟩
      simp only [Nat.add_sub_cancel]
      rw [← h5]
      split_ifs with h7
      · rw [insert_inter_of_mem h7, card_insert_of_notMem (by simp [h6])]
      · rw [insert_inter_of_notMem h7, add_zero]
    simp only [Rk]
    split_ifs with h5 h6 h6
    · simpa [h5] using north h6.1 h6.2
    · exact east (by tauto)
    · exact east h6
    · have h7 : 1 ≤ h ∧ Reg T B i (h - 1) := by tauto
      simpa [h5] using north h7.1 h7.2

/-! ### The corank-nullity formula -/

section formula

variable {R : Type*} [CommRing R] (X Y : R)

/-- Weight of an east step: `1 + Y` for bottom contacts. -/
def eB (B : Finset ℕ) (Y : R) (j g : ℕ) : R := if j ∉ B ∧ g = ht B j then 1 + Y else 1

/-- Weight of a north step: `1 + X` for left contacts. -/
def vT (T : Finset ℕ) (X : R) (j g : ℕ) : R := if j ∈ T ∧ g = ht T j then 1 + X else 1

theorem W_eq_sum_sets (hO : Ord T B) : ∀ i h, Reg T B i h →
    W T B (eB B Y) (vT T X) i h =
      ∑ A ∈ (range i).powerset, X ^ (h - Rk T B i h A) * Y ^ (A.card - Rk T B i h A) := by
  intro i
  induction i with
  | zero =>
    intro h hr
    obtain rfl : h = 0 := by have := hr.2; simpa using this
    simp [W_zero, Rk]
  | succ i ih =>
    intro h hr
    have hins : ∀ A ∈ (range i).powerset, i ∉ A := fun A hA hi => by
      simpa using mem_powerset.1 hA hi
    have hcard : ∀ A ∈ (range i).powerset, (insert i A).card = A.card + 1 := fun A hA =>
      card_insert_of_notMem (hins A hA)
    have hR : ∀ h, ∀ A ∈ (range i).powerset, Rk T B i h (insert i A) = Rk T B i h A :=
      fun h A _ => Rk_congr i h fun j hj => by simp [mem_insert, hj.ne]
    have hint : ∀ A ∈ (range i).powerset, A ∩ range i = A := fun A hA =>
      inter_eq_left.2 (mem_powerset.1 hA)
    rw [range_add_one, Finset.sum_powerset_insert notMem_range_self]
    by_cases h1 : Reg T B i h
    · by_cases h2 : 1 ≤ h ∧ Reg T B i (h - 1)
      · obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
        have h2' : Reg T B i h := h2.2
        rw [W_succ_succ _ _ hr, ih _ h1, ih _ h2']
        have e1 : eB B Y i (h + 1) = 1 := if_neg fun h3 => by have := h2'.1; omega
        have e2 : vT T X i h = 1 := if_neg fun h3 => by have := h1.2; omega
        rw [e1, e2, mul_one, mul_one]
        congr 1
        · refine sum_congr rfl fun A hA => ?_
          simp only [Rk, if_neg (hins A hA), if_pos h1]
        · refine sum_congr rfl fun A hA => ?_
          have h3 := (Rk_le hO A i h h2')
          simp only [Rk, mem_insert_self, if_true, Nat.add_sub_cancel, hR h A hA, hcard A hA]
          rw [if_pos ⟨by omega, h2'⟩, Nat.add_sub_add_right, Nat.add_sub_add_right]
      · have hc : i ∉ B ∧ h = ht B i := by
          have h3 := ht_step B i
          have h4 := hr.1
          have h5 : h = ht B i := by
            by_contra h6
            exact h2 ⟨by have := h1.1; omega, by have := h1.1; omega, by have := h1.2; omega⟩
          exact ⟨fun h6 => by rw [ht_succ_mem h6] at h4; omega, h5⟩
        have hW : W T B (eB B Y) (vT T X) (i + 1) h =
            W T B (eB B Y) (vT T X) i h * (1 + Y) := by
          rcases h with _ | h
          · rw [W_succ_zero _ _ hr, eB, if_pos hc]
          · rw [W_succ_succ _ _ hr, W_of_not_reg _ _ (h := h) fun h3 => h2 ⟨by omega, h3⟩, eB,
              if_pos hc]
            ring
        rw [hW, ih _ h1, mul_add, mul_one, sum_mul]
        congr 1
        · refine sum_congr rfl fun A hA => ?_
          simp only [Rk, if_neg (hins A hA), if_pos h1]
        · refine sum_congr rfl fun A hA => ?_
          have h3 := (Rk_le hO A i h h1).2
          rw [hint A hA] at h3
          simp only [Rk, mem_insert_self, if_true, if_neg h2, hR h A hA, hcard A hA]
          rw [show A.card + 1 - Rk T B i h A = A.card - Rk T B i h A + 1 by omega, pow_succ]
          ring
    · obtain ⟨h2, h3, h4, h5⟩ := (reg_pred hO hr).resolve_left h1
      obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h3
      rw [W_succ_succ _ _ hr, W_of_not_reg _ _ h1, zero_mul, zero_add, ih _ h3, vT,
        if_pos ⟨h5, by omega⟩, mul_add, mul_one, sum_mul, add_comm]
      congr 1
      · refine sum_congr rfl fun A hA => ?_
        have h6 := (Rk_le hO A i h h3).1
        simp only [Rk, if_neg (hins A hA), if_neg h1, Nat.add_sub_cancel]
        rw [show h + 1 - Rk T B i h A = h - Rk T B i h A + 1 by omega, pow_succ]
        ring
      · refine sum_congr rfl fun A hA => ?_
        simp only [Rk, mem_insert_self, if_true, Nat.add_sub_cancel, hR h A hA, hcard A hA]
        rw [if_pos ⟨by omega, h3⟩, Nat.add_sub_add_right, Nat.add_sub_add_right]

lemma wt_contacts (m : ℕ) (P : Finset ℕ) :
    wt (eB B Y) (vT T X) m P = (1 + Y) ^ ec m P B * (1 + X) ^ nc m P T := by
  rw [wt, ec, nc, ← prod_const, ← prod_const, prod_filter, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ P <;> simp [hj, eB, vT]

end formula

lemma Region.ord {m : ℕ} (h : Region m T B) : Ord T B := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · simp
  · rcases Nat.lt_or_ge i m with h2 | h2
    · exact (h.lt i h1 h2).le
    · rw [ht_eq_card (h.subT.trans (range_subset_range.2 h2)),
        ht_eq_card (h.subB.trans (range_subset_range.2 h2)), h.card]

lemma Region.reg_end {m : ℕ} (h : Region m T B) : Reg T B m T.card :=
  ⟨by rw [ht_eq_card h.subB, h.card], by rw [ht_eq_card h.subT]⟩

/-- The rank of a set of steps: the largest number of its elements that are north steps of the
same path. -/
def rk (m : ℕ) (T B A : Finset ℕ) : ℕ := (Paths m T B).sup fun P => (P ∩ A).card

lemma rk_eq {m : ℕ} (h : Region m T B) (A : Finset ℕ) : rk m T B A = Rk T B m T.card A := by
  refine le_antisymm (Finset.sup_le fun P hP => card_le_Rk h.ord A _ _ P hP) ?_
  obtain ⟨P, h1, h2⟩ := exists_Rk h.ord A m T.card h.reg_end
  rw [← h2]
  exact Finset.le_sup (f := fun P => (P ∩ A).card) h1

/-- **The corank-nullity formula** for bottom and left contacts. -/
theorem contact_formula {R : Type*} [CommRing R] (X Y : R) {m : ℕ} (h : Region m T B) :
    ∑ P ∈ Paths m T B, (1 + Y) ^ ec m P B * (1 + X) ^ nc m P T =
      ∑ A ∈ (range m).powerset, X ^ (T.card - rk m T B A) * Y ^ (A.card - rk m T B A) := by
  simp_rw [rk_eq h, ← W_eq_sum_sets X Y h.ord m T.card h.reg_end, ← wt_contacts X Y]
  rfl

end Contacts
