import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units

/-!
# Vertex connectivity of unit graphs of finite commutative rings of odd order

For a finite commutative ring `R` with `2` invertible, the vertex connectivity of the unit graph is
`min_T (|R| / ∏_{m ∈ T} |R/m|) * (∏_{m ∈ T} (|R/m| - 1) - 1)`, over nonempty sets `T` of maximal
ideals. This disproves two conjectures of Alsaluli, Fakieh and Alashwali (Axioms 13 (2024), 873).
-/

namespace UnitConn

open Finset

section Cross

/-- The weighted size of the extremal pair of families attached to the set `T` of coordinates. -/
def val {k : ℕ} (q : Fin k → ℕ) (α β : ℕ) (T : Finset (Fin k)) : ℕ :=
  (∏ i, if i ∈ T then 1 else q i) *
    max (α + β * ((∏ i, if i ∈ T then q i else 1) - ∏ i, if i ∈ T then q i - 1 else 1))
      (β + α * ((∏ i, if i ∈ T then q i else 1) - ∏ i, if i ∈ T then q i - 1 else 1))

/-- The maximum of `val` over nonempty coordinate sets. -/
def bound {k : ℕ} (q : Fin k → ℕ) (α β : ℕ) : ℕ :=
  (univ.filter fun T : Finset (Fin k) => T.Nonempty).sup (val q α β)

theorem val_le_bound {k : ℕ} (q : Fin k → ℕ) (α β : ℕ) {T : Finset (Fin k)} (hT : T.Nonempty) :
    val q α β T ≤ bound q α β :=
  le_sup (mem_filter.2 ⟨mem_univ _, hT⟩)

theorem val_comm {k : ℕ} (q : Fin k → ℕ) (α β : ℕ) (T : Finset (Fin k)) :
    val q α β T = val q β α T := by
  unfold val
  rw [max_comm]

theorem bound_comm {k : ℕ} (q : Fin k → ℕ) (α β : ℕ) : bound q α β = bound q β α :=
  sup_congr rfl fun T _ => val_comm q α β T

variable {k : ℕ}

/-- Adding a coordinate that is not used by `T`. -/
def skip (T : Finset (Fin k)) : Finset (Fin (k + 1)) := T.map (Fin.succEmb k)

/-- Adding a coordinate that is used by `T`. -/
def take (T : Finset (Fin k)) : Finset (Fin (k + 1)) := insert 0 (skip T)

theorem zero_notMem_skip (T : Finset (Fin k)) : (0 : Fin (k + 1)) ∉ skip T := by
  simp [skip, Fin.succ_ne_zero]

theorem succ_mem_skip (T : Finset (Fin k)) (i : Fin k) : i.succ ∈ skip T ↔ i ∈ T := by
  simp [skip]

theorem succ_mem_take (T : Finset (Fin k)) (i : Fin k) : i.succ ∈ take T ↔ i ∈ T := by
  simp [take, succ_mem_skip, Fin.succ_ne_zero]

theorem val_skip (q : Fin (k + 1) → ℕ) (α β : ℕ) (T : Finset (Fin k)) :
    val q α β (skip T) = q 0 * val (fun i => q i.succ) α β T := by
  simp only [val, Fin.prod_univ_succ, zero_notMem_skip, succ_mem_skip, ite_false, one_mul]
  ring

theorem val_take (q : Fin (k + 1) → ℕ) (α β : ℕ) (T : Finset (Fin k)) :
    val q α β (take T) = (∏ i : Fin k, if i ∈ T then 1 else q i.succ) *
      max (α + β * (q 0 * (∏ i, if i ∈ T then q i.succ else 1)
          - (q 0 - 1) * ∏ i, if i ∈ T then q i.succ - 1 else 1))
        (β + α * (q 0 * (∏ i, if i ∈ T then q i.succ else 1)
          - (q 0 - 1) * ∏ i, if i ∈ T then q i.succ - 1 else 1)) := by
  have h0 : (0 : Fin (k + 1)) ∈ take T := mem_insert_self _ _
  simp only [val, Fin.prod_univ_succ, h0, succ_mem_take, if_true, one_mul]

/-- The arithmetic of the case where one family lies in a single slice. -/
theorem one_slice_arith {q α β Q P N : ℕ} (hq : 2 ≤ q) (hP : P + 1 ≤ Q) :
    β * (N * Q) + N * max (α + β * (q - 1) * (Q - P)) (β * (q - 1) + α * (Q - P))
      ≤ N * max (α + β * (q * Q - (q - 1) * P)) (β + α * (q * Q - (q - 1) * P)) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, 1 ≤ x ∧ Q = P + x := ⟨Q - P, by omega, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have e1 : P + x - P = x := by omega
  have e2 : (r + 2) * (P + x) - (r + 2 - 1) * P = (P + x) + (r + 1) * x := by
    rw [show r + 2 - 1 = r + 1 by omega]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [e1, e2, show r + 2 - 1 = r + 1 by omega, show β * (N * (P + x)) = N * (β * (P + x)) by ring,
    ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  by_cases hx1 : x = 1
  · subst hx1
    have : max (α + β * (r + 1) * 1) (β * (r + 1) + α * 1) = α + β * (r + 1) := by
      rw [mul_one, mul_one, add_comm (β * (r + 1)), max_self]
    rw [this]
    refine le_trans ?_ (le_max_left _ _)
    apply le_of_eq
    ring
  rcases le_total (β * (r + 1) + α * x) (α + β * (r + 1) * x) with h | h
  · rw [max_eq_left h]
    refine le_trans ?_ (le_max_left _ _)
    apply le_of_eq
    ring
  · rw [max_eq_right h]
    refine le_trans ?_ (le_max_right _ _)
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    have h0 : 0 < y := by omega
    have hab : β * (r + 1) ≤ α := by
      refine le_of_mul_le_mul_right ?_ h0
      nlinarith
    have : β ≤ α := le_trans (Nat.le_mul_of_pos_right β (by omega)) hab
    nlinarith [Nat.mul_le_mul_right (P + (y + 1) + r) this, Nat.zero_le (α * r * y)]

/-- Multiplicity of a tail `y` in the family `A`: the number of first coordinates that complete it. -/
def mult {K : Fin (k + 1) → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (A : Finset (∀ i, K i)) (y : ∀ i : Fin k, K i.succ) : ℕ :=
  (univ.filter fun s : K 0 => (Fin.cons s y : ∀ i, K i) ∈ A).card

/-- The tails of multiplicity greater than `j`. -/
def level {K : Fin (k + 1) → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (A : Finset (∀ i, K i)) (j : ℕ) : Finset (∀ i : Fin k, K i.succ) :=
  univ.filter fun y => j < mult A y

variable {K : Fin (k + 1) → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

theorem level_anti (A : Finset (∀ i, K i)) {i j : ℕ} (h : i ≤ j) : level A j ⊆ level A i := by
  intro y hy
  simp only [level, mem_filter, mem_univ, true_and] at hy ⊢
  omega

theorem sum_level (A : Finset (∀ i, K i)) :
    ∑ j ∈ range (Fintype.card (K 0)), (level A j).card = A.card := by
  have h1 : A.card = ∑ y : (∀ i : Fin k, K i.succ), mult A y := by
    have : A.card = (univ.filter fun p : K 0 × (∀ i : Fin k, K i.succ) =>
        (Fin.cons p.1 p.2 : ∀ i, K i) ∈ A).card := by
      refine (card_bij (fun p _ => (Fin.cons p.1 p.2 : ∀ i, K i)) (fun p hp => (mem_filter.1 hp).2)
        (fun p _ q _ h => ?_) (fun a ha => ?_)).symm
      · have := Fin.cons_inj.1 h
        exact Prod.ext this.1 this.2
      · exact ⟨(a 0, Fin.tail a), mem_filter.2 ⟨mem_univ _, by rwa [Fin.cons_self_tail]⟩,
          Fin.cons_self_tail a⟩
    rw [this, card_filter, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun y _ => (card_filter _ _).symm
  have h2 : ∀ y, mult A y = ∑ j ∈ range (Fintype.card (K 0)), if j < mult A y then 1 else 0 := by
    intro y
    have hm : mult A y ≤ Fintype.card (K 0) := card_le_univ _
    rw [← card_filter, show (range (Fintype.card (K 0))).filter (· < mult A y)
      = range (mult A y) by ext; simp; omega, card_range]
  rw [h1, sum_congr rfl fun y _ => h2 y, sum_comm]
  exact sum_congr rfl fun j _ => card_filter _ _

/-- Every member of `A` agrees with every member of `C` in some coordinate. -/
def Cross {n : ℕ} {L : Fin n → Type} (A C : Finset (∀ i, L i)) : Prop :=
  ∀ a ∈ A, ∀ c ∈ C, ∃ i, a i = c i

theorem Cross.symm {n : ℕ} {L : Fin n → Type} {A C : Finset (∀ i, L i)} (h : Cross A C) :
    Cross C A := fun c hc a ha =>
  let ⟨i, e⟩ := h a ha c hc
  ⟨i, e.symm⟩

theorem cross_level {A C : Finset (∀ i, K i)} (h : Cross A C) {i j : ℕ} (hij : 1 ≤ i ∨ 1 ≤ j) :
    Cross (level A i) (level C j) := by
  intro x hx y hy
  simp only [level, mem_filter, mem_univ, true_and] at hx hy
  have key : ∃ s t : K 0, s ≠ t ∧ (Fin.cons s x : ∀ i, K i) ∈ A ∧ (Fin.cons t y : ∀ i, K i) ∈ C := by
    rcases hij with hi | hj
    · obtain ⟨t, ht⟩ := card_pos.1 (show 0 < mult C y by omega)
      obtain ⟨s, hs, hst⟩ := exists_mem_ne (show 1 < mult A x by omega) t
      exact ⟨s, t, hst, (mem_filter.1 hs).2, (mem_filter.1 ht).2⟩
    · obtain ⟨s, hs⟩ := card_pos.1 (show 0 < mult A x by omega)
      obtain ⟨t, ht, hts⟩ := exists_mem_ne (show 1 < mult C y by omega) s
      exact ⟨s, t, hts.symm, (mem_filter.1 hs).2, (mem_filter.1 ht).2⟩
  obtain ⟨s, t, hst, ha, hc⟩ := key
  obtain ⟨m, hm⟩ := h _ ha _ hc
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m, rfl⟩
  · exact absurd (by simpa using hm) hst
  · exact ⟨m, by simpa using hm⟩

/-- The statement of the cross-agreeing inequality in `k` coordinates. -/
def Holds (k : ℕ) : Prop :=
  ∀ (K : Fin k → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)],
    (∀ i, 2 ≤ Fintype.card (K i)) → ∀ (α β : ℕ) (A C : Finset (∀ i, K i)),
    A.Nonempty → C.Nonempty → Cross A C →
    α * A.card + β * C.card ≤ bound (fun i => Fintype.card (K i)) α β

theorem one_slice (ih : Holds k) (h2 : ∀ i, 2 ≤ Fintype.card (K i)) (α β : ℕ)
    (A C : Finset (∀ i, K i)) (hA : A.Nonempty) (h : Cross A C) (h1 : level A 1 = ∅) :
    α * A.card + β * C.card ≤ bound (fun i => Fintype.card (K i)) α β := by
  set q : Fin (k + 1) → ℕ := fun i => Fintype.card (K i) with hq
  have q2 : 2 ≤ q 0 := h2 0
  have zero : ∀ j, 1 ≤ j → level A j = ∅ := fun j hj =>
    subset_empty.1 (h1 ▸ level_anti A hj)
  have aA : A.card = (level A 0).card := by
    rw [← sum_level A, sum_eq_single 0 (fun j _ hj => by rw [zero j (by omega), card_empty])]
    intro c
    exact absurd (mem_range.2 (show 0 < Fintype.card (K 0) by have := h2 0; omega)) c
  have A0 : (level A 0).Nonempty := card_pos.1 (aA ▸ card_pos.2 hA)
  have cC : C.card ≤ (level C 0).card + (q 0 - 1) * (level C 1).card := by
    rw [← sum_level C]
    obtain ⟨r, hr⟩ : ∃ r, Fintype.card (K 0) = r + 1 := ⟨Fintype.card (K 0) - 1, by
      have := h2 0; omega⟩
    rw [hr, sum_range_succ', add_comm, show q 0 - 1 = r by simp [hq, hr]]
    apply Nat.add_le_add_left
    calc ∑ j ∈ range r, (level C (j + 1)).card ≤ ∑ j ∈ range r, (level C 1).card :=
          sum_le_sum fun j _ => card_le_card (level_anti C (by omega))
      _ = r * (level C 1).card := by rw [sum_const, card_range, smul_eq_mul]
  have full : (level C 0).card ≤ ∏ i : Fin k, q i.succ :=
    le_trans (card_le_univ _) (le_of_eq Fintype.card_pi)
  rcases (level C 1).eq_empty_or_nonempty with hC1 | hC1
  · have T0 : (take (∅ : Finset (Fin k))).Nonempty := insert_nonempty _ _
    refine le_trans ?_ (val_le_bound q α β T0)
    rw [val_take]
    have e : q 0 - (q 0 - 1) = 1 := by omega
    simp only [notMem_empty, if_false, prod_const_one, mul_one, e]
    rw [max_eq_left (by rw [add_comm]), aA]
    rw [hC1, card_empty, mul_zero, add_zero] at cC
    calc α * (level A 0).card + β * C.card
        ≤ α * (∏ i : Fin k, q i.succ) + β * ∏ i : Fin k, q i.succ :=
          add_le_add (Nat.mul_le_mul_left _ (le_trans (card_le_univ _) (le_of_eq Fintype.card_pi)))
            (Nat.mul_le_mul_left _ (cC.trans full))
      _ = (∏ i : Fin k, q i.succ) * (α + β) := by ring
  have I := ih (fun i => K i.succ) (fun i => h2 _) α (β * (q 0 - 1)) _ _ A0 hC1
    (cross_level h (Or.inr le_rfl))
  obtain ⟨M, hM⟩ : ∃ M, M = level A 0 := ⟨_, rfl⟩
  have hne : (univ.filter fun T : Finset (Fin k) => T.Nonempty).Nonempty := by
    by_contra c
    rw [not_nonempty_iff_eq_empty] at c
    rw [bound, c, sup_empty] at I
    obtain ⟨x, hx⟩ := A0
    obtain ⟨y, hy⟩ := hC1
    obtain ⟨m, -⟩ := cross_level h (Or.inr le_rfl) x hx y hy
    have : ({m} : Finset (Fin k)) ∈ univ.filter fun T : Finset (Fin k) => T.Nonempty := by simp
    rw [c] at this
    simp at this
  obtain ⟨T, hT, eT⟩ := exists_mem_eq_sup _ hne (val (fun i => q i.succ) α (β * (q 0 - 1)))
  have hT' : T.Nonempty := (mem_filter.1 hT).2
  refine le_trans ?_ (val_le_bound q α β (show (take T).Nonempty from insert_nonempty _ _))
  change _ ≤ bound (fun i => q i.succ) α (β * (q 0 - 1)) at I
  rw [bound, eT] at I
  rw [val_take]
  set Q := ∏ i, if i ∈ T then q i.succ else 1 with hQ
  set P := ∏ i, if i ∈ T then q i.succ - 1 else 1 with hPdef
  set N := ∏ i, if i ∈ T then 1 else q i.succ with hN
  have NQ : ∏ i : Fin k, q i.succ = N * Q := by
    rw [hN, hQ, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by split <;> simp
  have PQ : P + 1 ≤ Q := by
    obtain ⟨m, hm⟩ := hT'
    rw [hQ, hPdef, ← mul_prod_erase univ (fun i => if i ∈ T then q i.succ else 1) (mem_univ m),
      ← mul_prod_erase univ (fun i => if i ∈ T then q i.succ - 1 else 1) (mem_univ m),
      if_pos hm, if_pos hm]
    have le : (∏ i ∈ univ.erase m, if i ∈ T then q i.succ - 1 else 1)
        ≤ ∏ i ∈ univ.erase m, if i ∈ T then q i.succ else 1 :=
      prod_le_prod' fun i _ => by split <;> omega
    have pos : 0 < ∏ i ∈ univ.erase m, if i ∈ T then q i.succ else 1 :=
      prod_pos fun i _ => by
        split
        · have : 2 ≤ q i.succ := h2 _
          omega
        · omega
    have qm : 2 ≤ q m.succ := h2 _
    obtain ⟨d, hd⟩ : ∃ d, q m.succ = d + 1 := ⟨q m.succ - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel, add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ le) pos
  refine le_trans ?_ (one_slice_arith q2 PQ)
  unfold val at I
  rw [← hQ, ← hPdef, ← hN] at I
  rw [aA, ← NQ]
  calc α * (level A 0).card + β * C.card
      ≤ α * (level A 0).card + β * ((∏ i : Fin k, q i.succ) + (q 0 - 1) * (level C 1).card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _
          (cC.trans (Nat.add_le_add_right full _))) _
    _ = β * (∏ i : Fin k, q i.succ) +
        (α * (level A 0).card + β * (q 0 - 1) * (level C 1).card) := by ring
    _ ≤ _ := Nat.add_le_add_left I _

/-- **Cross-agreeing inequality.** -/
theorem holds : ∀ k, Holds k := by
  intro k
  induction k with
  | zero =>
    intro K _ _ _ α β A C hA hC h
    obtain ⟨a, ha⟩ := hA
    obtain ⟨c, hc⟩ := hC
    obtain ⟨i, -⟩ := h a ha c hc
    exact i.elim0
  | succ k ih =>
    intro K _ _ h2 α β A C hA hC h
    set q : Fin (k + 1) → ℕ := fun i => Fintype.card (K i) with hq
    rcases (level A 1).eq_empty_or_nonempty with hA1 | hA1
    · exact one_slice ih h2 α β A C hA h hA1
    rcases (level C 1).eq_empty_or_nonempty with hC1 | hC1
    · rw [add_comm, bound_comm]
      exact one_slice ih h2 β α C A hC h.symm hC1
    set F := bound (fun i => q i.succ) α β with hF
    have q2 : 2 ≤ Fintype.card (K 0) := h2 0
    have A0 : (level A 0).Nonempty := hA1.mono (level_anti A (by omega))
    have C0 : (level C 0).Nonempty := hC1.mono (level_anti C (by omega))
    have I : ∀ i j : ℕ, (1 ≤ i ∨ 1 ≤ j) → (level A i).Nonempty → (level C j).Nonempty →
        α * (level A i).card + β * (level C j).card ≤ F := fun i j hij hi hj =>
      ih (fun i => K i.succ) (fun i => h2 _) α β _ _ hi hj (cross_level h hij)
    have term : ∀ j ∈ range (Fintype.card (K 0)),
        α * (level A j).card + β * (level C (Equiv.swap 0 1 j)).card ≤ F := by
      intro j _
      by_cases j0 : j = 0
      · subst j0
        rw [Equiv.swap_apply_left]
        exact I 0 1 (Or.inr le_rfl) A0 hC1
      by_cases j1 : j = 1
      · subst j1
        rw [Equiv.swap_apply_right]
        exact I 1 0 (Or.inl le_rfl) hA1 C0
      rw [Equiv.swap_apply_of_ne_of_ne j0 j1]
      refine le_trans (add_le_add (Nat.mul_le_mul_left _ (card_le_card (level_anti A ?_)))
        (Nat.mul_le_mul_left _ (card_le_card (level_anti C ?_)))) (I 1 1 (Or.inl le_rfl) hA1 hC1)
      all_goals omega
    have perm : ∑ j ∈ range (Fintype.card (K 0)), (level C (Equiv.swap 0 1 j)).card = C.card := by
      rw [← sum_level C]
      refine Equiv.Perm.sum_comp (Equiv.swap 0 1) _ (fun j => (level C j).card) fun j hj => ?_
      rw [coe_range, Set.mem_Iio]
      by_contra c
      apply hj
      exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have tot : α * A.card + β * C.card ≤ q 0 * F := by
      rw [← sum_level A, ← perm, mul_sum, mul_sum, ← sum_add_distrib]
      refine (sum_le_sum term).trans (le_of_eq ?_)
      rw [sum_const, card_range, smul_eq_mul]
    refine tot.trans ?_
    have hne : (univ.filter fun T : Finset (Fin k) => T.Nonempty).Nonempty := by
      obtain ⟨x, hx⟩ := hA1
      obtain ⟨y, hy⟩ := C0
      obtain ⟨m, -⟩ := cross_level h (Or.inl le_rfl) x hx y hy
      exact ⟨{m}, by simp⟩
    obtain ⟨T, hT, eT⟩ := exists_mem_eq_sup _ hne (val (fun i => q i.succ) α β)
    rw [hF, bound, eT, ← val_skip]
    exact val_le_bound q α β (by
      obtain ⟨m, hm⟩ := (mem_filter.1 hT).2
      exact ⟨m.succ, (succ_mem_skip T m).2 hm⟩)

end Cross

end UnitConn
