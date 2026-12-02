import Proofs.Involve_12_7
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Conjecture 4.4 of Ball, Chaiser, Dustin, Edgar, Lagarde: dominance intervals

T. Ball, R. Chaiser, D. Dustin, T. Edgar, P. Lagarde, *Some combinatorics from Zeckendorf
representations*, Involve 12(7) (2019) 1241–1260, §4, Conjecture 4.4 and the question after it.

For `L ∈ Hz(n)` the paper sets `S(L) = {ℓ : ℓ ⊙ (n - ℓ) = L}` (its Figure 9 shows `0 ∈ S(L)`, so
`ℓ` ranges over `0, …, n`), writes `x ⪯_z y` for digitwise dominance of Zeckendorf
representations and `[a, b]_z = {x : a ⪯_z x ⪯_z b}`. Conjecture 4.4 asserts that `S(L)` is a
disjoint union of dominance intervals, and the paper then asks how many intervals there are and
for their minimal and maximal elements.

* `conjecture44`: as stated, the conjecture holds trivially, since `[x, x]_z = {x}`.
* `not_conjecture44_proper`: if every interval must have two distinct endpoints, it fails
  (`n = 3`, `L = 1 ⊙ 2`, `S(L) = {1, 2}`).
* `maxInt_partition`: the maximal dominance intervals contained in `S(L)` partition `S(L)`. There
  are `2 ^ longRuns L` of them, each with `2 ^ shortRuns L` elements, where the runs are the
  maximal blocks of consecutive digits `1` of `L`, of length `≥ 2` and `= 1` respectively.
* `isMaxInt_iff`: the maximal intervals are exactly `[a, a + ∑_{i ∈ shortPos L} F_i]_z` for
  `a ∈ S(L)` with digit `0` at every short-run position.
-/

namespace HyperZeck

open Nat

/-- Zeckendorf dominance `x ⪯_z y`. Zeckendorf lists have no repeated index, so digitwise
`≤` is inclusion of index lists. -/
def Dom (x y : ℕ) : Prop := zeckendorf x ⊆ zeckendorf y

/-- The dominance interval `[a, b]_z`. -/
def DomInt (a b : ℕ) : Set ℕ := {x | Dom a x ∧ Dom x b}

/-- `S(L) = {ℓ : 0 ≤ ℓ ≤ n, ℓ ⊙ (n - ℓ) = L}`. -/
def S (n : ℕ) (L : Multiset ℕ) : Set ℕ := {l | l ≤ n ∧ odot l (n - l) = L}

/-- Conjecture 4.4 as stated: `S(L)` is a disjoint union of dominance intervals. -/
def Conjecture44 : Prop :=
  ∀ n, ∀ L ∈ Hz n, ∃ (j : ℕ) (a b : Fin j → ℕ),
    (S n L = ⋃ i, DomInt (a i) (b i)) ∧
      Pairwise fun i i' => Disjoint (DomInt (a i) (b i)) (DomInt (a i') (b i'))

/-- Conjecture 4.4 with every interval required to have two distinct endpoints `a ⪯_z b`. -/
def Conjecture44Proper : Prop :=
  ∀ n, ∀ L ∈ Hz n, ∃ (j : ℕ) (a b : Fin j → ℕ),
    (∀ i, Dom (a i) (b i) ∧ a i ≠ b i) ∧ (S n L = ⋃ i, DomInt (a i) (b i)) ∧
      Pairwise fun i i' => Disjoint (DomInt (a i) (b i)) (DomInt (a i') (b i'))

/-- `I` is a maximal dominance interval contained in `S(L)`. -/
def IsMaxInt (n : ℕ) (L : Multiset ℕ) (I : Set ℕ) : Prop :=
  (∃ a b, Dom a b ∧ I = DomInt a b) ∧ I ⊆ S n L ∧
    ∀ a b, Dom a b → I ⊆ DomInt a b → DomInt a b ⊆ S n L → DomInt a b = I

/-- Number of maximal runs of digits `1` of length at least two (counted by their first index). -/
def longRuns (L : Multiset ℕ) : ℕ :=
  (L.toFinset.filter fun i => L.count i = 1 ∧ L.count (i + 1) = 1 ∧ L.count (i - 1) ≠ 1).card

/-- Positions of the runs of digits `1` of length one. -/
def shortPos (L : Multiset ℕ) : Finset ℕ :=
  L.toFinset.filter fun i => L.count i = 1 ∧ L.count (i + 1) ≠ 1 ∧ L.count (i - 1) ≠ 1

/-- Number of runs of digits `1` of length one. -/
def shortRuns (L : Multiset ℕ) : ℕ := (shortPos L).card

/-! ## Auxiliary material

We encode digit vectors as multisets of Fibonacci indices: `L.count i ∈ {0,1,2}` is the digit at
position `i`, and `val L = ∑ i ∈ L, fib i`.

For `L ∈ Hz n` one has `L ∈ Admissible` (`mem_Hz_admissible`), and `L ∈ Hz n ↔ Admissible L ∧
val L = n` (`mem_Hz_iff`).

A *choice set* `P ⊆ L.toFinset` (`IsChoice L P`) is the support of the Zeckendorf representation
of some `x ∈ S n L`: it contains every doubled index, and on every run of `1`s it alternates.
`mem_S_iff_choice : x ∈ S n L ↔ ∃ P, IsChoice L P ∧ zval P = x`, and `dom_zval_iff` turns
dominance into inclusion of choice sets. A maximal interval fixes the phase of every long run and
leaves every short run free (`phaseBox`), which gives the count `2 ^ longRuns L` of intervals and
the size `2 ^ shortRuns L` of each.
-/

/-! ### Counting sums -/

/-- The sum of a multiset of indices, weighted by Fibonacci numbers. -/
lemma val_eq_sum_toFinset (L : Multiset ℕ) :
    val L = ∑ i ∈ L.toFinset, L.count i * fib i := by
  induction L using Multiset.induction with
  | empty => simp [val]
  | cons a s ih =>
    have hval : val (a ::ₘ s) = fib a + val s := by
      unfold val; rw [Multiset.map_cons, Multiset.sum_cons]
    rw [hval, ih, Multiset.toFinset_cons]
    have hpt : ∀ x ∈ s.toFinset,
        (a ::ₘ s).count x * fib x = s.count x * fib x + if x = a then fib a else 0 := by
      intro x _
      by_cases hxa : x = a
      · subst hxa
        rw [if_pos rfl, Multiset.count_cons_self]; ring
      · rw [if_neg hxa, Multiset.count_cons_of_ne hxa]; ring
    by_cases h : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem h, Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
        Finset.sum_ite_eq', if_pos h]
      omega
    · rw [Finset.sum_insert h, Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
        Finset.sum_ite_eq', if_neg h, add_zero]
      rw [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem (by simpa using h)]
      ring

/-! ### A choice set and the value map -/

/-- The value `∑_{i ∈ P} fib i` of a set of indices. -/
def zval (P : Finset ℕ) : ℕ := val P.val

lemma val_coe_finset (s : Finset ℕ) : val s.val = ∑ i ∈ s, fib i := by
  induction s using Finset.induction with
  | empty => simp [val]
  | insert a s h ih =>
    rw [Finset.sum_insert h]
    have hval : val (insert a s).val = fib a + val s.val := by
      have hc : (insert a s).val = a ::ₘ s.val := Finset.insert_val_of_notMem h
      rw [hc]
      unfold val
      rw [Multiset.map_cons, Multiset.sum_cons]
    rw [hval, ih]

lemma zval_eq_sum (P : Finset ℕ) : zval P = ∑ i ∈ P, fib i := val_coe_finset P

/-! ### The two easy theorems -/

/-- `val` of a Zeckendorf representation is the number it represents. -/
lemma val_zeckendorf (n : ℕ) : val (zeckendorf n : Multiset ℕ) = n := by
  unfold val
  rw [Multiset.map_coe, Multiset.sum_coe]
  exact Nat.sum_zeckendorf_fib n

/-- `Dom x x` holds, and `Dom x y` with `Dom y x` forces `x = y`. -/
lemma dom_refl (x : ℕ) : Dom x x := List.Subset.refl _

lemma dom_antisymm {x y : ℕ} (hxy : Dom x y) (hyx : Dom y x) : x = y := by
  have h1 : (zeckendorf x : Multiset ℕ) = zeckendorf y := by
    apply Multiset.Nodup.toFinset_inj
    · simpa using nodup_zeckendorf x
    · simpa using nodup_zeckendorf y
    · apply Finset.Subset.antisymm
      · intro a ha
        rw [Multiset.mem_toFinset] at ha ⊢
        exact hxy ha
      · intro a ha
        rw [Multiset.mem_toFinset] at ha ⊢
        exact hyx ha
  have hv := congrArg val h1
  rwa [val_zeckendorf, val_zeckendorf] at hv

/-- `S n L` is finite (it is contained in `{0, …, n}`). -/
lemma S_finite (n : ℕ) (L : Multiset ℕ) : (S n L).Finite := by
  have h : S n L ⊆ ↑(Finset.range (n + 1)) := by
    intro x hx
    rw [S, Set.mem_ofPred_eq] at hx
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  exact (Finset.finite_toSet _).subset h

lemma domInt_self (x : ℕ) : DomInt x x = {x} := by
  ext y
  simp only [DomInt, Dom, Set.mem_setOf_eq, Set.mem_singleton_iff]
  exact ⟨fun h => dom_antisymm h.2 h.1, fun h => h ▸ ⟨List.Subset.refl _, List.Subset.refl _⟩⟩

theorem conjecture44 : Conjecture44 := by
  intro n L hL
  let T := (S_finite n L).toFinset
  have hT : ∀ x, x ∈ T ↔ x ∈ S n L := fun x => (S_finite n L).mem_toFinset
  let f : Fin T.card → ℕ := fun k => ((T.equivFin.symm k : T) : ℕ)
  refine ⟨T.card, f, f, ?_, ?_⟩
  · have hpoint : ∀ k : Fin T.card, DomInt (f k) (f k) = {f k} := fun k => domInt_self (f k)
    ext x
    constructor
    · intro hx
      refine Set.mem_iUnion.mpr ⟨T.equivFin ⟨x, (hT x).mpr hx⟩, ?_⟩
      rw [hpoint, Set.mem_singleton_iff]
      exact (congrArg (fun t : T => (t : ℕ))
        (Equiv.symm_apply_apply T.equivFin ⟨x, (hT x).mpr hx⟩)).symm
    · intro hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      rw [hpoint k, Set.mem_singleton_iff] at hk
      rw [hk]
      exact (hT _).mp (T.equivFin.symm k).2
  · intro i i' hne
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    rw [domInt_self] at hx hx'
    rw [Set.mem_singleton_iff] at hx hx'
    exact hne (T.equivFin.symm.injective (Subtype.ext (hx.symm.trans hx')))

/-! ### The counterexample to the "proper" version: `n = 3`, `L = 1 ⊙ 2` -/

lemma zeck_one : zeckendorf 1 = [2] := by
  rw [show (1:ℕ) = 0 + 1 by norm_num, Nat.zeckendorf_succ]
  rw [show Nat.greatestFib 1 = 2 by rfl, Nat.fib_two, Nat.zeckendorf_zero]

lemma zeck_two : zeckendorf 2 = [3] := by
  rw [show (2:ℕ) = 1 + 1 by norm_num, Nat.zeckendorf_succ]
  rw [show Nat.greatestFib 2 = 3 by rfl,
    show fib 3 = 2 by
      rw [show (3:ℕ) = 1 + 2 by norm_num, Nat.fib_add_two, Nat.fib_one, Nat.fib_two],
    Nat.zeckendorf_zero]

lemma zeck_three : zeckendorf 3 = [4] := by
  rw [show (3:ℕ) = 2 + 1 by norm_num, Nat.zeckendorf_succ]
  rw [show Nat.greatestFib 3 = 4 by rfl,
    show fib 4 = 3 by
      rw [show (4:ℕ) = 2 + 2 by norm_num, Nat.fib_add_two, Nat.fib_two,
        show fib 3 = 2 by
          rw [show (3:ℕ) = 1 + 2 by norm_num, Nat.fib_add_two, Nat.fib_one, Nat.fib_two]],
    Nat.zeckendorf_zero]

lemma mem_zeck_one {i : ℕ} : i ∈ zeckendorf 1 ↔ i = 2 := by
  rw [zeck_one]; simp

lemma mem_zeck_two {i : ℕ} : i ∈ zeckendorf 2 ↔ i = 3 := by
  rw [zeck_two]; simp

lemma mem_zeck_three {i : ℕ} : i ∈ zeckendorf 3 ↔ i = 4 := by
  rw [zeck_three]; simp

/-- `1 ⊙ 2 = {2, 3}`. -/
lemma odot_one_two : odot 1 2 = (↑[2, 3] : Multiset ℕ) := by
  unfold odot
  rw [zeck_one, zeck_two]
  decide

/-- `L = 1 ⊙ 2` is in `Hz 3`. -/
lemma mem_Hz_three : (↑[2, 3] : Multiset ℕ) ∈ Hz 3 := by
  rw [← odot_one_two]
  exact Finset.mem_image.mpr ⟨1, by simp, rfl⟩

/-- `0 ⊙ 3 = {4}`. -/
lemma odot_zero_three : odot 0 3 = (↑[4] : Multiset ℕ) := by
  unfold odot
  rw [Nat.zeckendorf_zero, zeck_three]
  simp

/-- `2 ⊙ 1 = {2, 3}`. -/
lemma odot_two_one : odot 2 1 = (↑[2, 3] : Multiset ℕ) := by
  unfold odot
  rw [zeck_one, zeck_two]
  decide

/-- `S 3 (1 ⊙ 2) = {1, 2}`. -/
lemma S_three : S 3 (↑[2, 3] : Multiset ℕ) = {1, 2} := by
  ext x
  simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hL⟩
    have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx' with rfl | rfl | rfl | rfl
    · rw [show (3:ℕ) - 0 = 3 by norm_num, odot_zero_three] at hL
      exact absurd hL (by decide)
    · left; rfl
    · right; rfl
    · rw [show (3:ℕ) - 3 = 0 by norm_num, odot, Nat.zeckendorf_zero, zeck_three] at hL
      simp at hL
      exact absurd hL (by decide)
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, ?_⟩
      rw [show (3:ℕ) - 1 = 2 by norm_num, ← odot_one_two]
    · refine ⟨by norm_num, ?_⟩
      rw [show (3:ℕ) - 2 = 1 by norm_num, odot_two_one]

lemma not_dom_one_two : ¬ Dom 1 2 := by
  intro h
  have h' := h (show 2 ∈ zeckendorf 1 by rw [zeck_one]; simp)
  rw [zeck_two] at h'
  simp at h'

lemma not_dom_two_one : ¬ Dom 2 1 := by
  intro h
  have h' := h (show 3 ∈ zeckendorf 2 by rw [zeck_two]; simp)
  rw [zeck_one] at h'
  simp at h'

theorem not_conjecture44_proper : ¬ Conjecture44Proper := by
  intro h
  obtain ⟨j, a, b, hproper, hunion, hdisj⟩ := h 3 (↑[2, 3] : Multiset ℕ) mem_Hz_three
  have h1S : (1 : ℕ) ∈ S 3 (↑[2, 3] : Multiset ℕ) := by
    rw [S_three]; simp
  have h1 : (1 : ℕ) ∈ ⋃ i, DomInt (a i) (b i) := hunion ▸ h1S
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h1
  -- the endpoints of the interval containing `1` both lie in `S = {1, 2}`
  have hains : a i ∈ ({1, 2} : Set ℕ) := by
    have : a i ∈ ⋃ k, DomInt (a k) (b k) :=
      Set.mem_iUnion.mpr ⟨i, dom_refl _, (hproper i).1⟩
    rw [← hunion, S_three] at this
    exact this
  have hbins : b i ∈ ({1, 2} : Set ℕ) := by
    have : b i ∈ ⋃ k, DomInt (a k) (b k) :=
      Set.mem_iUnion.mpr ⟨i, (hproper i).1, dom_refl _⟩
    rw [← hunion, S_three] at this
    exact this
  have hdom := (hproper i).1
  have hne := (hproper i).2
  rcases Set.mem_insert_iff.mp hains with ha1 | ha2
  · rcases Set.mem_insert_iff.mp hbins with hb1 | hb2
    · exact hne (ha1.trans hb1.symm)
    · rw [ha1, hb2] at hdom
      exact not_dom_one_two hdom
  · rcases Set.mem_insert_iff.mp hbins with hb1 | hb2
    · rw [ha2, hb1] at hdom
      exact not_dom_two_one hdom
    · exact hne (ha2.trans hb2.symm)


/-! ### `val`, supports and the choice-set model of `S n L` -/

/-! ## Basic lemmas on `val` -/

lemma val_eq_sum_toFinset' (L : Multiset ℕ) :
    val L = ∑ i ∈ L.toFinset, L.count i * fib i := val_eq_sum_toFinset L

/-- `val` of a difference of multisets. -/
lemma val_sub {L P : Multiset ℕ} (hP : P ≤ L) :
    val (L - P) = val L - val P := by
  have h : val (L - P) + val P = val L := by
    rw [← val_add, Multiset.sub_add_cancel hP]
  omega

lemma count_coe_finset (P : Finset ℕ) (i : ℕ) : (P.val).count i = if i ∈ P then 1 else 0 := by
  by_cases h : i ∈ P
  · rw [if_pos h, Multiset.count_eq_one_of_mem P.nodup h]
  · rw [if_neg h, Multiset.count_eq_zero.mpr (by simpa using h)]

lemma mem_val_pos {L : Multiset ℕ} (h2 : ∀ i ∈ L, 2 ≤ i) (h : L ≠ 0) : 0 < val L := by
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero h
  have hfib : 0 < fib i := by have := h2 i hi; exact Nat.fib_pos.mpr (by omega)
  have hci : 0 < L.count i := Multiset.count_pos.mpr hi
  rw [val_eq_sum_toFinset]
  apply Finset.sum_pos'
  · intro j _; exact Nat.zero_le _
  · exact ⟨i, Multiset.mem_toFinset.mpr hi, Nat.mul_pos hci hfib⟩

/-- `val` is strictly monotone in the multiset order. -/
lemma val_lt_of_lt {A B : Multiset ℕ} (hle : A ≤ B) (h2 : ∀ i ∈ B, 2 ≤ i) (hne : A ≠ B) :
    val A < val B := by
  have hdiff : B - A ≠ 0 := by
    intro h0
    apply hne
    have hsub := Multiset.sub_add_cancel hle
    rw [h0, Multiset.zero_add] at hsub
    exact hsub
  have hv : val B = val (B - A) + val A := by
    conv_lhs => rw [← Multiset.sub_add_cancel hle]
    rw [val_add, add_comm]
  have hpos : 0 < val (B - A) := by
    apply mem_val_pos _ hdiff
    intro i hi
    rw [Multiset.mem_sub] at hi
    exact h2 i (Multiset.count_pos.mp (by omega))
  rw [hv]
  exact Nat.lt_add_of_pos_left hpos


/-! ## `Dom` via digit counts -/

lemma dom_iff_mem {x y : ℕ} : Dom x y ↔ ∀ i ∈ zeckendorf x, i ∈ zeckendorf y :=
  ⟨fun h i hi => h hi, fun h i hi => h i hi⟩

/-- `Dom x y` iff the digit vector of `x` is a multiset sub-vector of that of `y`. -/
lemma dom_iff_count {x y : ℕ} :
    Dom x y ↔ ∀ i, (zeckendorf x : Multiset ℕ).count i ≤ (zeckendorf y : Multiset ℕ).count i := by
  rw [dom_iff_mem]
  constructor
  · intro h i
    by_cases hi : i ∈ zeckendorf x
    · rw [Multiset.coe_count, Multiset.coe_count,
        List.count_eq_one_of_mem (nodup_zeckendorf x) hi,
        List.count_eq_one_of_mem (nodup_zeckendorf y) (h i hi)]
    · rw [Multiset.coe_count, List.count_eq_zero.mpr hi]; exact Nat.zero_le _
  · intro h i hi
    by_contra hcon
    have h1 : (zeckendorf y : Multiset ℕ).count i = 0 := by
      rw [Multiset.coe_count]; exact List.count_eq_zero.mpr hcon
    have h2 : (zeckendorf x : Multiset ℕ).count i = 1 := by
      rw [Multiset.coe_count]; exact List.count_eq_one_of_mem (nodup_zeckendorf x) hi
    have h3 := h i
    rw [h1, h2] at h3
    exact absurd h3 (by omega)


lemma S_val (n : ℕ) (L : Multiset ℕ) (x : ℕ) (hx : x ∈ HyperZeck.S n L) : HyperZeck.val L = n := by
  have h := hx.2
  have hv := HyperZeck.val_odot x (n - x)
  rw [h] at hv
  have hle := hx.1
  omega

lemma S_count_eq {n : ℕ} {L : Multiset ℕ} {x : ℕ} (hx : x ∈ HyperZeck.S n L) (i : ℕ) :
    L.count i = (zeckendorf x : Multiset ℕ).count i + (zeckendorf (n - x) : Multiset ℕ).count i := by
  rw [← hx.2, HyperZeck.odot, Multiset.count_add, Multiset.coe_count, Multiset.coe_count]

lemma nodup_count_le (m : ℕ) (i : ℕ) : (zeckendorf m : Multiset ℕ).count i ≤ 1 := by
  rw [Multiset.coe_count]
  exact List.nodup_iff_count_le_one.mp (HyperZeck.nodup_zeckendorf m) i

lemma not_adj (m i : ℕ) :
    ¬((zeckendorf m : Multiset ℕ).count i = 1 ∧ (zeckendorf m : Multiset ℕ).count (i + 1) = 1) := by
  rintro ⟨ha, hb⟩
  have hmem : i ∈ zeckendorf m := by
    rw [Multiset.coe_count] at ha
    exact List.count_pos_iff.mp (by omega)
  have hmem2 : i + 1 ∈ zeckendorf m := by
    rw [Multiset.coe_count] at hb
    exact List.count_pos_iff.mp (by omega)
  exact HyperZeck.IsZeckendorfRep.not_mem_succ (Nat.isZeckendorfRep_zeckendorf m) hmem hmem2

lemma S_alternate {n : ℕ} {L : Multiset ℕ} {x : ℕ} (hx : x ∈ HyperZeck.S n L) {i : ℕ}
    (hi : L.count i = 1) (hi1 : L.count (i + 1) = 1) :
    (zeckendorf x : Multiset ℕ).count i + (zeckendorf x : Multiset ℕ).count (i + 1) = 1 := by
  have h1 := S_count_eq hx i
  have h2 := S_count_eq hx (i + 1)
  have hx1 := nodup_count_le x i
  have hx2 := nodup_count_le x (i + 1)
  have hy1 := nodup_count_le (n - x) i
  have hy2 := nodup_count_le (n - x) (i + 1)
  have e1 : (zeckendorf x : Multiset ℕ).count i + (zeckendorf x : Multiset ℕ).count (i + 1) ≤ 1 := by
    have := not_adj x i
    omega
  have e2 : (zeckendorf (n - x) : Multiset ℕ).count i +
      (zeckendorf (n - x) : Multiset ℕ).count (i + 1) ≤ 1 := by
    have := not_adj (n - x) i
    omega
  omega

lemma S_supp {n : ℕ} {L : Multiset ℕ} {x : ℕ} (hx : x ∈ HyperZeck.S n L) {i : ℕ}
    (hi : i ∈ zeckendorf x) : i ∈ L := by
  have h := S_count_eq hx i
  have hi' : 0 < (zeckendorf x : Multiset ℕ).count i := by
    rw [Multiset.coe_count]; exact List.count_pos_iff.mpr hi
  exact Multiset.count_pos.mp (by omega)

lemma S_double_in_x {n : ℕ} {L : Multiset ℕ} {x : ℕ} (hx : x ∈ HyperZeck.S n L) {i : ℕ}
    (hi : L.count i = 2) : i ∈ zeckendorf x := by
  have h := S_count_eq hx i
  have hxle := nodup_count_le x i
  have hyle := nodup_count_le (n - x) i
  have hsum : (zeckendorf x : Multiset ℕ).count i + (zeckendorf (n - x) : Multiset ℕ).count i = 2 := by
    rw [← h, hi]
  have hpos : 0 < (zeckendorf x : Multiset ℕ).count i := by omega
  rw [Multiset.coe_count] at hpos
  exact List.count_pos_iff.mp hpos

/-- Restriction of a choice set to `L`'s support is the inclusion condition. -/
def IsChoice (L : Multiset ℕ) (P : Finset ℕ) : Prop :=
  P ⊆ L.toFinset ∧
    (∀ i, L.count i = 2 → i ∈ P) ∧
    (∀ i, L.count i = 1 → L.count (i + 1) = 1 →
      ((i ∈ P ∧ i + 1 ∉ P) ∨ (i ∉ P ∧ i + 1 ∈ P)))

/-- Every `x ∈ S n L` gives a choice set, namely the support of its Zeckendorf representation. -/
lemma choice_of_S {n : ℕ} {L : Multiset ℕ} {x : ℕ} (hx : x ∈ HyperZeck.S n L) :
    IsChoice L (zeckendorf x).toFinset := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [List.mem_toFinset] at hi
    rw [Multiset.mem_toFinset]
    exact S_supp hx hi
  · intro i hi
    rw [List.mem_toFinset]
    exact S_double_in_x hx hi
  · intro i hi hi1
    have halt := S_alternate hx hi hi1
    have hmi : (i ∈ (zeckendorf x).toFinset) ↔ (zeckendorf x : Multiset ℕ).count i = 1 := by
      rw [List.mem_toFinset, Multiset.coe_count]
      constructor
      · intro h; exact List.count_eq_one_of_mem (HyperZeck.nodup_zeckendorf x) h
      · intro h; exact List.count_pos_iff.mp (by omega)
    have hmi1 : (i + 1 ∈ (zeckendorf x).toFinset) ↔ (zeckendorf x : Multiset ℕ).count (i + 1) = 1 := by
      rw [List.mem_toFinset, Multiset.coe_count]
      constructor
      · intro h; exact List.count_eq_one_of_mem (HyperZeck.nodup_zeckendorf x) h
      · intro h; exact List.count_pos_iff.mp (by omega)
    by_cases h : i ∈ (zeckendorf x).toFinset
    · left; refine ⟨h, ?_⟩
      intro hc
      have := hmi.mp h
      have := hmi1.mp hc
      omega
    · right; refine ⟨h, ?_⟩
      have h0 : (zeckendorf x : Multiset ℕ).count i = 0 := by
        have := hmi.not.mp h
        omega
      rw [hmi1]
      omega


/-! ### The choice-set model: `S n L` is the image of `zval` on choice sets -/

lemma shortPos_subset {L : Multiset ℕ} : shortPos L ⊆ L.toFinset := Finset.filter_subset _ _

lemma mem_shortPos {L : Multiset ℕ} {i : ℕ} :
    i ∈ shortPos L ↔ L.count i = 1 ∧ L.count (i + 1) ≠ 1 ∧ L.count (i - 1) ≠ 1 := by
  unfold shortPos
  rw [Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Multiset.count_pos.mp (by omega), h1, h2, h3⟩

lemma IsChoice.count_le {L : Multiset ℕ} {P : Finset ℕ} (h : IsChoice L P) (i : ℕ) :
    (P.val).count i ≤ L.count i := by
  rw [count_coe_finset]
  by_cases hi : i ∈ P
  · rw [if_pos hi]
    have hmem := h.1 hi
    rw [Multiset.mem_toFinset] at hmem
    exact Multiset.count_pos.mpr hmem
  · rw [if_neg hi]
    exact Nat.zero_le _

lemma IsChoice.val_le {L : Multiset ℕ} {P : Finset ℕ} (h : IsChoice L P) : P.val ≤ L :=
  Multiset.le_iff_count.mpr h.count_le

lemma IsChoice.neighbour_absent {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P)
    {j : ℕ} (h0 : L.count j = 0) : j ∉ P := by
  intro hmem
  have hsupp := hP.1 hmem
  rw [Multiset.mem_toFinset] at hsupp
  rw [Multiset.count_eq_zero] at h0
  exact h0 hsupp

/-- A position of `P` has an index `≥ 2` (as everything in `L`). -/
lemma IsChoice.two_le {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P)
    (hL : Admissible L) {i : ℕ} (hi : i ∈ P) : 2 ≤ i := by
  have hmem := hP.1 hi
  rw [Multiset.mem_toFinset] at hmem
  exact hL.1 i hmem

/-- A position of `P` inside a `1`-run has no `P`-neighbour (the alternation is strict). -/
lemma IsChoice.notMem_succ {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P)
    (hL : Admissible L) {i : ℕ} (hi : i ∈ P) : i + 1 ∉ P := by
  have hpos : 1 ≤ L.count i := by
    have hmem := hP.1 hi
    rw [Multiset.mem_toFinset] at hmem
    exact Multiset.count_pos.mpr hmem
  have hle2 : L.count i ≤ 2 := hL.2.1 i
  rcases Nat.lt_or_ge (L.count i) 2 with hlt | hge
  · have h1 : L.count i = 1 := by omega
    by_cases h0 : L.count (i + 1) = 0
    · exact hP.neighbour_absent h0
    · by_cases h2 : L.count (i + 1) = 2
      · have hz := (hL.2.2 (i + 1) h2).2
        rw [show i + 1 - 1 = i by omega] at hz
        omega
      · have h2' : L.count (i + 1) = 1 := by
          have := hL.2.1 (i + 1); omega
        rcases hP.2.2 i h1 h2' with ⟨-, hn⟩ | ⟨hni, -⟩
        · exact hn
        · exact absurd hi hni
  · have h2 : L.count i = 2 := by omega
    exact hP.neighbour_absent (hL.2.2 i h2).1

/-- Mirror form: a position of `P` inside a `1`-run has no `P`-predecessor. -/
lemma IsChoice.notMem_pred {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P)
    (hL : Admissible L) {i : ℕ} (hi : i ∈ P) : i - 1 ∉ P := by
  have hi2 : 2 ≤ i := hP.two_le hL hi
  have hpos : 1 ≤ L.count i := by
    have hmem := hP.1 hi
    rw [Multiset.mem_toFinset] at hmem
    exact Multiset.count_pos.mpr hmem
  have hle2 : L.count i ≤ 2 := hL.2.1 i
  rcases Nat.lt_or_ge (L.count i) 2 with hlt | hge
  · have h1 : L.count i = 1 := by omega
    by_cases h0 : L.count (i - 1) = 0
    · exact hP.neighbour_absent h0
    · by_cases h2 : L.count (i - 1) = 2
      · have hz := (hL.2.2 (i - 1) h2).1
        rw [show i - 1 + 1 = i by omega] at hz
        omega
      · have h2' : L.count (i - 1) = 1 := by
          have := hL.2.1 (i - 1); omega
        have h2'' : L.count (i - 1 + 1) = 1 := by rwa [show i - 1 + 1 = i by omega]
        have halt := hP.2.2 (i - 1) h2' h2''
        rw [show i - 1 + 1 = i by omega] at halt
        rcases halt with ⟨-, hn⟩ | ⟨h, -⟩
        · exact absurd hi hn
        · exact h
  · have h2 : L.count i = 2 := by omega
    exact hP.neighbour_absent (hL.2.2 i h2).2

lemma IsChoice.zrep_val {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P)
    (hL : Admissible L) : ZRep (P.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hiP : i ∈ P := by simpa using hi
    have hmem := hP.1 hiP
    rw [Multiset.mem_toFinset] at hmem
    exact hL.1 i hmem
  · intro i
    rw [count_coe_finset]
    split <;> omega
  · intro i hi
    have hiP : i ∈ P := by
      by_cases h : i ∈ P
      · exact h
      · rw [count_coe_finset, if_neg h] at hi; omega
    constructor
    · rw [count_coe_finset, if_neg (hP.notMem_succ hL hiP)]
    · rw [count_coe_finset, if_neg (hP.notMem_pred hL hiP)]

/-- The complement `L - P` of a choice set is again a Zeckendorf representation. -/
lemma IsChoice.zrep_compl {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P)
    (hL : Admissible L) : ZRep (L - P.val) := by
  have hPc : ∀ j, (P.val).count j = if j ∈ P then 1 else 0 := fun j => count_coe_finset P j
  have hPle1 : ∀ j, (P.val).count j ≤ 1 := fun j => by rw [hPc j]; split <;> omega
  have hsubc : ∀ j, (L - P.val).count j = L.count j - (P.val).count j :=
    fun j => Multiset.count_sub j L P.val
  have hmemP : ∀ j, j ∈ P ↔ (P.val).count j = 1 := by
    intro j
    rw [hPc j]
    by_cases h : j ∈ P <;> simp [h]
  -- a count-`1` position of the complement is a run position outside `P` or a double of `P`
  have hPeq : ∀ j, (L - P.val).count j = 1 →
      (L.count j = 1 ∧ j ∉ P) ∨ (L.count j = 2 ∧ j ∈ P) := by
    intro j hj
    have hsub := hsubc j
    have hPle := hP.count_le j
    have hle2 := hL.2.1 j
    rcases Nat.lt_or_ge (L.count j) 2 with hlt | hge
    · left
      refine ⟨by omega, ?_⟩
      intro hmem
      have := (hmemP j).mp hmem
      omega
    · right
      refine ⟨by omega, ?_⟩
      by_contra hmem
      have h0 : (P.val).count j = 0 := by
        have h1 : (P.val).count j ≠ 1 := fun h1 => hmem ((hmemP j).mpr h1)
        omega
      omega
  -- the neighbour of an absent position of a `1`-run is present in `P`
  have key0 : ∀ k, L.count k = 0 → (L - P.val).count k = 0 := by
    intro k hk
    have hkP : k ∉ P := hP.neighbour_absent hk
    rw [hsubc, hk, hPc k, if_neg hkP]
  have hle1 : ∀ j, (L - P.val).count j ≤ 1 := by
    intro j
    rw [hsubc, hPc]
    have hle2 := hL.2.1 j
    by_cases h : j ∈ P
    · rw [if_pos h]; omega
    · rw [if_neg h]
      by_cases h2 : L.count j = 2
      · exact absurd (hP.2.1 j h2) h
      · omega
  have hzero : ∀ j, (L - P.val).count j = 1 →
      (L - P.val).count (j + 1) = 0 ∧ (L - P.val).count (j - 1) = 0 := by
    intro j hj
    obtain ⟨hjL, hjP⟩ | ⟨hjL, hjP⟩ := hPeq j hj
    · have hj2 : 2 ≤ j := by
        have hpos : 0 < L.count j := by omega
        exact hL.1 j (Multiset.count_pos.mp hpos)
      constructor
      · rcases Nat.eq_zero_or_pos (L.count (j + 1)) with h0 | h1
        · exact key0 _ h0
        · by_cases h2 : L.count (j + 1) = 2
          · have hz := (hL.2.2 (j + 1) h2).2
            rw [show j + 1 - 1 = j by omega] at hz
            rw [hz] at hjL
            omega
          · have h1' : L.count (j + 1) = 1 := by
              have hle2 := hL.2.1 (j + 1); omega
            have halt := hP.2.2 j hjL h1'
            have hmem : j + 1 ∈ P := by
              rcases halt with ⟨hin, -⟩ | ⟨-, hin⟩
              · exact absurd hin hjP
              · exact hin
            rw [hsubc, hPc, if_pos hmem, h1']
      · rcases Nat.eq_zero_or_pos (L.count (j - 1)) with h0 | h1
        · exact key0 _ h0
        · by_cases h2 : L.count (j - 1) = 2
          · have hz := (hL.2.2 (j - 1) h2).1
            rw [show j - 1 + 1 = j by omega] at hz
            rw [hz] at hjL
            omega
          · have h1' : L.count (j - 1) = 1 := by
              have hle2 := hL.2.1 (j - 1); omega
            have h1'' : L.count (j - 1 + 1) = 1 := by
              rw [show j - 1 + 1 = j by omega]; exact hjL
            have halt := hP.2.2 (j - 1) h1' h1''
            rw [show j - 1 + 1 = j by omega] at halt
            have hmem : j - 1 ∈ P := by
              rcases halt with ⟨hin, -⟩ | ⟨-, hin⟩
              · exact hin
              · exact absurd hin hjP
            rw [hsubc, hPc, if_pos hmem, h1']
    · -- a doubled position of `L`: both neighbours of `L` vanish
      have hz1 := (hL.2.2 j hjL).1
      have hz2 := (hL.2.2 j hjL).2
      exact ⟨key0 _ hz1, key0 _ hz2⟩
  refine ⟨?_, hle1, fun j hj => hj ▸ hzero j hj⟩
  intro i hi
  have hpos : 0 < (L - P.val).count i := Multiset.count_pos.mpr hi
  rw [hsubc] at hpos
  exact hL.1 i (Multiset.count_pos.mp (by omega))

lemma val_toFinset_of_nodup {s : Multiset ℕ} (h : s.Nodup) : zval s.toFinset = val s := by
  have h1 : s.toFinset.val = s := by
    have hc := congrArg Finset.val (Multiset.toFinset_eq h)
    simpa using hc.symm
  rw [zval, h1]

lemma IsChoice.zeckendorf_zval {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P)
    (hL : Admissible L) : (zeckendorf (zval P) : Multiset ℕ) = P.val :=
  ZRep.zeckendorf_val (hP.zrep_val hL)

lemma mem_zeck_zval {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P) (hL : Admissible L)
    (i : ℕ) : i ∈ zeckendorf (zval P) ↔ i ∈ P := by
  rw [← Multiset.mem_coe, hP.zeckendorf_zval hL]
  exact Finset.mem_def

theorem mem_S_of_choice {n : ℕ} {L : Multiset ℕ} (hL : L ∈ Hz n) {P : Finset ℕ}
    (hP : IsChoice L P) : zval P ∈ S n L := by
  obtain ⟨hadm, hval⟩ := (mem_Hz_iff n L).mp hL
  have hle : P.val ≤ L := hP.val_le
  have hz : (zeckendorf (zval P) : Multiset ℕ) = P.val := hP.zeckendorf_zval hadm
  have hz2 : (zeckendorf (val (L - P.val)) : Multiset ℕ) = L - P.val :=
    ZRep.zeckendorf_val (hP.zrep_compl hadm)
  have hsumL' : (L - P.val) + P.val = L := Multiset.sub_add_cancel hle
  have hsum : val P.val + val (L - P.val) = n := by
    have hv : (Multiset.map fib L).sum = (Multiset.map fib (L - P.val)).sum
        + (Multiset.map fib P.val).sum := by
      conv_lhs => rw [← hsumL']
      rw [Multiset.map_add, Multiset.sum_add]
    have hval' : (Multiset.map fib L).sum = n := hval
    show (Multiset.map fib P.val).sum + (Multiset.map fib (L - P.val)).sum = n
    omega
  refine ⟨?_, ?_⟩
  · unfold zval; omega
  · have hx : n - zval P = val (L - P.val) := by
      unfold zval; omega
    rw [hx, odot, hz, hz2, Multiset.add_comm]
    exact Multiset.sub_add_cancel hle

theorem mem_S_iff_choice (n : ℕ) (L : Multiset ℕ) (hL : L ∈ Hz n) (x : ℕ) :
    x ∈ S n L ↔ ∃ P : Finset ℕ, IsChoice L P ∧ zval P = x := by
  constructor
  · intro hx
    refine ⟨(zeckendorf x).toFinset, choice_of_S hx, ?_⟩
    have h1 : zval (zeckendorf x).toFinset = val (zeckendorf x : Multiset ℕ) :=
      val_toFinset_of_nodup (by simpa using nodup_zeckendorf x)
    rw [h1, val_zeckendorf]
  · rintro ⟨P, hP, rfl⟩
    exact mem_S_of_choice hL hP

theorem dom_zval_iff {L : Multiset ℕ} {P Q : Finset ℕ} (hL : Admissible L)
    (hP : IsChoice L P) (hQ : IsChoice L Q) : Dom (zval P) (zval Q) ↔ P ⊆ Q := by
  rw [dom_iff_mem]
  constructor
  · intro h i hi
    exact (mem_zeck_zval hQ hL i).mp (h i ((mem_zeck_zval hP hL i).mpr hi))
  · intro h i hi
    exact (mem_zeck_zval hQ hL i).mpr (h ((mem_zeck_zval hP hL i).mp hi))

lemma zval_inj_on {L : Multiset ℕ} {P Q : Finset ℕ} (hL : Admissible L)
    (hP : IsChoice L P) (hQ : IsChoice L Q) (h : zval P = zval Q) : P = Q := by
  have h1 : Dom (zval P) (zval Q) := by rw [h]; exact dom_refl _
  have h2 : Dom (zval Q) (zval P) := by rw [h]; exact dom_refl _
  exact Finset.Subset.antisymm ((dom_zval_iff hL hP hQ).mp h1) ((dom_zval_iff hL hQ hP).mp h2)

lemma IsChoice.erase_short {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P) {i : ℕ}
    (hi : i ∈ shortPos L) : IsChoice L (P.erase i) := by
  obtain ⟨hci, hsi, hpi⟩ := mem_shortPos.mp hi
  refine ⟨(Finset.erase_subset i P).trans hP.1, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_erase]
    refine ⟨?_, hP.2.1 j hj⟩
    intro hji
    rw [hji, hci] at hj
    omega
  · intro j hj hj1
    have hne1 : j ≠ i := by
      intro h
      rw [h] at hj1
      exact hsi hj1
    have hne2 : j + 1 ≠ i := by
      intro h
      have hji : j = i - 1 := by omega
      rw [hji] at hj
      exact hpi hj
    have e1 : (j ∈ P.erase i) = (j ∈ P) := by simp [Finset.mem_erase, hne1]
    have e2 : (j + 1 ∈ P.erase i) = (j + 1 ∈ P) := by simp [Finset.mem_erase, hne2]
    rw [e1, e2]
    exact hP.2.2 j hj hj1

lemma IsChoice.insert_short {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P) {i : ℕ}
    (hi : i ∈ shortPos L) (hni : i ∉ P) : IsChoice L (insert i P) := by
  obtain ⟨hci, hsi, hpi⟩ := mem_shortPos.mp hi
  refine ⟨Finset.insert_subset (shortPos_subset hi) hP.1, ?_, ?_⟩
  · intro j hj
    exact Finset.mem_insert_of_mem (hP.2.1 j hj)
  · intro j hj hj1
    have hne1 : j ≠ i := by
      intro h
      rw [h] at hj1
      exact hsi hj1
    have hne2 : j + 1 ≠ i := by
      intro h
      have hji : j = i - 1 := by omega
      rw [hji] at hj
      exact hpi hj
    have e1 : (j ∈ insert i P) = (j ∈ P) := by simp [Finset.mem_insert, hne1]
    have e2 : (j + 1 ∈ insert i P) = (j + 1 ∈ P) := by simp [Finset.mem_insert, hne2]
    rw [e1, e2]
    exact hP.2.2 j hj hj1

lemma IsChoice.sdiff_of_subset_shortPos {L : Multiset ℕ} {P Q : Finset ℕ} (hP : IsChoice L P)
    (hQ : Q ⊆ shortPos L) : IsChoice L (P \ Q) := by
  induction Q using Finset.induction with
  | empty => simpa using hP
  | insert a s ha ih =>
    have hs : s ⊆ shortPos L := (Finset.subset_insert a s).trans hQ
    have ha' : a ∈ shortPos L := hQ (Finset.mem_insert_self a s)
    have his := ih hs
    rw [Finset.sdiff_insert]
    exact his.erase_short ha'

lemma IsChoice.sdiff_shortPos {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P) :
    IsChoice L (P \ shortPos L) :=
  hP.sdiff_of_subset_shortPos (Finset.Subset.refl _)

/-- Adding any subset of the short positions to a choice set that misses them stays a choice set. -/
lemma IsChoice.union_short {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P)
    {T : Finset ℕ} (hT : T ⊆ shortPos L) (hd : Disjoint P T) :
    IsChoice L (P ∪ T) := by
  induction T using Finset.induction with
  | empty => simpa using hP
  | insert a s ha ih =>
    have hs : s ⊆ shortPos L := (Finset.subset_insert a s).trans hT
    have ha' : a ∈ shortPos L := hT (Finset.mem_insert_self a s)
    have hd' : Disjoint P s := hd.mono_right (Finset.subset_insert a s)
    have his := ih hs hd'
    have hni : a ∉ P ∪ s := by
      rw [Finset.mem_union]
      rintro (hamem | hamem)
      · exact (Finset.disjoint_left.mp hd) hamem (Finset.mem_insert_self a s)
      · exact ha hamem
    rw [Finset.union_insert]
    exact his.insert_short ha' hni

lemma zval_union_disjoint {P Q : Finset ℕ} (h : Disjoint P Q) :
    zval (P ∪ Q) = zval P + zval Q := by
  rw [zval_eq_sum, zval_eq_sum, zval_eq_sum]
  exact Finset.sum_union h

lemma zval_shortPos_eq_sum (L : Multiset ℕ) :
    zval (shortPos L) = ∑ i ∈ shortPos L, fib i := val_coe_finset _

/-! ### Run structure of a digit vector -/

/-- Start positions of the maximal runs of digits `1` of length at least two. -/
def longPos (L : Multiset ℕ) : Finset ℕ :=
  L.toFinset.filter fun i => L.count i = 1 ∧ L.count (i + 1) = 1 ∧ L.count (i - 1) ≠ 1

lemma longRuns_eq_longPos_card (L : Multiset ℕ) : longRuns L = (longPos L).card := rfl

lemma mem_longPos {L : Multiset ℕ} {i : ℕ} :
    i ∈ longPos L ↔ L.count i = 1 ∧ L.count (i + 1) = 1 ∧ L.count (i - 1) ≠ 1 := by
  unfold longPos
  rw [Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Multiset.count_pos.mp (by omega), h1, h2, h3⟩

lemma longPos_subset {L : Multiset ℕ} : longPos L ⊆ L.toFinset := Finset.filter_subset _ _

/-- In a `1`-run of `L`, walking down from `i` reaches the run start, and the whole interval
`[s, i]` consists of positions of digit `1`. -/
lemma run_start (L : Multiset ℕ) (hadm : Admissible L) :
    ∀ i, L.count i = 1 → ∃ s ≤ i, L.count s = 1 ∧ L.count (s - 1) ≠ 1 ∧
      ∀ j, s ≤ j → j ≤ i → L.count j = 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hi2 : 2 ≤ i := by
      have hpos : 0 < L.count i := by omega
      exact hadm.1 i (Multiset.count_pos.mp hpos)
    by_cases hprev : L.count (i - 1) = 1
    · obtain ⟨s, hsle, hs1, hs0, hall⟩ := ih (i - 1) (by omega) hprev
      refine ⟨s, by omega, hs1, hs0, ?_⟩
      intro j hsj hji
      rcases Nat.lt_or_ge j i with hlt2 | hge2
      · exact hall j hsj (by omega)
      · have hje : j = i := by omega
        rw [hje]; exact hi
    · refine ⟨i, le_rfl, hi, hprev, ?_⟩
      intro j h1 h2
      have hje : j = i := by omega
      rw [hje]; exact hi

/-- At a `1`-run, membership flips when moving one step right inside the run. -/
lemma IsChoice.succ_iff_not {L : Multiset ℕ} {P : Finset ℕ} (hP : IsChoice L P) {j : ℕ}
    (hj : L.count j = 1) (hj1 : L.count (j + 1) = 1) : j + 1 ∈ P ↔ j ∉ P := by
  rcases hP.2.2 j hj hj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun h => (h2 h).elim, fun h => (h h1).elim⟩
  · exact ⟨fun _ => h1, fun _ => h2⟩

/-- Two comparable choice sets that agree at a run start and whose successor is also in the run
agree at the start. -/
lemma IsChoice.agree_on_start {L : Multiset ℕ} {P Q : Finset ℕ} (hP : IsChoice L P)
    (hQ : IsChoice L Q) (hPQ : P ⊆ Q) {s : ℕ} (hs : L.count s = 1)
    (hs1 : L.count (s + 1) = 1) : s ∈ P ↔ s ∈ Q := by
  refine ⟨fun h => hPQ h, ?_⟩
  intro hsQ
  by_contra hsP
  have hP1 : s + 1 ∈ P := (hP.succ_iff_not hs hs1).mpr hsP
  have hQ1 : s + 1 ∉ Q := fun h => ((hQ.succ_iff_not hs hs1).mp h) hsQ
  exact hQ1 (hPQ hP1)

/-- Two comparable choice sets agree at every position of a `1`-run strictly after its start. -/
lemma IsChoice.agree_on_run {L : Multiset ℕ} {P Q : Finset ℕ} (hP : IsChoice L P)
    (hQ : IsChoice L Q) (hPQ : P ⊆ Q) :
    ∀ s i, L.count s = 1 → (∀ j, s ≤ j → j ≤ i → L.count j = 1) → s < i →
      (i ∈ P ↔ i ∈ Q) := by
  intro s i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hs hall hlt
    rcases Nat.eq_or_lt_of_le (show s + 1 ≤ i from hlt) with heq | hgt
    · -- `i = s + 1`: flip at the start, where the sets agree
      have hs1 : L.count (s + 1) = 1 := hall (s + 1) (by omega) (by omega)
      have hstart := hP.agree_on_start hQ hPQ hs hs1
      have eP := hP.succ_iff_not hs hs1
      have eQ := hQ.succ_iff_not hs hs1
      subst heq
      rw [eP, eQ]
      exact not_congr hstart
    · -- `i > s + 1`: flip at `i - 1`, where the sets agree by induction
      have hi1 : s < i - 1 := by omega
      have hipos : i - 1 < i := by omega
      have hall' : ∀ j, s ≤ j → j ≤ i - 1 → L.count j = 1 := fun j h1 h2 => hall j h1 (by omega)
      have hIH : i - 1 ∈ P ↔ i - 1 ∈ Q := ih (i - 1) hipos hs hall' hi1
      have hc1 : L.count (i - 1) = 1 := hall (i - 1) (by omega) (by omega)
      have hci : L.count i = 1 := hall i (by omega) le_rfl
      have hc2 : L.count (i - 1 + 1) = 1 := by
        rw [show i - 1 + 1 = i by omega]; exact hci
      have eP := hP.succ_iff_not hc1 hc2
      have eQ := hQ.succ_iff_not hc1 hc2
      rw [show i - 1 + 1 = i by omega] at eP eQ
      rw [eP, eQ, hIH]

/-- **Rigidity.** Comparable choice sets agree at every position outside `shortPos L`. -/
lemma IsChoice.rigid {L : Multiset ℕ} {P Q : Finset ℕ} (hP : IsChoice L P) (hQ : IsChoice L Q)
    (hL : Admissible L) (hPQ : P ⊆ Q) {i : ℕ} (hi : i ∉ shortPos L) : i ∈ P ↔ i ∈ Q := by
  by_cases hsupp : i ∈ L.toFinset
  · have hci : 1 ≤ L.count i := by
      rw [Multiset.mem_toFinset] at hsupp
      exact Multiset.count_pos.mpr hsupp
    have hle2 : L.count i ≤ 2 := hL.2.1 i
    rcases Nat.lt_or_ge (L.count i) 2 with hlt | hge
    · -- `i` is a run position with a `1`-neighbour
      have h1 : L.count i = 1 := by omega
      have hnb : L.count (i + 1) = 1 ∨ L.count (i - 1) = 1 := by
        by_contra hcon
        push_neg at hcon
        exact hi (mem_shortPos.mpr ⟨h1, hcon.1, hcon.2⟩)
      obtain ⟨s, hsi, hs1, hs0, hall⟩ := run_start L hL i h1
      rcases Nat.lt_or_ge s i with hlt2 | hge2
      · exact hP.agree_on_run hQ hPQ s i hs1 hall hlt2
      · -- `i` is the run start
        have hsi' : s = i := by omega
        have hs1'' : L.count (s + 1) = 1 := by
          rcases hnb with h | h
          · rw [hsi']; exact h
          · rw [hsi'] at hs0; exact absurd h hs0
        have hstart := hP.agree_on_start hQ hPQ hs1 hs1''
        rw [hsi'] at hstart
        exact hstart
    · -- `i` is a doubled position, hence in both
      have h2 : L.count i = 2 := by omega
      exact iff_of_true (hP.2.1 i h2) (hQ.2.1 i h2)
  · -- `i` is outside the support of `L`, hence outside both choice sets
    have hPi : i ∉ P := fun h => hsupp (hP.1 h)
    have hQi : i ∉ Q := fun h => hsupp (hQ.1 h)
    exact iff_of_false hPi hQi

/-- **Subset rigidity.** Two choice sets, one contained in the other, agree outside `shortPos`. -/
lemma IsChoice.subset_shortPos {L : Multiset ℕ} {P Q : Finset ℕ} (hP : IsChoice L P)
    (hQ : IsChoice L Q) (hL : Admissible L) (hPQ : P ⊆ Q) : Q \ shortPos L ⊆ P := by
  intro i hi
  rw [Finset.mem_sdiff] at hi
  exact (IsChoice.rigid hP hQ hL hPQ hi.2).mpr hi.1

/-- **Boxes of choice sets lie in `S`.** If `P ⊆ Q` are choice sets (so they differ only at short
positions), every element of `DomInt (zval P) (zval Q)` lies in `S n L`. -/
theorem domInt_zval_subset_S {n : ℕ} {L : Multiset ℕ} (hL : L ∈ Hz n) {P Q : Finset ℕ}
    (hP : IsChoice L P) (hQ : IsChoice L Q) (hPQ : P ⊆ Q) :
    DomInt (zval P) (zval Q) ⊆ S n L := by
  obtain ⟨hadm, hval⟩ := (mem_Hz_iff n L).mp hL
  have hQdiff : Q \ shortPos L ⊆ P := hP.subset_shortPos hQ hadm hPQ
  rintro x ⟨hax, hxb⟩
  -- the support of `x` is squeezed between `P` and `Q`
  have hPx : P ⊆ (zeckendorf x).toFinset := by
    intro i hi
    have h1 : i ∈ (zeckendorf (zval P) : Multiset ℕ) := (mem_zeck_zval hP hadm i).mpr hi
    have h2 : i ∈ (zeckendorf x : Multiset ℕ) := hax (Multiset.mem_coe.mp h1)
    exact List.mem_toFinset.mpr (Multiset.mem_coe.mp h2)
  have hxQ : (zeckendorf x).toFinset ⊆ Q := by
    intro i hi
    have h1 : i ∈ (zeckendorf x : Multiset ℕ) := List.mem_toFinset.mp hi
    exact (mem_zeck_zval hQ hadm i).mp (hxb (Multiset.mem_coe.mp h1))
  -- `x`'s support is `P` plus some short positions
  have hT : (zeckendorf x).toFinset \ P ⊆ shortPos L := by
    intro i hi
    rw [Finset.mem_sdiff] at hi
    obtain ⟨hix, hiP⟩ := hi
    by_contra hs
    exact hiP (hQdiff (Finset.mem_sdiff.mpr ⟨hxQ hix, hs⟩))
  have hdisj : Disjoint P ((zeckendorf x).toFinset \ P) :=
    Finset.disjoint_sdiff
  have hunion : P ∪ ((zeckendorf x).toFinset \ P) = (zeckendorf x).toFinset :=
    Finset.union_sdiff_of_subset hPx
  have hchoice : IsChoice L (zeckendorf x).toFinset := by
    rw [← hunion]
    exact hP.union_short hT hdisj
  have hxz : x = zval (zeckendorf x).toFinset := by
    rw [zval]
    have h1 : ((zeckendorf x).toFinset).val = (zeckendorf x : Multiset ℕ) := by
      have hc := congrArg Finset.val
        (Multiset.toFinset_eq (s := (zeckendorf x : Multiset ℕ)) (by simpa using nodup_zeckendorf x))
      simpa using hc.symm
    rw [h1, val_zeckendorf]
  rw [hxz]
  exact mem_S_of_choice hL hchoice

/-- `zval` of the support of `a` is `a`. -/
lemma zval_zeck_eq (a : ℕ) : zval (zeckendorf a).toFinset = a := by
  have h : zval ((zeckendorf a : Multiset ℕ)).toFinset = val (zeckendorf a : Multiset ℕ) :=
    val_toFinset_of_nodup (by simpa using nodup_zeckendorf a)
  have h2 : val (zeckendorf a : Multiset ℕ) = a := val_zeckendorf a
  simpa using h.trans h2

/-- `zeckendorf` of `zval` of the Zeckendorf support is the support itself. -/
lemma zeckendorf_zval_zeck (a : ℕ) :
    (zeckendorf (zval (zeckendorf a).toFinset) : Multiset ℕ) = zeckendorf a := by
  have h1 : zval (zeckendorf a).toFinset = val (zeckendorf a : Multiset ℕ) :=
    val_toFinset_of_nodup (by simpa using nodup_zeckendorf a)
  rw [h1, val_zeckendorf]

/-- Monotonicity of boxes in both endpoints (choice-set form). -/
lemma domInt_zval_mono {L : Multiset ℕ} {P P' Q Q' : Finset ℕ}
    (hadm : Admissible L)
    (hP : IsChoice L P) (hP' : IsChoice L P') (hQ : IsChoice L Q) (hQ' : IsChoice L Q')
    (h1 : P' ⊆ P) (h2 : Q ⊆ Q') :
    DomInt (zval P) (zval Q) ⊆ DomInt (zval P') (zval Q') := by
  rintro x ⟨hx1, hx2⟩
  exact ⟨List.Subset.trans ((dom_zval_iff hadm hP' hP).mpr h1) hx1,
    List.Subset.trans hx2 ((dom_zval_iff hadm hQ hQ').mpr h2)⟩

/-- **Maximality of boxes.** If `a ∈ S` avoids the short positions, then
`[a, a + ∑ short fib]` is a maximal dominance interval inside `S n L`. -/
theorem isMaxInt_of_box {n : ℕ} {L : Multiset ℕ} (hL : L ∈ Hz n) {a : ℕ} (ha : a ∈ S n L)
    (hdisj : Disjoint (zeckendorf a).toFinset (shortPos L)) :
    IsMaxInt n L (DomInt a (a + ∑ i ∈ shortPos L, fib i)) := by
  obtain ⟨hadm, -⟩ := (mem_Hz_iff n L).mp hL
  have hP : IsChoice L (zeckendorf a).toFinset := choice_of_S ha
  have hzP : zval (zeckendorf a).toFinset = a := zval_zeck_eq a
  have hQ : IsChoice L ((zeckendorf a).toFinset ∪ shortPos L) :=
    hP.union_short (Finset.Subset.refl _) hdisj
  have hPQ : (zeckendorf a).toFinset ⊆ (zeckendorf a).toFinset ∪ shortPos L :=
    Finset.subset_union_left
  have hsumQ : zval ((zeckendorf a).toFinset ∪ shortPos L) = a + ∑ i ∈ shortPos L, fib i := by
    rw [zval_union_disjoint hdisj, hzP, zval_shortPos_eq_sum]
  have hbox : DomInt a (a + ∑ i ∈ shortPos L, fib i)
      = DomInt (zval (zeckendorf a).toFinset)
          (zval ((zeckendorf a).toFinset ∪ shortPos L)) := by
    rw [hzP, hsumQ]
  have hdom : Dom a (a + ∑ i ∈ shortPos L, fib i) := by
    have h := (dom_zval_iff hadm hP hQ).mpr hPQ
    rwa [hzP, hsumQ] at h
  refine ⟨⟨a, a + ∑ i ∈ shortPos L, fib i, hdom, rfl⟩, ?_, ?_⟩
  · rw [hbox]
    exact domInt_zval_subset_S hL hP hQ hPQ
  · intro a' b' hdom' hsub hSsub
    have haS : a' ∈ S n L := hSsub ⟨dom_refl _, hdom'⟩
    have hbS : b' ∈ S n L := hSsub ⟨hdom', dom_refl _⟩
    have hPa' : IsChoice L (zeckendorf a').toFinset := choice_of_S haS
    have hPb' : IsChoice L (zeckendorf b').toFinset := choice_of_S hbS
    have hza' : zval (zeckendorf a').toFinset = a' := zval_zeck_eq a'
    have hzb' : zval (zeckendorf b').toFinset = b' := zval_zeck_eq b'
    have hsub' : (zeckendorf a').toFinset ⊆ (zeckendorf b').toFinset :=
      (dom_zval_iff hadm hPa' hPb').mp (by simpa [hza', hzb'] using hdom')
    have haIn : a ∈ DomInt a' b' := hsub ⟨dom_refl _, hdom⟩
    have hP'a : (zeckendorf a').toFinset ⊆ (zeckendorf a).toFinset :=
      (dom_zval_iff hadm hPa' hP).mp (by simpa [hza', hzP] using haIn.1)
    have hPab' : (zeckendorf a).toFinset ⊆ (zeckendorf b').toFinset :=
      (dom_zval_iff hadm hP hPb').mp (by simpa [hzP, hzb'] using haIn.2)
    have hrig : (zeckendorf b').toFinset \ shortPos L ⊆ (zeckendorf a).toFinset :=
      hP.subset_shortPos hPb' hadm hPab'
    have hPb'sub : (zeckendorf b').toFinset ⊆ (zeckendorf a).toFinset ∪ shortPos L := by
      intro i hi
      by_cases his : i ∈ shortPos L
      · exact Finset.mem_union_right _ his
      · exact Finset.mem_union_left _ (hrig (Finset.mem_sdiff.mpr ⟨hi, his⟩))
    have hfinal : DomInt a' b' ⊆ DomInt a (a + ∑ i ∈ shortPos L, fib i) := by
      rintro x ⟨hx1, hx2⟩
      have hxS : x ∈ S n L := hSsub ⟨hx1, hx2⟩
      have hPx : IsChoice L (zeckendorf x).toFinset := choice_of_S hxS
      have hzx : zval (zeckendorf x).toFinset = x := zval_zeck_eq x
      have hxsub : (zeckendorf x).toFinset ⊆ (zeckendorf b').toFinset :=
        (dom_zval_iff hadm hPx hPb').mp (by simpa [hzx, hzb'] using hx2)
      have hxrig : (zeckendorf b').toFinset \ shortPos L ⊆ (zeckendorf x).toFinset :=
        hPx.subset_shortPos hPb' hadm hxsub
      have hPsub : (zeckendorf a).toFinset ⊆ (zeckendorf x).toFinset := by
        intro i hi
        by_cases his : i ∈ shortPos L
        · exact absurd his ((Finset.disjoint_left.mp hdisj) hi)
        · exact hxrig (Finset.mem_sdiff.mpr ⟨hPab' hi, his⟩)
      have h1 := (dom_zval_iff hadm hP hPx).mpr hPsub
      rw [hzP, hzx] at h1
      have hxsub' : (zeckendorf x).toFinset ⊆ (zeckendorf a).toFinset ∪ shortPos L :=
        fun i hi => hPb'sub (hxsub hi)
      have h2 := (dom_zval_iff hadm hPx hQ).mpr hxsub'
      rw [hzx, hsumQ] at h2
      exact ⟨h1, h2⟩
    exact Set.Subset.antisymm hfinal hsub

/-- The maximal intervals are the boxes `[a, a + ∑_{i ∈ shortPos L} F_i]_z` with `a ∈ S n L`
having digit `0` at every short-run position. -/
theorem isMaxInt_iff (n : ℕ) (L : Multiset ℕ) (hL : L ∈ Hz n) (I : Set ℕ) :
    IsMaxInt n L I ↔
      ∃ a ∈ S n L, Disjoint (zeckendorf a).toFinset (shortPos L) ∧
        I = DomInt a (a + ∑ i ∈ shortPos L, fib i) := by
  constructor
  · rintro ⟨⟨a, b, hdom, hIeq⟩, hIS, hmax⟩
    obtain ⟨hadm, -⟩ := (mem_Hz_iff n L).mp hL
    have haS : a ∈ S n L := (hIeq ▸ hIS) ⟨dom_refl _, hdom⟩
    have hbS : b ∈ S n L := (hIeq ▸ hIS) ⟨hdom, dom_refl _⟩
    have hPa : IsChoice L (zeckendorf a).toFinset := choice_of_S haS
    have hPb : IsChoice L (zeckendorf b).toFinset := choice_of_S hbS
    have hza : zval (zeckendorf a).toFinset = a := zval_zeck_eq a
    have hzb : zval (zeckendorf b).toFinset = b := zval_zeck_eq b
    have hdomZ : Dom (zval (zeckendorf a).toFinset) (zval (zeckendorf b).toFinset) := by
      rw [hza, hzb]; exact hdom
    have hIeqZ : I = DomInt (zval (zeckendorf a).toFinset)
        (zval (zeckendorf b).toFinset) := by
      rw [hIeq, hza, hzb]
    have hPab : (zeckendorf a).toFinset ⊆ (zeckendorf b).toFinset :=
      (dom_zval_iff hadm hPa hPb).mp hdomZ
    -- Step 1: no short position belongs to the support of `a`
    have hdisj : Disjoint (zeckendorf a).toFinset (shortPos L) := by
      rw [Finset.disjoint_left]
      intro i hi hiT
      have hP' : IsChoice L ((zeckendorf a).toFinset.erase i) := hPa.erase_short hiT
      have hP'sub : (zeckendorf a).toFinset.erase i ⊆ (zeckendorf b).toFinset :=
        (Finset.erase_subset i _).trans hPab
      have hIJ : I ⊆ DomInt (zval ((zeckendorf a).toFinset.erase i))
          (zval (zeckendorf b).toFinset) := by
        rw [hIeqZ]
        exact domInt_zval_mono hadm hPa hP' hPb hPb (Finset.erase_subset i _)
          (Finset.Subset.refl _)
      have hJS : DomInt (zval ((zeckendorf a).toFinset.erase i))
          (zval (zeckendorf b).toFinset) ⊆ S n L :=
        domInt_zval_subset_S hL hP' hPb hP'sub
      have hdom' : Dom (zval ((zeckendorf a).toFinset.erase i))
          (zval (zeckendorf b).toFinset) :=
        (dom_zval_iff hadm hP' hPb).mpr hP'sub
      have heq := hmax _ _ hdom' hIJ hJS
      have hmemJ : zval ((zeckendorf a).toFinset.erase i) ∈
          DomInt (zval ((zeckendorf a).toFinset.erase i))
            (zval (zeckendorf b).toFinset) := ⟨dom_refl _, hdom'⟩
      rw [heq] at hmemJ
      have hnotI : zval ((zeckendorf a).toFinset.erase i) ∉ I := by
        rw [hIeqZ]
        intro hcon
        have h1 : (zeckendorf a).toFinset ⊆ (zeckendorf a).toFinset.erase i :=
          (dom_zval_iff hadm hPa hP').mp hcon.1
        exact Finset.notMem_erase i _ (h1 hi)
      exact hnotI hmemJ
    -- Step 2: every short position belongs to the support of `b`
    have hTsub : shortPos L ⊆ (zeckendorf b).toFinset := by
      intro i hiT
      by_contra hiP
      have hP'' : IsChoice L (insert i (zeckendorf b).toFinset) := hPb.insert_short hiT hiP
      have hPab'' : (zeckendorf a).toFinset ⊆ insert i (zeckendorf b).toFinset :=
        hPab.trans (Finset.subset_insert i _)
      have hIJ : I ⊆ DomInt (zval (zeckendorf a).toFinset)
          (zval (insert i (zeckendorf b).toFinset)) := by
        rw [hIeqZ]
        exact domInt_zval_mono hadm hPa hPa hPb hP'' (Finset.Subset.refl _)
          (Finset.subset_insert i _)
      have hJS : DomInt (zval (zeckendorf a).toFinset)
          (zval (insert i (zeckendorf b).toFinset)) ⊆ S n L :=
        domInt_zval_subset_S hL hPa hP'' hPab''
      have hdom'' : Dom (zval (zeckendorf a).toFinset)
          (zval (insert i (zeckendorf b).toFinset)) :=
        (dom_zval_iff hadm hPa hP'').mpr hPab''
      have heq := hmax _ _ hdom'' hIJ hJS
      have hmemJ : zval (insert i (zeckendorf b).toFinset) ∈
          DomInt (zval (zeckendorf a).toFinset)
            (zval (insert i (zeckendorf b).toFinset)) := ⟨hdom'', dom_refl _⟩
      rw [heq] at hmemJ
      have hnotI : zval (insert i (zeckendorf b).toFinset) ∉ I := by
        rw [hIeqZ]
        intro hcon
        have h1 : insert i (zeckendorf b).toFinset ⊆ (zeckendorf b).toFinset :=
          (dom_zval_iff hadm hP'' hPb).mp hcon.2
        exact hiP (h1 (Finset.mem_insert_self i _))
      exact hnotI hmemJ
    -- Step 3: consequently `b = a + ∑ fib`
    have hb_eq : b = a + ∑ i ∈ shortPos L, fib i := by
      have hPb_eq : (zeckendorf b).toFinset = (zeckendorf a).toFinset ∪ shortPos L := by
        apply Finset.Subset.antisymm
        · intro i hi
          by_cases his : i ∈ shortPos L
          · exact Finset.mem_union_right _ his
          · exact Finset.mem_union_left _ (hPa.subset_shortPos hPb hadm hPab
              (Finset.mem_sdiff.mpr ⟨hi, his⟩))
        · exact Finset.union_subset hPab hTsub
      calc b = zval (zeckendorf b).toFinset := hzb.symm
        _ = zval ((zeckendorf a).toFinset ∪ shortPos L) := by rw [hPb_eq]
        _ = a + ∑ i ∈ shortPos L, fib i := by
            rw [zval_union_disjoint hdisj, hza, zval_shortPos_eq_sum]
    refine ⟨a, haS, hdisj, ?_⟩
    rw [hb_eq] at hIeq
    exact hIeq
  · rintro ⟨a, haS, hdisj, hIeq⟩
    rw [hIeq]
    exact isMaxInt_of_box hL haS hdisj

lemma box_start_eq {n : ℕ} {L : Multiset ℕ} (hL : L ∈ Hz n) {a x : ℕ} (haS : a ∈ S n L)
    (hdisj : Disjoint (zeckendorf a).toFinset (shortPos L)) (hxS : x ∈ S n L)
    (hx : x ∈ DomInt a (a + ∑ i ∈ shortPos L, fib i)) :
    (zeckendorf a).toFinset = (zeckendorf x).toFinset \ shortPos L := by
  obtain ⟨hadm, -⟩ := (mem_Hz_iff n L).mp hL
  have hP : IsChoice L (zeckendorf a).toFinset := choice_of_S haS
  have hQ : IsChoice L ((zeckendorf a).toFinset ∪ shortPos L) :=
    hP.union_short (Finset.Subset.refl _) hdisj
  have hPx : IsChoice L (zeckendorf x).toFinset := choice_of_S hxS
  have hza : zval (zeckendorf a).toFinset = a := zval_zeck_eq a
  have hzx : zval (zeckendorf x).toFinset = x := zval_zeck_eq x
  have hsumQ : zval ((zeckendorf a).toFinset ∪ shortPos L) = a + ∑ i ∈ shortPos L, fib i := by
    rw [zval_union_disjoint hdisj, hza, zval_shortPos_eq_sum]
  have hax : (zeckendorf a).toFinset ⊆ (zeckendorf x).toFinset :=
    (dom_zval_iff hadm hP hPx).mp (by rw [hza, hzx]; exact hx.1)
  have hxQ : (zeckendorf x).toFinset ⊆ (zeckendorf a).toFinset ∪ shortPos L :=
    (dom_zval_iff hadm hPx hQ).mp (by rw [hzx, hsumQ]; exact hx.2)
  apply Finset.Subset.antisymm
  · intro i hi
    exact Finset.mem_sdiff.mpr ⟨hax hi, (Finset.disjoint_left.mp hdisj) hi⟩
  · intro i hi
    rw [Finset.mem_sdiff] at hi
    obtain ⟨hix, hishort⟩ := hi
    rcases Finset.mem_union.mp (hxQ hix) with h | h
    · exact h
    · exact absurd h hishort

lemma maxInt_cover (n : ℕ) (L : Multiset ℕ) (hL : L ∈ Hz n) :
    ∀ x ∈ S n L, ∃ I, IsMaxInt n L I ∧ x ∈ I := by
  obtain ⟨hadm, -⟩ := (mem_Hz_iff n L).mp hL
  intro x hx
  have hP : IsChoice L (zeckendorf x).toFinset := choice_of_S hx
  have hzx : zval (zeckendorf x).toFinset = x := zval_zeck_eq x
  -- remove the short positions from the support of `x`
  set P' := (zeckendorf x).toFinset \ shortPos L with hP'def
  have hP' : IsChoice L P' := hP.sdiff_shortPos
  have hdisjP' : Disjoint P' (shortPos L) := by
    rw [Finset.disjoint_left]
    intro i hi
    exact (Finset.mem_sdiff.mp hi).2
  have hsub1 : P' ⊆ (zeckendorf x).toFinset := Finset.sdiff_subset
  have hsub2 : (zeckendorf x).toFinset ⊆ P' ∪ shortPos L := by
    intro i hi
    by_cases his : i ∈ shortPos L
    · exact Finset.mem_union_right _ his
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, his⟩)
  set a := zval P' with hadef
  have haS : a ∈ S n L := mem_S_of_choice hL hP'
  have hdisj : Disjoint (zeckendorf a).toFinset (shortPos L) := by
    rw [Finset.disjoint_left]
    intro i hi hiT
    have h1 : i ∈ (zeckendorf a : Multiset ℕ) := List.mem_toFinset.mp hi
    rw [hP'.zeckendorf_zval hadm] at h1
    exact (Finset.disjoint_left.mp hdisjP') (Finset.mem_def.mp h1) hiT
  refine ⟨DomInt a (a + ∑ i ∈ shortPos L, fib i), isMaxInt_of_box hL haS hdisj, ?_⟩
  -- `a ⪯ x ⪯ a + ∑ fib`
  have hbox : DomInt a (a + ∑ i ∈ shortPos L, fib i)
      = DomInt (zval P') (zval (P' ∪ shortPos L)) := by
    have h1 : zval (P' ∪ shortPos L) = a + ∑ i ∈ shortPos L, fib i := by
      rw [zval_union_disjoint hdisjP', hadef, zval_shortPos_eq_sum]
    rw [h1]
  have hQ : IsChoice L (P' ∪ shortPos L) := hP'.union_short (Finset.Subset.refl _) hdisjP'
  rw [hbox]
  constructor
  · rw [← hzx, ← hadef]
    exact (dom_zval_iff hadm hP' hP).mpr hsub1
  · rw [← hzx]
    exact (dom_zval_iff hadm hP hQ).mpr hsub2

/-- Uniqueness: two maximal intervals that intersect coincide. -/
lemma maxInt_unique (n : ℕ) (L : Multiset ℕ) (hL : L ∈ Hz n) :
    ∀ I J, IsMaxInt n L I → IsMaxInt n L J → (I ∩ J).Nonempty → I = J := by
  intro I J hI hJ hint
  -- `I ∩ J` is nonempty, so it contains some `x ∈ S n L`
  obtain ⟨x, hxI, hxJ⟩ := hint
  have hxS : x ∈ S n L := hI.2.1 hxI
  -- the interval generated by `x` is contained in both `I` and `J`, hence maximal in both
  obtain ⟨a, haS, hdisj, hIeq⟩ := (isMaxInt_iff n L hL I).mp hI
  obtain ⟨b, hbS, hdisjb, hJeq⟩ := (isMaxInt_iff n L hL J).mp hJ
  rw [hIeq] at hxI
  rw [hJeq] at hxJ
  -- the start `a₀ = zval ((zeck x).toFinset \ shortPos)` of `x`'s box
  obtain ⟨hadm, -⟩ := (mem_Hz_iff n L).mp hL
  have hPx : IsChoice L (zeckendorf x).toFinset := choice_of_S hxS
  have hPx' : IsChoice L ((zeckendorf x).toFinset \ shortPos L) := hPx.sdiff_shortPos
  have hxI' : x ∈ DomInt a (a + ∑ i ∈ shortPos L, fib i) := hxI
  have hxJ' : x ∈ DomInt b (b + ∑ i ∈ shortPos L, fib i) := hxJ
  -- both `a` and `b` are the same "x with short positions zeroed"
  have hzeq : (zeckendorf a).toFinset = (zeckendorf x).toFinset \ shortPos L :=
    box_start_eq hL haS hdisj hxS hxI'
  have hzeqb : (zeckendorf b).toFinset = (zeckendorf x).toFinset \ shortPos L :=
    box_start_eq hL hbS hdisjb hxS hxJ'
  have hab : a = b := by
    rw [← zval_zeck_eq a, ← zval_zeck_eq b, hzeq, hzeqb]
  rw [hab] at hIeq
  exact hIeq.trans hJeq.symm

/-- The members of a box `[a, a + ∑ short fib]` are exactly `zval (zeck a ∪ T)` for `T` a subset
of the short positions. -/
lemma box_eq_image {n : ℕ} {L : Multiset ℕ} (hL : L ∈ Hz n) {a : ℕ} (haS : a ∈ S n L)
    (hdisj : Disjoint (zeckendorf a).toFinset (shortPos L)) :
    DomInt a (a + ∑ i ∈ shortPos L, fib i)
      = ↑((shortPos L).powerset.image fun T => zval ((zeckendorf a).toFinset ∪ T)) := by
  obtain ⟨hadm, -⟩ := (mem_Hz_iff n L).mp hL
  have hP : IsChoice L (zeckendorf a).toFinset := choice_of_S haS
  have hQ : IsChoice L ((zeckendorf a).toFinset ∪ shortPos L) :=
    hP.union_short (Finset.Subset.refl _) hdisj
  have hzP : zval (zeckendorf a).toFinset = a := zval_zeck_eq a
  have hsumQ : zval ((zeckendorf a).toFinset ∪ shortPos L) = a + ∑ i ∈ shortPos L, fib i := by
    rw [zval_union_disjoint hdisj, hzP, zval_shortPos_eq_sum]
  have hdisjT : ∀ T ⊆ shortPos L, Disjoint (zeckendorf a).toFinset T := by
    intro T hT
    rw [Finset.disjoint_left]
    intro i hi hiT
    exact (Finset.disjoint_left.mp hdisj) hi (hT hiT)
  have hchoice : ∀ T ⊆ shortPos L, IsChoice L ((zeckendorf a).toFinset ∪ T) := fun T hT =>
    hP.union_short hT (hdisjT T hT)
  -- rewrite the box in `zval` form once, to avoid capture when substituting `a`
  have hboxeq : DomInt a (a + ∑ i ∈ shortPos L, fib i)
      = DomInt (zval (zeckendorf a).toFinset)
          (zval ((zeckendorf a).toFinset ∪ shortPos L)) := by
    rw [hsumQ, hzP]
  ext x
  change x ∈ DomInt a (a + ∑ i ∈ shortPos L, fib i) ↔
    x ∈ (shortPos L).powerset.image (fun T => zval ((zeckendorf a).toFinset ∪ T))
  constructor
  · intro hx
    rw [hboxeq] at hx
    have hxS : x ∈ S n L :=
      domInt_zval_subset_S hL hP hQ Finset.subset_union_left hx
    have hPx : IsChoice L (zeckendorf x).toFinset := choice_of_S hxS
    have hxsub : (zeckendorf x).toFinset ⊆ (zeckendorf a).toFinset ∪ shortPos L := by
      refine (dom_zval_iff hadm hPx hQ).mp ?_
      rw [zval_zeck_eq x]; exact hx.2
    have hax : (zeckendorf a).toFinset ⊆ (zeckendorf x).toFinset := by
      refine (dom_zval_iff hadm hP hPx).mp ?_
      rw [zval_zeck_eq x]; exact hx.1
    set T := (zeckendorf x).toFinset \ (zeckendorf a).toFinset with hTdef
    have hT : T ⊆ shortPos L := by
      intro i hi
      have hi' := Finset.mem_sdiff.mp hi
      rcases Finset.mem_union.mp (hxsub hi'.1) with h | h
      · exact absurd h hi'.2
      · exact h
    have hunion : (zeckendorf a).toFinset ∪ T = (zeckendorf x).toFinset :=
      Finset.union_sdiff_of_subset hax
    refine Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hT, ?_⟩
    rw [hunion]
    exact zval_zeck_eq x
  · intro hmem
    obtain ⟨T, hTmem, rfl⟩ := Finset.mem_image.mp hmem
    have hT : T ⊆ shortPos L := Finset.mem_powerset.mp hTmem
    have hPc := hchoice T hT
    have hz : zval ((zeckendorf a).toFinset ∪ T) = zval (zeckendorf a).toFinset + zval T :=
      zval_union_disjoint (hdisjT T hT)
    have hTsub : T ⊆ shortPos L := hT
    have hsumT : zval T ≤ ∑ i ∈ shortPos L, fib i := by
      rw [zval_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun i _ _ => Nat.zero_le _)
    rw [hboxeq]
    refine ⟨(dom_zval_iff hadm hP hPc).mpr Finset.subset_union_left, ?_⟩
    refine (dom_zval_iff hadm hPc hQ).mpr ?_
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (hTsub h)

/-- Each maximal interval has `2 ^ shortRuns L` elements. -/
lemma maxInt_size (n : ℕ) (L : Multiset ℕ) (hL : L ∈ Hz n) :
    ∀ I, IsMaxInt n L I → I.ncard = 2 ^ shortRuns L := by
  obtain ⟨hadm, -⟩ := (mem_Hz_iff n L).mp hL
  intro I hI
  obtain ⟨a, haS, hdisj, hIeq⟩ := (isMaxInt_iff n L hL I).mp hI
  have hP : IsChoice L (zeckendorf a).toFinset := choice_of_S haS
  have hzP : zval (zeckendorf a).toFinset = a := zval_zeck_eq a
  have hdisjT : ∀ T ⊆ shortPos L, Disjoint (zeckendorf a).toFinset T := by
    intro T hT
    rw [Finset.disjoint_left]
    intro i hi hiT
    exact (Finset.disjoint_left.mp hdisj) hi (hT hiT)
  have hchoice : ∀ T ⊆ shortPos L, IsChoice L ((zeckendorf a).toFinset ∪ T) := fun T hT =>
    hP.union_short hT (hdisjT T hT)
  rw [hIeq, box_eq_image hL haS hdisj]
  rw [Set.ncard_coe_finset, shortRuns, Finset.card_image_of_injOn]
  · exact Finset.card_powerset _
  · intro T hT T' hT' heq
    have hTsub := Finset.mem_powerset.mp hT
    have hT'sub := Finset.mem_powerset.mp hT'
    have h1 : IsChoice L ((zeckendorf a).toFinset ∪ T) := hchoice T hTsub
    have h2 : IsChoice L ((zeckendorf a).toFinset ∪ T') := hchoice T' hT'sub
    have hze := zval_inj_on hadm h1 h2 heq
    have e1 : (zeckendorf a).toFinset ∪ T = (zeckendorf a).toFinset ∪ T' := hze
    have hd1 : Disjoint (zeckendorf a).toFinset T := hdisjT T hTsub
    ext i
    constructor
    · intro hi
      have hmem : i ∈ (zeckendorf a).toFinset ∪ T' := e1 ▸ Finset.mem_union_right _ hi
      rcases Finset.mem_union.mp hmem with h | h
      · exact ((Finset.disjoint_left.mp hd1) h hi).elim
      · exact h
    · intro hi
      have hmem : i ∈ (zeckendorf a).toFinset ∪ T := e1.symm ▸ Finset.mem_union_right _ hi
      have hd1' : Disjoint (zeckendorf a).toFinset T' := hdisjT T' hT'sub
      rcases Finset.mem_union.mp hmem with h | h
      · exact ((Finset.disjoint_left.mp hd1') h hi).elim
      · exact h

def InRun (L : Multiset ℕ) (s i : ℕ) : Prop :=
  s ≤ i ∧ L.count s = 1 ∧ L.count (s - 1) ≠ 1 ∧ ∀ j, s ≤ j → j ≤ i → L.count j = 1

lemma inRun_self {L : Multiset ℕ} {s : ℕ} (hs : s ∈ longPos L) : InRun L s s := by
  obtain ⟨h1, h2, h3⟩ := mem_longPos.mp hs
  exact ⟨le_rfl, h1, h3, fun j hj1 hj2 => by rw [show j = s by omega]; exact h1⟩

lemma inRun_mono {L : Multiset ℕ} {s j i : ℕ} (h : InRun L s j) (hsi : s ≤ i) (hij : i ≤ j) :
    InRun L s i := by
  obtain ⟨-, h1, h2, h3⟩ := h
  exact ⟨hsi, h1, h2, fun k hk1 hk2 => h3 k hk1 (le_trans hk2 hij)⟩

lemma inRun_unique {L : Multiset ℕ} {s s' i : ℕ} (h : InRun L s i) (h' : InRun L s' i) :
    s = s' := by
  obtain ⟨hsi, hs1, hs0, hsall⟩ := h
  obtain ⟨hs'i, hs'1, hs'0, hs'all⟩ := h'
  rcases Nat.lt_trichotomy s s' with hlt | heq | hgt
  · exact absurd (hsall (s' - 1) (by omega) (by omega)) hs'0
  · exact heq
  · exact absurd (hs'all (s - 1) (by omega) (by omega)) hs0

lemma inRun_exists {L : Multiset ℕ} (hadm : Admissible L) {i : ℕ} (hi : L.count i = 1) :
    ∃ s, InRun L s i := by
  obtain ⟨s, hsi, hs1, hs0, hall⟩ := run_start L hadm i hi
  exact ⟨s, hsi, hs1, hs0, hall⟩

/-- The phase choice: doubles taken, long runs follow `T`, short runs `0`. -/
noncomputable def choicePhase (L : Multiset ℕ) (T : Finset ℕ) : Finset ℕ := by
  classical
  exact L.toFinset.filter fun i =>
    L.count i = 2 ∨ (L.count i = 1 ∧ ∃ s ∈ longPos L, InRun L s i ∧ (Even (i - s) ↔ s ∈ T))

lemma mem_choicePhase {L : Multiset ℕ} {T : Finset ℕ} {i : ℕ} :
    i ∈ choicePhase L T ↔ i ∈ L.toFinset ∧
      (L.count i = 2 ∨ (L.count i = 1 ∧ ∃ s ∈ longPos L, InRun L s i ∧ (Even (i - s) ↔ s ∈ T))) := by
  classical
  unfold choicePhase
  rw [Finset.mem_filter]

lemma choicePhase_subset {L : Multiset ℕ} (T : Finset ℕ) : choicePhase L T ⊆ L.toFinset :=
  fun _ hi => (mem_choicePhase.mp hi).1

lemma choicePhase_double {L : Multiset ℕ} {T : Finset ℕ} {i : ℕ} (hi : L.count i = 2) :
    i ∈ choicePhase L T := by
  rw [mem_choicePhase]
  exact ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), Or.inl hi⟩

/-- In a long run, membership in `choicePhase` is decided at the start by `T`. -/
lemma choicePhase_inRun {L : Multiset ℕ} {T : Finset ℕ} {s i : ℕ} (hs : s ∈ longPos L)
    (hr : InRun L s i) : (i ∈ choicePhase L T ↔ (Even (i - s) ↔ s ∈ T)) := by
  obtain ⟨hsi, hs1, hs0, hall⟩ := hr
  have hr' : InRun L s i := ⟨hsi, hs1, hs0, hall⟩
  have hi1 : L.count i = 1 := hall i hsi le_rfl
  have h1 : L.count i ≠ 2 := by omega
  rw [mem_choicePhase]
  constructor
  · rintro ⟨-, h | ⟨-, s', hs'long, hrun', hph⟩⟩
    · omega
    · have hss : s = s' := inRun_unique hr' hrun'
      rw [← hss] at hph
      exact hph
  · intro hph
    exact ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)),
      Or.inr ⟨hi1, s, hs, hr', hph⟩⟩

lemma choicePhase_long {L : Multiset ℕ} {T : Finset ℕ} {s : ℕ} (hs : s ∈ longPos L) :
    (s ∈ choicePhase L T ↔ s ∈ T) := by
  have h := choicePhase_inRun (T := T) hs (inRun_self hs)
  rw [h]
  simp

lemma choicePhase_short {L : Multiset ℕ} {T : Finset ℕ} {i : ℕ} (hi : i ∈ shortPos L) :
    i ∉ choicePhase L T := by
  rw [mem_choicePhase]
  rintro ⟨-, h2 | ⟨h1, s, hsl, hrun, -⟩⟩
  · obtain ⟨hc, -⟩ := mem_shortPos.mp hi
    omega
  · obtain ⟨hsi, -, hprev, hall⟩ := hrun
    obtain ⟨hci, hnext, hprevi⟩ := mem_shortPos.mp hi
    -- `i` has digit `1`, and `i ∈ shortPos` means both neighbours have digit `≠ 1`;
    -- so the run containing `i` is `{i}`, whose start is `i` itself
    rcases Nat.lt_or_ge s i with hlt | hge
    · have hc : L.count (i - 1) = 1 := hall (i - 1) (by omega) (by omega)
      exact hprevi hc
    · have hsi : s = i := by omega
      have hs1 : L.count (s + 1) = 1 := (mem_longPos.mp hsl).2.1
      rw [hsi] at hs1
      exact hnext hs1

lemma inRun_succ {L : Multiset ℕ} {s i : ℕ} (h : InRun L s i) (hi : L.count (i + 1) = 1) :
    InRun L s (i + 1) := by
  obtain ⟨hsi, hs1, hs0, hall⟩ := h
  exact ⟨by omega, hs1, hs0, fun j hj1 hj2 => by
    rcases Nat.lt_or_ge j (i + 1) with hlt | hge
    · exact hall j hj1 (by omega)
    · have hje : j = i + 1 := by omega
      rw [hje]; exact hi⟩

lemma choicePhase_alt {L : Multiset ℕ} (hadm : Admissible L) {T : Finset ℕ} {i : ℕ}
    (h1 : L.count i = 1) (h2 : L.count (i + 1) = 1) :
    i ∈ choicePhase L T ↔ i + 1 ∉ choicePhase L T := by
  obtain ⟨s, hr0⟩ := inRun_exists hadm h1
  have hr : InRun L s i := hr0
  have hr2 : InRun L s (i + 1) := inRun_succ hr h2
  -- both `s` and `i` lie on the same run, and `s` is a member of `longPos`
  obtain ⟨hsi, hs1, hs0, hall⟩ := hr0
  have hsl : s ∈ longPos L := by
    rw [mem_longPos]
    refine ⟨hs1, ?_, hs0⟩
    rcases Nat.lt_or_ge s i with hlt | hge
    · exact hall (s + 1) (by omega) (by omega)
    · have hse : s = i := by omega
      rw [hse]; exact h2
  rw [choicePhase_inRun hsl hr, choicePhase_inRun hsl hr2]
  have he : i + 1 - s = (i - s) + 1 := by omega
  rw [he, Nat.even_add_one]
  tauto

lemma choicePhase_isChoice {L : Multiset ℕ} (hadm : Admissible L) (T : Finset ℕ) :
    IsChoice L (choicePhase L T) := by
  refine ⟨choicePhase_subset T, ?_, ?_⟩
  · intro i hi
    exact choicePhase_double hi
  · intro i hi hi1
    have h := choicePhase_alt (T := T) hadm hi hi1
    tauto

/-- Two choice sets that agree at a run start agree on the whole run. -/
lemma IsChoice.agree_on_run_iff {L : Multiset ℕ} {P Q : Finset ℕ} (hP : IsChoice L P)
    (hQ : IsChoice L Q) {s i : ℕ}
    (hall : ∀ j, s ≤ j → j ≤ i → L.count j = 1) (hsi : s ≤ i)
    (hstart : s ∈ P ↔ s ∈ Q) : (i ∈ P ↔ i ∈ Q) := by
  rcases Nat.lt_or_ge s i with hlt | hge
  · -- walk right from `s`, flipping at each step
    have key : ∀ n, s ≤ n → n ≤ i → (n ∈ P ↔ n ∈ Q) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hsn hni
        rcases Nat.lt_or_ge s n with hlt2 | hge2
        · have hc1 : L.count (n - 1) = 1 := hall (n - 1) (by omega) (by omega)
          have hcn : L.count n = 1 := hall n hsn hni
          have hc2 : L.count (n - 1 + 1) = 1 := by rw [show n - 1 + 1 = n by omega]; exact hcn
          have hIH : n - 1 ∈ P ↔ n - 1 ∈ Q := ih (n - 1) (by omega) (by omega) (by omega)
          have eP := hP.succ_iff_not hc1 hc2
          have eQ := hQ.succ_iff_not hc1 hc2
          rw [show n - 1 + 1 = n by omega] at eP eQ
          rw [eP, eQ, hIH]
        · have hsn' : s = n := by omega
          rw [← hsn']; exact hstart
    exact key i hsi le_rfl
  · have hsi' : s = i := by omega
    rw [← hsi']; exact hstart

/-- A run start whose run has length one and is not doubled is a short position. -/
lemma run_start_short {L : Multiset ℕ} {s : ℕ} (hs : L.count s = 1) (hprev : L.count (s - 1) ≠ 1)
    (hnext : L.count (s + 1) ≠ 1) : s ∈ shortPos L := by
  rw [mem_shortPos]
  refine ⟨hs, ?_, hprev⟩
  intro hcon
  exact hnext (by rwa [show s + 1 = s + 1 by rfl])

/-- **Phase determination.** Two choice sets avoiding short positions and agreeing on the
long-run starts are equal. -/
lemma long_determined {L : Multiset ℕ} (hadm : Admissible L) {P Q : Finset ℕ}
    (hP : IsChoice L P) (hQ : IsChoice L Q) (hPl : Disjoint P (shortPos L))
    (hQl : Disjoint Q (shortPos L))
    (hl : ∀ i ∈ longPos L, (i ∈ P ↔ i ∈ Q)) : P = Q := by
  ext k
  by_cases hmem : k ∈ L.toFinset
  · have hpos : 0 < L.count k := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hmem)
    have hle := hadm.2.1 k
    rcases Nat.lt_or_ge (L.count k) 2 with hlt | hge
    · have h1 : L.count k = 1 := by omega
      obtain ⟨s, hsk, hs1, hs0, hall⟩ := run_start L hadm k h1
      have hstart : s ∈ P ↔ s ∈ Q := by
        by_cases hlong : L.count (s + 1) = 1
        · exact hl s (mem_longPos.mpr ⟨hs1, hlong, hs0⟩)
        · have hshort : s ∈ shortPos L := run_start_short hs1 hs0 hlong
          exact iff_of_false (fun h => (Finset.disjoint_left.mp hPl) h hshort)
            (fun h => (Finset.disjoint_left.mp hQl) h hshort)
      exact hP.agree_on_run_iff hQ hall hsk hstart
    · have h2 : L.count k = 2 := by omega
      exact iff_of_true (hP.2.1 k h2) (hQ.2.1 k h2)
  · have hPk : k ∉ P := fun h => hmem (hP.1 h)
    have hQk : k ∉ Q := fun h => hmem (hQ.1 h)
    exact iff_of_false hPk hQk

lemma disjoint_shortPos_choicePhase {L : Multiset ℕ} (T : Finset ℕ) :
    Disjoint (choicePhase L T) (shortPos L) := by
  rw [Finset.disjoint_left]
  intro i hi his
  exact choicePhase_short his hi

/-- **The box of a phase**: `[zval P, zval (P ∪ shortPos)]` in choice-set form. -/
noncomputable def phaseBox (L : Multiset ℕ) (T : Finset ℕ) : Set ℕ :=
  DomInt (zval (choicePhase L T)) (zval (choicePhase L T ∪ shortPos L))

lemma phaseBox_sum (L : Multiset ℕ) (T : Finset ℕ) :
    phaseBox L T
      = DomInt (zval (choicePhase L T)) (zval (choicePhase L T) + ∑ i ∈ shortPos L, fib i) := by
  unfold phaseBox
  rw [zval_union_disjoint (disjoint_shortPos_choicePhase T), zval_shortPos_eq_sum]

lemma phaseBox_isMaxInt {n : ℕ} {L : Multiset ℕ} (hL : L ∈ Hz n) (T : Finset ℕ) :
    IsMaxInt n L (phaseBox L T) := by
  obtain ⟨hadm, -⟩ := (mem_Hz_iff n L).mp hL
  have hP : IsChoice L (choicePhase L T) := choicePhase_isChoice hadm T
  have haS : zval (choicePhase L T) ∈ S n L := mem_S_of_choice hL hP
  have hdisj : Disjoint (zeckendorf (zval (choicePhase L T))).toFinset (shortPos L) := by
    rw [Finset.disjoint_left]
    intro i hi his
    exact (Finset.disjoint_left.mp (disjoint_shortPos_choicePhase T))
      ((mem_zeck_zval hP hadm i).mp (List.mem_toFinset.mp hi)) his
  rw [phaseBox_sum]
  exact isMaxInt_of_box hL haS hdisj

lemma mem_phaseBox_self {n : ℕ} {L : Multiset ℕ} (hL : L ∈ Hz n) (T : Finset ℕ) :
    zval (choicePhase L T) ∈ phaseBox L T := by
  obtain ⟨hadm, -⟩ := (mem_Hz_iff n L).mp hL
  have hP : IsChoice L (choicePhase L T) := choicePhase_isChoice hadm T
  have hQ : IsChoice L (choicePhase L T ∪ shortPos L) :=
    hP.union_short (Finset.Subset.refl _) (disjoint_shortPos_choicePhase T)
  exact ⟨dom_refl _, (dom_zval_iff hadm hP hQ).mpr Finset.subset_union_left⟩

lemma phaseBox_inj {n : ℕ} {L : Multiset ℕ} (hL : L ∈ Hz n) {T T' : Finset ℕ}
    (hT : T ⊆ longPos L) (hT' : T' ⊆ longPos L) (h : phaseBox L T = phaseBox L T') :
    T = T' := by
  obtain ⟨hadm, -⟩ := (mem_Hz_iff n L).mp hL
  have hP : IsChoice L (choicePhase L T) := choicePhase_isChoice hadm T
  have hP' : IsChoice L (choicePhase L T') := choicePhase_isChoice hadm T'
  -- the lower endpoints of the two equal boxes agree
  have hPT := mem_phaseBox_self hL T
  have hPT' := mem_phaseBox_self hL T'
  rw [h] at hPT
  rw [← h] at hPT'
  have hle : zval (choicePhase L T) = zval (choicePhase L T') :=
    dom_antisymm hPT'.1 hPT.1
  have hPeq : choicePhase L T = choicePhase L T' := zval_inj_on hadm hP hP' hle
  ext i
  constructor
  · intro hi
    have hl : i ∈ longPos L := hT hi
    rw [← choicePhase_long hl, ← hPeq, choicePhase_long hl]
    exact hi
  · intro hi
    have hl : i ∈ longPos L := hT' hi
    rw [← choicePhase_long hl, hPeq, choicePhase_long hl]
    exact hi

lemma phaseBox_surj {n : ℕ} {L : Multiset ℕ} (hL : L ∈ Hz n) {I : Set ℕ}
    (hI : IsMaxInt n L I) : ∃ T ⊆ longPos L, I = phaseBox L T := by
  obtain ⟨hadm, -⟩ := (mem_Hz_iff n L).mp hL
  obtain ⟨a, haS, hdisj, hIeq⟩ := (isMaxInt_iff n L hL I).mp hI
  have hPa : IsChoice L (zeckendorf a).toFinset := choice_of_S haS
  set T := (zeckendorf a).toFinset ∩ longPos L with hTdef
  have hT : T ⊆ longPos L := Finset.inter_subset_right
  refine ⟨T, hT, ?_⟩
  have hP : IsChoice L (choicePhase L T) := choicePhase_isChoice hadm T
  have hPl : Disjoint (choicePhase L T) (shortPos L) := disjoint_shortPos_choicePhase T
  have hPeq : choicePhase L T = (zeckendorf a).toFinset := by
    refine long_determined hadm hP hPa hPl hdisj ?_
    have hTmem : ∀ j, (j ∈ T ↔ (j ∈ (zeckendorf a).toFinset ∧ j ∈ longPos L)) := by
      intro j; rw [hTdef]; exact Finset.mem_inter
    intro i hi
    rw [choicePhase_long hi, hTmem]
    constructor
    · rintro ⟨h1, -⟩; exact h1
    · intro h; exact ⟨h, hi⟩
  have hz : zval (choicePhase L T) = a := by
    rw [hPeq, zval_zeck_eq]
  rw [hIeq, phaseBox_sum, hz]

lemma maxInt_num (n : ℕ) (L : Multiset ℕ) (hL : L ∈ Hz n) :
    {I | IsMaxInt n L I}.ncard = 2 ^ longRuns L := by
  classical
  have hset : {I | IsMaxInt n L I} = phaseBox L '' ↑((longPos L).powerset) := by
    ext I
    constructor
    · intro hI
      obtain ⟨T, hT, rfl⟩ := phaseBox_surj hL hI
      exact ⟨T, Finset.mem_powerset.mpr hT, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      exact phaseBox_isMaxInt hL T
  have hinj : Set.InjOn (phaseBox L) ↑((longPos L).powerset) := by
    intro T hT T' hT' heq
    exact phaseBox_inj hL (Finset.mem_powerset.mp hT) (Finset.mem_powerset.mp hT') heq
  rw [hset, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_powerset,
    longRuns_eq_longPos_card]


theorem maxInt_partition (n : ℕ) (L : Multiset ℕ) (hL : L ∈ Hz n) :
    (∀ x ∈ S n L, ∃ I, IsMaxInt n L I ∧ x ∈ I) ∧
      (∀ I J, IsMaxInt n L I → IsMaxInt n L J → (I ∩ J).Nonempty → I = J) ∧
      {I | IsMaxInt n L I}.ncard = 2 ^ longRuns L ∧
      ∀ I, IsMaxInt n L I → I.ncard = 2 ^ shortRuns L :=
  ⟨maxInt_cover n L hL, maxInt_unique n L hL, maxInt_num n L hL, maxInt_size n L hL⟩

end HyperZeck

#print axioms HyperZeck.conjecture44
#print axioms HyperZeck.not_conjecture44_proper
#print axioms HyperZeck.maxInt_partition
#print axioms HyperZeck.isMaxInt_iff
