import Proofs.HesitatingCoeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Finite.Card

/-!
# Hesitating walks in the quadrant and in the octant

For every `n` the following sets of hesitating walks of length `2 n` starting at the origin have the
same number of elements: excursions in the quadrant, walks in the octant ending on the horizontal
axis, and walks in the octant ending on the thick diagonal `x = y` or `x = y + 1`.  This is
Conjecture 4 of J. Courtiel, É. Fusy, M. Lepoutre and M. Mishna (arXiv:1611.04489).
-/

namespace Hesitating

open Finset

/-- The two unit vectors. -/
def unit : Bool → ℤ × ℤ
  | true => (1, 0)
  | false => (0, 1)

/-- A pair of consecutive single steps of a hesitating walk. -/
inductive Pair
  /-- a positive step followed by a zero step -/
  | up (e : Bool)
  /-- a zero step followed by a negative step -/
  | down (e : Bool)
  /-- a positive step followed by a negative step -/
  | updown (e f : Bool)
  deriving DecidableEq

instance : Fintype Pair :=
  ⟨{.up true, .up false, .down true, .down false, .updown true true, .updown true false,
    .updown false true, .updown false false}, by rintro (_ | _) <;> decide +revert⟩

/-- The first single step of a pair. -/
def Pair.fst : Pair → ℤ × ℤ
  | .up e => unit e
  | .down _ => 0
  | .updown e _ => unit e

/-- The second single step of a pair. -/
def Pair.snd : Pair → ℤ × ℤ
  | .up _ => 0
  | .down e => -unit e
  | .updown _ f => -unit f

/-- The end point of a walk that starts at the origin. -/
def pos (w : List Pair) : ℤ × ℤ := (w.map fun s => s.fst + s.snd).sum

/-- The walk stays in the region `R` after every single step. -/
def Stays (R : ℤ × ℤ → Prop) (w : List Pair) : Prop :=
  ∀ u s, u ++ [s] <+: w → R (pos u + s.fst) ∧ R (pos u + s.fst + s.snd)

/-- The quadrant. -/
def Quadrant (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2

/-- The octant. -/
def Octant (p : ℤ × ℤ) : Prop := 0 ≤ p.2 ∧ p.2 ≤ p.1

theorem pos_snoc (w : List Pair) (s : Pair) : pos (w ++ [s]) = pos w + s.fst + s.snd := by
  simp [pos, add_assoc]

theorem stays_snoc (R : ℤ × ℤ → Prop) (w : List Pair) (s : Pair) :
    Stays R (w ++ [s]) ↔ Stays R w ∧ R (pos w + s.fst) ∧ R (pos w + s.fst + s.snd) := by
  constructor
  · intro h
    exact ⟨fun u t hu => h u t (hu.trans (List.prefix_append _ _)), h w s List.prefix_rfl⟩
  · rintro ⟨h1, h2⟩ u t hu
    rcases List.prefix_concat_iff.1 hu with h | h
    · obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
      cases h'
      exact h2
    · exact h1 u t h

/-- All lists of `n` pairs. -/
def lists : ℕ → Finset (List Pair)
  | 0 => {[]}
  | n + 1 => univ.biUnion fun s : Pair => (lists n).image (· ++ [s])

theorem mem_lists (n : ℕ) (w : List Pair) : w ∈ lists n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [lists]
  | succ n ih =>
    simp only [lists, mem_biUnion, mem_univ, true_and, mem_image, ih]
    constructor
    · rintro ⟨s, u, rfl, rfl⟩; simp
    · intro h
      have hne : w ≠ [] := by rintro rfl; simp at h
      refine ⟨w.getLast hne, w.dropLast, by simp [h], List.dropLast_append_getLast hne⟩

open Classical in
/-- The number of walks with `n` pairs that stay in `R` and end at `p`. -/
noncomputable def cnt (R : ℤ × ℤ → Prop) (n : ℕ) (p : ℤ × ℤ) : ℕ :=
  #{w ∈ lists n | Stays R w ∧ pos w = p}

open Classical in
theorem cnt_succ (R : ℤ × ℤ → Prop) (n : ℕ) (p : ℤ × ℤ) (hp : R p) :
    cnt R (n + 1) p = ∑ s : Pair, if R (p - s.snd) then cnt R n (p - s.snd - s.fst) else 0 := by
  rw [cnt, lists, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun s _ => ?_
    rw [filter_image, card_image_of_injective _ (List.append_left_injective [s])]
    split_ifs with h
    · rw [cnt]
      congr 1
      refine filter_congr fun w _ => ?_
      rw [stays_snoc, pos_snoc]
      constructor
      · rintro ⟨⟨h1, -, -⟩, h2⟩
        exact ⟨h1, by rw [← h2]; abel⟩
      · rintro ⟨h1, h2⟩
        have h3 : pos w + s.fst = p - s.snd := by rw [h2]; abel
        exact ⟨⟨h1, by rwa [h3], by rw [h3]; simpa using hp⟩, by rw [h3]; abel⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro w - ⟨h1, h2⟩
      rw [stays_snoc] at h1
      rw [pos_snoc] at h2
      apply h
      have h3 : p - s.snd = pos w + s.fst := by rw [← h2]; abel
      rw [h3]; exact h1.2.1
  · intro s _ t _ hst
    simp only [Function.onFun, disjoint_left, mem_filter, mem_image]
    rintro _ ⟨⟨u, _, rfl⟩, _⟩ ⟨⟨v, _, h⟩, _⟩
    have := (List.append_inj' h rfl).2
    simp only [List.cons.injEq, and_true] at this
    exact hst this.symm

theorem cnt_outside (R : ℤ × ℤ → Prop) (h0 : R 0) (n : ℕ) (p : ℤ × ℤ) (hp : ¬R p) :
    cnt R n p = 0 := by
  classical
  rw [cnt, card_eq_zero, filter_eq_empty_iff]
  rintro w - ⟨h1, rfl⟩
  apply hp
  rcases List.eq_nil_or_concat w with rfl | ⟨u, s, rfl⟩
  · exact h0
  · rw [List.concat_eq_append] at *
    rw [pos_snoc]; exact ((stays_snoc R u s).1 h1).2.2

theorem sum_pair (f : Pair → ℤ) : ∑ s, f s = f (.up true) + f (.up false) + f (.down true) +
    f (.down false) + f (.updown true true) + f (.updown true false) + f (.updown false true) +
    f (.updown false false) := by
  change ∑ s ∈ ({.up true, .up false, .down true, .down false, .updown true true,
    .updown true false, .updown false true, .updown false false} : Finset Pair), f s = _
  simp [add_assoc]

theorem cnt_zero (R : ℤ × ℤ → Prop) (p : ℤ × ℤ) : cnt R 0 p = if p = 0 then 1 else 0 := by
  classical
  have h : Stays R [] := fun u s h => by simp at h
  simp only [cnt, lists, filter_singleton, h, true_and]
  by_cases hp : p = 0
  · subst hp; simp [pos]
  · have : ¬pos [] = p := fun h' => hp (by rw [← h']; rfl)
    simp [this, hp]

/-- The reflection principle in the octant. -/
theorem cnt_octant (n : ℕ) (x y : ℤ) (h1 : 0 ≤ y) (h2 : y ≤ x) :
    (cnt Octant n (x, y) : ℤ) = oct (c n) x y := by
  classical
  induction n generalizing x y with
  | zero =>
    rw [cnt_zero]
    simp only [oct, c, Prod.mk_eq_zero]
    rw [if_neg (show ¬(x + 1 = 0 ∧ y - 1 = 0) by omega),
      if_neg (show ¬(x + 3 = 0 ∧ y - 2 = 0) by omega),
      if_neg (show ¬(x + 4 = 0 ∧ y - 2 = 0) by omega),
      if_neg (show ¬(x + 5 = 0 ∧ y - 1 = 0) by omega),
      if_neg (show ¬(x + 5 = 0 ∧ y = 0) by omega),
      if_neg (show ¬(x + 4 = 0 ∧ y + 2 = 0) by omega),
      if_neg (show ¬(x + 3 = 0 ∧ y + 3 = 0) by omega),
      if_neg (show ¬(x + 1 = 0 ∧ y + 4 = 0) by omega),
      if_neg (show ¬(x = 0 ∧ y + 4 = 0) by omega),
      if_neg (show ¬(x - 1 = 0 ∧ y + 3 = 0) by omega),
      if_neg (show ¬(x - 1 = 0 ∧ y + 2 = 0) by omega)]
    split_ifs <;> simp
  | succ n ih =>
    have key : ∀ u v : ℤ, -1 ≤ v → v ≤ u + 1 → (cnt Octant n (u, v) : ℤ) = oct (c n) u v := by
      intro u v hv hu
      by_cases hR : Octant (u, v)
      · exact ih u v hR.1 hR.2
      · rw [cnt_outside Octant ⟨le_rfl, le_rfl⟩ n _ hR]
        simp only [Octant, not_and_or, not_le] at hR
        rcases hR with h | h
        · obtain rfl : v = -1 := by omega
          rw [oct_bottom]; rfl
        · obtain rfl : v = u + 1 := by omega
          rw [oct_diag]; rfl
    rw [cnt_succ Octant n (x, y) ⟨h1, h2⟩]
    push_cast
    rw [sum_pair]
    simp only [Pair.fst, Pair.snd, unit, Prod.mk_sub_mk, sub_zero, sub_neg_eq_add,
      Prod.mk_add_mk, add_zero, add_sub_cancel_right]
    change _ = oct (T (c n)) x y
    rw [oct_T, T]
    have a1 := key (x - 1) y (by omega) (by omega)
    have a2 := key x (y - 1) (by omega) (by omega)
    have a3 := key (x + 1) y (by omega) (by omega)
    have a4 := key x (y + 1) (by omega) (by omega)
    have a5 := key x y (by omega) (by omega)
    have a7 := key (x + 1) (y - 1) (by omega) (by omega)
    have o : ∀ q, ¬Octant q → (cnt Octant n q : ℤ) = 0 := fun q hq => by
      rw [cnt_outside Octant ⟨le_rfl, le_rfl⟩ n q hq]; rfl
    have e : ∀ q, (if Octant q then (cnt Octant n q : ℤ) else 0) = cnt Octant n q := fun q => by
      split_ifs with hq
      · rfl
      · rw [o q hq]
    have t1 : Octant (x, y) := ⟨h1, h2⟩
    have t2 : Octant (x + 1, y) := ⟨h1, by simp only; omega⟩
    rw [e, e, if_pos t1, if_pos t1, if_pos t2, if_pos t2, a1, a2, a3, a4, a5]
    rcases eq_or_lt_of_le h2 with h | h
    · subst h
      have t3 : ¬Octant (y, y + 1) := fun h => by have := h.2; simp only at this; omega
      rw [if_neg t3, if_neg t3]
      have b1 := oct_anti n y y
      have b2 := oct_diag n (y - 1)
      have b3 := oct_diag n y
      rw [sub_add_cancel] at b2
      linarith
    · have t3 : Octant (x, y + 1) := ⟨by simp only; omega, by simp only; omega⟩
      have a6 := key (x - 1) (y + 1) (by omega) (by omega)
      rw [if_pos t3, if_pos t3]
      linarith

/-- The reflection principle in the quadrant. -/
theorem cnt_quadrant (n : ℕ) (x y : ℤ) (h1 : 0 ≤ x) (h2 : 0 ≤ y) :
    (cnt Quadrant n (x, y) : ℤ) = quad (c n) x y := by
  classical
  induction n generalizing x y with
  | zero =>
    rw [cnt_zero]
    simp only [quad, c, Prod.mk_eq_zero]
    rw [if_neg (show ¬(x + 2 = 0 ∧ y - 1 = 0) by omega),
      if_neg (show ¬(x - 1 = 0 ∧ y + 2 = 0) by omega),
      if_neg (show ¬(x = 0 ∧ y + 3 = 0) by omega),
      if_neg (show ¬(x + 3 = 0 ∧ y = 0) by omega),
      if_neg (show ¬(x + 2 = 0 ∧ y + 2 = 0) by omega)]
    split_ifs <;> simp
  | succ n ih =>
    have key : ∀ u v : ℤ, -1 ≤ u → -1 ≤ v → (cnt Quadrant n (u, v) : ℤ) = quad (c n) u v := by
      intro u v hu hv
      by_cases hR : Quadrant (u, v)
      · exact ih u v hR.1 hR.2
      · rw [cnt_outside Quadrant ⟨le_rfl, le_rfl⟩ n _ hR]
        simp only [Quadrant, not_and_or, not_le] at hR
        rcases hR with h | h
        · obtain rfl : u = -1 := by omega
          rw [quad_left]; rfl
        · obtain rfl : v = -1 := by omega
          rw [quad_bottom]; rfl
    rw [cnt_succ Quadrant n (x, y) ⟨h1, h2⟩]
    push_cast
    rw [sum_pair]
    simp only [Pair.fst, Pair.snd, unit, Prod.mk_sub_mk, sub_zero, sub_neg_eq_add,
      Prod.mk_add_mk, add_zero, add_sub_cancel_right]
    change _ = quad (T (c n)) x y
    rw [quad_T, T]
    have e : ∀ q, (if Quadrant q then (cnt Quadrant n q : ℤ) else 0) = cnt Quadrant n q :=
      fun q => by
        split_ifs with hq
        · rfl
        · rw [cnt_outside Quadrant ⟨le_rfl, le_rfl⟩ n q hq]; rfl
    have t1 : Quadrant (x, y) := ⟨h1, h2⟩
    have t2 : Quadrant (x + 1, y) := ⟨by simp only; omega, h2⟩
    have t3 : Quadrant (x, y + 1) := ⟨h1, by simp only; omega⟩
    rw [e, e, if_pos t1, if_pos t1, if_pos t2, if_pos t2, if_pos t3, if_pos t3,
      key (x - 1) y (by omega) (by omega), key x (y - 1) (by omega) (by omega),
      key (x + 1) y (by omega) (by omega), key x (y + 1) (by omega) (by omega),
      key x y (by omega) (by omega), key (x + 1) (y - 1) (by omega) (by omega),
      key (x - 1) (y + 1) (by omega) (by omega)]
    ring

/-! ### The three families -/

/-- An end point of an octant walk with `n` pairs has abscissa at most `n`. -/
theorem pos_le (w : List Pair) : (pos w).1 ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [pos]
  | append_singleton w s ih =>
    rw [pos_snoc, List.length_append, List.length_singleton]
    push_cast
    rcases s with (_ | _) | (_ | _) | ⟨_ | _, _ | _⟩ <;> simp [Pair.fst, Pair.snd, unit] <;> omega

theorem stays_pos (R : ℤ × ℤ → Prop) (h0 : R 0) (w : List Pair) (h : Stays R w) : R (pos w) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨u, s, rfl⟩
  · exact h0
  · rw [List.concat_eq_append] at *
    rw [pos_snoc]; exact ((stays_snoc R u s).1 h).2.2

/-- Octant walks ending on a set of points that is met once for every index `i`. -/
theorem card_line (n : ℕ) (P : ℤ × ℤ → Prop) (g : ℤ × ℤ → ℤ) (q : ℤ → ℤ × ℤ)
    (h1 : ∀ p, Octant p → P p → q (g p) = p ∧ 0 ≤ g p ∧ g p ≤ p.1)
    (h2 : ∀ i, 0 ≤ i → P (q i) ∧ g (q i) = i) :
    Nat.card {w : List Pair // w.length = n ∧ Stays Octant w ∧ P (pos w)} =
      ∑ i ∈ range (n + 1), cnt Octant n (q i) := by
  classical
  have e : Nat.card {w : List Pair // w.length = n ∧ Stays Octant w ∧ P (pos w)} =
      #{w ∈ lists n | Stays Octant w ∧ P (pos w)} := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w => by simp [mem_lists])
  rw [e, card_eq_sum_card_fiberwise (f := fun w => (g (pos w)).toNat) (t := range (n + 1))]
  · refine sum_congr rfl fun i _ => ?_
    rw [cnt, filter_filter]
    congr 1
    refine filter_congr fun w _ => ?_
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩
      obtain ⟨h6, h7, -⟩ := h1 _ (stays_pos Octant ⟨le_rfl, le_rfl⟩ w h3) h4
      refine ⟨h3, ?_⟩
      rw [← h6]; congr 1; omega
    · rintro ⟨h3, h4⟩
      obtain ⟨h5, h6⟩ := h2 i (by omega)
      rw [h4, h6]
      exact ⟨⟨h3, h5⟩, by simp⟩
  · intro w hw
    simp only [coe_filter, Set.mem_setOf_eq, mem_lists] at hw
    obtain ⟨-, h7, h8⟩ := h1 _ (stays_pos Octant ⟨le_rfl, le_rfl⟩ w hw.2.1) hw.2.2
    have := pos_le w
    simp only [coe_range, Set.mem_Iio]
    omega

theorem telescope (f : ℤ → ℤ) (n : ℕ) :
    ∑ i ∈ range n, (f i - f (i + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Octant walks ending on the axis `y = 0`, counted by quadrant excursions. -/
theorem card_axis (n : ℕ) :
    Nat.card {w : List Pair // w.length = n ∧ Stays Octant w ∧ (pos w).2 = 0} =
      cnt Quadrant n 0 := by
  rw [card_line n (fun p => p.2 = 0) (fun p => p.1) (fun i => (i, 0))
    (fun p h h' => ⟨Prod.ext rfl h'.symm, h.1.trans h.2, le_rfl⟩) (fun i _ => ⟨rfl, rfl⟩)]
  have h := cnt_quadrant n 0 0 le_rfl le_rfl
  zify
  rw [show (0 : ℤ × ℤ) = (0, 0) from rfl, h, ← PA_zero,
    sum_congr rfl fun (i : ℕ) _ =>
      (cnt_octant n (i : ℤ) 0 le_rfl (by omega)).trans (oct_axis n i),
    telescope, PA_large n ((n + 1 : ℕ) : ℤ) (by push_cast; omega), sub_zero]

/-- Octant walks ending on the thick diagonal, counted by quadrant excursions. -/
theorem card_diagonal (n : ℕ) :
    Nat.card {w : List Pair // w.length = n ∧ Stays Octant w ∧
      ((pos w).1 = (pos w).2 ∨ (pos w).1 = (pos w).2 + 1)} = cnt Quadrant n 0 := by
  classical
  have e : Nat.card {w : List Pair // w.length = n ∧ Stays Octant w ∧
      ((pos w).1 = (pos w).2 ∨ (pos w).1 = (pos w).2 + 1)} =
      Nat.card {w : List Pair // w.length = n ∧ Stays Octant w ∧ (pos w).1 = (pos w).2} +
      Nat.card {w : List Pair // w.length = n ∧ Stays Octant w ∧ (pos w).1 = (pos w).2 + 1} := by
    have k : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P],
        Nat.card {w : List Pair // w.length = n ∧ Stays Octant w ∧ P (pos w)} =
          #{w ∈ lists n | Stays Octant w ∧ P (pos w)} := fun P _ => by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun w => by simp [mem_lists])
    rw [k fun p => p.1 = p.2 ∨ p.1 = p.2 + 1, k fun p => p.1 = p.2, k fun p => p.1 = p.2 + 1,
      ← card_union_of_disjoint, ← filter_or]
    · congr 1; ext w; simp only [mem_filter]; tauto
    · rw [disjoint_filter]; rintro w - ⟨-, h⟩ ⟨-, h'⟩; omega
  rw [e, card_line n (fun p => p.1 = p.2) (fun p => p.2) (fun i => (i, i))
    (fun p h h' => ⟨Prod.ext h'.symm rfl, h.1, h.2⟩) (fun i _ => ⟨rfl, rfl⟩),
    card_line n (fun p => p.1 = p.2 + 1) (fun p => p.2) (fun i => (i + 1, i))
    (fun p h h' => ⟨Prod.ext h'.symm rfl, h.1, h.2⟩) (fun i _ => ⟨rfl, rfl⟩), ← sum_add_distrib]
  have h := cnt_quadrant n 0 0 le_rfl le_rfl
  zify
  rw [show (0 : ℤ × ℤ) = (0, 0) from rfl, h, ← PA_zero, ← PD_zero,
    sum_congr rfl fun (i : ℕ) _ => by
      rw [cnt_octant n (i : ℤ) i (by omega) le_rfl, cnt_octant n ((i : ℤ) + 1) i (by omega) (by omega),
        oct_thick n i],
    telescope, PD_large n ((n + 1 : ℕ) : ℤ) (by push_cast; omega), sub_zero]

theorem card_excursion (n : ℕ) :
    Nat.card {w : List Pair // w.length = n ∧ Stays Quadrant w ∧ pos w = 0} = cnt Quadrant n 0 := by
  classical
  rw [cnt, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w => by simp [mem_lists])

theorem finite_length (n : ℕ) (P : List Pair → Prop) :
    Finite {w : List Pair // w.length = n ∧ P w} := by
  refine Set.Finite.to_subtype (s := {w | w.length = n ∧ P w}) ?_
  exact (lists n).finite_toSet.subset fun w hw => (mem_lists n w).2 hw.1

/-- **Conjecture 4** of Courtiel, Fusy, Lepoutre and Mishna: for every `n` the hesitating excursions
of length `2 n` in the quadrant, the hesitating walks of length `2 n` in the octant that end on the
axis, and those that end on the thick diagonal are in bijection. -/
theorem conjecture_4 (n : ℕ) :
    Nonempty ({w : List Pair // w.length = n ∧ Stays Quadrant w ∧ pos w = 0} ≃
      {w : List Pair // w.length = n ∧ Stays Octant w ∧ (pos w).2 = 0}) ∧
    Nonempty ({w : List Pair // w.length = n ∧ Stays Quadrant w ∧ pos w = 0} ≃
      {w : List Pair // w.length = n ∧ Stays Octant w ∧
        ((pos w).1 = (pos w).2 ∨ (pos w).1 = (pos w).2 + 1)}) := by
  have f1 := finite_length n fun w => Stays Quadrant w ∧ pos w = 0
  have f2 := finite_length n fun w => Stays Octant w ∧ (pos w).2 = 0
  have f3 := finite_length n fun w => Stays Octant w ∧
    ((pos w).1 = (pos w).2 ∨ (pos w).1 = (pos w).2 + 1)
  exact ⟨Finite.card_eq.1 ((card_excursion n).trans (card_axis n).symm),
    Finite.card_eq.1 ((card_excursion n).trans (card_diagonal n).symm)⟩

end Hesitating
