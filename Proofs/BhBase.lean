import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine signed permutations, transpositions, and total displacement

The affine Weyl group of type C with window size `n` is the group of the bijections `w` of `ℤ`
with `w (-i) = -w i` and `w (i + (2 n + 2)) = w i + (2 n + 2)`.  Type B is the subgroup given by an evenness
condition.  This file contains the basic facts about these groups.
-/

namespace Bargain
open Finset

/-- Affine signed permutations (affine type C, window size `n`). -/
structure InC (n : ℕ) (w : Equiv.Perm ℤ) : Prop where
  odd : ∀ i, w (-i) = -w i
  shift : ∀ i, w (i + (2 * n + 2)) = w i + (2 * n + 2)

/-- Affine type B: the number of `i > 0` with `w i < 0` is even. -/
def InB (n : ℕ) (w : Equiv.Perm ℤ) : Prop :=
  InC n w ∧ Even {i : ℤ | 0 < i ∧ w i < 0}.ncard

/-- `x` and `y` are in the same symmetry class. -/
def Cl (n : ℕ) (x y : ℤ) : Prop := (2 * n + 2 : ℤ) ∣ x - y ∨ (2 * n + 2 : ℤ) ∣ x + y

/-- The transpositions of affine type B: elements that exchange two different integers `x`, `y` and
fix all integers outside the symmetry classes of `x` and `y`. -/
def IsTransp (n : ℕ) (t : Equiv.Perm ℤ) : Prop :=
  InB n t ∧ ∃ x y : ℤ, x ≠ y ∧ t x = y ∧ t y = x ∧ ∀ i, ¬ Cl n i x → ¬ Cl n i y → t i = i

/-- Total displacement. -/
def dis (n : ℕ) (w : Equiv.Perm ℤ) : ℤ := ∑ i ∈ Icc (1 : ℤ) n, |w i - i|

variable {n : ℕ} {w v t : Equiv.Perm ℤ}

theorem InC.shiftk (h : InC n w) (i k : ℤ) :
    w (i + (2 * n + 2) * k) = w i + (2 * n + 2) * k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show i + (2 * n + 2) * ((k : ℤ) + 1) = i + (2 * n + 2) * k + (2 * n + 2) by ring,
      h.shift, ih]
    ring
  | pred k ih =>
    have := h.shift (i + (2 * n + 2) * (-(k : ℤ) - 1))
    rw [show i + (2 * n + 2) * (-(k : ℤ) - 1) + (2 * n + 2) = i + (2 * n + 2) * (-(k : ℤ)) by ring,
      ih] at this
    linarith

theorem InC.zero (h : InC n w) : w 0 = 0 := by
  have := h.odd 0; simp at this; omega

theorem InC.mid (h : InC n w) : w (n + 1) = n + 1 := by
  have h1 := h.odd (n + 1)
  have h2 := h.shift (-(n + 1))
  rw [show (-(n + 1) + (2 * n + 2) : ℤ) = n + 1 by ring] at h2
  omega

theorem InC.refl' (h : InC n w) (i : ℤ) : w (2 * n + 2 - i) = 2 * n + 2 - w i := by
  have := h.shift (-i)
  rw [h.odd, show -i + (2 * n + 2) = 2 * n + 2 - i by ring] at this
  linarith

theorem InC.mul (h : InC n w) (h' : InC n v) : InC n (w * v) :=
  ⟨fun i => by simp [h'.odd, h.odd], fun i => by simp [h'.shift, h.shift]⟩

theorem InC.one : InC n 1 := ⟨fun _ => rfl, fun _ => rfl⟩

theorem InC.ne_zero (h : InC n w) {i : ℤ} (hi : i ≠ 0) : w i ≠ 0 := by
  intro h0; exact hi (w.injective (h0.trans h.zero.symm))

/-- The set in the evenness condition is finite. -/
theorem InC.fin (h : InC n w) : {i : ℤ | 0 < i ∧ w i < 0}.Finite := by
  set N : ℤ := 2 * n + 2 with hN
  have N0 : 0 < N := by omega
  refine (Set.finite_Icc (1 : ℤ) (N + ∑ r ∈ Ico 0 N, |w r|)).subset ?_
  rintro i ⟨h0, h1⟩
  have e := Int.emod_add_mul_ediv i N
  have r0 := Int.emod_nonneg i N0.ne'
  have r1 := Int.emod_lt_of_pos i N0
  have hs := h.shiftk (i % N) (i / N)
  rw [← hN, e] at hs
  have hb : |w (i % N)| ≤ ∑ r ∈ Ico 0 N, |w r| :=
    single_le_sum (f := fun r => |w r|) (fun _ _ => abs_nonneg _) (mem_Ico.2 ⟨r0, r1⟩)
  have := neg_abs_le (w (i % N))
  constructor <;> omega

theorem even_mul (h : InC n w) (h' : InC n v)
    (e : Even {i : ℤ | 0 < i ∧ w i < 0}.ncard) (e' : Even {i : ℤ | 0 < i ∧ v i < 0}.ncard) :
    Even {i : ℤ | 0 < i ∧ (w * v) i < 0}.ncard := by
  set S := {i : ℤ | 0 < i ∧ v i < 0} with hS
  set A := {i : ℤ | 0 < i ∧ w (|v i|) < 0} with hA
  have hAc : A.ncard = {i : ℤ | 0 < i ∧ w i < 0}.ncard := by
    rw [← Set.InjOn.ncard_image (f := fun i => |v i|) (s := A)]
    · congr 1; ext k; constructor
      · rintro ⟨i, ⟨h0, h1⟩, rfl⟩
        exact ⟨abs_pos.2 (h'.ne_zero h0.ne'), h1⟩
      · rintro ⟨h0, h1⟩
        obtain ⟨i, hi⟩ := v.surjective k
        have hi0 : i ≠ 0 := by rintro rfl; rw [h'.zero] at hi; omega
        have hv : |v (|i|)| = k := by
          rcases abs_cases i with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a]
          · rw [hi, abs_of_pos h0]
          · rw [h'.odd, hi, abs_neg, abs_of_pos h0]
        exact ⟨|i|, ⟨abs_pos.2 hi0, by rw [hv]; exact h1⟩, hv⟩
    · rintro i ⟨h0, _⟩ k ⟨h1, _⟩ hik
      rcases abs_eq_abs.1 hik with e | e
      · exact v.injective e
      · rw [← h'.odd] at e; have := v.injective e; omega
  have hSf : S.Finite := h'.fin
  have hAf : A.Finite := by
    by_contra hinf
    have h0 := hAc
    have : (fun i => |v i|) '' A ⊆ {i : ℤ | 0 < i ∧ w i < 0} := by
      rintro _ ⟨i, ⟨h0, h1⟩, rfl⟩; exact ⟨abs_pos.2 (h'.ne_zero h0.ne'), h1⟩
    refine hinf (Set.Finite.of_finite_image (h.fin.subset this) ?_)
    rintro i ⟨h0, _⟩ k ⟨h1, _⟩ hik
    rcases abs_eq_abs.1 hik with e | e
    · exact v.injective e
    · rw [← h'.odd] at e; have := v.injective e; omega
  have key : {i : ℤ | 0 < i ∧ (w * v) i < 0} = (S \ A) ∪ (A \ S) := by
    ext i
    simp only [hS, hA, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, Equiv.Perm.mul_apply]
    by_cases h0 : 0 < i
    · have hv := h'.ne_zero h0.ne'
      have hw := h.ne_zero hv
      rcases lt_or_gt_of_ne hv with h1 | h1
      · rw [abs_of_neg h1, h.odd]; omega
      · rw [abs_of_pos h1]; omega
    · simp [h0]
  rw [key, Set.ncard_union_eq (Set.disjoint_left.2 (by rintro i ⟨_, a⟩ ⟨b, _⟩; exact a b)) hSf.sdiff hAf.sdiff]
  have h1 := Set.ncard_inter_add_ncard_diff_eq_ncard S A hSf
  have h2 := Set.ncard_inter_add_ncard_diff_eq_ncard A S hAf
  rw [Set.inter_comm] at h2
  rw [← hAc] at e
  rw [Nat.even_iff] at *
  omega

theorem InB.mul (h : InB n w) (h' : InB n v) : InB n (w * v) :=
  ⟨h.1.mul h'.1, even_mul h.1 h'.1 h.2 h'.2⟩

theorem InB.one : InB n 1 := by
  refine ⟨InC.one, ?_⟩
  have : {i : ℤ | 0 < i ∧ (1 : Equiv.Perm ℤ) i < 0} = ∅ := by
    ext i; simp; omega
  rw [this]; simp

/-! ### Symmetry classes -/

theorem small {z : ℤ} (h : (2 * n + 2 : ℤ) ∣ z) (h1 : -(2 * n + 2) < z) (h2 : z < 2 * n + 2) :
    z = 0 := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h1, h2⟩)

theorem cl_unique {r s : ℤ} (hr : r ∈ Icc (1 : ℤ) n) (hs : s ∈ Icc (1 : ℤ) n) (h : Cl n r s) :
    r = s := by
  rw [mem_Icc] at hr hs
  rcases h with h | h <;> have := small h (by omega) (by omega) <;> omega

theorem Cl.symm {x y : ℤ} (h : Cl n x y) : Cl n y x := by
  rcases h with h | h
  · left; rw [← neg_sub]; exact (dvd_neg).2 h
  · right; rwa [add_comm y x]

theorem Cl.trans {x y z : ℤ} (h : Cl n x y) (h' : Cl n y z) : Cl n x z := by
  rcases h with h | h <;> rcases h' with h' | h'
  · left; have := dvd_add h h'; rwa [show x - y + (y - z) = x - z by ring] at this
  · right; have := dvd_add h h'; rwa [show x - y + (y + z) = x + z by ring] at this
  · right; have := dvd_sub h h'; rwa [show x + y - (y - z) = x + z by ring] at this
  · left; have := dvd_sub h h'; rwa [show x + y - (y + z) = x - z by ring] at this

theorem InC.nonfix (h : InC n w) {x : ℤ} (hx : w x ≠ x) : ¬ (2 * n + 2 : ℤ) ∣ 2 * x := by
  rintro ⟨k, hk⟩
  apply hx
  have hx' : x = (n + 1) * k := by linarith
  rcases Int.even_or_odd' k with ⟨c, rfl | rfl⟩
  · have := h.shiftk 0 c
    rw [h.zero, zero_add] at this
    rw [hx', show ((n : ℤ) + 1) * (2 * c) = (2 * n + 2) * c by ring, this]
  · have := h.shiftk (n + 1) c
    rw [h.mid] at this
    rw [hx', show ((n : ℤ) + 1) * (2 * c + 1) = n + 1 + (2 * n + 2) * c by ring, this]

theorem exists_rep {x : ℤ} (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x) :
    ∃ r ∈ Icc (1 : ℤ) n, ∃ k : ℤ, x = r + (2 * n + 2) * k ∨ x = -r + (2 * n + 2) * k := by
  have N0 : (0 : ℤ) < 2 * n + 2 := by omega
  have e := Int.emod_add_mul_ediv x (2 * n + 2)
  have r0 := Int.emod_nonneg x N0.ne'
  have r1 := Int.emod_lt_of_pos x N0
  set r := x % (2 * n + 2)
  set k := x / (2 * n + 2)
  have a0 : r ≠ 0 := fun h => hx ⟨2 * k, by rw [← e, h]; ring⟩
  have a1 : r ≠ n + 1 := fun h => hx ⟨2 * k + 1, by rw [← e, h]; ring⟩
  by_cases h : r ≤ n
  · exact ⟨r, mem_Icc.2 ⟨by omega, h⟩, k, Or.inl e.symm⟩
  · refine ⟨2 * n + 2 - r, mem_Icc.2 ⟨by omega, by omega⟩, k + 1, Or.inr ?_⟩
    rw [← e]; ring

theorem not_dvd_two {x : ℤ} (h0 : x ≠ 0) (h : |x| ≤ n) : ¬ (2 * n + 2 : ℤ) ∣ 2 * x := by
  rw [abs_le] at h
  intro hd; have := small hd (by omega) (by omega); omega

/-- Two sums that differ in at most two places. -/
theorem sum_two {s : Finset ℤ} {F G : ℤ → ℤ} {a b : ℤ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (h : ∀ i ∈ s, i ≠ a → i ≠ b → F i = G i) :
    ∑ i ∈ s, F i = ∑ i ∈ s, G i + (F a - G a) + (F b - G b) := by
  have : ∑ i ∈ s, (F i - G i) = ∑ i ∈ {a, b}, (F i - G i) := by
    refine (sum_subset (by simp [insert_subset_iff, ha, hb]) ?_).symm
    intro i hi hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    rw [h i hi hn.1 hn.2, sub_self]
  rw [sum_pair hab, sum_sub_distrib] at this
  linarith

theorem sum_one {s : Finset ℤ} {F G : ℤ → ℤ} {a : ℤ} (ha : a ∈ s)
    (h : ∀ i ∈ s, i ≠ a → F i = G i) :
    ∑ i ∈ s, F i = ∑ i ∈ s, G i + (F a - G a) := by
  have : ∑ i ∈ s, (F i - G i) = ∑ i ∈ {a}, (F i - G i) := by
    refine (sum_subset (by simp [ha]) ?_).symm
    intro i hi hn
    rw [h i hi (by simpa using hn), sub_self]
  rw [sum_singleton, sum_sub_distrib] at this
  linarith

/-- Data of a transposition `t` (without the evenness condition). -/
structure Tr (n : ℕ) (t : Equiv.Perm ℤ) (x y : ℤ) : Prop where
  c : InC n t
  ne : x ≠ y
  tx : t x = y
  ty : t y = x
  fix : ∀ i, ¬ Cl n i x → ¬ Cl n i y → t i = i

theorem Tr.symm {x y : ℤ} (h : Tr n t x y) : Tr n t y x :=
  ⟨h.c, h.ne.symm, h.ty, h.tx, fun i a b => h.fix i b a⟩

theorem Tr.neg {x y : ℤ} (h : Tr n t x y) : Tr n t (-x) (-y) := by
  refine ⟨h.c, by have := h.ne; omega, by rw [h.c.odd, h.tx], by rw [h.c.odd, h.ty], ?_⟩
  intro i a b
  refine h.fix i (fun c => a ?_) (fun c => b ?_)
  · rcases c with c | c
    · right; simpa [sub_eq_add_neg] using c
    · left; simpa using c
  · rcases c with c | c
    · right; simpa [sub_eq_add_neg] using c
    · left; simpa using c

theorem Tr.shift {x y : ℤ} (h : Tr n t x y) (k : ℤ) :
    Tr n t (x + (2 * n + 2) * k) (y + (2 * n + 2) * k) := by
  have aux : ∀ i z : ℤ, Cl n i z → Cl n i (z + (2 * n + 2) * k) := by
    intro i z c
    exact c.trans (Or.inl ⟨-k, by ring⟩)
  refine ⟨h.c, by have := h.ne; omega, by rw [h.c.shiftk, h.tx], by rw [h.c.shiftk, h.ty], ?_⟩
  intro i a b
  exact h.fix i (fun c => a (aux _ _ c)) (fun c => b (aux _ _ c))

theorem abs_class (h : InC n v) {i k : ℤ} (hc : Cl n i k) : |v i - i| = |v k - k| := by
  rcases hc with ⟨c, hc⟩ | ⟨c, hc⟩
  · have e : i = k + (2 * n + 2) * c := by linarith
    rw [e, h.shiftk]; congr 1; ring
  · have e : i = -k + (2 * n + 2) * c := by linarith
    rw [e, h.shiftk, h.odd, ← abs_neg]; congr 1; ring

theorem rep_cl {x : ℤ} (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x) : ∃ r ∈ Icc (1 : ℤ) n, Cl n r x := by
  obtain ⟨r, hr, k, h | h⟩ := exists_rep hx
  · exact ⟨r, hr, Or.inl ⟨-k, by rw [h]; ring⟩⟩
  · exact ⟨r, hr, Or.inr ⟨k, by rw [h]; ring⟩⟩

theorem Tr.nd {x y : ℤ} (h : Tr n t x y) : ¬ (2 * n + 2 : ℤ) ∣ 2 * x :=
  h.c.nonfix (by rw [h.tx]; exact h.ne.symm)

/-- Change of the total displacement, different classes. -/
theorem dis_diff {x y : ℤ} (hw : InC n w) (h : Tr n t x y) (hc : ¬ Cl n x y) :
    dis n (w * t) = dis n w + (|w y - x| - |w x - x|) + (|w x - y| - |w y - y|) := by
  obtain ⟨a, ha, hax⟩ := rep_cl h.nd
  obtain ⟨b, hb, hby⟩ := rep_cl h.symm.nd
  have hab : a ≠ b := by rintro rfl; exact hc (hax.symm.trans hby)
  unfold dis
  rw [sum_two (G := fun i => |w i - i|) ha hb hab]
  · have e1 := abs_class (hw.mul h.c) hax
    have e2 := abs_class (hw.mul h.c) hby
    have e3 := abs_class hw hax
    have e4 := abs_class hw hby
    simp only [Equiv.Perm.mul_apply, h.tx, h.ty] at e1 e2 ⊢
    rw [e1, e2, e3, e4]
  · intro i hi h1 h2
    rw [Equiv.Perm.mul_apply, h.fix i]
    · exact fun c => h1 (cl_unique hi ha (c.trans hax.symm))
    · exact fun c => h2 (cl_unique hi hb (c.trans hby.symm))

/-- Change of the total displacement, same class. -/
theorem dis_same {x y : ℤ} (hw : InC n w) (h : Tr n t x y) (hc : Cl n x y) :
    dis n (w * t) = dis n w + (|w y - x| - |w x - x|) := by
  obtain ⟨a, ha, hax⟩ := rep_cl h.nd
  unfold dis
  rw [sum_one (G := fun i => |w i - i|) ha]
  · have e1 := abs_class (hw.mul h.c) hax
    have e3 := abs_class hw hax
    simp only [Equiv.Perm.mul_apply, h.tx] at e1 ⊢
    rw [e1, e3]
  · intro i hi h1
    rw [Equiv.Perm.mul_apply, h.fix i]
    · exact fun c => h1 (cl_unique hi ha (c.trans hax.symm))
    · exact fun c => h1 (cl_unique hi ha ((c.trans hc.symm).trans hax.symm))

theorem dis_one : dis n 1 = 0 := by simp [dis]

theorem Tr.dis_diff {x y : ℤ} (h : Tr n t x y) (hc : ¬ Cl n x y) : dis n t = 2 * |y - x| := by
  have := Bargain.dis_diff InC.one h hc
  simp only [one_mul, dis_one, Equiv.Perm.one_apply, sub_self, abs_zero] at this
  rw [this, abs_sub_comm x y]; ring

theorem Tr.dis_same {x y : ℤ} (h : Tr n t x y) (hc : Cl n x y) : dis n t = |y - x| := by
  have := Bargain.dis_same InC.one h hc
  simp only [one_mul, dis_one, Equiv.Perm.one_apply, sub_self, abs_zero] at this
  rw [this]; ring

/-! ### Construction of transpositions -/

/-- The function that exchanges `x` and `y` and commutes with the symmetries. -/
def rf (N x y i : ℤ) : ℤ :=
  if N ∣ i - x then i + (y - x) else if N ∣ i - y then i + (x - y)
  else if N ∣ i + x then i + (x - y) else if N ∣ i + y then i + (y - x) else i

theorem dz {a : ℤ} : (2 * n + 2 : ℤ) ∣ a ↔ (a : ZMod (2 * n + 2)) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl

theorem rf_invol {x y : ℤ} (hxy : ¬ (2 * n + 2 : ℤ) ∣ x - y) (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x)
    (hy : ¬ (2 * n + 2 : ℤ) ∣ 2 * y) (i : ℤ) :
    rf (2 * n + 2) x y (rf (2 * n + 2) x y i) = i := by
  unfold rf
  simp only [dz] at *
  push_cast at *
  generalize (x : ZMod (2 * n + 2)) = X at *
  generalize (y : ZMod (2 * n + 2)) = Y at *
  split_ifs <;> first | ring1 | (exfalso; push_cast at *; grind)

/-- The transposition of `x` and `y`. -/
def tr {x y : ℤ} (hxy : ¬ (2 * n + 2 : ℤ) ∣ x - y) (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x)
    (hy : ¬ (2 * n + 2 : ℤ) ∣ 2 * y) : Equiv.Perm ℤ :=
  ⟨rf (2 * n + 2) x y, rf (2 * n + 2) x y, rf_invol hxy hx hy, rf_invol hxy hx hy⟩

theorem exists_tr {x y : ℤ} (hxy : ¬ (2 * n + 2 : ℤ) ∣ x - y) (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x)
    (hy : ¬ (2 * n + 2 : ℤ) ∣ 2 * y) :
    ∃ t : Equiv.Perm ℤ, Tr n t x y ∧ t * t = 1 := by
  refine ⟨tr hxy hx hy, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    change rf _ _ _ _ = - rf _ _ _ _
    unfold rf
    simp only [dz] at *
    push_cast at *
    generalize (x : ZMod (2 * n + 2)) = X at *
    generalize (y : ZMod (2 * n + 2)) = Y at *
    split_ifs <;> first | ring1 | (exfalso; grind)
  · intro i
    change rf _ _ _ _ = rf _ _ _ _ + _
    have e : ((2 * n + 2 : ℤ) : ZMod (2 * n + 2)) = 0 := dz.1 dvd_rfl
    unfold rf
    simp only [dz] at *
    push_cast at *
    generalize (x : ZMod (2 * n + 2)) = X at *
    generalize (y : ZMod (2 * n + 2)) = Y at *
    split_ifs <;> first | ring1 | (exfalso; grind)
  · rintro rfl; simp at hxy
  · change rf _ _ _ _ = _
    simp [rf]
  · change rf _ _ _ _ = _
    have : ¬ (2 * n + 2 : ℤ) ∣ y - x := fun h => hxy (by rw [← neg_sub]; exact dvd_neg.2 h)
    simp [rf, this]
  · intro i a b
    unfold Cl at a b
    push_neg at a b
    change rf _ _ _ _ = _
    simp [rf, a, b]
  · ext i; exact rf_invol hxy hx hy i

end Bargain
