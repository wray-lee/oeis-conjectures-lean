import TauCeti.InformationTheory.Coding.EuclideanDual
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Colour counts on maximal totally isotropic subspaces

Let n = 2k+1. The even vectors of F_2^n (those orthogonal to the all-ones vector) carry a
nondegenerate alternating form. We count the k-dimensional self-orthogonal subspaces through one
and through two given even vectors, and deduce: if the even vectors are coloured so that two
vectors with dot product 1 never share a colour, then on some k-dimensional self-orthogonal
subspace at least 1 + 2^k/3 colours occur.
-/

namespace Orth

open Finset Module
open scoped Classical

/-- The space F_2^n. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

instance fact_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable instance (n : ℕ) : Fintype (Submodule (ZMod 2) (V n)) :=
  have : Finite (Submodule (ZMod 2) (V n)) :=
    Finite.of_injective (fun M => (M : Set (V n))) SetLike.coe_injective
  Fintype.ofFinite _

variable {n k : ℕ}

lemma ne_zero_iff (c : ZMod 2) : c ≠ 0 ↔ c = 1 := by revert c; decide

lemma dot_self (x : V n) : x ⬝ᵥ x = x ⬝ᵥ 1 := by
  simp only [dotProduct, Pi.one_apply, mul_one]
  exact Finset.sum_congr rfl fun i _ => by generalize x i = c; revert c; decide

lemma add_self (x : V n) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)

/-- The transvection with centre a. -/
def tv (a : V n) : V n →ₗ[ZMod 2] V n where
  toFun x := x + (a ⬝ᵥ x) • a
  map_add' x y := by rw [dotProduct_add, add_smul]; abel
  map_smul' c x := by simp [dotProduct_smul, smul_add, smul_smul]

lemma tv_apply (a x : V n) : tv a x = x + (a ⬝ᵥ x) • a := rfl

lemma two_eq : (2 : ZMod 2) = 0 := by decide

lemma dot_tv {a : V n} (ha : a ⬝ᵥ a = 0) (x y : V n) : tv a x ⬝ᵥ tv a y = x ⬝ᵥ y := by
  simp only [tv_apply, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, ha,
    smul_eq_mul]
  rw [dotProduct_comm x a]
  linear_combination ((a ⬝ᵥ x) * (a ⬝ᵥ y)) * two_eq

lemma tv_tv {a : V n} (ha : a ⬝ᵥ a = 0) (x : V n) : tv a (tv a x) = x := by
  simp only [tv_apply, dotProduct_add, dotProduct_smul, ha, smul_eq_mul, mul_zero, add_zero]
  rw [add_assoc, add_self, add_zero]

/-- The transvection as a linear equivalence. -/
def tvE (a : V n) (ha : a ⬝ᵥ a = 0) : V n ≃ₗ[ZMod 2] V n :=
  LinearEquiv.ofInvolutive (tv a) (tv_tv ha)

/-- The k-dimensional self-orthogonal subspaces. -/
noncomputable def Lag (n k : ℕ) : Finset (Submodule (ZMod 2) (V n)) :=
  univ.filter fun M => M.IsSelfOrthogonal ∧ finrank (ZMod 2) M = k

lemma mem_Lag {M : Submodule (ZMod 2) (V n)} :
    M ∈ Lag n k ↔ M.IsSelfOrthogonal ∧ finrank (ZMod 2) M = k := by
  simp [Lag]

/-- The number of members of Lag n k through p and q. -/
noncomputable def cnt (n k : ℕ) (p q : V n) : ℕ :=
  ((Lag n k).filter fun M => p ∈ M ∧ q ∈ M).card

lemma map_mem_Lag {a : V n} (ha : a ⬝ᵥ a = 0) {M : Submodule (ZMod 2) (V n)}
    (hM : M ∈ Lag n k) : M.map (tvE a ha : V n →ₗ[ZMod 2] V n) ∈ Lag n k := by
  rw [mem_Lag] at hM ⊢
  refine ⟨?_, by rw [LinearEquiv.finrank_map_eq]; exact hM.2⟩
  rw [Submodule.isSelfOrthogonal_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (dot_tv ha x y).trans (Submodule.isSelfOrthogonal_iff.mp hM.1 x hx y hy)

lemma map_map_tv {a : V n} (ha : a ⬝ᵥ a = 0) (M : Submodule (ZMod 2) (V n)) :
    (M.map (tvE a ha : V n →ₗ[ZMod 2] V n)).map (tvE a ha : V n →ₗ[ZMod 2] V n) = M := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have : (tvE a ha : V n →ₗ[ZMod 2] V n) ((tvE a ha : V n →ₗ[ZMod 2] V n) y) = y := tv_tv ha y
    rw [this]; exact hy
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, tv_tv ha x⟩

lemma cnt_le_tv {a : V n} (ha : a ⬝ᵥ a = 0) (p q : V n) :
    cnt n k p q ≤ cnt n k (tv a p) (tv a q) := by
  refine Finset.card_le_card_of_injOn
    (fun M => M.map (tvE a ha : V n →ₗ[ZMod 2] V n)) ?_ ?_
  · intro M hM
    have hM' := Finset.mem_filter.mp hM
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨map_mem_Lag ha hM'.1, ⟨p, hM'.2.1, rfl⟩, ⟨q, hM'.2.2, rfl⟩⟩)
  · intro M _ M' _ h
    have := congrArg (Submodule.map (tvE a ha : V n →ₗ[ZMod 2] V n)) h
    simpa only [map_map_tv] using this

lemma cnt_tv {a : V n} (ha : a ⬝ᵥ a = 0) (p q : V n) :
    cnt n k (tv a p) (tv a q) = cnt n k p q := by
  refine le_antisymm ?_ (cnt_le_tv ha p q)
  have := cnt_le_tv (k := k) ha (tv a p) (tv a q)
  rwa [tv_tv ha, tv_tv ha] at this

/-- Two even vectors with dot product 1, both orthogonal to p, lie in equally many members. -/
lemma cnt_move {p q r : V n} (hq : q ⬝ᵥ 1 = 0) (hr : r ⬝ᵥ 1 = 0) (hpq : p ⬝ᵥ q = 0)
    (hpr : p ⬝ᵥ r = 0) (hqr : q ⬝ᵥ r = 1) : cnt n k p q = cnt n k p r := by
  have hqq : q ⬝ᵥ q = 0 := by rw [dot_self, hq]
  have hrr : r ⬝ᵥ r = 0 := by rw [dot_self, hr]
  have ha : (q + r) ⬝ᵥ (q + r) = 0 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hqq, hrr, dotProduct_comm r q, hqr]
    decide
  have h1 : tv (q + r) p = p := by
    rw [tv_apply, dotProduct_comm, dotProduct_add, hpq, hpr, add_zero, zero_smul, add_zero]
  have h2 : tv (q + r) q = r := by
    rw [tv_apply, add_dotProduct, hqq, dotProduct_comm r q, hqr, zero_add, one_smul, ← add_assoc,
      add_self, zero_add]
  have := cnt_tv (k := k) ha p q
  rw [h1, h2] at this
  exact this.symm

lemma exists_dot {W : Submodule (ZMod 2) (V n)} {q : V n} (hq : q ∉ W) :
    ∃ r ∈ W.euclideanDual, q ⬝ᵥ r = 1 := by
  by_contra! h
  have h1 : W.euclideanDual ≤ (Submodule.span (ZMod 2) {q}).euclideanDual := by
    intro r hr
    rw [Submodule.mem_euclideanDual_span]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    by_contra h0
    exact h r hr ((ne_zero_iff _).mp h0)
  exact hq (Submodule.euclideanDual_le_euclideanDual_iff.mp h1
    (Submodule.mem_span_singleton_self q))

lemma exists_dot_two {W : Submodule (ZMod 2) (V n)} {q q' : V n} (hq : q ∉ W) (hq' : q' ∉ W) :
    ∃ r ∈ W.euclideanDual, q ⬝ᵥ r = 1 ∧ q' ⬝ᵥ r = 1 := by
  obtain ⟨r, hr, e⟩ := exists_dot hq
  obtain ⟨s, hs, f⟩ := exists_dot hq'
  by_cases h1 : q' ⬝ᵥ r = 1
  · exact ⟨r, hr, e, h1⟩
  by_cases h2 : q ⬝ᵥ s = 1
  · exact ⟨s, hs, h2, f⟩
  have h1' : q' ⬝ᵥ r = 0 := by_contra fun h => h1 ((ne_zero_iff _).mp h)
  have h2' : q ⬝ᵥ s = 0 := by_contra fun h => h2 ((ne_zero_iff _).mp h)
  exact ⟨r + s, add_mem hr hs, by rw [dotProduct_add, e, h2', add_zero],
    by rw [dotProduct_add, f, h1', zero_add]⟩

/-- The span of the all-ones vector and p. -/
def W (p : V n) : Submodule (ZMod 2) (V n) := Submodule.span (ZMod 2) {1, p}

lemma mem_dual_W {p x : V n} : x ∈ (W p).euclideanDual ↔ x ⬝ᵥ 1 = 0 ∧ p ⬝ᵥ x = 0 := by
  rw [W, Submodule.mem_euclideanDual_span]
  constructor
  · intro h
    exact ⟨by rw [dotProduct_comm]; exact h (Set.mem_insert _ _),
      h (Set.mem_insert_of_mem _ rfl)⟩
  · rintro ⟨h1, h2⟩ y hy
    rcases hy with rfl | hy
    · rw [dotProduct_comm]; exact h1
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact h2

lemma one_dot_one (hn : Odd n) : (1 : V n) ⬝ᵥ 1 = 1 := by
  simp only [dotProduct, Pi.one_apply, mul_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  obtain ⟨m, rfl⟩ := hn
  push_cast
  rw [two_eq]; ring

lemma notMem_W (hn : Odd n) {p q : V n} (hp : p ⬝ᵥ 1 = 0) (hq : q ⬝ᵥ 1 = 0) (h0 : q ≠ 0)
    (h1 : q ≠ p) : q ∉ W p := by
  intro h
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h
  have ha : a = 0 := by
    have := congrArg (· ⬝ᵥ (1 : V n)) hab
    simpa [add_dotProduct, smul_dotProduct, one_dot_one hn, hp, hq] using this
  subst ha
  rw [zero_smul, zero_add] at hab
  by_cases hb : b = 0
  · subst hb; rw [zero_smul] at hab; exact h0 hab.symm
  · rw [(ne_zero_iff b).mp hb, one_smul] at hab; exact h1 hab.symm

/-- The count through p and q does not depend on q. For p = 0 this is the count through q. -/
lemma cnt_const (hn : Odd n) {p q q' : V n} (hp : p ⬝ᵥ 1 = 0) (hq : q ⬝ᵥ 1 = 0)
    (hq' : q' ⬝ᵥ 1 = 0) (hpq : p ⬝ᵥ q = 0) (hpq' : p ⬝ᵥ q' = 0) (h0 : q ≠ 0) (h1 : q ≠ p)
    (h0' : q' ≠ 0) (h1' : q' ≠ p) : cnt n k p q = cnt n k p q' := by
  obtain ⟨r, hr, e, e'⟩ := exists_dot_two (notMem_W hn hp hq h0 h1) (notMem_W hn hp hq' h0' h1')
  obtain ⟨r1, r2⟩ := mem_dual_W.mp hr
  rw [cnt_move hq r1 hpq r2 e, cnt_move hq' r1 hpq' r2 e']

lemma card_mem (S : Submodule (ZMod 2) (V n)) :
    (univ.filter fun x : V n => x ∈ S).card = 2 ^ finrank (ZMod 2) S := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := S)).trans (by rw [Nat.card_zmod])

lemma even_of_mem {M : Submodule (ZMod 2) (V n)} (hM : M ∈ Lag n k) {x : V n} (hx : x ∈ M) :
    x ⬝ᵥ 1 = 0 := by
  rw [← dot_self]; exact Submodule.isSelfOrthogonal_iff.mp (mem_Lag.mp hM).1 x hx x hx

/-- Double counting of the members through p. -/
lemma double_count (hn : Odd n) {p q : V n} (hp : p ⬝ᵥ 1 = 0) (hq : q ⬝ᵥ 1 = 0)
    (hpq : p ⬝ᵥ q = 0) (h0 : q ≠ 0) (h1 : q ≠ p) :
    (2 ^ finrank (ZMod 2) (W p).euclideanDual - ({0, p} : Finset (V n)).card) * cnt n k p q =
      cnt n k 0 p * (2 ^ k - ({0, p} : Finset (V n)).card) := by
  set B : Finset (V n) := {0, p}
  have hpp : p ⬝ᵥ p = 0 := by rw [dot_self, hp]
  let s := (univ.filter fun x : V n => x ∈ (W p).euclideanDual) \ B
  let t := (Lag n k).filter fun M => p ∈ M
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := s) (t := t) (fun x M => x ∈ M)
  have hB : B ⊆ univ.filter fun x : V n => x ∈ (W p).euclideanDual := by
    intro x hx
    rw [mem_filter, mem_dual_W]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · rw [Finset.mem_singleton] at hx; subst hx; exact ⟨mem_univ _, hp, hpp⟩
  have hs : s.card = 2 ^ finrank (ZMod 2) (W p).euclideanDual - B.card := by
    rw [Finset.card_sdiff_of_subset hB, card_mem]
  have ht : t.card = cnt n k 0 p := by
    simp only [t, cnt, zero_mem, true_and]
  have hl : ∀ x ∈ s, (t.bipartiteAbove (fun x M => x ∈ M) x).card = cnt n k p q := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨e1, e2⟩ := mem_dual_W.mp (mem_filter.mp hx1).2
    have h0x : x ≠ 0 := fun h => hx2 (by simp [B, h])
    have h1x : x ≠ p := fun h => hx2 (by simp [B, h])
    rw [cnt_const hn hp hq e1 hpq e2 h0 h1 h0x h1x]
    simp only [t, cnt, Finset.bipartiteAbove, Finset.filter_filter]
  have hr : ∀ M ∈ t, (s.bipartiteBelow (fun x M => x ∈ M) M).card = 2 ^ k - B.card := by
    intro M hM
    obtain ⟨hM1, hpM⟩ := mem_filter.mp hM
    have hBM : B ⊆ univ.filter fun x : V n => x ∈ M := by
      intro x hx
      rw [mem_filter]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨mem_univ _, zero_mem _⟩
      · rw [Finset.mem_singleton] at hx; subst hx; exact ⟨mem_univ _, hpM⟩
    have : s.bipartiteBelow (fun x M => x ∈ M) M = (univ.filter fun x : V n => x ∈ M) \ B := by
      ext x
      simp only [Finset.bipartiteBelow, s, mem_filter, Finset.mem_sdiff, mem_univ, true_and,
        mem_dual_W]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩
        exact ⟨⟨⟨even_of_mem hM1 h',
          Submodule.isSelfOrthogonal_iff.mp (mem_Lag.mp hM1).1 p hpM x h'⟩, h⟩, h'⟩
    rw [this, Finset.card_sdiff_of_subset hBM, card_mem, (mem_Lag.mp hM1).2]
  rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, hs, ht] at key
  exact key

lemma one_ne_zero' (hn : Odd n) : (1 : V n) ≠ 0 := by
  intro h
  have := one_dot_one hn
  rw [h, zero_dotProduct] at this
  exact absurd this (by decide)

lemma finrank_W_zero (hn : Odd n) : finrank (ZMod 2) (W (0 : V n)) = 1 := by
  have : W (0 : V n) = Submodule.span (ZMod 2) {1} := by
    rw [W, Set.pair_comm, Submodule.span_insert_zero]
  rw [this, finrank_span_singleton (one_ne_zero' hn)]

lemma finrank_W (hn : Odd n) {p : V n} (hp : p ⬝ᵥ 1 = 0) (h0 : p ≠ 0) :
    finrank (ZMod 2) (W p) = 2 := by
  have hli : LinearIndependent (ZMod 2) ![(1 : V n), p] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have ha : a = 0 := by
      have := congrArg (· ⬝ᵥ (1 : V n)) hab
      simpa [add_dotProduct, smul_dotProduct, one_dot_one hn, hp] using this
    subst ha
    rw [zero_smul, zero_add] at hab
    exact ⟨rfl, (smul_eq_zero.mp hab).resolve_right h0⟩
  have := finrank_span_eq_card hli
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at this

/-- The number of even vectors. -/
lemma card_even (j : ℕ) :
    finrank (ZMod 2) (W (0 : V (2 * j + 3))).euclideanDual = 2 * j + 2 := by
  have h := Submodule.finrank_add_finrank_euclideanDual (W (0 : V (2 * j + 3)))
  rw [finrank_W_zero ⟨j + 1, by ring⟩, Fintype.card_fin] at h
  omega

/-- Members through a nonzero even vector: |Lag| = (2^(j+1)+1) a. -/
lemma card_Lag (j : ℕ) {q : V (2 * j + 3)} (hq : q ⬝ᵥ 1 = 0) (h0 : q ≠ 0) :
    (Lag (2 * j + 3) (j + 1)).card = (2 * 2 ^ j + 1) * cnt (2 * j + 3) (j + 1) 0 q := by
  have h := double_count (k := j + 1) (n := 2 * j + 3) ⟨j + 1, by ring⟩ (p := 0) (q := q)
    (zero_dotProduct _) hq (zero_dotProduct _) h0 h0
  have hT : cnt (2 * j + 3) (j + 1) 0 0 = (Lag (2 * j + 3) (j + 1)).card := by
    simp [cnt]
  rw [card_even, hT] at h
  have hb : ({0, 0} : Finset (V (2 * j + 3))).card = 1 := by simp
  rw [hb] at h
  have hx : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  generalize (Lag (2 * j + 3) (j + 1)).card = T at h ⊢
  generalize cnt (2 * j + 3) (j + 1) 0 q = a at h ⊢
  have e1 : 2 ^ (2 * j + 2) - 1 = (2 * 2 ^ j + 1) * (2 * 2 ^ j - 1) := by
    obtain ⟨y, hy⟩ : ∃ y, 2 * 2 ^ j = y + 1 := ⟨2 * 2 ^ j - 1, by omega⟩
    have : 2 ^ (2 * j + 2) = (2 * 2 ^ j) * (2 * 2 ^ j) := by ring
    rw [this, hy, Nat.add_sub_cancel]
    have : (y + 1) * (y + 1) = (y + 1 + 1) * y + 1 := by ring
    rw [this, Nat.add_sub_cancel]
  have e2 : 2 ^ (j + 1) - 1 = 2 * 2 ^ j - 1 := by rw [pow_succ, mul_comm]
  rw [e1, e2] at h
  have hpos : 0 < 2 * 2 ^ j - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← h]; ring

/-- Members through two orthogonal even vectors. -/
lemma cnt_pair (j : ℕ) (hj : 1 ≤ j) {p q : V (2 * j + 3)} (hp : p ⬝ᵥ 1 = 0) (hq : q ⬝ᵥ 1 = 0)
    (hpq : p ⬝ᵥ q = 0) (hp0 : p ≠ 0) (h0 : q ≠ 0) (h1 : q ≠ p) :
    cnt (2 * j + 3) (j + 1) 0 p = (2 ^ j + 1) * cnt (2 * j + 3) (j + 1) p q := by
  have hn : Odd (2 * j + 3) := ⟨j + 1, by ring⟩
  have h := double_count (k := j + 1) hn hp hq hpq h0 h1
  have hd : finrank (ZMod 2) (W p).euclideanDual = 2 * j + 1 := by
    have h := Submodule.finrank_add_finrank_euclideanDual (W p)
    rw [finrank_W hn hp hp0, Fintype.card_fin] at h
    omega
  have hb : ({0, p} : Finset (V (2 * j + 3))).card = 2 := Finset.card_pair (Ne.symm hp0)
  rw [hd, hb] at h
  have hx : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  generalize cnt (2 * j + 3) (j + 1) 0 p = a at h ⊢
  generalize cnt (2 * j + 3) (j + 1) p q = b at h ⊢
  have e2 : 2 ^ (j + 1) - 2 = 2 * (2 ^ j - 1) := by rw [pow_succ]; omega
  have e1 : 2 ^ (2 * j + 1) - 2 = (2 ^ j + 1) * (2 * (2 ^ j - 1)) := by
    obtain ⟨y, hy⟩ : ∃ y, 2 ^ j = y + 1 := ⟨2 ^ j - 1, by omega⟩
    have : 2 ^ (2 * j + 1) = 2 * (2 ^ j * 2 ^ j) := by ring
    rw [this, hy, Nat.add_sub_cancel]
    have : 2 * ((y + 1) * (y + 1)) = (y + 1 + 1) * (2 * y) + 2 := by ring
    rw [this, Nat.add_sub_cancel]
  rw [e1, e2] at h
  have hpos : 0 < 2 * (2 ^ j - 1) := by omega
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← h]; ring

/-- A set of pairwise orthogonal even vectors has at most 2^(j+1) elements. -/
lemma card_le_of_orth (j : ℕ) {A : Finset (V (2 * j + 3))}
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ⬝ᵥ q = 0) : A.card ≤ 2 * 2 ^ j := by
  have hS : (Submodule.span (ZMod 2) (A : Set (V (2 * j + 3)))).IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff_le, Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
    intro y hy
    exact hA y hy x hx
  have h2 : 2 * finrank (ZMod 2) (Submodule.span (ZMod 2) (A : Set (V (2 * j + 3))))
      ≤ Fintype.card (Fin (2 * j + 3)) := hS.two_mul_finrank_le_card
  rw [Fintype.card_fin] at h2
  calc A.card ≤ (univ.filter fun x : V (2 * j + 3) =>
        x ∈ Submodule.span (ZMod 2) (A : Set (V (2 * j + 3)))).card :=
        Finset.card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, Submodule.subset_span hx⟩
    _ = 2 ^ finrank (ZMod 2) (Submodule.span (ZMod 2) (A : Set (V (2 * j + 3)))) := card_mem _
    _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 * 2 ^ j := by ring

/-- The members that meet A. -/
noncomputable def meet (n k : ℕ) (A : Finset (V n)) : Finset (Submodule (ZMod 2) (V n)) :=
  (Lag n k).filter fun M => ∃ m ∈ A, m ∈ M

/-- Second moment bound for the number of members that meet a set of pairwise orthogonal
nonzero even vectors. -/
lemma meet_bound (j : ℕ) (hj : 1 ≤ j) {a : ℕ}
    (ha : ∀ q : V (2 * j + 3), q ⬝ᵥ 1 = 0 → q ≠ 0 → cnt (2 * j + 3) (j + 1) 0 q = a)
    (ha0 : 0 < a) {A : Finset (V (2 * j + 3))} (h0 : (0 : V (2 * j + 3)) ∉ A)
    (hE : ∀ p ∈ A, p ⬝ᵥ 1 = 0) (hA : ∀ p ∈ A, ∀ q ∈ A, p ⬝ᵥ q = 0) :
    A.card * a * (2 ^ j + 1) ≤ (meet (2 * j + 3) (j + 1) A).card * (3 * 2 ^ j - 1) := by
  rcases Finset.eq_empty_or_nonempty A with rfl | hne
  · simp
  set T := meet (2 * j + 3) (j + 1) A with hTdef
  have hne0 : ∀ p ∈ A, p ≠ 0 := fun p hp h => h0 (h ▸ hp)
  let f : Submodule (ZMod 2) (V (2 * j + 3)) → ℕ := fun M => (A.filter fun m => m ∈ M).card
  have s1 : ∑ M ∈ T, f M = A.card * a := by
    have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := A) (t := T) (fun x M => x ∈ M)
    have : ∀ p ∈ A, (T.bipartiteAbove (fun x M => x ∈ M) p).card = a := by
      intro p hp
      rw [← ha p (hE p hp) (hne0 p hp)]
      unfold cnt
      congr 1
      ext M
      simp only [Finset.bipartiteAbove, hTdef, meet, mem_filter, zero_mem, true_and]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, p, hp, h.2⟩, h.2⟩⟩
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul] at key
    exact key.symm
  have s2 : (2 ^ j + 1) * ∑ M ∈ T, f M ^ 2 = A.card * a * (2 ^ j + A.card) := by
    have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := A ×ˢ A) (t := T) (fun x M => x.1 ∈ M ∧ x.2 ∈ M)
    have hb : ∀ M ∈ T, ((A ×ˢ A).bipartiteBelow (fun x M => x.1 ∈ M ∧ x.2 ∈ M) M).card
        = f M ^ 2 := by
      intro M _
      simp only [f, sq, ← Finset.card_product]
      congr 1
      ext x
      simp only [Finset.bipartiteBelow, mem_filter, mem_product]
      tauto
    have hc : ∀ x ∈ A ×ˢ A, (T.bipartiteAbove (fun x M => x.1 ∈ M ∧ x.2 ∈ M) x).card
        = cnt (2 * j + 3) (j + 1) x.1 x.2 := by
      intro x hx
      unfold cnt
      congr 1
      ext M
      simp only [Finset.bipartiteAbove, hTdef, meet, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, x.1, (mem_product.mp hx).1, h.2.1⟩, h.2⟩⟩
    rw [Finset.sum_congr rfl hb, Finset.sum_congr rfl hc, Finset.sum_product] at key
    rw [← key, Finset.mul_sum]
    have hrow : ∀ p ∈ A, (2 ^ j + 1) * ∑ q ∈ A, cnt (2 * j + 3) (j + 1) p q
        = a * (2 ^ j + A.card) := by
      intro p hp
      have hap := ha p (hE p hp) (hne0 p hp)
      rw [← Finset.add_sum_erase A _ hp, mul_add, Finset.mul_sum]
      have hd : cnt (2 * j + 3) (j + 1) p p = a := by
        rw [← hap]; simp [cnt]
      have ho : ∀ q ∈ A.erase p, (2 ^ j + 1) * cnt (2 * j + 3) (j + 1) p q = a := by
        intro q hq
        obtain ⟨hqp, hq⟩ := Finset.mem_erase.mp hq
        rw [← hap]
        exact (cnt_pair j hj (hE p hp) (hE q hq) (hA p hp q hq) (hne0 p hp) (hne0 q hq) hqp).symm
      rw [Finset.sum_congr rfl ho, Finset.sum_const, smul_eq_mul, hd, Finset.card_erase_of_mem hp]
      have : 1 ≤ A.card := Finset.card_pos.mpr ⟨p, hp⟩
      obtain ⟨c, hc⟩ : ∃ c, A.card = c + 1 := ⟨A.card - 1, by omega⟩
      rw [hc, Nat.add_sub_cancel]; ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]; ring
  have cs : (∑ M ∈ T, f M) ^ 2 ≤ T.card * ∑ M ∈ T, f M ^ 2 := sq_sum_le_card_mul_sum_sq
  have hcard : A.card + 1 ≤ 2 * 2 ^ j := by
    have := card_le_of_orth j (A := insert 0 A) (by
      intro p hp q hq
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact zero_dotProduct _
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact dotProduct_zero _
      exact hA p hp q hq)
    rwa [Finset.card_insert_of_notMem h0] at this
  have hpos : 0 < A.card * a := Nat.mul_pos (Finset.card_pos.mpr hne) ha0
  have h3 : A.card * a * (A.card * a * (2 ^ j + 1)) ≤ A.card * a * (T.card * (2 ^ j + A.card)) := by
    calc A.card * a * (A.card * a * (2 ^ j + 1)) = (2 ^ j + 1) * (∑ M ∈ T, f M) ^ 2 := by
          rw [s1]; ring
      _ ≤ (2 ^ j + 1) * (T.card * ∑ M ∈ T, f M ^ 2) := Nat.mul_le_mul_left _ cs
      _ = T.card * ((2 ^ j + 1) * ∑ M ∈ T, f M ^ 2) := by ring
      _ = A.card * a * (T.card * (2 ^ j + A.card)) := by rw [s2]; ring
  exact (Nat.le_of_mul_le_mul_left h3 hpos).trans (Nat.mul_le_mul_left _ (by omega))

/-- Even vectors, coloured so that dot product 1 forces different colours, show at least
1 + 2^(j+1)/3 colours on some (j+1)-dimensional self-orthogonal subspace. -/
theorem exists_many_colours (j : ℕ) (hj : 1 ≤ j) (hL : (Lag (2 * j + 3) (j + 1)).Nonempty)
    {κ : Type*} [Fintype κ] (g : V (2 * j + 3) → κ)
    (hg : ∀ p q : V (2 * j + 3), p ⬝ᵥ 1 = 0 → q ⬝ᵥ 1 = 0 → g p = g q → p ⬝ᵥ q = 0) :
    ∃ M ∈ Lag (2 * j + 3) (j + 1),
      2 * 2 ^ j + 3 ≤ 3 * ((univ.filter fun x : V (2 * j + 3) => x ∈ M).image g).card := by
  by_contra! hcon
  have hx : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  -- a nonzero even vector in a member
  obtain ⟨M0, hM0⟩ := hL
  have hM0' : M0 ≠ ⊥ := by
    rintro rfl
    have := (mem_Lag.mp hM0).2
    rw [finrank_bot] at this; omega
  obtain ⟨q0, hq0, hq0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0'
  have hq0e := even_of_mem hM0 hq0
  set a := cnt (2 * j + 3) (j + 1) 0 q0 with hadef
  have ha : ∀ q : V (2 * j + 3), q ⬝ᵥ 1 = 0 → q ≠ 0 → cnt (2 * j + 3) (j + 1) 0 q = a :=
    fun q hq hq' => cnt_const ⟨j + 1, by ring⟩ (zero_dotProduct _) hq hq0e (zero_dotProduct _)
      (zero_dotProduct _) hq' hq' hq0' hq0'
  have ha0 : 0 < a := Finset.card_pos.mpr ⟨M0, mem_filter.mpr ⟨hM0, zero_mem _, hq0⟩⟩
  have hT := card_Lag j hq0e hq0'
  rw [← hadef] at hT
  set L := Lag (2 * j + 3) (j + 1) with hLdef
  let E : Finset (V (2 * j + 3)) := univ.filter fun x => x ⬝ᵥ 1 = 0
  let A : κ → Finset (V (2 * j + 3)) := fun c => E.filter fun x => g x = c
  have hEcard : E.card = 4 * (2 ^ j * 2 ^ j) := by
    have h1 : E = univ.filter fun x : V (2 * j + 3) =>
        x ∈ (W (0 : V (2 * j + 3))).euclideanDual := by
      ext x
      rw [mem_filter, mem_filter, mem_dual_W]
      simp
    rw [h1, card_mem, card_even]; ring
  have hAorth : ∀ c, ∀ p ∈ A c, ∀ q ∈ A c, p ⬝ᵥ q = 0 := by
    intro c p hp q hq
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
    exact hg p q (mem_filter.mp hp1).2 (mem_filter.mp hq1).2 (hp2.trans hq2.symm)
  -- the number of colours on M, summed over M
  have hsum : ∑ M ∈ L, ((univ.filter fun x : V (2 * j + 3) => x ∈ M).image g).card
      = ∑ c, (meet (2 * j + 3) (j + 1) (A c)).card := by
    have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := L) (t := (univ : Finset κ)) (fun M c => ∃ m ∈ A c, m ∈ M)
    refine Eq.trans (Finset.sum_congr rfl ?_) (key.trans (Finset.sum_congr rfl ?_))
    · intro M hM
      congr 1
      ext c
      simp only [Finset.bipartiteAbove, mem_filter, mem_univ, true_and, Finset.mem_image, A, E]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, ⟨even_of_mem hM hx, rfl⟩, hx⟩
      · rintro ⟨x, ⟨_, rfl⟩, hx⟩; exact ⟨x, hx, rfl⟩
    · intro c _
      rfl
  have hzero : (meet (2 * j + 3) (j + 1) (A (g 0))).card = L.card := by
    congr 1
    refine Finset.filter_true_of_mem fun M _ => ⟨0, ?_, zero_mem _⟩
    simp [A, E]
  have hAcard : ∑ c, (A c).card = E.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := univ)
      (fun _ _ => Finset.mem_coe.mpr (mem_univ _))]
  have hA0 : (A (g 0)).card ≤ 2 * 2 ^ j := card_le_of_orth j (hAorth _)
  -- lower bound for the sum
  have hlow : L.card * (3 * 2 ^ j - 1) + (∑ c ∈ univ.erase (g 0), (A c).card) * a * (2 ^ j + 1)
      ≤ (∑ c, (meet (2 * j + 3) (j + 1) (A c)).card) * (3 * 2 ^ j - 1) := by
    rw [← Finset.add_sum_erase univ (fun c => (meet (2 * j + 3) (j + 1) (A c)).card)
      (mem_univ (g 0)), hzero, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun c hc => ?_) _
    refine meet_bound j hj ha ha0 ?_ ?_ (hAorth c)
    · intro h
      exact (Finset.mem_erase.mp hc).1 (mem_filter.mp h).2.symm
    · intro p hp
      exact (mem_filter.mp (mem_filter.mp hp).1).2
  have hrest : 4 * (2 ^ j * 2 ^ j) ≤ 2 * 2 ^ j + ∑ c ∈ univ.erase (g 0), (A c).card := by
    rw [← hEcard, ← hAcard, ← Finset.add_sum_erase univ (fun c => (A c).card) (mem_univ (g 0))]
    omega
  have hup : 3 * ∑ c, (meet (2 * j + 3) (j + 1) (A c)).card ≤ L.card * (2 * 2 ^ j + 2) := by
    rw [← hsum, Finset.mul_sum]
    calc _ ≤ ∑ _M ∈ L, (2 * 2 ^ j + 2) :=
          Finset.sum_le_sum fun M hM => by have := hcon M hM; omega
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  generalize ∑ c, (meet (2 * j + 3) (j + 1) (A c)).card = S at hlow hup
  generalize ∑ c ∈ univ.erase (g 0), (A c).card = R at hlow hrest
  rw [hT] at hlow hup
  generalize 2 ^ j = x at *
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 := ⟨x - 2, by omega⟩
  have e : 3 * (y + 2) - 1 = 3 * y + 5 := by omega
  rw [e] at hlow
  obtain ⟨R', rfl⟩ : ∃ R', R = 4 * ((y + 2) * (y + 2)) - 2 * (y + 2) + R' :=
    ⟨R - (4 * ((y + 2) * (y + 2)) - 2 * (y + 2)), by omega⟩
  have e2 : 4 * ((y + 2) * (y + 2)) - 2 * (y + 2) = 4 * (y * y) + 14 * y + 12 := by
    have : 4 * ((y + 2) * (y + 2)) = 4 * (y * y) + 14 * y + 12 + 2 * (y + 2) := by ring
    rw [this, Nat.add_sub_cancel]
  rw [e2] at hlow
  have h1 : 3 * ((2 * (y + 2) + 1) * a * (3 * y + 5)
      + (4 * (y * y) + 14 * y + 12 + R') * a * (y + 2 + 1))
      ≤ (2 * (y + 2) + 1) * a * (2 * (y + 2) + 2) * (3 * y + 5) := by
    calc _ ≤ 3 * (S * (3 * y + 5)) := Nat.mul_le_mul_left _ hlow
      _ = 3 * S * (3 * y + 5) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hup
  have h2 : a * (3 * ((2 * (y + 2) + 1) * (3 * y + 5)
      + (4 * (y * y) + 14 * y + 12 + R') * (y + 2 + 1)))
      ≤ a * ((2 * (y + 2) + 1) * (2 * (y + 2) + 2) * (3 * y + 5)) := by
    calc _ = _ := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  have h3 := Nat.le_of_mul_le_mul_left h2 ha0
  nlinarith [Nat.zero_le (R' * y), Nat.zero_le R', Nat.zero_le y, Nat.zero_le (y * y),
    Nat.zero_le (y * y * y)]

end Orth
