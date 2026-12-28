import Proofs.PermAdjBorder
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.Order.Kleene
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The permanent of the permanent-adjugate

For a matrix A over a commutative additively idempotent semiring, let
adj(A) be the matrix of permanents of the once-deleted submatrices, with
adj(A) i j = per (A with row j and column i removed). Then
per (adj A) = (per A) ^ (n - 1), for n = N + 1 a positive integer.

The proof works monomial by
monomial. In an idempotent semiring, x ≤ y iff x + y = y, and finite sums
are suprema, so it suffices to show that every monomial occurring on
either side occurs on the other side. A monomial is determined by a
nonnegative integer matrix D (the exponent matrix): m(D) = prod A i j ^ D i j.
Monomials of (per A) ^ N are exactly m(D) with all line sums N, by Koenig's
theorem (PermAdjKoenig). Monomials of per (adj A) come from a permutation
sigma and bijections on the deleted index sets. The easy inclusion uses
Koenig directly; the hard inclusion factors D through the bordered matrix
(PermAdjBorder).
-/

open Finset Matrix

namespace PermAdjMain

variable {S : Type*} [IdemCommSemiring S] {N : ℕ}

/-- The permanent-adjugate: adj(A) i j is the permanent of the submatrix
obtained by deleting row j and column i. -/
def permAdj (A : Matrix (Fin (N + 1)) (Fin (N + 1)) S) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) S :=
  fun i j => (A.submatrix j.succAbove i.succAbove).permanent

/-- The monomial attached to an exponent matrix D. -/
def monom (A : Matrix (Fin (N + 1)) (Fin (N + 1)) S)
    (D : Fin (N + 1) → Fin (N + 1) → ℕ) : S :=
  ∏ i, ∏ j, A i j ^ D i j

/-- Monomials multiply by adding exponent matrices. -/
theorem monom_add (A : Matrix (Fin (N + 1)) (Fin (N + 1)) S)
    (D E : Fin (N + 1) → Fin (N + 1) → ℕ) :
    monom A (fun i j => D i j + E i j) = monom A D * monom A E := by
  unfold monom
  simp only [pow_add, Finset.prod_mul_distrib]



/-- Expand (per A) ^ N as a sum of monomials indexed by tuples of
permutations. The term of a permutation sigma is prod i, A (sigma i) i. -/
theorem pow_permanent_expand (A : Matrix (Fin (N + 1)) (Fin (N + 1)) S) :
    A.permanent ^ N
      = ∑ p : Fin N → Equiv.Perm (Fin (N + 1)),
          ∏ t : Fin N, ∏ i : Fin (N + 1), A ((p t) i) i := by
  unfold Matrix.permanent
  rw [Fintype.sum_pow]

/-- A tuple of permutations defines an exponent matrix. -/
def expOfTuple (p : Fin N → Equiv.Perm (Fin (N + 1))) :
    Fin (N + 1) → Fin (N + 1) → ℕ :=
  fun r c => #{t : Fin N | p t c = r}

/-- The monomial of a tuple of permutations is the product of the
permutation terms. -/
theorem monom_expOfTuple (A : Matrix (Fin (N + 1)) (Fin (N + 1)) S)
    (p : Fin N → Equiv.Perm (Fin (N + 1))) :
    monom A (expOfTuple p) = ∏ t : Fin N, ∏ i : Fin (N + 1), A ((p t) i) i := by
  classical
  have h1 : ∀ (c : Fin (N + 1)) (r : Fin (N + 1)),
      A r c ^ expOfTuple p r c
        = ∏ t ∈ Finset.univ.filter (fun t => p t c = r), A r c := by
    intro c r
    unfold expOfTuple
    rw [Finset.prod_const]
  calc monom A (expOfTuple p)
      = ∏ c : Fin (N + 1), ∏ r : Fin (N + 1), A r c ^ expOfTuple p r c := by
        unfold monom
        exact Finset.prod_comm
    _ = ∏ c : Fin (N + 1), ∏ t : Fin N, A ((p t) c) c := by
        refine Finset.prod_congr rfl fun c _ => ?_
        rw [Finset.prod_congr rfl (fun r _ => h1 c r)]
        rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
          (t := (Finset.univ : Finset (Fin (N + 1))))
          (g := fun t : Fin N => p t c) (f := fun t : Fin N => A ((p t) c) c)
          (fun t _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun r _ => ?_
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [Finset.mem_filter] at ht
        rw [ht.2]
    _ = ∏ t : Fin N, ∏ c : Fin (N + 1), A ((p t) c) c := Finset.prod_comm


/-- Column sums of expOfTuple are all N: each column receives exactly one
hit per layer. -/
theorem expOfTuple_col_sum (p : Fin N → Equiv.Perm (Fin (N + 1)))
    (c : Fin (N + 1)) : ∑ r : Fin (N + 1), expOfTuple p r c = N := by
  classical
  have hexp : ∀ (r c : Fin (N + 1)), expOfTuple p r c
      = ∑ t : Fin N, if p t c = r then (1 : ℕ) else 0 := by
    intro r c
    unfold expOfTuple
    rw [Finset.sum_boole]
    simp
  have hsingle : ∀ (t : Fin N) (c : Fin (N + 1)),
      (∑ r : Fin (N + 1), if p t c = r then (1 : ℕ) else 0) = 1 := by
    intro t c
    rw [Finset.sum_eq_single (p t c)]
    · simp
    · intro r _ hr
      rw [if_neg (fun h => hr h.symm)]
    · simp
  rw [Finset.sum_congr rfl (fun r _ => hexp r c), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun t _ => hsingle t c)]
  simp

/-- Row sums of expOfTuple are all N. -/
theorem expOfTuple_row_sum (p : Fin N → Equiv.Perm (Fin (N + 1)))
    (r : Fin (N + 1)) : ∑ c : Fin (N + 1), expOfTuple p r c = N := by
  classical
  have hexp : ∀ (r c : Fin (N + 1)), expOfTuple p r c
      = ∑ t : Fin N, if p t c = r then (1 : ℕ) else 0 := by
    intro r c
    unfold expOfTuple
    rw [Finset.sum_boole]
    simp
  have hsingle : ∀ (t : Fin N) (r : Fin (N + 1)),
      (∑ c : Fin (N + 1), if p t c = r then (1 : ℕ) else 0) = 1 := by
    intro t r
    rw [Finset.sum_eq_single ((p t).symm r)]
    · simp
    · intro c _ hc
      rw [if_neg]
      intro hpc
      apply hc
      have h1 : (p t).symm r = c := by
        rw [← hpc]
        exact Equiv.symm_apply_apply (p t) c
      exact h1.symm
    · simp
  rw [Finset.sum_congr rfl (fun c _ => hexp r c), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun t _ => hsingle t r)]
  simp


/-- In an idempotent semiring, a sum is below any element that bounds
every term. -/
theorem sum_le_of_forall_le {ι : Type*} [Fintype ι] {f : ι → S} {x : S}
    (h : ∀ i, f i ≤ x) : (∑ i, f i) ≤ x := by
  classical
  have h0 : (0 : S) ≤ x := add_eq_right_iff_le.1 (zero_add x)
  have key : ∀ (s : Finset ι), (∑ i ∈ s, f i) ≤ x := by
    intro s
    induction s using Finset.induction with
    | empty => simp [h0]
    | insert a s has ih =>
      rw [Finset.sum_insert has]
      have h1 : f a ≤ x := h a
      have h2 : (∑ i ∈ s, f i) ≤ x := ih
      calc f a + ∑ i ∈ s, f i ≤ f a + x := by gcongr
        _ = x := add_eq_right_iff_le.2 h1
  exact key Finset.univ

/-- Termwise comparison of finite sums and products in an idempotent
semiring. -/
theorem sum_le_sum' {ι : Type*} [Fintype ι] {f g : ι → S}
    (h : ∀ i, f i ≤ g i) : (∑ i, f i) ≤ ∑ i, g i :=
  Finset.sum_le_sum fun i _ => h i

theorem prod_le_prod' {ι : Type*} [Fintype ι] {f g : ι → S}
    (h : ∀ i, f i ≤ g i) : (∏ i, f i) ≤ ∏ i, g i :=
  Finset.prod_le_prod fun i _ => h i

/-- A single term of a finite sum is below the sum. -/
theorem single_le_sum' {ι : Type*} [Fintype ι] {f : ι → S} (i : ι) :
    f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => add_eq_right_iff_le.1 (zero_add (f j))) (Finset.mem_univ i)


/-- A product of matrix entries, indexed by a finset of positions with a
choice of row and column for each index, is the monomial of its counting
matrix. -/
theorem prod_eq_monom {ι : Type*} [Fintype ι]
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (R C : ι → Fin (N + 1)) :
    (∏ t : ι, A (R t) (C t))
      = monom A (fun r c => #{t : ι | R t = r ∧ C t = c}) := by
  classical
  have h1 : ∀ (c : Fin (N + 1)) (r : Fin (N + 1)),
      A r c ^ (#{t : ι | R t = r ∧ C t = c})
        = ∏ t ∈ Finset.univ.filter (fun t => R t = r ∧ C t = c), A r c := by
    intro c r
    rw [Finset.prod_const]
  calc (∏ t : ι, A (R t) (C t))
      = ∏ c : Fin (N + 1), ∏ t ∈ Finset.univ.filter (fun t => C t = c), A (R t) (C t) := by
        rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
          (t := (Finset.univ : Finset (Fin (N + 1))))
          (g := fun t : ι => C t) (f := fun t : ι => A (R t) (C t))
          (fun t _ => Finset.mem_univ _)]
    _ = ∏ c : Fin (N + 1), ∏ r : Fin (N + 1),
          ∏ t ∈ Finset.univ.filter (fun t => R t = r ∧ C t = c), A (R t) (C t) := by
        refine Finset.prod_congr rfl fun c _ => ?_
        rw [← Finset.prod_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun t => C t = c))
          (t := (Finset.univ : Finset (Fin (N + 1))))
          (g := fun t : ι => R t) (f := fun t : ι => A (R t) (C t))
          (fun t _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hfilter : (Finset.univ.filter (fun t => C t = c)).filter (fun t => R t = r)
            = Finset.univ.filter (fun t => R t = r ∧ C t = c) := by
          ext t
          simp [and_comm]
        rw [hfilter]
    _ = ∏ c : Fin (N + 1), ∏ r : Fin (N + 1), A r c ^ (#{t : ι | R t = r ∧ C t = c}) := by
        refine Finset.prod_congr rfl fun c _ => ?_
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [Finset.prod_congr rfl (g := fun t => A r c) (fun t ht => by
          rw [Finset.mem_filter] at ht
          rw [ht.2.1, ht.2.2])]
        exact (h1 c r).symm
    _ = monom A (fun r c => #{t : ι | R t = r ∧ C t = c}) := by
        unfold monom
        exact Finset.prod_comm

/-- Expand per (permAdj A) as a sum over matrix-column indices (outer
permutation) and, for each column, a permutation of the deleted index
set. -/
theorem permAdj_expand (A : Matrix (Fin (N + 1)) (Fin (N + 1)) S) :
    (permAdj A).permanent
      = ∑ σ : Equiv.Perm (Fin (N + 1)),
          ∑ τ : ∀ i : Fin (N + 1), Equiv.Perm (Fin N),
            ∏ i : Fin (N + 1), ∏ k : Fin N,
              A (i.succAbove ((τ i) k)) ((σ i).succAbove k) := by
  classical
  unfold Matrix.permanent permAdj
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hexp : ∀ i : Fin (N + 1),
      (A.submatrix i.succAbove (σ i).succAbove).permanent
        = ∑ τi : Equiv.Perm (Fin N), ∏ k : Fin N,
            A (i.succAbove ((τi) k)) ((σ i).succAbove k) := by
    intro i
    unfold Matrix.permanent
    refine Finset.sum_congr rfl fun τi _ => ?_
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Matrix.submatrix_apply]
  rw [Finset.prod_congr rfl (fun i _ => hexp i)]
  rw [Fintype.prod_sum]

open PermAdjKoenig in
/-- König's theorem reindexed by Fin: a matrix with all line sums k is a
sum of k permutation matrices permInd (g t), where the layers are indexed
by t : Fin k. -/
theorem koenig_fin {n k : ℕ} {D : Fin n → Fin n → ℕ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, D i j = k)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, D i j = k) :
    ∃ g : Fin k → Fin n → Fin n, (∀ t, Function.Bijective (g t)) ∧
      ∀ i j, (∑ t : Fin k, permInd (g t) i j) = D i j := by
  obtain ⟨L, hLbij, hLlen, hLsum⟩ :=
    PermAdjKoenig.exists_list_permInd_sum hrow hcol
  refine ⟨fun t => L.get (finCongr hLlen.symm t), ?_, ?_⟩
  · intro t
    exact hLbij _ (L.get_mem _)
  · intro i j
    rw [← hLsum i j]
    rw [Equiv.sum_comp (finCongr hLlen.symm)
      (fun s : Fin L.length => permInd (L.get s) i j)]
    rw [← Fin.sum_ofFn]
    show (List.ofFn ((fun σ => permInd σ i j) ∘ L.get)).sum
      = (L.map (fun σ => permInd σ i j)).sum
    rw [← List.map_ofFn, List.ofFn_get]

/-- Reindex a sum over Fin (N+1) by a permutation of Fin (N+1). -/
theorem sum_perm_comp (e : Equiv.Perm (Fin (N + 1)))
    (f : Fin (N + 1) → ℕ) : (∑ x : Fin (N + 1), f (e x)) = ∑ x : Fin (N + 1), f x :=
  Equiv.sum_comp e f

/-- Card of the filter for a bijection hits a fixed value once. -/
theorem card_filter_bijective_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ ι) (a : ι) : #{t : ι | e t = a} = 1 := by
  classical
  rw [Finset.card_eq_one]
  exact ⟨e.symm a, by ext t; simp [Equiv.apply_eq_iff_eq_symm_apply]⟩

/-- #{x | x ≠ a} on Fin (N+1) is N. -/
theorem card_filter_ne (a : Fin (N + 1)) : #{x : Fin (N + 1) | x ≠ a} = N := by
  classical
  have h1 : (Finset.univ.filter (fun x : Fin (N + 1) => x ≠ a)) = Finset.univ.erase a := by
    ext x
    simp [eq_comm]
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  omega


/-- For i ≠ r there is exactly one k with i.succAbove ((τ i) k) = r. -/
theorem count_succAbove_eq_one (τi : Equiv.Perm (Fin N))
    {i r : Fin (N + 1)} (h : i ≠ r) :
    #{k : Fin N | i.succAbove ((τi) k) = r} = 1 := by
  classical
  rw [Finset.card_eq_one]
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (x := r) (y := i)
    (fun hEq => h hEq.symm)
  refine ⟨(τi).symm z, ?_⟩
  rw [Finset.eq_singleton_iff_unique_mem]
  constructor
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Equiv.apply_symm_apply, hz]
  · intro k hk
    rw [Finset.mem_filter] at hk
    have h2 : (τi) k = z := Fin.succAbove_right_injective (by rw [hk.2, hz])
    have h4 : (τi) k = (τi) ((τi).symm z) := by
      rw [h2, Equiv.apply_symm_apply]
    exact (τi).injective h4

/-- #{k | i.succAbove ((τ i) k) = r} is 1 if i ≠ r and 0 if i = r. -/
theorem card_succAbove (τi : Equiv.Perm (Fin N)) (i r : Fin (N + 1)) :
    #{k : Fin N | i.succAbove ((τi) k) = r} = if i = r then 0 else 1 := by
  classical
  by_cases h : i = r
  · subst h
    rw [if_pos rfl]
    rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
    intro k _
    exact Fin.succAbove_ne _ _
  · rw [if_neg h]
    exact count_succAbove_eq_one τi h

/-- For a ≠ c there is exactly one k with a.succAbove k = c. -/
theorem count_succAbove_eq_one' {a : Fin (N + 1)} (c : Fin (N + 1)) (h : a ≠ c) :
    #{k : Fin N | a.succAbove k = c} = 1 := by
  classical
  rw [Finset.card_eq_one]
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (x := c) (y := a)
    (fun hEq => h hEq.symm)
  refine ⟨z, ?_⟩
  rw [Finset.eq_singleton_iff_unique_mem]
  constructor
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hz⟩
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact Fin.succAbove_right_injective (by rw [hk.2, hz])

/-- #{k | a.succAbove k = c} is 1 if a ≠ c and 0 if a = c. -/
theorem card_succAbove' (a c : Fin (N + 1)) :
    #{k : Fin N | a.succAbove k = c} = if a = c then 0 else 1 := by
  classical
  by_cases h : a = c
  · subst h
    rw [if_pos rfl]
    rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
    intro k _
    exact Fin.succAbove_ne _ _
  · rw [if_neg h]
    exact count_succAbove_eq_one' c h


/-- The exponent matrix of one term of per (permAdj A). -/
def expOfTerm (σ : Equiv.Perm (Fin (N + 1)))
    (τ : ∀ i : Fin (N + 1), Equiv.Perm (Fin N)) :
    Fin (N + 1) → Fin (N + 1) → ℕ :=
  fun r c => #{x : Fin (N + 1) × Fin N |
    x.1.succAbove ((τ x.1) x.2) = r ∧ (σ x.1).succAbove x.2 = c}

/-- A term of per (permAdj A) is the monomial of expOfTerm. -/
theorem term_eq_monom (A : Matrix (Fin (N + 1)) (Fin (N + 1)) S)
    (σ : Equiv.Perm (Fin (N + 1)))
    (τ : ∀ i : Fin (N + 1), Equiv.Perm (Fin N)) :
    (∏ i : Fin (N + 1), ∏ k : Fin N,
        A (i.succAbove ((τ i) k)) ((σ i).succAbove k))
      = monom A (expOfTerm σ τ) := by
  classical
  rw [← Fintype.prod_prod_type (fun x : Fin (N + 1) × Fin N =>
    A (x.1.succAbove ((τ x.1) x.2)) ((σ x.1).succAbove x.2))]
  exact prod_eq_monom A _ _

/-- Count of pairs with fixed first component equals count over the
second component. -/
theorem card_filter_fst_eq (P : Fin (N + 1) × Fin N → Prop) [DecidablePred P]
    (Q : Fin N → Prop) [DecidablePred Q] (i : Fin (N + 1))
    (hQ : ∀ k, Q k ↔ P (i, k)) :
    #{x : Fin (N + 1) × Fin N | P x ∧ x.1 = i} = #{k : Fin N | Q k} := by
  classical
  have himage : (Finset.univ.filter (fun x : Fin (N + 1) × Fin N => P x ∧ x.1 = i))
      = (Finset.univ.filter Q).image (Prod.mk i) := by
    apply Finset.ext
    rintro ⟨a, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hk, rfl⟩
      exact ⟨k, (hQ k).2 hk, rfl, rfl⟩
    · rintro ⟨b, hb, hba, hbk⟩
      subst hba; subst hbk
      exact ⟨(hQ b).1 hb, rfl⟩
  rw [himage, Finset.card_image_of_injOn]
  intro a _ b _ h
  exact (Prod.ext_iff.mp h).2

/-- Row sums of expOfTerm are all N. -/
theorem expOfTerm_row_sum (σ : Equiv.Perm (Fin (N + 1)))
    (τ : ∀ i : Fin (N + 1), Equiv.Perm (Fin N)) (r : Fin (N + 1)) :
    ∑ c : Fin (N + 1), expOfTerm σ τ r c = N := by
  classical
  have h1 : ∑ c : Fin (N + 1), expOfTerm σ τ r c
      = #{x : Fin (N + 1) × Fin N | x.1.succAbove ((τ x.1) x.2) = r} := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun x : Fin (N + 1) × Fin N =>
        x.1.succAbove ((τ x.1) x.2) = r))
      (t := (Finset.univ : Finset (Fin (N + 1))))
      (f := fun x : Fin (N + 1) × Fin N => (σ x.1).succAbove x.2)
      (fun x _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold expOfTerm
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [h1]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun x : Fin (N + 1) × Fin N =>
      x.1.succAbove ((τ x.1) x.2) = r))
    (t := (Finset.univ : Finset (Fin (N + 1))))
    (f := fun x : Fin (N + 1) × Fin N => x.1)
    (fun x _ => Finset.mem_univ _)]
  have hterm : ∀ i : Fin (N + 1),
      #{x ∈ Finset.univ.filter (fun x : Fin (N + 1) × Fin N =>
        x.1.succAbove ((τ x.1) x.2) = r) | x.1 = i}
        = if i ≠ r then 1 else 0 := by
    intro i
    rw [Finset.filter_filter]
    rw [card_filter_fst_eq _ _ i (fun k => Iff.rfl)]
    rw [card_succAbove (τ i) i r]
    by_cases h : i = r <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_boole]
  exact_mod_cast card_filter_ne r

/-- Column sums of expOfTerm are all N. -/
theorem expOfTerm_col_sum (σ : Equiv.Perm (Fin (N + 1)))
    (τ : ∀ i : Fin (N + 1), Equiv.Perm (Fin N)) (c : Fin (N + 1)) :
    ∑ r : Fin (N + 1), expOfTerm σ τ r c = N := by
  classical
  have h1 : ∑ r : Fin (N + 1), expOfTerm σ τ r c
      = #{x : Fin (N + 1) × Fin N | (σ x.1).succAbove x.2 = c} := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun x : Fin (N + 1) × Fin N =>
        (σ x.1).succAbove x.2 = c))
      (t := (Finset.univ : Finset (Fin (N + 1))))
      (f := fun x : Fin (N + 1) × Fin N => x.1.succAbove ((τ x.1) x.2))
      (fun x _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold expOfTerm
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [h1]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun x : Fin (N + 1) × Fin N =>
      (σ x.1).succAbove x.2 = c))
    (t := (Finset.univ : Finset (Fin (N + 1))))
    (f := fun x : Fin (N + 1) × Fin N => x.1)
    (fun x _ => Finset.mem_univ _)]
  have hterm : ∀ a : Fin (N + 1),
      #{x ∈ Finset.univ.filter (fun x : Fin (N + 1) × Fin N =>
        (σ x.1).succAbove x.2 = c) | x.1 = a}
        = if a ≠ σ.symm c then 1 else 0 := by
    intro a
    rw [Finset.filter_filter]
    rw [card_filter_fst_eq _ _ a (fun k => Iff.rfl)]
    rw [card_succAbove' (σ a) c]
    by_cases h : σ a = c
    · have ha : a = σ.symm c := by rw [← h]; exact (Equiv.symm_apply_apply σ a).symm
      simp [h, ha]
    · have ha : a ≠ σ.symm c := fun h' => h (by rw [h', Equiv.apply_symm_apply])
      simp [h, ha]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  rw [Finset.sum_boole]
  exact_mod_cast card_filter_ne (σ.symm c)


/-- Easy inclusion: every monomial of per (permAdj A) is a monomial of
(per A) ^ N, by Koenig's theorem applied to expOfTerm. -/
theorem permAdj_le_pow (A : Matrix (Fin (N + 1)) (Fin (N + 1)) S) :
    (permAdj A).permanent ≤ A.permanent ^ N := by
  classical
  rw [permAdj_expand, pow_permanent_expand]
  refine sum_le_of_forall_le fun σ => ?_
  refine sum_le_of_forall_le fun τ => ?_
  rw [term_eq_monom]
  obtain ⟨g, hg, hgsum⟩ := koenig_fin
    (D := expOfTerm σ τ) (expOfTerm_row_sum σ τ) (expOfTerm_col_sum σ τ)
  have hexp : expOfTerm σ τ
      = expOfTuple (fun t => (Equiv.ofBijective (g t) (hg t)).symm) := by
    funext r c
    rw [← hgsum r c]
    unfold expOfTuple PermAdjKoenig.permInd
    rw [Finset.sum_boole]
    have hset : (Finset.univ.filter (fun t => g t r = c))
        = Finset.univ.filter (fun t =>
            ((Equiv.ofBijective (g t) (hg t)).symm) c = r) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rw [← h]
        exact Equiv.ofBijective_symm_apply_apply (g t) (hg t) r
      · intro h
        have h3 := Equiv.ofBijective_apply_symm_apply (g t) (hg t) c
        rw [h] at h3
        exact h3
    exact_mod_cast congrArg Finset.card hset
  rw [hexp, monom_expOfTuple]
  exact single_le_sum'
    (f := fun p : Fin N → Equiv.Perm (Fin (N + 1)) => ∏ t, ∏ i, A ((p t) i) i)
    (fun t => (Equiv.ofBijective (g t) (hg t)).symm)


/-- The layers of the bordered decomposition miss distinct old rows:
if two layers missed the same old row, that row's last-column entry
would get two contributions, exceeding the border value 1. -/
theorem missedRow_injective {D : Fin (N + 1) → Fin (N + 1) → ℕ}
    {g : Fin (N + 1) → Fin (N + 2) → Fin (N + 2)}
    (hg : ∀ t, Function.Bijective (g t))
    (havoid : ∀ t, g t (Fin.last (N + 1)) ≠ Fin.last (N + 1))
    (hgsum : ∀ i j, (∑ t : Fin (N + 1),
      PermAdjKoenig.permInd (g t) i j) = PermAdjBorder.border D i j)
    {t₁ t₂ : Fin (N + 1)} (hne : t₁ ≠ t₂)
    (hEq : PermAdjBorder.missedRow (hg t₁) (havoid t₁)
      = PermAdjBorder.missedRow (hg t₂) (havoid t₂)) :
    False := by
  classical
  set r := PermAdjBorder.missedRow (hg t₁) (havoid t₁) with hr_def
  have hspec₁ : g t₁ r.castSucc = Fin.last (N + 1) :=
    PermAdjBorder.missedRow_spec (hg t₁) (havoid t₁)
  have hspec₂ : g t₂ r.castSucc = Fin.last (N + 1) := by
    have h2 := PermAdjBorder.missedRow_spec (hg t₂) (havoid t₂)
    rw [← hEq] at h2
    exact h2
  have hsum := hgsum r.castSucc (Fin.last (N + 1))
  rw [PermAdjBorder.border_castSucc_last] at hsum
  have hsub : ({t₁, t₂} : Finset (Fin (N + 1)))
      ⊆ Finset.univ.filter (fun t => PermAdjKoenig.permInd (g t) r.castSucc (Fin.last (N + 1)) = 1) := by
    intro t ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ t, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · unfold PermAdjKoenig.permInd
      rw [if_pos hspec₁]
    · unfold PermAdjKoenig.permInd
      rw [if_pos hspec₂]
  have hcardle : ({t₁, t₂} : Finset (Fin (N + 1))).card
      ≤ (Finset.univ.filter (fun t =>
        PermAdjKoenig.permInd (g t) r.castSucc (Fin.last (N + 1)) = 1)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hcardle
  have hboole : (∑ t : Fin (N + 1),
        PermAdjKoenig.permInd (g t) r.castSucc (Fin.last (N + 1)))
      = ∑ t : Fin (N + 1), if PermAdjKoenig.permInd (g t) r.castSucc
          (Fin.last (N + 1)) = 1 then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : g t r.castSucc = Fin.last (N + 1) <;>
      simp [PermAdjKoenig.permInd, h]
  rw [hboole, Finset.sum_boole] at hsum
  have hcard : (Finset.univ.filter (fun t =>
      PermAdjKoenig.permInd (g t) r.castSucc (Fin.last (N + 1)) = 1)).card
      = 1 := by exact_mod_cast hsum
  omega

/-- The layers of the bordered decomposition miss distinct old columns. -/
theorem missedCol_injective {D : Fin (N + 1) → Fin (N + 1) → ℕ}
    {g : Fin (N + 1) → Fin (N + 2) → Fin (N + 2)}
    (hg : ∀ t, Function.Bijective (g t))
    (havoid : ∀ t, g t (Fin.last (N + 1)) ≠ Fin.last (N + 1))
    (hgsum : ∀ i j, (∑ t : Fin (N + 1),
      PermAdjKoenig.permInd (g t) i j) = PermAdjBorder.border D i j)
    {t₁ t₂ : Fin (N + 1)} (hne : t₁ ≠ t₂)
    (hEq : PermAdjBorder.missedCol (havoid t₁)
      = PermAdjBorder.missedCol (havoid t₂)) :
    False := by
  classical
  set j := PermAdjBorder.missedCol (havoid t₁) with hj_def
  have hspec₁ : g t₁ (Fin.last (N + 1)) = j.castSucc :=
    PermAdjBorder.missedCol_spec (havoid t₁)
  have hspec₂ : g t₂ (Fin.last (N + 1)) = j.castSucc := by
    have h2 := PermAdjBorder.missedCol_spec (havoid t₂)
    rw [← hEq] at h2
    exact h2
  have hsum := hgsum (Fin.last (N + 1)) j.castSucc
  rw [PermAdjBorder.border_last_castSucc] at hsum
  have hsub : ({t₁, t₂} : Finset (Fin (N + 1)))
      ⊆ Finset.univ.filter (fun t => PermAdjKoenig.permInd (g t) (Fin.last (N + 1)) j.castSucc = 1) := by
    intro t ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ t, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · unfold PermAdjKoenig.permInd
      rw [if_pos hspec₁]
    · unfold PermAdjKoenig.permInd
      rw [if_pos hspec₂]
  have hcardle : ({t₁, t₂} : Finset (Fin (N + 1))).card
      ≤ (Finset.univ.filter (fun t =>
        PermAdjKoenig.permInd (g t) (Fin.last (N + 1)) j.castSucc = 1)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hcardle
  have hboole : (∑ t : Fin (N + 1),
        PermAdjKoenig.permInd (g t) (Fin.last (N + 1)) j.castSucc)
      = ∑ t : Fin (N + 1), if PermAdjKoenig.permInd (g t) (Fin.last (N + 1))
          j.castSucc = 1 then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : g t (Fin.last (N + 1)) = j.castSucc <;>
      simp [PermAdjKoenig.permInd, h]
  rw [hboole, Finset.sum_boole] at hsum
  have hcard : (Finset.univ.filter (fun t =>
      PermAdjKoenig.permInd (g t) (Fin.last (N + 1)) j.castSucc = 1)).card
      = 1 := by exact_mod_cast hsum
  omega


/-- The coordinate of x : Fin (N+1) in the succAbove parametrization
at the gap i. -/
noncomputable def coordAbove (i x : Fin (N + 1)) (h : x ≠ i) : Fin N :=
  Classical.choose (Fin.exists_succAbove_eq h)

theorem coordAbove_spec (i x : Fin (N + 1)) (h : x ≠ i) :
    i.succAbove (coordAbove i x h) = x :=
  Classical.choose_spec (Fin.exists_succAbove_eq h)

theorem coordAbove_eq_of {i x : Fin (N + 1)} (h : x ≠ i) {k : Fin N}
    (hk : i.succAbove k = x) : coordAbove i x h = k :=
  Fin.succAbove_right_injective (by rw [coordAbove_spec, hk])

/-- The layer coordinate map: for a layer σ avoiding the corner, k maps
to the row coordinate whose image under σ is the k-th old column
different from the missed column. -/
noncomputable def layerCoord {σ : Fin (N + 2) → Fin (N + 2)}
    (hσ : Function.Bijective σ) (havoid : σ (Fin.last (N + 1)) ≠ Fin.last (N + 1))
    (k : Fin N) : Fin N :=
  coordAbove (PermAdjBorder.missedRow hσ havoid)
    (Fin.castPred
      (Classical.choose (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove k).castSucc)))
      (by
        intro hpre
        have hspec := Classical.choose_spec
          (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove k).castSucc))
        rw [hpre] at hspec
        have h2 := PermAdjBorder.missedCol_spec havoid
        have h3 : (PermAdjBorder.missedCol havoid).succAbove k
            = PermAdjBorder.missedCol havoid := by
          apply Fin.castSucc_injective (N + 1)
          rw [← hspec, h2]
        exact Fin.succAbove_ne _ _ h3))
    (by
      intro hEq
      have hpre : Classical.choose
          (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove k).castSucc))
          = (PermAdjBorder.missedRow hσ havoid).castSucc := by
        have h4 := congrArg Fin.castSucc hEq
        rwa [Fin.castSucc_castPred] at h4
      have hspec := Classical.choose_spec
        (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove k).castSucc))
      rw [hpre] at hspec
      have h5 := PermAdjBorder.missedRow_spec hσ havoid
      rw [h5] at hspec
      exact Fin.castSucc_ne_last _ hspec.symm)

/-- Unfolding the layer coordinate map at the succAbove level. -/
theorem layerCoord_succAbove {σ : Fin (N + 2) → Fin (N + 2)}
    (hσ : Function.Bijective σ) (havoid : σ (Fin.last (N + 1)) ≠ Fin.last (N + 1))
    (k : Fin N) :
    ∃ h : Classical.choose (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove k).castSucc))
        ≠ Fin.last (N + 1),
      (PermAdjBorder.missedRow hσ havoid).succAbove (layerCoord hσ havoid k)
        = Fin.castPred (Classical.choose
            (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove k).castSucc))) h :=
  ⟨_, coordAbove_spec _ _ _⟩

/-- The layer coordinate map hits the intended column. -/
theorem layerCoord_spec {σ : Fin (N + 2) → Fin (N + 2)}
    (hσ : Function.Bijective σ) (havoid : σ (Fin.last (N + 1)) ≠ Fin.last (N + 1))
    (k : Fin N) :
    σ (((PermAdjBorder.missedRow hσ havoid).succAbove
        (layerCoord hσ havoid k)).castSucc)
      = (((PermAdjBorder.missedCol havoid).succAbove k).castSucc) := by
  obtain ⟨hp, hspec⟩ := layerCoord_succAbove hσ havoid k
  have h3 : ((PermAdjBorder.missedRow hσ havoid).succAbove
        (layerCoord hσ havoid k)).castSucc
      = Classical.choose (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove k).castSucc)) := by
    rw [hspec]
    exact Fin.castSucc_castPred _ _
  rw [h3]
  exact Classical.choose_spec (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove k).castSucc))

/-- The layer coordinate map is bijective. -/
theorem layerCoord_bijective {σ : Fin (N + 2) → Fin (N + 2)}
    (hσ : Function.Bijective σ) (havoid : σ (Fin.last (N + 1)) ≠ Fin.last (N + 1)) :
    Function.Bijective (layerCoord hσ havoid) := by
  constructor
  · intro k₁ k₂ hk
    have h1 : (PermAdjBorder.missedRow hσ havoid).succAbove
          (layerCoord hσ havoid k₁)
        = (PermAdjBorder.missedRow hσ havoid).succAbove
          (layerCoord hσ havoid k₂) := by rw [hk]
    have h2 := layerCoord_spec hσ havoid k₁
    have h3 := layerCoord_spec hσ havoid k₂
    rw [h1] at h2
    have h4 : ((PermAdjBorder.missedCol havoid).succAbove k₁).castSucc
        = ((PermAdjBorder.missedCol havoid).succAbove k₂).castSucc := by
      rw [← h2, h3]
    have h5 := Fin.castSucc_injective (N + 1) h4
    exact Fin.succAbove_right_injective h5
  · intro m
    set r := (PermAdjBorder.missedRow hσ havoid).succAbove m with hr_def
    have hrne : r ≠ PermAdjBorder.missedRow hσ havoid :=
      Fin.succAbove_ne _ _
    have hσr : σ r.castSucc ≠ Fin.last (N + 1) := by
      intro hbad
      have h1 := PermAdjBorder.missedRow_spec hσ havoid
      have h2 : r.castSucc = (PermAdjBorder.missedRow hσ havoid).castSucc :=
        hσ.1 (by rw [hbad, h1])
      exact hrne (Fin.castSucc_injective (N + 1) h2)
    set c := Fin.castPred (σ r.castSucc) hσr with hc_def
    have hc : c.castSucc = σ r.castSucc := Fin.castSucc_castPred _ _
    have hcne : c ≠ PermAdjBorder.missedCol havoid := by
      intro hbad
      have h1 := PermAdjBorder.missedCol_spec havoid
      have h2 : r.castSucc = Fin.last (N + 1) :=
        hσ.1 (by rw [← hc, hbad, h1])
      exact Fin.castSucc_ne_last _ h2
    refine ⟨coordAbove (PermAdjBorder.missedCol havoid) c hcne, ?_⟩
    have hk : (PermAdjBorder.missedCol havoid).succAbove
        (coordAbove (PermAdjBorder.missedCol havoid) c hcne) = c :=
      coordAbove_spec _ _ _
    have hpre : Classical.choose
        (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove
          (coordAbove (PermAdjBorder.missedCol havoid) c hcne)).castSucc))
        = r.castSucc := by
      apply hσ.1
      have hspec := Classical.choose_spec
        (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove
          (coordAbove (PermAdjBorder.missedCol havoid) c hcne)).castSucc))
      rw [hspec, hk, hc]
    have hcast2 : ∀ hproof : Classical.choose
          (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove
            (coordAbove (PermAdjBorder.missedCol havoid) c hcne)).castSucc))
          ≠ Fin.last (N + 1),
        Fin.castPred (Classical.choose
          (hσ.2 (((PermAdjBorder.missedCol havoid).succAbove
            (coordAbove (PermAdjBorder.missedCol havoid) c hcne)).castSucc))) hproof
          = r := by
      intro hproof
      apply Fin.castSucc_injective
      rw [Fin.castSucc_castPred, hpre]
    obtain ⟨hp, hspec⟩ := layerCoord_succAbove hσ havoid
      (coordAbove (PermAdjBorder.missedCol havoid) c hcne)
    refine Fin.succAbove_right_injective
      (p := PermAdjBorder.missedRow hσ havoid) ?_
    rw [hspec, hcast2, hr_def]


/-- Fiber count: for fixed layer data (missed row a, missed column b)
and target (r, c), the number of k with a.succAbove ((layerCoord) k) = r
and b.succAbove k = c is 1 exactly when c ≠ b and the layer sends
r.castSucc to c.castSucc. -/
theorem fiber_count {σl : Fin (N + 2) → Fin (N + 2)}
    (hσl : Function.Bijective σl)
    (havoid : σl (Fin.last (N + 1)) ≠ Fin.last (N + 1))
    (a b r c : Fin (N + 1))
    (ha : a = PermAdjBorder.missedRow hσl havoid)
    (hb : b = PermAdjBorder.missedCol havoid) :
    #{k : Fin N | a.succAbove (layerCoord hσl havoid k) = r
        ∧ b.succAbove k = c}
      = if (c ≠ b ∧ σl r.castSucc = c.castSucc) then 1 else 0 := by
  classical
  subst ha
  subst hb
  by_cases hcb : c = PermAdjBorder.missedCol havoid
  · subst hcb
    rw [if_neg (fun h => h.1 rfl)]
    rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
    intro k _ hk
    exact Fin.succAbove_ne _ _ hk.2
  · obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq (x := c)
      (y := PermAdjBorder.missedCol havoid) hcb
    by_cases hcond : σl r.castSucc = c.castSucc
    · rw [if_pos ⟨hcb, hcond⟩]
      have hrk0 : (PermAdjBorder.missedRow hσl havoid).succAbove
            (layerCoord hσl havoid k₀) = r := by
        have hspec := layerCoord_spec hσl havoid k₀
        rw [hk₀] at hspec
        have h2 : ((PermAdjBorder.missedRow hσl havoid).succAbove
              (layerCoord hσl havoid k₀)).castSucc = r.castSucc :=
          hσl.1 (by rw [hspec, hcond])
        exact Fin.castSucc_injective (N + 1) h2
      rw [Finset.card_eq_one]
      refine ⟨k₀, ?_⟩
      rw [Finset.eq_singleton_iff_unique_mem]
      constructor
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hrk0, hk₀⟩
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact Fin.succAbove_right_injective (by rw [hk.2.2, hk₀])
    · rw [if_neg (fun h => hcond h.2)]
      rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
      intro k _ hk
      obtain ⟨h1, h2⟩ := hk
      apply hcond
      have hspec := layerCoord_spec hσl havoid k
      rw [h2] at hspec
      rw [← hspec, ← h1]


/-- Hard inclusion: every monomial of (per A) ^ N is a monomial of
per (permAdj A), via the bordered matrix and Koenig's theorem. -/
theorem pow_le_permAdj (A : Matrix (Fin (N + 1)) (Fin (N + 1)) S) :
    A.permanent ^ N ≤ (permAdj A).permanent := by
  classical
  rw [pow_permanent_expand, permAdj_expand]
  refine sum_le_of_forall_le fun p => ?_
  obtain ⟨g, hg, hgsum⟩ := koenig_fin
    (D := PermAdjBorder.border (expOfTuple p))
    (PermAdjBorder.border_row_sum (expOfTuple_row_sum p))
    (PermAdjBorder.border_col_sum (expOfTuple_col_sum p))
  have havoid : ∀ t, g t (Fin.last (N + 1)) ≠ Fin.last (N + 1) := by
    intro t hlast
    have hsum := hgsum (Fin.last (N + 1)) (Fin.last (N + 1))
    rw [PermAdjBorder.border_last_last] at hsum
    have hle : PermAdjKoenig.permInd (g t) (Fin.last (N + 1)) (Fin.last (N + 1))
        ≤ ∑ s : Fin (N + 1), PermAdjKoenig.permInd (g s)
          (Fin.last (N + 1)) (Fin.last (N + 1)) :=
      Finset.single_le_sum
        (f := fun s : Fin (N + 1) => PermAdjKoenig.permInd (g s)
          (Fin.last (N + 1)) (Fin.last (N + 1)))
        (fun s _ => Nat.zero_le _) (Finset.mem_univ t)
    rw [hsum] at hle
    have hterm : PermAdjKoenig.permInd (g t) (Fin.last (N + 1))
        (Fin.last (N + 1)) = 1 := by
      unfold PermAdjKoenig.permInd
      rw [if_pos hlast]
    omega
  have hMRinj : Function.Injective
      (fun t => PermAdjBorder.missedRow (hg t) (havoid t)) := by
    intro t₁ t₂ h
    by_contra hne
    exact missedRow_injective hg havoid hgsum hne h
  have hMRbij : Function.Bijective
      (fun t => PermAdjBorder.missedRow (hg t) (havoid t)) :=
    Finite.injective_iff_bijective.mp hMRinj
  have hMCinj : Function.Injective
      (fun t => PermAdjBorder.missedCol (havoid t)) := by
    intro t₁ t₂ h
    by_contra hne
    exact missedCol_injective hg havoid hgsum hne h
  set eMR : Equiv.Perm (Fin (N + 1)) :=
    Equiv.ofBijective (fun t => PermAdjBorder.missedRow (hg t) (havoid t)) hMRbij
    with heMR_def
  set tOf : Fin (N + 1) → Fin (N + 1) := fun i => eMR.symm i with htOf_def
  have htOf_spec : ∀ i, PermAdjBorder.missedRow (hg (tOf i)) (havoid (tOf i)) = i := by
    intro i
    exact Equiv.apply_symm_apply eMR i
  set σfun : Fin (N + 1) → Fin (N + 1) :=
    fun i => PermAdjBorder.missedCol (havoid (tOf i)) with hσfun_def
  have hσinj : Function.Injective σfun := by
    intro i₁ i₂ h
    have htEq : tOf i₁ = tOf i₂ := by
      by_contra hne
      exact missedCol_injective hg havoid hgsum hne h
    exact eMR.symm.injective htEq
  have hσbij : Function.Bijective σfun :=
    Finite.injective_iff_bijective.mp hσinj
  set σperm : Equiv.Perm (Fin (N + 1)) := Equiv.ofBijective σfun hσbij
    with hσperm_def
  set τ : ∀ i : Fin (N + 1), Equiv.Perm (Fin N) :=
    fun i => Equiv.ofBijective (layerCoord (hg (tOf i)) (havoid (tOf i)))
      (layerCoord_bijective _ _) with hτ_def
  have hτapply : ∀ i k, (τ i) k = layerCoord (hg (tOf i)) (havoid (tOf i)) k := by
    intro i k
    rfl
  have hσapply : ∀ i, σperm i = σfun i := fun i => rfl
  -- D-count along layers, reindexed by tOf.
  have hDcount : ∀ r c : Fin (N + 1), expOfTuple p r c
      = #{s : Fin (N + 1) | g (tOf s) r.castSucc = c.castSucc} := by
    intro r c
    have h1 : expOfTuple p r c
        = ∑ t : Fin (N + 1), if g t r.castSucc = c.castSucc then (1 : ℕ) else 0 := by
      have h2 := hgsum r.castSucc c.castSucc
      rw [PermAdjBorder.border_castSucc_castSucc] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : g t r.castSucc = c.castSucc <;>
        simp [PermAdjKoenig.permInd, h]
    have h3 : (∑ t : Fin (N + 1), if g t r.castSucc = c.castSucc then (1 : ℕ) else 0)
        = ∑ s : Fin (N + 1), if g (tOf s) r.castSucc = c.castSucc then (1 : ℕ) else 0 :=
      (Equiv.sum_comp eMR.symm
        (fun t : Fin (N + 1) => if g t r.castSucc = c.castSucc then (1 : ℕ) else 0)).symm
    rw [h1, h3, Finset.sum_boole]
    simp
  -- The exponent matrix of the assembled term equals expOfTuple p.
  have hED : expOfTerm σperm τ = expOfTuple p := by
    funext r c
    have hE1 : expOfTerm σperm τ r c
        = #{x : Fin (N + 1) × Fin N |
            x.1.succAbove ((τ x.1) x.2) = r ∧ (σperm x.1).succAbove x.2 = c} := rfl
    rw [hE1]
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun x : Fin (N + 1) × Fin N =>
        x.1.succAbove ((τ x.1) x.2) = r ∧ (σperm x.1).succAbove x.2 = c))
      (t := (Finset.univ : Finset (Fin (N + 1))))
      (f := fun x : Fin (N + 1) × Fin N => x.1)
      (fun x _ => Finset.mem_univ _)]
    have hfiber : ∀ i : Fin (N + 1),
        #{x ∈ Finset.univ.filter (fun x : Fin (N + 1) × Fin N =>
            x.1.succAbove ((τ x.1) x.2) = r ∧ (σperm x.1).succAbove x.2 = c)
          | x.1 = i}
          = #{k : Fin N | i.succAbove ((τ i) k) = r ∧ (σperm i).succAbove k = c} := by
      intro i
      rw [Finset.filter_filter]
      exact card_filter_fst_eq
        (fun x : Fin (N + 1) × Fin N =>
          x.1.succAbove ((τ x.1) x.2) = r ∧ (σperm x.1).succAbove x.2 = c)
        (fun k : Fin N =>
          i.succAbove ((τ i) k) = r ∧ (σperm i).succAbove k = c) i (fun k => Iff.rfl)
    rw [Finset.sum_congr rfl (fun i _ => hfiber i)]
    have hfibercount : ∀ i : Fin (N + 1),
        #{k : Fin N | i.succAbove ((τ i) k) = r ∧ (σperm i).succAbove k = c}
          = if (c ≠ σperm i ∧ g (tOf i) r.castSucc = c.castSucc) then 1 else 0 := by
      intro i
      exact fiber_count (hg (tOf i)) (havoid (tOf i)) i (σperm i) r c
        (htOf_spec i).symm rfl
    rw [Finset.sum_congr rfl (fun i _ => hfibercount i)]
    have hsum2 : ∀ i : Fin (N + 1),
        (if (c ≠ σperm i ∧ g (tOf i) r.castSucc = c.castSucc) then (1 : ℕ) else 0)
        = (if g (tOf i) r.castSucc = c.castSucc then (1 : ℕ) else 0) := by
      intro i
      by_cases hg1 : g (tOf i) r.castSucc = c.castSucc
      · rw [if_pos hg1]
        have hne : c ≠ σperm i := by
          intro hbad
          have h1 : PermAdjBorder.missedCol (havoid (tOf i)) = c := hbad.symm
          have h2 := PermAdjBorder.missedCol_spec (havoid (tOf i))
          rw [h1] at h2
          have h3 : r.castSucc = Fin.last (N + 1) :=
            (hg (tOf i)).1 (by rw [hg1, h2])
          exact Fin.castSucc_ne_last _ h3
        rw [if_pos ⟨hne, hg1⟩]
      · rw [if_neg hg1, if_neg (fun h => hg1 h.2)]
    rw [Finset.sum_congr rfl (fun i _ => hsum2 i)]
    rw [hDcount r c, Finset.sum_boole]
    simp
  have hterm : (∏ i : Fin (N + 1), ∏ k : Fin N,
        A (i.succAbove ((τ i) k)) ((σperm i).succAbove k))
      = ∏ t : Fin N, ∏ i : Fin (N + 1), A ((p t) i) i := by
    rw [term_eq_monom, hED, monom_expOfTuple]
  rw [← hterm]
  exact (single_le_sum'
    (f := fun τ' : ∀ i : Fin (N + 1), Equiv.Perm (Fin N) =>
      ∏ i : Fin (N + 1), ∏ k : Fin N,
        A (i.succAbove ((τ' i) k)) ((σperm i).succAbove k)) τ).trans
    (single_le_sum'
      (f := fun σ : Equiv.Perm (Fin (N + 1)) =>
        ∑ τ' : ∀ i : Fin (N + 1), Equiv.Perm (Fin N),
          ∏ i : Fin (N + 1), ∏ k : Fin N,
            A (i.succAbove ((τ' i) k)) ((σ i).succAbove k)) σperm)


/-- Main theorem: the permanent of the permanent-adjugate equals the
(N-th) power of the permanent, over any commutative additively
idempotent semiring. -/
theorem permanent_permAdj (A : Matrix (Fin (N + 1)) (Fin (N + 1)) S) :
    (permAdj A).permanent = A.permanent ^ N :=
  le_antisymm (permAdj_le_pow A) (pow_le_permAdj A)

end PermAdjMain
