import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Preorder.Finite

/-!
Foundation definitions for `r221-lehmer-homomesy`: homomesic permutation
patterns under Lehmer code rotation (Problem 4.36 of Elder, Lafreniere,
McNicholas, Striker, and Welch, Math. Comp. 93 (2024), 921-976,
DOI 10.1090/mcom/3866, arXiv:2206.13409). Definitions are frozen by
`.scratch/r221-lehmer-homomesy/frozen.lean`; this file supplies the proofs.
-/

namespace LehmerHomomesy

/-- The space of 0-indexed Lehmer codes of length `n`: entry `i` lies in
`{0, ..., n - 1 - i}` (Definition 4.1 of Elder et al. 2024). -/
abbrev LehmerCode (n : ℕ) : Type := (i : Fin n) → Fin (n - i.1)

/-- The Lehmer code of a permutation `σ ∈ S_n`:
`lehmerCodeOf σ i = #{j > i | σ j < σ i}` (Definition 4.1). -/
def lehmerCodeOf {n : ℕ} (σ : Equiv.Perm (Fin n)) : LehmerCode n :=
  fun i =>
    ⟨((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ σ j < σ i).card, by
      have hsub : ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ σ j < σ i) ⊆
          (Finset.univ : Finset (Fin n)).filter fun j => i < j := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      have hcard : ((Finset.univ : Finset (Fin n)).filter fun j => i < j).card = n - i.1 - 1 := by
        have heq : (Finset.univ.filter fun j => i < j) = Finset.Ioi i := by
          ext j
          simp [Finset.mem_Ioi]
        rw [heq, Fin.card_Ioi]; omega
      have hi := i.2
      have := Finset.card_le_card hsub
      omega⟩

/-- Rank of `x` among the elements outside `S`: if `x ∉ S` and `y ∉ S` have the
same rank, then `x = y`. -/
private lemma eq_of_rank_eq {n : ℕ} {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∉ S) (hy : y ∉ S)
    (h : x.1 - (S.filter (· < x)).card = y.1 - (S.filter (· < y)).card) : x = y := by
  have hrank : ∀ z : Fin n, z.1 - (S.filter (· < z)).card =
      ((Finset.univ \ S).filter (· < z)).card := by
    intro z
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (· < z))
      (p := (· ∈ S))
    have hIio : (Finset.univ.filter (· < z)).card = z.1 := by
      have heq : (Finset.univ.filter (· < z)) = Finset.Iio z := by
        ext j
        simp [Finset.mem_Iio]
      rw [heq, Fin.card_Iio]
    have h1 : (Finset.univ.filter (· < z)).filter (· ∈ S) = S.filter (· < z) := by
      ext j
      simp [and_comm]
    have h2 : (Finset.univ.filter (· < z)).filter (· ∉ S) =
        (Finset.univ \ S).filter (· < z) := by
      ext j
      simp [Finset.mem_sdiff, and_comm]
    rw [h1, h2] at hpart
    omega
  have hlt : ∀ {x y : Fin n}, x ∉ S → x < y →
      x.1 - (S.filter (· < x)).card < y.1 - (S.filter (· < y)).card := by
    intro x y hx hxy
    rw [hrank x, hrank y]
    apply Finset.card_lt_card
    have hsub : (Finset.univ \ S).filter (· < x) ⊆ (Finset.univ \ S).filter (· < y) := by
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_trans hz.2 hxy⟩
    exact (Finset.ssubset_iff_of_subset hsub).mpr
      ⟨x, by simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact ⟨hx, hxy⟩,
        by simp⟩
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (hlt hx hxy))
  · exact hxy
  · exact absurd h.symm (ne_of_lt (hlt hy hxy))

/-- The Lehmer code map is injective: forward induction on positions, where at
step `i` the previous values `S = {σ j | j < i}` determine the rank function
`x ↦ x.1 - #{s ∈ S | s < x}`, injective off `S`, and the code entry equals that
rank. -/
theorem lehmerCodeOf_injective {n : ℕ} :
    Function.Injective (lehmerCodeOf (n := n)) := by
  intro σ τ hστ
  have hform : ∀ (ρ : Equiv.Perm (Fin n)) (i : Fin n),
      (lehmerCodeOf ρ i).1 +
        (((Finset.univ.filter (· < i)).image ρ).filter (· < ρ i)).card = (ρ i).1 := by
    intro ρ i
    set S := (Finset.univ.filter (· < i)).image ρ with hSdef
    have hbij : ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ ρ j < ρ i).card =
        ((Finset.Iio (ρ i)) \ S).card := by
      apply Finset.card_bij (fun j _ => ρ j)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_sdiff, Finset.mem_Iio, hSdef, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hj.2, ?_⟩
        rintro ⟨a, ha, hje⟩
        have haj : a = j := ρ.injective hje
        have hlt : a < j := lt_trans ha hj.1
        exact ne_of_lt hlt haj
      · exact ρ.injective.injOn
      · intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_Iio, hSdef, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨ρ.symm v, ?_, ρ.apply_symm_apply v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : ρ.symm v ≠ i := by
          intro he
          have hvi : v = ρ i := by rw [← he, ρ.apply_symm_apply]
          rw [hvi] at hv
          exact lt_irrefl _ hv.1
        have hnotlt : ¬ ρ.symm v < i := by
          intro hlt
          apply hv.2
          exact ⟨ρ.symm v, hlt, ρ.apply_symm_apply v⟩
        exact ⟨lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hne), by
          rw [ρ.apply_symm_apply]; exact hv.1⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Iio (ρ i))
      (p := (· ∈ S))
    have h1 : (Finset.Iio (ρ i)).filter (· ∈ S) = S.filter (· < ρ i) := by
      ext j
      simp [Finset.mem_Iio, and_comm]
    have h2 : (Finset.Iio (ρ i)).filter (· ∉ S) = (Finset.Iio (ρ i)) \ S := by
      ext j
      simp [Finset.mem_sdiff, Finset.mem_Iio]
    rw [h1, h2, Fin.card_Iio] at hpart
    have hcode : (lehmerCodeOf ρ i).1 =
        ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ ρ j < ρ i).card := rfl
    omega
  have key : ∀ k : ℕ, ∀ i : Fin n, i.1 = k → σ i = τ i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      have hprev : ∀ j : Fin n, j < i → σ j = τ j := by
        intro j hj
        exact ih j.1 (by rw [← hi]; exact hj) j rfl
      set S := (Finset.univ.filter (· < i)).image σ with hSdef
      have hSeq : (Finset.univ.filter (· < i)).image τ = S := by
        ext v
        simp only [hSdef, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact exists_congr fun j => and_congr_right fun hj => by rw [hprev j hj]
      have hLi : (lehmerCodeOf σ i).1 = (lehmerCodeOf τ i).1 := by rw [hστ]
      have h1 := hform σ i
      rw [← hSdef] at h1
      have h2 := hform τ i
      rw [hSeq] at h2
      have hσS : σ i ∉ S := by
        rw [hSdef, Finset.mem_image]
        rintro ⟨j, hj, hje⟩
        have hlt : j < i := (Finset.mem_filter.mp hj).2
        have hji : j = i := σ.injective hje
        subst hji
        exact lt_irrefl _ hlt
      have hτS : τ i ∉ S := by
        have hτS' : τ i ∉ (Finset.univ.filter (· < i)).image τ := by
          rw [Finset.mem_image]
          rintro ⟨j, hj, hje⟩
          have hlt : j < i := (Finset.mem_filter.mp hj).2
          have hji : j = i := τ.injective hje
          subst hji
          exact lt_irrefl _ hlt
        rwa [hSeq] at hτS'
      have hrank : (σ i).1 - (S.filter (· < σ i)).card =
          (τ i).1 - (S.filter (· < τ i)).card := by omega
      exact eq_of_rank_eq hσS hτS hrank
  exact Equiv.ext fun i => key i.1 i rfl

/-- There are `n!` Lehmer codes of length `n`. -/
theorem card_lehmerCode (n : ℕ) : Fintype.card (LehmerCode n) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun a => n - a) n]
  calc ∏ a ∈ Finset.range n, (n - a)
      = ∏ a ∈ Finset.range n, ((n - 1 - a) + 1) := by
        apply Finset.prod_congr rfl
        intro a ha
        have ha' : a < n := Finset.mem_range.mp ha
        omega
    _ = ∏ a ∈ Finset.range n, (a + 1) := Finset.prod_range_reflect _ _
    _ = n.factorial := (Nat.factorial_eq_prod_range_add_one n).symm

/-- The Lehmer code bijection `Equiv.Perm (Fin n) ≃ LehmerCode n` whose forward
map is definitionally `lehmerCodeOf`. -/
noncomputable def lehmerEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ LehmerCode n :=
  Equiv.ofBijective lehmerCodeOf
    ((Fintype.bijective_iff_injective_and_card lehmerCodeOf).mpr
      ⟨lehmerCodeOf_injective, by
        rw [card_lehmerCode, Fintype.card_perm, Fintype.card_fin]⟩)

theorem lehmerEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    lehmerEquiv n σ = lehmerCodeOf σ := rfl

/-- Digitwise `+1 mod (n - i)` rotation on Lehmer codes (Definition 4.4). -/
def lehmerRotateCode {n : ℕ} : Equiv.Perm (LehmerCode n) :=
  Equiv.piCongrRight fun i => finRotate (n - i.1)

/-- The Lehmer code rotation `L` on `Equiv.Perm (Fin n)` (FindStat Map 149,
Definition 4.4 of Elder et al. 2024). -/
noncomputable def lehmerRot {n : ℕ} : Equiv.Perm (Equiv.Perm (Fin n)) :=
  (lehmerEquiv n).trans (lehmerRotateCode.trans (lehmerEquiv n).symm)

/-- The universal orbit period `lcm(1, ..., n)` (equal to `1` when `n = 0`). -/
def orbitPeriod (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

/-- The Lehmer-rotation orbit of `σ ∈ S_n`. -/
noncomputable def orbitFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  (Finset.range (orbitPeriod n)).image fun k => (lehmerRot ^ k) σ

/-- A `ℤ`-valued statistic on `S_n` is homomesic under Lehmer code rotation if
every orbit has the same average (expressed cross-multiplied in `ℤ` with no
truncation and no denominators). -/
def IsHomomesicZ {n : ℕ} (f : Equiv.Perm (Fin n) → ℤ) : Prop :=
  ∀ σ τ : Equiv.Perm (Fin n),
    (∑ x ∈ orbitFinset σ, f x) * ((orbitFinset τ).card : ℤ) =
    (∑ x ∈ orbitFinset τ, f x) * ((orbitFinset σ).card : ℤ)

/-- An occurrence of a vincular pattern `(pat, adj)` in `σ ∈ S_n`:
a strictly increasing `k`-tuple of positions respecting adjacency mask `adj`
and matching the relative order of the permutation `pat ∈ S_k`
(Definitions 3.3 and 3.5 of Elder et al. 2024). -/
def isOccGen {n k : ℕ} (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (σ : Equiv.Perm (Fin n)) (idx : Fin k → Fin n) : Prop :=
  StrictMono idx ∧
  (∀ i : Fin (k - 1), adj i = true →
    (idx ⟨i.1 + 1, by omega⟩).1 = (idx ⟨i.1, by omega⟩).1 + 1) ∧
  (∀ a b : Fin k, σ (idx a) < σ (idx b) ↔ pat a < pat b)

noncomputable instance {n k : ℕ} (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) (σ : Equiv.Perm (Fin n)) :
    DecidablePred (isOccGen pat adj σ) := by
  classical infer_instance

/-- Number of occurrences of vincular pattern `(pat, adj)` in `σ ∈ S_n`. -/
noncomputable def occGen {n k : ℕ} (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin n)).filter (isOccGen pat adj σ)).card

noncomputable def occClassical {n k : ℕ} (pat : Equiv.Perm (Fin k))
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  occGen pat (fun _ => false) σ

noncomputable def occConsecutive {n k : ℕ} (pat : Equiv.Perm (Fin k))
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  occGen pat (fun _ => true) σ

noncomputable def occVincAB_C {n : ℕ} (pat : Equiv.Perm (Fin 3))
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  occGen pat (fun i => decide (i.1 = 0)) σ

noncomputable def occVincA_BC {n : ℕ} (pat : Equiv.Perm (Fin 3))
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  occGen pat (fun i => decide (i.1 = 1)) σ

/-- Position-anchored barred pattern `|ab-c` (positions `(0, 1, k)` with `1 < k`):
the pattern defined in Definition 4.34 and Proposition 4.35 of Elder et al. (2024)
(where the name was printed with a typo as `|1-23`). -/
noncomputable def occStartPair {n : ℕ} (pat : Equiv.Perm (Fin 3))
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin 3 → Fin n)).filter fun idx =>
    isOccGen pat (fun _ => false) σ idx ∧ (idx 0).1 = 0 ∧ (idx 1).1 = 1).card

/-- Position-anchored barred pattern `|abc` (positions `(0, 1, 2)`). -/
noncomputable def occStartBlock {n : ℕ} (pat : Equiv.Perm (Fin 3))
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin 3 → Fin n)).filter fun idx =>
    isOccGen pat (fun _ => true) σ idx ∧ (idx 0).1 = 0).card

/-- Position-anchored barred pattern `abc|` (positions `(n-3, n-2, n-1)`). -/
noncomputable def occEndBlock {n : ℕ} (pat : Equiv.Perm (Fin 3))
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin 3 → Fin n)).filter fun idx =>
    isOccGen pat (fun _ => true) σ idx ∧ (idx 2).1 + 1 = n).card

/-- Position-anchored barred pattern `|a-b-c` (first matched entry at index `0`). -/
noncomputable def occStartClassical {n : ℕ} (pat : Equiv.Perm (Fin 3))
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin 3 → Fin n)).filter fun idx =>
    isOccGen pat (fun _ => false) σ idx ∧ (idx 0).1 = 0).card

/-- Position-anchored literal barred pattern `|a-bc` (`idx 0 = 0` and
`idx 2 = idx 1 + 1`, distinct from Elder et al. Definition 4.34's text). -/
noncomputable def occStartConsec23 {n : ℕ} (pat : Equiv.Perm (Fin 3))
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin 3 → Fin n)).filter fun idx =>
    isOccGen pat (fun i => decide (i.1 = 1)) σ idx ∧ (idx 0).1 = 0).card

/-- Last entry `σ_n` (1-indexed value in `{1, ..., n}`). -/
def lastEntry {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (σ ⟨n - 1, by omega⟩).1 + 1

/-- Double-bar length-2 pattern `|1-2|`: indicator of `σ_1 < σ_n`. -/
def occFirstLtLast {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  if σ ⟨0, by omega⟩ < σ ⟨n - 1, by omega⟩ then 1 else 0

/-- The six permutations of `Fin 3` in canonical order:
`0: 123, 1: 132, 2: 213, 3: 231, 4: 312, 5: 321`. -/
def pat123 : Equiv.Perm (Fin 3) := 1
def pat132 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
def pat213 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def pat231 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
def pat312 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
def pat321 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

def pat3 : Fin 6 → Equiv.Perm (Fin 3)
  | ⟨0, _⟩ => pat123
  | ⟨1, _⟩ => pat132
  | ⟨2, _⟩ => pat213
  | ⟨3, _⟩ => pat231
  | ⟨4, _⟩ => pat312
  | ⟨5, _⟩ => pat321

/-- Equivariant suffix projection `π_m : S_n → S_m` dropping the first `n - m`
Lehmer coordinates (equivalently standardizing the last `m` entries of `σ`). -/
def projCode {m n : ℕ} (h : m ≤ n) (c : LehmerCode n) : LehmerCode m :=
  fun j =>
    ⟨(c ⟨(n - m) + j.1, by omega⟩).1, by
      have hc := (c ⟨(n - m) + j.1, by omega⟩).2
      dsimp only at hc
      have hj := j.2
      omega⟩

noncomputable def projPerm {m n : ℕ} (h : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin m) :=
  (lehmerEquiv m).symm (projCode h (lehmerEquiv n σ))

/-- The Lehmer code of the suffix projection is the suffix of the Lehmer code:
`lehmerCodeOf (projPerm h σ) = projCode h (lehmerCodeOf σ)`. -/
theorem lehmerCodeOf_projPerm {m n : ℕ} (h : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    lehmerCodeOf (projPerm h σ) = projCode h (lehmerCodeOf σ) := by
  have h1 : lehmerEquiv m (projPerm h σ) = projCode h (lehmerEquiv n σ) := by
    simp [projPerm]
  simp only [lehmerEquiv_apply] at h1
  exact h1

end LehmerHomomesy
