import Proofs.LehmerHomomesy_Bridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Classical length-3 patterns under Lehmer code rotation (Elder et al. 2024,
Proposition 4.31 and the complete linear classification for `n ≥ 6`).

We prove:
1. The three homomesic pair sums (`123+132`, `312+321`, `213+231`) and the
   fourth pointwise linear invariant `[132]+[231]+[321] = ∑ j, j * L(σ)_j`.
2. Exact one-step `insertFirst` identities expressing `∑ x, occStartClassical`
   as `occClassical` plus a homomesic bracket (using only the three pair sums
   and `inv`/`asc`), giving centered `(n+2)` fiber-difference scaling for
   `occClassical` and level-shifting for `occStartClassical`.
3. Transfer of the `S_6` witness sums from `LehmerHomomesy_WitnessData`,
   yielding `classical3_linear_homomesic_iff` and
   `classical3_single_not_homomesic`.
-/

namespace LehmerHomomesy

open scoped BigOperators

/-! ### Helper counting lemmas on `Fin n` -/

/-- Number of strictly increasing pairs inside a finite subset of `Fin n`. -/
private theorem card_lt_pairs {n : ℕ} (S : Finset (Fin n)) :
    ((S ×ˢ S).filter fun p => p.1 < p.2).card = S.card * (S.card - 1) / 2 := by
  classical
  have hlt_gt : ((S ×ˢ S).filter fun p => p.1 < p.2).card =
      ((S ×ˢ S).filter fun p => p.2 < p.1).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro a _ b _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hdiag : ((S ×ˢ S).filter fun p => p.1 = p.2).card = S.card := by
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Prod.ext hab (by rw [← ha', ← hb', hab])
    · intro x hx
      exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
  have hne : ((S ×ˢ S).filter fun p => p.1 ≠ p.2).card =
      ((S ×ˢ S).filter fun p => p.1 < p.2).card +
        ((S ×ˢ S).filter fun p => p.2 < p.1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hp, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
        · exact ⟨hp, ne_of_lt h⟩
        · exact ⟨hp, ne_of_gt h⟩
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have htot := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 = p.2)
  rw [Finset.card_product, hdiag, hne, hlt_gt] at htot
  have hmul : S.card * S.card = S.card + S.card * (S.card - 1) := by
    cases h : S.card with
    | zero => simp
    | succ m => simp [Nat.mul_succ, Nat.add_comm]
  omega

/-- Count of right-noninversions at position `i`: `n - 1 - i - L_i`. -/
private theorem card_right_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ σ i < σ j).card =
      n - 1 - i.1 - (lehmerCodeOf σ i).1 := by
  classical
  have hgt : ((Finset.univ : Finset (Fin n)).filter fun j => i < j).card = n - 1 - i.1 := by
    rw [← Finset.card_range (n - 1 - i.1)]
    apply Finset.card_bij (fun j _ => j.1 - (i.1 + 1))
    · intro j hj
      have hlt : i.1 < j.1 := (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb heq
      have ha' : i.1 < a.1 := (Finset.mem_filter.mp ha).2
      have hb' : i.1 < b.1 := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    · intro m hm
      have hm' : m < n - 1 - i.1 := Finset.mem_range.mp hm
      refine ⟨⟨m + i.1 + 1, by omega⟩, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.1 < m + i.1 + 1; omega⟩
  have hpart : ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ σ j < σ i).card +
      ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ σ i < σ j).card =
      ((Finset.univ : Finset (Fin n)).filter fun j => i < j).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : σ j ≠ σ i := fun heq => ne_of_gt h (σ.injective heq)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hlt⟩
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact lt_asymm (Finset.mem_filter.mp hj1).2.2 (Finset.mem_filter.mp hj2).2.2
  have hL : ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ σ j < σ i).card =
      (lehmerCodeOf σ i).1 := rfl
  omega

/-- Explicit triple-filter form of `occClassical` for each of the six length-3 patterns. -/
private theorem occClassical_pat_filter {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (occClassical pat123 σ = ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ σ t.1 < σ t.2.1 ∧ σ t.2.1 < σ t.2.2).card) ∧
    (occClassical pat132 σ = ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ σ t.1 < σ t.2.2 ∧ σ t.2.2 < σ t.2.1).card) ∧
    (occClassical pat213 σ = ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ σ t.2.1 < σ t.1 ∧ σ t.1 < σ t.2.2).card) ∧
    (occClassical pat231 σ = ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ σ t.2.2 < σ t.1 ∧ σ t.1 < σ t.2.1).card) ∧
    (occClassical pat312 σ = ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ σ t.2.1 < σ t.2.2 ∧ σ t.2.2 < σ t.1).card) ∧
    (occClassical pat321 σ = ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ σ t.2.2 < σ t.2.1 ∧ σ t.2.1 < σ t.1).card) := by
  classical
  have mk : ∀ (i : Fin 6) (P : Fin n × Fin n × Fin n → Prop) [DecidablePred P],
      (∀ t : Fin n × Fin n × Fin n, t.1 < t.2.1 → t.2.1 < t.2.2 →
        (((σ t.1 < σ t.2.1 ↔ (pat3 i) 0 < (pat3 i) 1) ∧
          (σ t.1 < σ t.2.2 ↔ (pat3 i) 0 < (pat3 i) 2) ∧
          (σ t.2.1 < σ t.2.2 ↔ (pat3 i) 1 < (pat3 i) 2)) ↔ P t)) →
      occClassical (pat3 i) σ =
        ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
          t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ P t).card := by
    intro i P _ hP
    rw [occClassical_eq_filter_card σ i]
    congr 1
    apply Finset.filter_congr
    intro t _
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hP t h1 h2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hP t h1 h2).mpr h3⟩
  have hne : ∀ {a b : Fin n}, a < b → (σ a).1 ≠ (σ b).1 := fun h heq =>
    ne_of_lt h (σ.injective (Fin.ext heq))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mk 0 _ fun t h1 h2 => by
      have := hne h1; have := hne h2; have := hne (lt_trans h1 h2)
      simp only [pat3, pat123, Fin.lt_def]
      change ((_ ↔ (0 : ℕ) < 1) ∧ (_ ↔ (0 : ℕ) < 2) ∧ (_ ↔ (1 : ℕ) < 2)) ↔ _
      omega
  · exact mk 1 _ fun t h1 h2 => by
      have := hne h1; have := hne h2; have := hne (lt_trans h1 h2)
      have c01 : (pat3 1) 0 < (pat3 1) 1 := by decide
      have c02 : (pat3 1) 0 < (pat3 1) 2 := by decide
      have c12 : ¬ (pat3 1) 1 < (pat3 1) 2 := by decide
      simp only [c01, c02, c12, iff_true, iff_false, Fin.lt_def]
      omega
  · exact mk 2 _ fun t h1 h2 => by
      have := hne h1; have := hne h2; have := hne (lt_trans h1 h2)
      have c01 : ¬ (pat3 2) 0 < (pat3 2) 1 := by decide
      have c02 : (pat3 2) 0 < (pat3 2) 2 := by decide
      have c12 : (pat3 2) 1 < (pat3 2) 2 := by decide
      simp only [c01, c02, c12, iff_true, iff_false, Fin.lt_def]
      omega
  · exact mk 3 _ fun t h1 h2 => by
      have := hne h1; have := hne h2; have := hne (lt_trans h1 h2)
      have c01 : (pat3 3) 0 < (pat3 3) 1 := by decide
      have c02 : ¬ (pat3 3) 0 < (pat3 3) 2 := by decide
      have c12 : ¬ (pat3 3) 1 < (pat3 3) 2 := by decide
      simp only [c01, c02, c12, iff_true, iff_false, Fin.lt_def]
      omega
  · exact mk 4 _ fun t h1 h2 => by
      have := hne h1; have := hne h2; have := hne (lt_trans h1 h2)
      have c01 : ¬ (pat3 4) 0 < (pat3 4) 1 := by decide
      have c02 : ¬ (pat3 4) 0 < (pat3 4) 2 := by decide
      have c12 : (pat3 4) 1 < (pat3 4) 2 := by decide
      simp only [c01, c02, c12, iff_true, iff_false, Fin.lt_def]
      omega
  · exact mk 5 _ fun t h1 h2 => by
      have := hne h1; have := hne h2; have := hne (lt_trans h1 h2)
      have c01 : ¬ (pat3 5) 0 < (pat3 5) 1 := by decide
      have c02 : ¬ (pat3 5) 0 < (pat3 5) 2 := by decide
      have c12 : ¬ (pat3 5) 1 < (pat3 5) 2 := by decide
      simp only [c01, c02, c12, iff_true, iff_false, Fin.lt_def]
      omega

/-- Disjoint-union sum over a triple filter as a nested `Fin n` sum. -/
theorem card_triple_eq_sum {n : ℕ} (P : Fin n × Fin n × Fin n → Prop)
    [DecidablePred P] :
    ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter P).card =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if P (a, b, c) then 1 else 0 := by
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- The six pattern counts as nested indicator sums. -/
private theorem occClassical_pat_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (occClassical pat123 σ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a < b ∧ b < c ∧ σ a < σ b ∧ σ b < σ c then 1 else 0) ∧
    (occClassical pat132 σ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a < b ∧ b < c ∧ σ a < σ c ∧ σ c < σ b then 1 else 0) ∧
    (occClassical pat213 σ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a < b ∧ b < c ∧ σ b < σ a ∧ σ a < σ c then 1 else 0) ∧
    (occClassical pat231 σ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a < b ∧ b < c ∧ σ c < σ a ∧ σ a < σ b then 1 else 0) ∧
    (occClassical pat312 σ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a < b ∧ b < c ∧ σ b < σ c ∧ σ c < σ a then 1 else 0) ∧
    (occClassical pat321 σ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a < b ∧ b < c ∧ σ c < σ b ∧ σ b < σ a then 1 else 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := occClassical_pat_filter σ
  rw [card_triple_eq_sum] at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Sum of two exclusive indicators. -/
private theorem ite_add_ite_or (A B : Prop) [Decidable A] [Decidable B] (h : ¬ (A ∧ B)) :
    (if A then (1 : ℕ) else 0) + (if B then 1 else 0) = if A ∨ B then 1 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp_all

/-! ### Four pointwise linear invariants for classical length-3 patterns -/

/-- The fourth linear invariant: `[132] + [231] + [321] = ∑ j, j * L(σ)_j`. -/
theorem classical3_fourth_invariant {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    occClassical pat132 σ + occClassical pat231 σ + occClassical pat321 σ =
    ∑ j : Fin n, j.1 * (lehmerCodeOf σ j).1 := by
  classical
  obtain ⟨_, h132, _, h231, _, h321⟩ := occClassical_pat_sum σ
  rw [h132, h231, h321, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hcomb : ∀ i : Fin n,
      (∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k ∧ σ i < σ k ∧ σ k < σ j then 1 else 0) +
      (∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k ∧ σ k < σ i ∧ σ i < σ j then 1 else 0) +
      (∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k ∧ σ k < σ j ∧ σ j < σ i then 1 else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k ∧ σ k < σ j then 1 else 0 := by
    intro i
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    by_cases hijk : i < j ∧ j < k ∧ σ k < σ j
    · rcases hijk with ⟨hij, hjk, hkj⟩
      have hne1 : (σ i).1 ≠ (σ j).1 := fun h => ne_of_lt hij (σ.injective (Fin.ext h))
      have hne2 : (σ i).1 ≠ (σ k).1 := fun h => ne_of_lt (lt_trans hij hjk) (σ.injective (Fin.ext h))
      simp only [Fin.lt_def] at hkj ⊢
      split_ifs <;> omega
    · have h1 : ¬ (i < j ∧ j < k ∧ σ i < σ k ∧ σ k < σ j) := fun h => hijk ⟨h.1, h.2.1, h.2.2.2⟩
      have h2 : ¬ (i < j ∧ j < k ∧ σ k < σ i ∧ σ i < σ j) := fun h => hijk ⟨h.1, h.2.1, lt_trans h.2.2.1 h.2.2.2⟩
      have h3 : ¬ (i < j ∧ j < k ∧ σ k < σ j ∧ σ j < σ i) := fun h => hijk ⟨h.1, h.2.1, h.2.2.1⟩
      simp only [hijk, h1, h2, h3, ↓reduceIte]
  rw [Finset.sum_congr rfl fun i _ => hcomb i, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin n,
      (∑ i : Fin n, if i < j ∧ j < k ∧ σ k < σ j then (1 : ℕ) else 0) =
        if j < k ∧ σ k < σ j then j.1 else 0 := by
    intro k
    by_cases hjk : j < k ∧ σ k < σ j
    · rw [if_pos hjk]
      have : (∑ i : Fin n, if i < j ∧ j < k ∧ σ k < σ j then (1 : ℕ) else 0) =
          ((Finset.univ : Finset (Fin n)).filter fun i => i < j).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl; intro i _
        simp [hjk]
      rw [this]
      have hlt : ((Finset.univ : Finset (Fin n)).filter fun i => i < j).card = j.1 := by
        rw [← Finset.card_range j.1]
        apply Finset.card_bij (fun i _ => i.1)
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro a _ b _ h; exact Fin.ext h
        · intro m hm
          have hm' : m < j.1 := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_trans hm' j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
      exact hlt
    · rw [if_neg hjk]
      apply Finset.sum_eq_zero; intro i _
      rw [if_neg fun h => hjk ⟨h.2.1, h.2.2⟩]
  rw [Finset.sum_congr rfl fun k _ => hinner k]
  have hsum : (∑ k : Fin n, if j < k ∧ σ k < σ j then j.1 else 0) =
      j.1 * ((Finset.univ : Finset (Fin n)).filter fun k => j < k ∧ σ k < σ j).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  exact hsum

/-- Pair sum `[123] + [132]` in terms of right-noninversions `R_i = n - 1 - i - L_i`. -/
theorem classical3_pair123_132 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    occClassical pat123 σ + occClassical pat132 σ =
      ∑ i : Fin n, (n - 1 - i.1 - (lehmerCodeOf σ i).1) *
        (n - 1 - i.1 - (lehmerCodeOf σ i).1 - 1) / 2 := by
  classical
  obtain ⟨h123, h132, _, _, _, _⟩ := occClassical_pat_sum σ
  rw [h123, h132, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  let S := (Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ σ i < σ j
  rw [← card_right_gt σ i, ← card_lt_pairs S, Finset.card_filter,
    Finset.sum_product]
  have h1 : (∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k ∧ σ i < σ j ∧ σ j < σ k then 1 else 0) +
      (∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k ∧ σ i < σ k ∧ σ k < σ j then 1 else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if (i < j ∧ σ i < σ j) ∧ (i < k ∧ σ i < σ k) ∧ j < k then 1 else 0 := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    by_cases h : (i < j ∧ σ i < σ j) ∧ (i < k ∧ σ i < σ k) ∧ j < k
    · rcases h with ⟨⟨hij, hsij⟩, ⟨hik, hsik⟩, hjk⟩
      have hne : (σ j).1 ≠ (σ k).1 := fun heq => ne_of_lt hjk (σ.injective (Fin.ext heq))
      simp only [Fin.lt_def] at hsij hsik ⊢
      split_ifs <;> omega
    · have ha : ¬ (i < j ∧ j < k ∧ σ i < σ j ∧ σ j < σ k) := fun hh =>
        h ⟨⟨hh.1, hh.2.2.1⟩, ⟨lt_trans hh.1 hh.2.1, lt_trans hh.2.2.1 hh.2.2.2⟩, hh.2.1⟩
      have hb : ¬ (i < j ∧ j < k ∧ σ i < σ k ∧ σ k < σ j) := fun hh =>
        h ⟨⟨hh.1, lt_trans hh.2.2.1 hh.2.2.2⟩, ⟨lt_trans hh.1 hh.2.1, hh.2.2.1⟩, hh.2.1⟩
      rw [if_neg ha, if_neg hb, if_neg h]
  rw [h1]
  have h2 : (∑ j ∈ S, ∑ k ∈ S, if j < k then (1 : ℕ) else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if (i < j ∧ σ i < σ j) ∧ (i < k ∧ σ i < σ k) ∧ j < k then 1 else 0 := by
    simp only [S, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : i < j ∧ σ i < σ j
    · rw [if_pos hj]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : i < k ∧ σ i < σ k
      · rw [if_pos hk]
        exact if_congr ⟨fun hjk => ⟨hj, hk, hjk⟩, fun hh => hh.2.2⟩ rfl rfl
      · rw [if_neg hk]
        exact (if_neg fun hh => hk hh.2.1).symm
    · rw [if_neg hj]
      symm; apply Finset.sum_eq_zero; intro k _
      exact if_neg fun hh => hj hh.1
  exact h2.symm

/-- Pair sum `[312] + [321]` in terms of Lehmer digits `L_i`. -/
theorem classical3_pair312_321 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    occClassical pat312 σ + occClassical pat321 σ =
      ∑ i : Fin n, (lehmerCodeOf σ i).1 * ((lehmerCodeOf σ i).1 - 1) / 2 := by
  classical
  obtain ⟨_, _, _, _, h312, h321⟩ := occClassical_pat_sum σ
  rw [h312, h321, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  let S := (Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ σ j < σ i
  have hS : S.card = (lehmerCodeOf σ i).1 := rfl
  rw [← hS, ← card_lt_pairs S, Finset.card_filter, Finset.sum_product]
  have h1 : (∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k ∧ σ j < σ k ∧ σ k < σ i then 1 else 0) +
      (∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k ∧ σ k < σ j ∧ σ j < σ i then 1 else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if (i < j ∧ σ j < σ i) ∧ (i < k ∧ σ k < σ i) ∧ j < k then 1 else 0 := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    by_cases h : (i < j ∧ σ j < σ i) ∧ (i < k ∧ σ k < σ i) ∧ j < k
    · rcases h with ⟨⟨hij, hsji⟩, ⟨hik, hski⟩, hjk⟩
      have hne : (σ j).1 ≠ (σ k).1 := fun heq => ne_of_lt hjk (σ.injective (Fin.ext heq))
      simp only [Fin.lt_def] at hsji hski ⊢
      split_ifs <;> omega
    · have ha : ¬ (i < j ∧ j < k ∧ σ j < σ k ∧ σ k < σ i) := fun hh =>
        h ⟨⟨hh.1, lt_trans hh.2.2.1 hh.2.2.2⟩, ⟨lt_trans hh.1 hh.2.1, hh.2.2.2⟩, hh.2.1⟩
      have hb : ¬ (i < j ∧ j < k ∧ σ k < σ j ∧ σ j < σ i) := fun hh =>
        h ⟨⟨hh.1, hh.2.2.2⟩, ⟨lt_trans hh.1 hh.2.1, lt_trans hh.2.2.1 hh.2.2.2⟩, hh.2.1⟩
      rw [if_neg ha, if_neg hb, if_neg h]
  rw [h1]
  have h2 : (∑ j ∈ S, ∑ k ∈ S, if j < k then (1 : ℕ) else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if (i < j ∧ σ j < σ i) ∧ (i < k ∧ σ k < σ i) ∧ j < k then 1 else 0 := by
    simp only [S, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : i < j ∧ σ j < σ i
    · rw [if_pos hj]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : i < k ∧ σ k < σ i
      · rw [if_pos hk]
        exact if_congr ⟨fun hjk => ⟨hj, hk, hjk⟩, fun hh => hh.2.2⟩ rfl rfl
      · rw [if_neg hk]
        exact (if_neg fun hh => hk hh.2.1).symm
    · rw [if_neg hj]
      symm; apply Finset.sum_eq_zero; intro k _
      exact if_neg fun hh => hj hh.1
  exact h2.symm

/-- Pair sum `[213] + [231]` equals `∑ i, L_i * (n - 1 - i - L_i)`. -/
theorem classical3_pair213_231 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    occClassical pat213 σ + occClassical pat231 σ =
      ∑ i : Fin n, (lehmerCodeOf σ i).1 * (n - 1 - i.1 - (lehmerCodeOf σ i).1) := by
  classical
  obtain ⟨_, _, h213, h231, _, _⟩ := occClassical_pat_sum σ
  rw [h213, h231, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  let SL := (Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ σ j < σ i
  let SR := (Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ σ i < σ j
  have hSL : SL.card = (lehmerCodeOf σ i).1 := rfl
  have hSR : SR.card = n - 1 - i.1 - (lehmerCodeOf σ i).1 := card_right_gt σ i
  rw [← hSR, ← hSL, ← Finset.card_product]
  have hbij : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
        (i < p.1 ∧ p.1 < p.2 ∧ σ p.1 < σ i ∧ σ i < σ p.2) ∨
        (i < p.1 ∧ p.1 < p.2 ∧ σ p.2 < σ i ∧ σ i < σ p.1)).card = (SL ×ˢ SR).card := by
    apply Finset.card_bij (fun (p : Fin n × Fin n) _ => if σ p.1 < σ i then (p.1, p.2) else (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, SL, SR] at hp ⊢
      rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · rw [if_pos h3]; exact ⟨⟨h1, h3⟩, ⟨lt_trans h1 h2, h4⟩⟩
      · rw [if_neg (lt_asymm h4)]; exact ⟨⟨lt_trans h1 h2, h3⟩, ⟨h1, h4⟩⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_cases ha1 : σ a.1 < σ i <;> by_cases hb1 : σ b.1 < σ i
      · rw [if_pos ha1, if_pos hb1] at hab
        exact Prod.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)
      · rw [if_pos ha1, if_neg hb1] at hab
        have h1 : a.1 = b.2 := congrArg Prod.fst hab
        have h2 : a.2 = b.1 := congrArg Prod.snd hab
        rcases ha with ⟨_, ha12, _, _⟩ | ⟨_, _, _, ha4⟩
        · rcases hb with ⟨_, _, hb3, _⟩ | ⟨_, hb12, _, _⟩
          · exact absurd hb3 hb1
          · exact absurd ha12 (by rw [h1, h2]; exact lt_asymm hb12)
        · exact absurd ha1 (lt_asymm ha4)
      · rw [if_neg ha1, if_pos hb1] at hab
        have h1 : a.2 = b.1 := congrArg Prod.fst hab
        have h2 : a.1 = b.2 := congrArg Prod.snd hab
        rcases hb with ⟨_, hb12, _, _⟩ | ⟨_, _, _, hb4⟩
        · rcases ha with ⟨_, _, ha3, _⟩ | ⟨_, ha12, _, _⟩
          · exact absurd ha3 ha1
          · exact absurd ha12 (by rw [h1, h2]; exact lt_asymm hb12)
        · exact absurd hb1 (lt_asymm hb4)
      · rw [if_neg ha1, if_neg hb1] at hab
        exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, SL, SR] at hq
      rcases hq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have hne : q.1 ≠ q.2 := fun heq => lt_asymm h2 (by rw [heq]; exact h4)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨(q.1, q.2), ?_, if_pos h2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨h1, hlt, h2, h4⟩
      · refine ⟨(q.2, q.1), ?_, if_neg (lt_asymm h4)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨h3, hlt, h2, h4⟩
  rw [← hbij, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  exact ite_add_ite_or _ _ (fun hh => lt_asymm hh.1.2.2.1 hh.2.2.2.2)

/-! ### Homomesy of the four invariants and sufficiency -/

theorem digit_sum_homomesic {n : ℕ} (g : ℕ → ℕ → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ j : Fin n, g j.1 (lehmerCodeOf σ j).1) := by
  apply isHomomesicZ_sum
  intro j _
  exact isHomomesicZ_digit_fn j (g j.1)

theorem inv_homomesic {n : ℕ} :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ j : Fin n, ((lehmerCodeOf σ j).1 : ℤ)) :=
  digit_sum_homomesic (fun _ l => (l : ℤ))

theorem pair123_132_homomesic {n : ℕ} :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      (occClassical pat123 σ : ℤ) + (occClassical pat132 σ : ℤ)) := by
  refine isHomomesicZ_congr (fun σ => ?_) (digit_sum_homomesic
    (fun i l => (((n - 1 - i - l) * (n - 1 - i - l - 1) / 2 : ℕ) : ℤ)))
  rw [← Nat.cast_add, classical3_pair123_132 σ, Nat.cast_sum]

theorem pair312_321_homomesic {n : ℕ} :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      (occClassical pat312 σ : ℤ) + (occClassical pat321 σ : ℤ)) := by
  refine isHomomesicZ_congr (fun σ => ?_) (digit_sum_homomesic
    (fun _ l => ((l * (l - 1) / 2 : ℕ) : ℤ)))
  rw [← Nat.cast_add, classical3_pair312_321 σ, Nat.cast_sum]

theorem pair213_231_homomesic {n : ℕ} :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      (occClassical pat213 σ : ℤ) + (occClassical pat231 σ : ℤ)) := by
  refine isHomomesicZ_congr (fun σ => ?_) (digit_sum_homomesic
    (fun i l => ((l * (n - 1 - i - l) : ℕ) : ℤ)))
  rw [← Nat.cast_add, classical3_pair213_231 σ, Nat.cast_sum]

theorem fourth_homomesic {n : ℕ} :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      (occClassical pat132 σ : ℤ) + (occClassical pat231 σ : ℤ) +
        (occClassical pat321 σ : ℤ)) := by
  refine isHomomesicZ_congr (fun σ => ?_) (digit_sum_homomesic
    (fun j l => ((j * l : ℕ) : ℤ)))
  rw [← Nat.cast_add, ← Nat.cast_add, classical3_fourth_invariant σ, Nat.cast_sum]

/-- Sufficiency in `classical3_linear_homomesic_iff`: any `α` satisfying
`α 0 - α 1 = α 2 - α 3 = α 4 - α 5` is a linear combination of the three pair
sums and the fourth invariant, hence homomesic. -/
theorem classical3_linear_homomesic_of {n : ℕ} (α : Fin 6 → ℤ)
    (h01 : α 0 - α 1 = α 2 - α 3) (h23 : α 2 - α 3 = α 4 - α 5) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) := by
  have hcomb : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      α 0 * ((occClassical pat123 σ : ℤ) + (occClassical pat132 σ : ℤ)) +
      α 2 * ((occClassical pat213 σ : ℤ) + (occClassical pat231 σ : ℤ)) +
      α 4 * ((occClassical pat312 σ : ℤ) + (occClassical pat321 σ : ℤ)) -
      (α 4 - α 5) * ((occClassical pat132 σ : ℤ) + (occClassical pat231 σ : ℤ) +
        (occClassical pat321 σ : ℤ))) :=
    isHomomesicZ_sub
      (isHomomesicZ_add
        (isHomomesicZ_add (isHomomesicZ_smul pair123_132_homomesic (α 0))
          (isHomomesicZ_smul pair213_231_homomesic (α 2)))
        (isHomomesicZ_smul pair312_321_homomesic (α 4)))
      (isHomomesicZ_smul fourth_homomesic (α 4 - α 5))
  refine isHomomesicZ_congr (fun σ => ?_) hcomb
  rw [Fin.sum_univ_six]
  change α 0 * _ + α 2 * _ + α 4 * _ - (α 4 - α 5) * _ =
    α 0 * (occClassical pat123 σ : ℤ) + α 1 * (occClassical pat132 σ : ℤ) +
    α 2 * (occClassical pat213 σ : ℤ) + α 3 * (occClassical pat231 σ : ℤ) +
    α 4 * (occClassical pat312 σ : ℤ) + α 5 * (occClassical pat321 σ : ℤ)
  have e1 : α 1 = α 0 - (α 4 - α 5) := by linarith
  have e3 : α 3 = α 2 - (α 4 - α 5) := by linarith
  rw [e1, e3]
  ring

/-! ### `insertFirst` decomposition and one-step fiber-difference scaling -/

theorem succAbove_lt_succAbove_iff' {n : ℕ} (x : Fin (n + 1)) (a b : Fin n) :
    x.succAbove a < x.succAbove b ↔ a < b := by
  rw [Fin.lt_def, Fin.lt_def, succAbove_val n x a.1 a.2, succAbove_val n x b.1 b.2]
  split_ifs <;> omega

/-- Splitting classical occurrences in `insertFirst x τ` by whether `idx 0 = 0`. -/
theorem occClassical_insertFirst {n : ℕ} (pat : Equiv.Perm (Fin 3))
    (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    occClassical pat (insertFirst x τ) =
      occClassical pat τ + occStartClassical pat (insertFirst x τ) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
      (isOccGen pat (fun _ => false) (insertFirst x τ)))
    (p := fun idx => (idx 0).1 = 0)
  have hstart : ((Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
        (isOccGen pat (fun _ => false) (insertFirst x τ)) |>.filter
        (fun idx => (idx 0).1 = 0)).card = occStartClassical pat (insertFirst x τ) := by
    unfold occStartClassical
    congr 1; ext idx; simp [Finset.mem_filter]
  have htail : ((Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
        (isOccGen pat (fun _ => false) (insertFirst x τ)) |>.filter
        (fun idx => ¬ (idx 0).1 = 0)).card = occClassical pat τ := by
    unfold occClassical occGen
    apply Finset.card_bij (fun idx hidx k =>
      (idx k).pred (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        intro hzero
        have hle : (idx 0).1 ≤ (idx k).1 := hidx.1.1.monotone (Fin.zero_le k)
        have hv : (idx k).1 = 0 := congrArg Fin.val hzero
        exact hidx.2 (by omega)))
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOccGen] at hidx ⊢
      refine ⟨?_, fun _ hj => Bool.noConfusion hj, ?_⟩
      · intro a b hab
        have hlt := hidx.1.1 hab
        rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]
        have ha0 : 0 < (idx a).1 := by
          have hle : (idx 0).1 ≤ (idx a).1 := hidx.1.1.monotone (Fin.zero_le a)
          have : (idx 0).1 ≠ 0 := hidx.2
          omega
        omega
      · intro a b
        have ha := Fin.succ_pred (idx a) (by
          intro hz
          have hle : (idx 0).1 ≤ (idx a).1 := hidx.1.1.monotone (Fin.zero_le a)
          have hv : (idx a).1 = 0 := congrArg Fin.val hz
          exact hidx.2 (by omega))
        have hb := Fin.succ_pred (idx b) (by
          intro hz
          have hle : (idx 0).1 ≤ (idx b).1 := hidx.1.1.monotone (Fin.zero_le b)
          have hv : (idx b).1 = 0 := congrArg Fin.val hz
          exact hidx.2 (by omega))
        have hcmp := hidx.1.2.2 a b
        rw [← ha, ← hb, insertFirst_succ, insertFirst_succ, succAbove_lt_succAbove_iff'] at hcmp
        exact hcmp
    · intro idx₁ h1 idx₂ h2 heq
      funext k
      have hk := congrFun heq k
      have h1k : idx₁ k ≠ 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
        intro hz
        have hle : (idx₁ 0).1 ≤ (idx₁ k).1 := h1.1.1.monotone (Fin.zero_le k)
        have hv : (idx₁ k).1 = 0 := congrArg Fin.val hz
        exact h1.2 (by omega)
      have h2k : idx₂ k ≠ 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
        intro hz
        have hle : (idx₂ 0).1 ≤ (idx₂ k).1 := h2.1.1.monotone (Fin.zero_le k)
        have hv : (idx₂ k).1 = 0 := congrArg Fin.val hz
        exact h2.2 (by omega)
      rw [← Fin.succ_pred (idx₁ k) h1k, ← Fin.succ_pred (idx₂ k) h2k, hk]
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOccGen] at hidx
      refine ⟨fun k => (idx k).succ, ?_, by funext k; exact Fin.pred_succ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOccGen]
      refine ⟨⟨fun a b hab => Fin.succ_lt_succ_iff.mpr (hidx.1 hab),
        fun _ hj => Bool.noConfusion hj, fun a b => ?_⟩, by simp⟩
      rw [insertFirst_succ, insertFirst_succ, succAbove_lt_succAbove_iff']
      exact hidx.2.2 a b
  have htot : occClassical pat (insertFirst x τ) =
      ((Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
        (isOccGen pat (fun _ => false) (insertFirst x τ))).card := rfl
  rw [hstart, htail] at hsplit
  rw [htot, ← hsplit, Nat.add_comm]

/-- Ordering of `x` against `x.succAbove u`: `x < x.succAbove u ↔ x.1 ≤ u.1`. -/
theorem lt_succAbove_iff {n : ℕ} (x : Fin (n + 1)) (u : Fin n) :
    x < x.succAbove u ↔ x.1 ≤ u.1 := by
  rw [Fin.lt_def, succAbove_val n x u.1 u.2]
  split_ifs <;> omega

theorem succAbove_lt_iff {n : ℕ} (x : Fin (n + 1)) (u : Fin n) :
    x.succAbove u < x ↔ u.1 < x.1 := by
  rw [Fin.lt_def, succAbove_val n x u.1 u.2]
  split_ifs <;> omega

/-- Expressing `occStartClassical (pat3 i) (insertFirst x τ)` as a pair sum over `a < b`. -/
private theorem occStartClassical_insertFirst_eq {n : ℕ} (x : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) (i : Fin 6) :
    occStartClassical (pat3 i) (insertFirst x τ) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
        p.1 < p.2 ∧
        (x < x.succAbove (τ p.1) ↔ (pat3 i) 0 < (pat3 i) 1) ∧
        (x < x.succAbove (τ p.2) ↔ (pat3 i) 0 < (pat3 i) 2) ∧
        (τ p.1 < τ p.2 ↔ (pat3 i) 1 < (pat3 i) 2)).card := by
  classical
  unfold occStartClassical
  refine Finset.card_bij (fun idx hidx =>
    ((idx 1).pred (by
      have h01 : idx 0 < idx 1 := (Finset.mem_filter.mp hidx).2.1.1 (by decide)
      exact Fin.ne_zero_of_lt h01),
     (idx 2).pred (by
      have h02 : idx 0 < idx 2 := (Finset.mem_filter.mp hidx).2.1.1 (by decide)
      exact Fin.ne_zero_of_lt h02))) ?_ ?_ ?_
  · intro idx hidx
    have hidx' := (Finset.mem_filter.mp hidx).2
    obtain ⟨⟨hmono, _, hcmp⟩, h0⟩ := hidx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h0eq : idx 0 = 0 := Fin.ext h0
    have h1ne : idx 1 ≠ 0 := Fin.ne_zero_of_lt (hmono (by decide : (0 : Fin 3) < 1))
    have h2ne : idx 2 ≠ 0 := Fin.ne_zero_of_lt (hmono (by decide : (0 : Fin 3) < 2))
    have h12 : (idx 1).pred h1ne < (idx 2).pred h2ne := by
      have := hmono (by decide : (1 : Fin 3) < 2)
      rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]
      have : 0 < (idx 1).1 := Nat.pos_of_ne_zero (fun h => h1ne (Fin.ext h))
      omega
    have hc01 := hcmp 0 1; have hc02 := hcmp 0 2; have hc12 := hcmp 1 2
    rw [h0eq, ← Fin.succ_pred (idx 1) h1ne, insertFirst_zero, insertFirst_succ] at hc01
    rw [h0eq, ← Fin.succ_pred (idx 2) h2ne, insertFirst_zero, insertFirst_succ] at hc02
    rw [← Fin.succ_pred (idx 1) h1ne, ← Fin.succ_pred (idx 2) h2ne,
      insertFirst_succ, insertFirst_succ, succAbove_lt_succAbove_iff'] at hc12
    exact ⟨h12, hc01, hc02, hc12⟩
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have ha0 : a 0 = 0 := Fin.ext ha'.2
    have hb0 : b 0 = 0 := Fin.ext hb'.2
    have ha1 : a 1 ≠ 0 := Fin.ne_zero_of_lt (ha'.1.1 (by decide : (0 : Fin 3) < 1))
    have ha2 : a 2 ≠ 0 := Fin.ne_zero_of_lt (ha'.1.1 (by decide : (0 : Fin 3) < 2))
    have hb1 : b 1 ≠ 0 := Fin.ne_zero_of_lt (hb'.1.1 (by decide : (0 : Fin 3) < 1))
    have hb2 : b 2 ≠ 0 := Fin.ne_zero_of_lt (hb'.1.1 (by decide : (0 : Fin 3) < 2))
    funext k; fin_cases k
    · exact ha0.trans hb0.symm
    · have e : (a 1).pred ha1 = (b 1).pred hb1 := congrArg Prod.fst hab
      exact (Fin.succ_pred (a 1) ha1).symm.trans
        ((congrArg Fin.succ e).trans (Fin.succ_pred (b 1) hb1))
    · have e : (a 2).pred ha2 = (b 2).pred hb2 := congrArg Prod.snd hab
      exact (Fin.succ_pred (a 2) ha2).symm.trans
        ((congrArg Fin.succ e).trans (Fin.succ_pred (b 2) hb2))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hp12, hc01, hc02, hc12⟩ := hp
    refine ⟨![0, p.1.succ, p.2.succ], Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    have hsymm : ∀ {u v : Fin (n + 1)} {q r : Fin 3},
        u ≠ v → q ≠ r → (u < v ↔ q < r) → (v < u ↔ r < q) := by
      intro u v q r huv hqr h
      constructor <;> intro hlt
      · rcases lt_or_gt_of_ne hqr with h1 | h1
        · exact absurd (h.mpr h1) (not_lt.mpr (le_of_lt hlt))
        · exact h1
      · rcases lt_or_gt_of_ne huv with h1 | h1
        · exact absurd (h.mp h1) (not_lt.mpr (le_of_lt hlt))
        · exact h1
    have hne01 : x ≠ x.succAbove (τ p.1) := (Fin.succAbove_ne x (τ p.1)).symm
    have hne02 : x ≠ x.succAbove (τ p.2) := (Fin.succAbove_ne x (τ p.2)).symm
    have hne12 : x.succAbove (τ p.1) ≠ x.succAbove (τ p.2) := fun h =>
      ne_of_lt hp12 (τ.injective (Fin.succAbove_right_injective h))
    have hp01 : (pat3 i) 0 ≠ (pat3 i) 1 := fun h => by have := (pat3 i).injective h; simp at this
    have hp02 : (pat3 i) 0 ≠ (pat3 i) 2 := fun h => by have := (pat3 i).injective h; simp at this
    have hp12' : (pat3 i) 1 ≠ (pat3 i) 2 := fun h => by have := (pat3 i).injective h; simp at this
    have hc12' : x.succAbove (τ p.1) < x.succAbove (τ p.2) ↔ (pat3 i) 1 < (pat3 i) 2 := by
      rw [succAbove_lt_succAbove_iff']; exact hc12
    have key : ∀ k : Fin 3, insertFirst x τ (![0, p.1.succ, p.2.succ] k) =
        ![x, x.succAbove (τ p.1), x.succAbove (τ p.2)] k := by
      intro k
      fin_cases k
      · exact insertFirst_zero x τ
      · exact insertFirst_succ x τ p.1
      · exact insertFirst_succ x τ p.2
    refine ⟨⟨?_, fun _ hj => Bool.noConfusion hj, ?_⟩, rfl⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
          | exact absurd hab (by decide)
          | exact Fin.succ_pos p.1
          | exact Fin.succ_pos p.2
          | exact Fin.succ_lt_succ_iff.mpr hp12
    · intro a b
      rw [key a, key b]
      fin_cases a <;> fin_cases b
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact hc01
      · exact hc02
      · exact hsymm hne01 hp01 hc01
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact hc12'
      · exact hsymm hne02 hp02 hc02
      · exact hsymm hne12 hp12' hc12'
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)

/-- Elementary interval counts in `Fin (n + 1)` for `u < v < n`. -/
theorem sum_x_le {n : ℕ} (u : Fin n) :
    (∑ x : Fin (n + 1), if x.1 ≤ u.1 then (1 : ℕ) else 0) = u.1 + 1 := by
  have h : ((Finset.univ : Finset (Fin (n + 1))).filter fun x => x.1 ≤ u.1).card = u.1 + 1 := by
    rw [← Finset.card_range (u.1 + 1)]
    apply Finset.card_bij (fun x _ => x.1)
    · intro x hx; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
    · intro a _ b _ heq; exact Fin.ext heq
    · intro m hm
      have hm' : m ≤ u.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
  rw [← Finset.card_filter]; exact h

private theorem sum_x_between {n : ℕ} (u v : Fin n) (huv : u < v) :
    (∑ x : Fin (n + 1), if u.1 < x.1 ∧ x.1 ≤ v.1 then (1 : ℕ) else 0) = v.1 - u.1 := by
  have h : ((Finset.univ : Finset (Fin (n + 1))).filter fun x => u.1 < x.1 ∧ x.1 ≤ v.1).card =
      v.1 - u.1 := by
    rw [← Finset.card_range (v.1 - u.1)]
    apply Finset.card_bij (fun x _ => x.1 - (u.1 + 1))
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    · intro m hm
      have hm' : m < v.1 - u.1 := Finset.mem_range.mp hm
      refine ⟨⟨m + u.1 + 1, by omega⟩, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by change u.1 < m + u.1 + 1; omega, by change m + u.1 + 1 ≤ v.1; omega⟩
  rw [← Finset.card_filter]; exact h

private theorem sum_x_gt {n : ℕ} (v : Fin n) :
    (∑ x : Fin (n + 1), if v.1 < x.1 then (1 : ℕ) else 0) = n - v.1 := by
  have h : ((Finset.univ : Finset (Fin (n + 1))).filter fun x => v.1 < x.1).card = n - v.1 := by
    rw [← Finset.card_range (n - v.1)]
    apply Finset.card_bij (fun x _ => x.1 - (v.1 + 1))
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    · intro m hm
      have hm' : m < n - v.1 := Finset.mem_range.mp hm
      refine ⟨⟨m + v.1 + 1, by omega⟩, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change v.1 < m + v.1 + 1; omega⟩
  rw [← Finset.card_filter]; exact h

/-- Counting values below, between, and above entries of a permutation `τ : S_n`. -/
theorem card_lt_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter fun c => τ c < u).card = u.1 := by
  rw [← Finset.card_range u.1]
  apply Finset.card_bij (fun c _ => (τ c).1)
  · intro c hc; exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
  · intro a _ b _ h; exact τ.injective (Fin.ext h)
  · intro m hm
    have hm' : m < u.1 := Finset.mem_range.mp hm
    refine ⟨τ.symm ⟨m, lt_trans hm' u.2⟩, ?_, by simp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact hm'⟩

private theorem card_between_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) (u v : Fin n) (huv : u < v) :
    ((Finset.univ : Finset (Fin n)).filter fun c => u < τ c ∧ τ c < v).card + 1 = v.1 - u.1 := by
  have h : ((Finset.univ : Finset (Fin n)).filter fun c => u < τ c ∧ τ c < v).card =
      v.1 - u.1 - 1 := by
    rw [← Finset.card_range (v.1 - u.1 - 1)]
    apply Finset.card_bij (fun c _ => (τ c).1 - (u.1 + 1))
    · intro c hc
      have hc' := (Finset.mem_filter.mp hc).2
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact τ.injective (Fin.ext (by omega))
    · intro m hm
      have hm' : m < v.1 - u.1 - 1 := Finset.mem_range.mp hm
      refine ⟨τ.symm ⟨m + u.1 + 1, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply, Fin.lt_def]
      omega
  omega

private theorem card_gt_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter fun c => v < τ c).card + 1 = n - v.1 := by
  have h : ((Finset.univ : Finset (Fin n)).filter fun c => v < τ c).card = n - 1 - v.1 := by
    rw [← Finset.card_range (n - 1 - v.1)]
    apply Finset.card_bij (fun c _ => (τ c).1 - (v.1 + 1))
    · intro c hc
      have hc' := (Finset.mem_filter.mp hc).2
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact τ.injective (Fin.ext (by omega))
    · intro m hm
      have hm' : m < n - 1 - v.1 := Finset.mem_range.mp hm
      refine ⟨τ.symm ⟨m + v.1 + 1, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply, Fin.lt_def]
      omega
  omega

/-- Splitting a triple sum over `a < b` and `c` distinct from `a, b` into the three
relative position orderings `c < a < b`, `a < c < b`, `a < b < c`. -/
private theorem sum_pair_third {n : ℕ} (P : Fin n → Fin n → Fin n → Prop)
    [∀ a b c, Decidable (P a b c)]
    (hdisj : ∀ a b c, P a b c → c ≠ a ∧ c ≠ b) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if a < b ∧ P a b c then (1 : ℕ) else 0) =
    (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if x < y ∧ y < z ∧ P y z x then 1 else 0) +
    (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if x < y ∧ y < z ∧ P x z y then 1 else 0) +
    (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if x < y ∧ y < z ∧ P x y z then 1 else 0) := by
  have h1 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if a < b ∧ P a b c then (1 : ℕ) else 0) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if c < a ∧ a < b ∧ P a b c then 1 else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if a < c ∧ c < b ∧ P a b c then 1 else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if a < b ∧ b < c ∧ P a b c then 1 else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    by_cases h : a < b ∧ P a b c
    · obtain ⟨hab, hp⟩ := h
      obtain ⟨hca, hcb⟩ := hdisj a b c hp
      have hca' : c.1 ≠ a.1 := fun heq => hca (Fin.ext heq)
      have hcb' : c.1 ≠ b.1 := fun heq => hcb (Fin.ext heq)
      simp only [hp, and_true]
      simp only [Fin.lt_def] at hab ⊢
      split_ifs <;> omega
    · have t1 : ¬ (c < a ∧ a < b ∧ P a b c) := fun hh => h ⟨hh.2.1, hh.2.2⟩
      have t2 : ¬ (a < c ∧ c < b ∧ P a b c) := fun hh => h ⟨lt_trans hh.1 hh.2.1, hh.2.2⟩
      have t3 : ¬ (a < b ∧ b < c ∧ P a b c) := fun hh => h ⟨hh.1, hh.2.2⟩
      simp only [h, t2, t3, ↓reduceIte, and_false]
  rw [h1]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
  · apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]

/-- Helper: rewrite `∑ x, occStartClassical (pat3 i) (insertFirst x τ)` as a triple sum
using a simplified predicate `Q x a b`. -/
private theorem sum_x_occStart {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin 6)
    (Q : Fin (n + 1) → Fin n → Fin n → Prop) [∀ x a b, Decidable (Q x a b)]
    (hQ : ∀ x a b, a < b →
      (((x < x.succAbove (τ a) ↔ (pat3 i) 0 < (pat3 i) 1) ∧
        (x < x.succAbove (τ b) ↔ (pat3 i) 0 < (pat3 i) 2) ∧
        (τ a < τ b ↔ (pat3 i) 1 < (pat3 i) 2)) ↔ Q x a b)) :
    (∑ x : Fin (n + 1), occStartClassical (pat3 i) (insertFirst x τ)) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ x : Fin (n + 1), if a < b ∧ Q x a b then 1 else 0 := by
  classical
  have h1 : ∀ x : Fin (n + 1),
      occStartClassical (pat3 i) (insertFirst x τ) =
        ∑ a : Fin n, ∑ b : Fin n, if a < b ∧ Q x a b then 1 else 0 := by
    intro x
    rw [occStartClassical_insertFirst_eq x τ i, Finset.card_filter,
      ← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    by_cases hab : a < b
    · simp only [hab, true_and, hQ x a b hab]
    · simp only [hab, false_and, ↓reduceIte]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]

/-- Trading an inserted-value count for one plus a count over `τ`-values. -/
private theorem pair_step {m k : ℕ} (A B : Prop) [Decidable A] [Decidable B]
    (R : Fin m → Prop) [DecidablePred R] (S : Fin k → Prop) [DecidablePred S]
    (h : B → (∑ x : Fin m, if R x then (1 : ℕ) else 0) =
      ((Finset.univ : Finset (Fin k)).filter S).card + 1) :
    (∑ x : Fin m, if A ∧ B ∧ R x then (1 : ℕ) else 0) =
      (if A ∧ B then 1 else 0) + ∑ c : Fin k, if A ∧ B ∧ S c then 1 else 0 := by
  by_cases hA : A
  · by_cases hB : B
    · simp only [hA, hB, true_and, ↓reduceIte]
      rw [h hB, Finset.card_filter, Nat.add_comm]
    · simp [hB]
  · simp [hA]

private theorem triple_if_congr {n : ℕ} {P Q : Fin n → Fin n → Fin n → Prop}
    [∀ x y z, Decidable (P x y z)] [∀ x y z, Decidable (Q x y z)]
    (h : ∀ x y z, P x y z ↔ Q x y z) :
    (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if P x y z then (1 : ℕ) else 0) =
    (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if Q x y z then (1 : ℕ) else 0) := by
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro z _
  simp only [h x y z]

/-- The six one-step `insertFirst` sums of `occStartClassical`, expressed directly
as `occClassical` plus `asc`/`inv` and one of the three homomesic pair sums. -/
theorem sum_insertFirst_occStartClassical {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    let invN : ℕ := ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.2 < τ p.1).card
    let ascN : ℕ := ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.1 < τ p.2).card
    ((∑ x : Fin (n + 1), occStartClassical pat123 (insertFirst x τ)) =
        occClassical pat123 τ + ascN + (occClassical pat213 τ + occClassical pat231 τ)) ∧
    ((∑ x : Fin (n + 1), occStartClassical pat132 (insertFirst x τ)) =
        occClassical pat132 τ + invN + (occClassical pat312 τ + occClassical pat321 τ)) ∧
    ((∑ x : Fin (n + 1), occStartClassical pat213 (insertFirst x τ)) =
        occClassical pat213 τ + ascN + (occClassical pat123 τ + occClassical pat132 τ)) ∧
    ((∑ x : Fin (n + 1), occStartClassical pat231 (insertFirst x τ)) =
        occClassical pat231 τ + invN + (occClassical pat312 τ + occClassical pat321 τ)) ∧
    ((∑ x : Fin (n + 1), occStartClassical pat312 (insertFirst x τ)) =
        occClassical pat312 τ + ascN + (occClassical pat123 τ + occClassical pat132 τ)) ∧
    ((∑ x : Fin (n + 1), occStartClassical pat321 (insertFirst x τ)) =
        occClassical pat321 τ + invN + (occClassical pat213 τ + occClassical pat231 τ)) := by
  classical
  intro invN ascN
  have hinvN : invN = ∑ a : Fin n, ∑ b : Fin n, if a < b ∧ τ b < τ a then 1 else 0 := by
    dsimp only [invN]; rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hascN : ascN = ∑ a : Fin n, ∑ b : Fin n, if a < b ∧ τ a < τ b then 1 else 0 := by
    dsimp only [ascN]; rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  obtain ⟨h123, h132, h213, h231, h312, h321⟩ := occClassical_pat_sum τ
  have hne : ∀ {a b : Fin n}, a < b → (τ a).1 ≠ (τ b).1 := fun h heq =>
    ne_of_lt h (τ.injective (Fin.ext heq))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- pat123
    have h0 := sum_x_occStart τ 0 (fun x a b => τ a < τ b ∧ x.1 ≤ (τ a).1) (by
      intro x a b hab
      have c01 : (pat3 0) 0 < (pat3 0) 1 := by decide
      have c02 : (pat3 0) 0 < (pat3 0) 2 := by decide
      have c12 : (pat3 0) 1 < (pat3 0) 2 := by decide
      simp only [c01, c02, c12, iff_true, lt_succAbove_iff]
      simp only [Fin.lt_def]
      omega)
    change (∑ x : Fin (n + 1), occStartClassical (pat3 0) (insertFirst x τ)) = _
    rw [h0]
    have hstep : ∀ a b : Fin n,
        (∑ x : Fin (n + 1), if a < b ∧ τ a < τ b ∧ x.1 ≤ (τ a).1 then (1 : ℕ) else 0) =
        (if a < b ∧ τ a < τ b then 1 else 0) +
          ∑ c : Fin n, if a < b ∧ τ a < τ b ∧ τ c < τ a then 1 else 0 := by
      intro a b
      exact pair_step (a < b) (τ a < τ b) (fun x : Fin (n + 1) => x.1 ≤ (τ a).1)
        (fun c : Fin n => τ c < τ a) (fun _ => (sum_x_le (τ a)).trans (by rw [card_lt_perm]))
    simp only [hstep, Finset.sum_add_distrib, ← hascN]
    rw [sum_pair_third (fun a b c => τ a < τ b ∧ τ c < τ a)
      (fun a b c h => by obtain ⟨h1, h2⟩ := h; constructor <;> rintro rfl <;> omega)]
    have t1 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if x < y ∧ y < z ∧ τ y < τ z ∧ τ x < τ y then 1 else 0) =
        occClassical pat123 τ := by
      rw [h123]; exact triple_if_congr fun x y z => by simp only [Fin.lt_def]; omega
    have t2 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if x < y ∧ y < z ∧ τ x < τ z ∧ τ y < τ x then 1 else 0) =
        occClassical pat213 τ := by
      rw [h213]; exact triple_if_congr fun x y z => by simp only [Fin.lt_def]; omega
    have t3 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if x < y ∧ y < z ∧ τ x < τ y ∧ τ z < τ x then 1 else 0) =
        occClassical pat231 τ := by
      rw [h231]; exact triple_if_congr fun x y z => by simp only [Fin.lt_def]; omega
    rw [t1, t2, t3]; omega
  · -- pat132
    have h1 := sum_x_occStart τ 1 (fun x a b => τ b < τ a ∧ x.1 ≤ (τ b).1) (by
      intro x a b hab
      have := hne hab
      have c01 : (pat3 1) 0 < (pat3 1) 1 := by decide
      have c02 : (pat3 1) 0 < (pat3 1) 2 := by decide
      have c12 : ¬ (pat3 1) 1 < (pat3 1) 2 := by decide
      simp only [c01, c02, c12, iff_true, iff_false, lt_succAbove_iff]
      simp only [Fin.lt_def]
      omega)
    change (∑ x : Fin (n + 1), occStartClassical (pat3 1) (insertFirst x τ)) = _
    rw [h1]
    have hstep : ∀ a b : Fin n,
        (∑ x : Fin (n + 1), if a < b ∧ τ b < τ a ∧ x.1 ≤ (τ b).1 then (1 : ℕ) else 0) =
        (if a < b ∧ τ b < τ a then 1 else 0) +
          ∑ c : Fin n, if a < b ∧ τ b < τ a ∧ τ c < τ b then 1 else 0 := by
      intro a b
      exact pair_step (a < b) (τ b < τ a) (fun x : Fin (n + 1) => x.1 ≤ (τ b).1)
        (fun c : Fin n => τ c < τ b) (fun _ => (sum_x_le (τ b)).trans (by rw [card_lt_perm]))
    simp only [hstep, Finset.sum_add_distrib, ← hinvN]
    rw [sum_pair_third (fun a b c => τ b < τ a ∧ τ c < τ b)
      (fun a b c h => by obtain ⟨h1, h2⟩ := h; constructor <;> rintro rfl <;> omega)]
    have t1 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if x < y ∧ y < z ∧ τ z < τ y ∧ τ x < τ z then 1 else 0) =
        occClassical pat132 τ := by
      rw [h132]; exact triple_if_congr fun x y z => by simp only [Fin.lt_def]; omega
    have t2 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if x < y ∧ y < z ∧ τ z < τ x ∧ τ y < τ z then 1 else 0) =
        occClassical pat312 τ := by
      rw [h312]; exact triple_if_congr fun x y z => by simp only [Fin.lt_def]; omega
    have t3 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if x < y ∧ y < z ∧ τ y < τ x ∧ τ z < τ y then 1 else 0) =
        occClassical pat321 τ := by
      rw [h321]; exact triple_if_congr fun x y z => by simp only [Fin.lt_def]; omega
    rw [t1, t2, t3]; omega
  · -- pat213
    have h2 := sum_x_occStart τ 2 (fun x a b => τ a < τ b ∧ (τ a).1 < x.1 ∧ x.1 ≤ (τ b).1) (by
      intro x a b hab
      have c01 : ¬ (pat3 2) 0 < (pat3 2) 1 := by decide
      have c02 : (pat3 2) 0 < (pat3 2) 2 := by decide
      have c12 : (pat3 2) 1 < (pat3 2) 2 := by decide
      simp only [c01, c02, c12, iff_true, iff_false, lt_succAbove_iff]
      simp only [Fin.lt_def]
      omega)
    change (∑ x : Fin (n + 1), occStartClassical (pat3 2) (insertFirst x τ)) = _
    rw [h2]
    have hstep : ∀ a b : Fin n,
        (∑ x : Fin (n + 1), if a < b ∧ τ a < τ b ∧ (τ a).1 < x.1 ∧ x.1 ≤ (τ b).1 then (1 : ℕ) else 0) =
        (if a < b ∧ τ a < τ b then 1 else 0) +
          ∑ c : Fin n, if a < b ∧ τ a < τ b ∧ τ a < τ c ∧ τ c < τ b then 1 else 0 := by
      intro a b
      exact pair_step (a < b) (τ a < τ b) (fun x : Fin (n + 1) => (τ a).1 < x.1 ∧ x.1 ≤ (τ b).1)
        (fun c : Fin n => τ a < τ c ∧ τ c < τ b) (fun h => (sum_x_between _ _ h).trans (card_between_perm τ _ _ h).symm)
    simp only [hstep, Finset.sum_add_distrib, ← hascN]
    rw [sum_pair_third (fun a b c => τ a < τ b ∧ τ a < τ c ∧ τ c < τ b)
      (fun a b c h => by obtain ⟨h1, h2⟩ := h; constructor <;> rintro rfl <;> omega)]
    have t1 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ y < τ z ∧ τ y < τ x ∧ τ x < τ z then 1 else 0) =
        occClassical pat213 τ := by
      rw [h213]; exact triple_if_congr fun x y z => by
        simp only [Fin.lt_def]; omega
    have t2 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ x < τ z ∧ τ x < τ y ∧ τ y < τ z then 1 else 0) =
        occClassical pat123 τ := by
      rw [h123]; exact triple_if_congr fun x y z => by
        simp only [Fin.lt_def]; omega
    have t3 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ x < τ y ∧ τ x < τ z ∧ τ z < τ y then 1 else 0) =
        occClassical pat132 τ := by
      rw [h132]; exact triple_if_congr fun x y z => by
        simp only [Fin.lt_def]; omega
    rw [t1, t2, t3]; omega
  · -- pat231
    have h3 := sum_x_occStart τ 3 (fun x a b => τ b < τ a ∧ (τ b).1 < x.1 ∧ x.1 ≤ (τ a).1) (by
      intro x a b hab
      have := hne hab
      have c01 : (pat3 3) 0 < (pat3 3) 1 := by decide
      have c02 : ¬ (pat3 3) 0 < (pat3 3) 2 := by decide
      have c12 : ¬ (pat3 3) 1 < (pat3 3) 2 := by decide
      simp only [c01, c02, c12, iff_true, iff_false, lt_succAbove_iff]
      simp only [Fin.lt_def]
      omega)
    change (∑ x : Fin (n + 1), occStartClassical (pat3 3) (insertFirst x τ)) = _
    rw [h3]
    have hstep : ∀ a b : Fin n,
        (∑ x : Fin (n + 1), if a < b ∧ τ b < τ a ∧ (τ b).1 < x.1 ∧ x.1 ≤ (τ a).1 then (1 : ℕ) else 0) =
        (if a < b ∧ τ b < τ a then 1 else 0) +
          ∑ c : Fin n, if a < b ∧ τ b < τ a ∧ τ b < τ c ∧ τ c < τ a then 1 else 0 := by
      intro a b
      exact pair_step (a < b) (τ b < τ a) (fun x : Fin (n + 1) => (τ b).1 < x.1 ∧ x.1 ≤ (τ a).1)
        (fun c : Fin n => τ b < τ c ∧ τ c < τ a) (fun h => (sum_x_between _ _ h).trans (card_between_perm τ _ _ h).symm)
    simp only [hstep, Finset.sum_add_distrib, ← hinvN]
    rw [sum_pair_third (fun a b c => τ b < τ a ∧ τ b < τ c ∧ τ c < τ a)
      (fun a b c h => by obtain ⟨h1, h2⟩ := h; constructor <;> rintro rfl <;> omega)]
    have t1 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ z < τ y ∧ τ z < τ x ∧ τ x < τ y then 1 else 0) =
        occClassical pat231 τ := by
      rw [h231]; exact triple_if_congr fun x y z => by
        simp only [Fin.lt_def]; omega
    have t2 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ z < τ x ∧ τ z < τ y ∧ τ y < τ x then 1 else 0) =
        occClassical pat321 τ := by
      rw [h321]; exact triple_if_congr fun x y z => by
        simp only [Fin.lt_def]; omega
    have t3 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ y < τ x ∧ τ y < τ z ∧ τ z < τ x then 1 else 0) =
        occClassical pat312 τ := by
      rw [h312]; exact triple_if_congr fun x y z => by
        simp only [Fin.lt_def]; omega
    rw [t1, t2, t3]; omega
  · -- pat312
    have h4 := sum_x_occStart τ 4 (fun x a b => τ a < τ b ∧ (τ b).1 < x.1) (by
      intro x a b hab
      have c01 : ¬ (pat3 4) 0 < (pat3 4) 1 := by decide
      have c02 : ¬ (pat3 4) 0 < (pat3 4) 2 := by decide
      have c12 : (pat3 4) 1 < (pat3 4) 2 := by decide
      simp only [c01, c02, c12, iff_true, iff_false, lt_succAbove_iff]
      simp only [Fin.lt_def]
      omega)
    change (∑ x : Fin (n + 1), occStartClassical (pat3 4) (insertFirst x τ)) = _
    rw [h4]
    have hstep : ∀ a b : Fin n,
        (∑ x : Fin (n + 1), if a < b ∧ τ a < τ b ∧ (τ b).1 < x.1 then (1 : ℕ) else 0) =
        (if a < b ∧ τ a < τ b then 1 else 0) +
          ∑ c : Fin n, if a < b ∧ τ a < τ b ∧ τ b < τ c then 1 else 0 := by
      intro a b
      exact pair_step (a < b) (τ a < τ b) (fun x : Fin (n + 1) => (τ b).1 < x.1)
        (fun c : Fin n => τ b < τ c) (fun _ => (sum_x_gt (τ b)).trans (card_gt_perm τ (τ b)).symm)
    simp only [hstep, Finset.sum_add_distrib, ← hascN]
    rw [sum_pair_third (fun a b c => τ a < τ b ∧ τ b < τ c)
      (fun a b c h => by obtain ⟨h1, h2⟩ := h; constructor <;> rintro rfl <;> omega)]
    have t1 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ y < τ z ∧ τ z < τ x then 1 else 0) =
        occClassical pat312 τ := by
      rw [h312]
    have t2 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ x < τ z ∧ τ z < τ y then 1 else 0) =
        occClassical pat132 τ := by
      rw [h132]
    have t3 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ x < τ y ∧ τ y < τ z then 1 else 0) =
        occClassical pat123 τ := by
      rw [h123]
    rw [t1, t2, t3]; omega
  · -- pat321
    have h5 := sum_x_occStart τ 5 (fun x a b => τ b < τ a ∧ (τ a).1 < x.1) (by
      intro x a b hab
      have := hne hab
      have c01 : ¬ (pat3 5) 0 < (pat3 5) 1 := by decide
      have c02 : ¬ (pat3 5) 0 < (pat3 5) 2 := by decide
      have c12 : ¬ (pat3 5) 1 < (pat3 5) 2 := by decide
      simp only [c01, c02, c12, iff_true, iff_false, lt_succAbove_iff]
      simp only [Fin.lt_def]
      omega)
    change (∑ x : Fin (n + 1), occStartClassical (pat3 5) (insertFirst x τ)) = _
    rw [h5]
    have hstep : ∀ a b : Fin n,
        (∑ x : Fin (n + 1), if a < b ∧ τ b < τ a ∧ (τ a).1 < x.1 then (1 : ℕ) else 0) =
        (if a < b ∧ τ b < τ a then 1 else 0) +
          ∑ c : Fin n, if a < b ∧ τ b < τ a ∧ τ a < τ c then 1 else 0 := by
      intro a b
      exact pair_step (a < b) (τ b < τ a) (fun x : Fin (n + 1) => (τ a).1 < x.1)
        (fun c : Fin n => τ a < τ c) (fun _ => (sum_x_gt (τ a)).trans (card_gt_perm τ (τ a)).symm)
    simp only [hstep, Finset.sum_add_distrib, ← hinvN]
    rw [sum_pair_third (fun a b c => τ b < τ a ∧ τ a < τ c)
      (fun a b c h => by obtain ⟨h1, h2⟩ := h; constructor <;> rintro rfl <;> omega)]
    have t1 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ z < τ y ∧ τ y < τ x then 1 else 0) =
        occClassical pat321 τ := by
      rw [h321]
    have t2 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ z < τ x ∧ τ x < τ y then 1 else 0) =
        occClassical pat231 τ := by
      rw [h231]
    have t3 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x < y ∧ y < z ∧ τ y < τ x ∧ τ x < τ z then 1 else 0) =
        occClassical pat213 τ := by
      rw [h213]
    rw [t1, t2, t3]; omega

/-- Pair-filter inversion and non-inversion counts are homomesic. -/
private theorem invPair_homomesic {n : ℕ} :
    IsHomomesicZ (fun τ : Equiv.Perm (Fin n) =>
      (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.2 < τ p.1).card : ℤ)) := by
  classical
  refine isHomomesicZ_congr (fun τ => ?_) inv_homomesic
  rw [inv_eq_sum_lehmerCode τ, Finset.card_filter, Nat.cast_sum]
  simpa using (Finset.sum_product' (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
    (fun i j => if i < j ∧ τ j < τ i then (1 : ℤ) else 0)).symm

theorem ascPair_homomesic {n : ℕ} :
    IsHomomesicZ (fun τ : Equiv.Perm (Fin n) =>
      (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.1 < τ p.2).card : ℤ)) := by
  classical
  let C : ℤ := (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card : ℤ)
  refine isHomomesicZ_congr (fun τ => ?_) (isHomomesicZ_sub (isHomomesicZ_const C) invPair_homomesic)
  have hsum : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.1 < τ p.2).card +
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.2 < τ p.1).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : τ p.1 ≠ τ p.2 := fun heq => ne_of_lt h (τ.injective heq)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hlt⟩
    · rw [Finset.disjoint_left]
      intro p h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hsumZ : (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.1 < τ p.2).card : ℤ) +
      (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.2 < τ p.1).card : ℤ) = C := by
    dsimp only [C]; exact_mod_cast hsum
  linarith

/-- Generic one-step fiber-diff scaling: if `∑ x, f (insertFirst x τ) = (n+2) * fₙ τ + g τ`
with `g` homomesic on `S_n`, then the fiber difference scales by `(n + 2)`. -/
theorem fiber_diff_scaling {m n : ℕ} (h : m ≤ n) (f : Equiv.Perm (Fin (n + 1)) → ℤ)
    (fₙ : Equiv.Perm (Fin n) → ℤ) (g : Equiv.Perm (Fin n) → ℤ) (hg : IsHomomesicZ g)
    (hstep : ∀ τ : Equiv.Perm (Fin n),
      (∑ x : Fin (n + 1), f (insertFirst x τ)) = ((n : ℤ) + 2) * fₙ τ + g τ)
    (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₁), f σ) -
      (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₂), f σ) =
    ((n : ℤ) + 2) * ((∑ σ ∈ projPreimage h (orbitFinset τ₁), fₙ σ) -
      (∑ σ ∈ projPreimage h (orbitFinset τ₂), fₙ σ)) := by
  rw [sum_projPreimage_succ h (orbitFinset τ₁) f, sum_projPreimage_succ h (orbitFinset τ₂) f]
  rw [Finset.sum_congr rfl (fun τ _ => hstep τ), Finset.sum_congr rfl (fun τ _ => hstep τ)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h4 := homomesic_preimage_sum_eq h g hg τ₁ τ₂
  linarith [h4]

/-- Generic one-step fiber-diff identification for start statistics. -/
theorem fiber_diff_start {m n : ℕ} (h : m ≤ n) (f : Equiv.Perm (Fin (n + 1)) → ℤ)
    (fₙ : Equiv.Perm (Fin n) → ℤ) (g : Equiv.Perm (Fin n) → ℤ) (hg : IsHomomesicZ g)
    (hstep : ∀ τ : Equiv.Perm (Fin n),
      (∑ x : Fin (n + 1), f (insertFirst x τ)) = fₙ τ + g τ)
    (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₁), f σ) -
      (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₂), f σ) =
    (∑ σ ∈ projPreimage h (orbitFinset τ₁), fₙ σ) -
      (∑ σ ∈ projPreimage h (orbitFinset τ₂), fₙ σ) := by
  rw [sum_projPreimage_succ h (orbitFinset τ₁) f, sum_projPreimage_succ h (orbitFinset τ₂) f]
  rw [Finset.sum_congr rfl (fun τ _ => hstep τ), Finset.sum_congr rfl (fun τ _ => hstep τ)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h4 := homomesic_preimage_sum_eq h g hg τ₁ τ₂
  linarith [h4]

/-- Existence of a homomesic bracket for every pattern's `occStartClassical` x-sum. -/
private theorem exists_homomesic_start_bracket (n : ℕ) (i : Fin 6) :
    ∃ g : Equiv.Perm (Fin n) → ℤ, IsHomomesicZ g ∧
      ∀ τ : Equiv.Perm (Fin n),
        (∑ x : Fin (n + 1), (occStartClassical (pat3 i) (insertFirst x τ) : ℤ)) =
          (occClassical (pat3 i) τ : ℤ) + g τ := by
  classical
  fin_cases i
  · refine ⟨fun τ => (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.1 < τ p.2).card : ℤ) +
        ((occClassical pat213 τ : ℤ) + (occClassical pat231 τ : ℤ)),
      isHomomesicZ_add ascPair_homomesic pair213_231_homomesic, fun τ => ?_⟩
    have h := (sum_insertFirst_occStartClassical τ).1
    change (∑ x : Fin (n + 1), (occStartClassical pat123 (insertFirst x τ) : ℤ)) =
      (occClassical pat123 τ : ℤ) + _
    rw [← Nat.cast_sum, h]; push_cast; ring
  · refine ⟨fun τ => (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.2 < τ p.1).card : ℤ) +
        ((occClassical pat312 τ : ℤ) + (occClassical pat321 τ : ℤ)),
      isHomomesicZ_add invPair_homomesic pair312_321_homomesic, fun τ => ?_⟩
    have h := (sum_insertFirst_occStartClassical τ).2.1
    change (∑ x : Fin (n + 1), (occStartClassical pat132 (insertFirst x τ) : ℤ)) =
      (occClassical pat132 τ : ℤ) + _
    rw [← Nat.cast_sum, h]; push_cast; ring
  · refine ⟨fun τ => (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.1 < τ p.2).card : ℤ) +
        ((occClassical pat123 τ : ℤ) + (occClassical pat132 τ : ℤ)),
      isHomomesicZ_add ascPair_homomesic pair123_132_homomesic, fun τ => ?_⟩
    have h := (sum_insertFirst_occStartClassical τ).2.2.1
    change (∑ x : Fin (n + 1), (occStartClassical pat213 (insertFirst x τ) : ℤ)) =
      (occClassical pat213 τ : ℤ) + _
    rw [← Nat.cast_sum, h]; push_cast; ring
  · refine ⟨fun τ => (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.2 < τ p.1).card : ℤ) +
        ((occClassical pat312 τ : ℤ) + (occClassical pat321 τ : ℤ)),
      isHomomesicZ_add invPair_homomesic pair312_321_homomesic, fun τ => ?_⟩
    have h := (sum_insertFirst_occStartClassical τ).2.2.2.1
    change (∑ x : Fin (n + 1), (occStartClassical pat231 (insertFirst x τ) : ℤ)) =
      (occClassical pat231 τ : ℤ) + _
    rw [← Nat.cast_sum, h]; push_cast; ring
  · refine ⟨fun τ => (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.1 < τ p.2).card : ℤ) +
        ((occClassical pat123 τ : ℤ) + (occClassical pat132 τ : ℤ)),
      isHomomesicZ_add ascPair_homomesic pair123_132_homomesic, fun τ => ?_⟩
    have h := (sum_insertFirst_occStartClassical τ).2.2.2.2.1
    change (∑ x : Fin (n + 1), (occStartClassical pat312 (insertFirst x τ) : ℤ)) =
      (occClassical pat312 τ : ℤ) + _
    rw [← Nat.cast_sum, h]; push_cast; ring
  · refine ⟨fun τ => (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ τ p.2 < τ p.1).card : ℤ) +
        ((occClassical pat213 τ : ℤ) + (occClassical pat231 τ : ℤ)),
      isHomomesicZ_add invPair_homomesic pair213_231_homomesic, fun τ => ?_⟩
    have h := (sum_insertFirst_occStartClassical τ).2.2.2.2.2
    change (∑ x : Fin (n + 1), (occStartClassical pat321 (insertFirst x τ) : ℤ)) =
      (occClassical pat321 τ : ℤ) + _
    rw [← Nat.cast_sum, h]; push_cast; ring

/-- Centered one-step scaling for `occClassical (pat3 i)`. -/
theorem occClassical_fiber_diff_scaling {m n : ℕ} (h : m ≤ n) (i : Fin 6)
    (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₁),
        (occClassical (pat3 i) σ : ℤ)) -
      (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₂),
        (occClassical (pat3 i) σ : ℤ)) =
    ((n : ℤ) + 2) * ((∑ σ ∈ projPreimage h (orbitFinset τ₁),
        (occClassical (pat3 i) σ : ℤ)) -
      (∑ σ ∈ projPreimage h (orbitFinset τ₂),
        (occClassical (pat3 i) σ : ℤ))) := by
  obtain ⟨g, hg, hstep⟩ := exists_homomesic_start_bracket n i
  apply fiber_diff_scaling h _ _ g hg
  intro τ
  have h1 : ∀ x : Fin (n + 1), (occClassical (pat3 i) (insertFirst x τ) : ℤ) =
      (occClassical (pat3 i) τ : ℤ) + (occStartClassical (pat3 i) (insertFirst x τ) : ℤ) :=
    fun x => by exact_mod_cast occClassical_insertFirst (pat3 i) x τ
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hstep τ]
  push_cast; ring

/-- One-step fiber-diff identification for `occStartClassical` (used by `Barred`). -/
theorem occStart_fiber_diff {m n : ℕ} (h : m ≤ n) (i : Fin 6)
    (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₁),
        (occStartClassical (pat3 i) σ : ℤ)) -
      (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₂),
        (occStartClassical (pat3 i) σ : ℤ)) =
    (∑ σ ∈ projPreimage h (orbitFinset τ₁), (occClassical (pat3 i) σ : ℤ)) -
      (∑ σ ∈ projPreimage h (orbitFinset τ₂), (occClassical (pat3 i) σ : ℤ)) := by
  obtain ⟨g, hg, hstep⟩ := exists_homomesic_start_bracket n i
  exact fiber_diff_start h _ _ g hg hstep τ₁ τ₂

/-! ### Computational bridge to `WitnessData.countClassical3` and `S_6` witnesses -/

private theorem countP_range_eq_card {m : ℕ} (q : ℕ → Prop) [DecidablePred q] :
    (List.range m).countP q = ((Finset.range m).filter q).card := by
  rw [Finset.card_filter]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ, List.countP_singleton]
    by_cases hq : q m <;> simp [hq]

theorem sum_range_eq_sum_fin {n : ℕ} (g : ℕ → ℕ) :
    (∑ k ∈ Finset.range n, g k) = ∑ i : Fin n, g i.1 := by
  apply Finset.sum_bij (fun k hk => (⟨k, Finset.mem_range.mp hk⟩ : Fin n))
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Fin.val h
  · intro i _; exact ⟨i.1, Finset.mem_range.mpr i.2, Fin.ext rfl⟩
  · intro _ _; rfl

private theorem bump3_getD {idx : ℕ} (hidx : idx < 6) (v : List ℕ) (hv : v.length = 6)
    (a b c : ℕ) :
    (WitnessData.bump3 v a b c).getD idx 0 =
      v.getD idx 0 + (if WitnessData.patIdx3 a b c = idx then 1 else 0) := by
  by_cases h : WitnessData.patIdx3 a b c = idx
  · rw [if_pos h]
    show (WitnessData.bumpAt v (WitnessData.patIdx3 a b c)).getD idx 0 = _
    rw [h]
    exact bumpAt_getD_self v idx (by omega)
  · rw [if_neg h]
    show (WitnessData.bumpAt v (WitnessData.patIdx3 a b c)).getD idx 0 = _
    rw [bumpAt_getD_ne v _ idx (fun hh => h hh.symm)]
    simp

private theorem countP_cons_ite (q : ℕ → Prop) [DecidablePred q] (x : ℕ) (xs : List ℕ) :
    (x :: xs).countP q = (if q x then 1 else 0) + xs.countP q := by
  rw [List.countP_cons]
  by_cases h : q x <;> simp [h, Nat.add_comm]

private theorem foldl_inner_length (p : List ℕ) (j k : ℕ) :
    ∀ (l : List ℕ) (v : List ℕ), v.length = 6 →
      (l.foldl (fun u ll => if k < ll then
          WitnessData.bump3 u (WitnessData.getAt p j) (WitnessData.getAt p k)
            (WitnessData.getAt p ll) else u) v).length = 6 := by
  intro l
  induction l with
  | nil => intro v hv; exact hv
  | cons x xs ih =>
    intro v hv
    rw [List.foldl_cons]
    exact ih _ (by
      by_cases hx : k < x
      · rw [if_pos hx]; exact bumpAt_length6 v hv _
      · rw [if_neg hx]; exact hv)

private theorem foldl_inner_getD {idx : ℕ} (hidx : idx < 6) (p : List ℕ) (j k : ℕ)
    (l : List ℕ) (v : List ℕ) (hv : v.length = 6) :
    (l.foldl (fun u ll => if k < ll then
        WitnessData.bump3 u (WitnessData.getAt p j) (WitnessData.getAt p k)
          (WitnessData.getAt p ll) else u) v).getD idx 0 =
      v.getD idx 0 + l.countP (fun ll => k < ll ∧
        WitnessData.patIdx3 (WitnessData.getAt p j) (WitnessData.getAt p k)
          (WitnessData.getAt p ll) = idx) := by
  induction l generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases hx : k < x
    · rw [if_pos hx, ih (WitnessData.bump3 v (WitnessData.getAt p j) (WitnessData.getAt p k)
        (WitnessData.getAt p x)) (bumpAt_length6 v hv _), bump3_getD hidx v hv, countP_cons_ite]
      by_cases hpat : WitnessData.patIdx3 (WitnessData.getAt p j) (WitnessData.getAt p k)
          (WitnessData.getAt p x) = idx
      · have hq : k < x ∧ WitnessData.patIdx3 (WitnessData.getAt p j) (WitnessData.getAt p k)
            (WitnessData.getAt p x) = idx := ⟨hx, hpat⟩
        rw [if_pos hpat, if_pos hq]; omega
      · have hq : ¬ (k < x ∧ WitnessData.patIdx3 (WitnessData.getAt p j) (WitnessData.getAt p k)
            (WitnessData.getAt p x) = idx) := fun hh => hpat hh.2
        rw [if_neg hpat, if_neg hq]; omega
    · have hq : ¬ (k < x ∧ WitnessData.patIdx3 (WitnessData.getAt p j) (WitnessData.getAt p k)
          (WitnessData.getAt p x) = idx) := fun hh => hx hh.1
      rw [if_neg hx, ih v hv, countP_cons_ite, if_neg hq, Nat.zero_add]

private theorem foldl_middle_length (p : List ℕ) (j : ℕ) :
    ∀ (l : List ℕ) (v : List ℕ), v.length = 6 →
      (l.foldl (fun w k => if j < k then
        (List.range p.length).foldl (fun u ll => if k < ll then
          WitnessData.bump3 u (WitnessData.getAt p j) (WitnessData.getAt p k)
            (WitnessData.getAt p ll) else u) w else w) v).length = 6 := by
  intro l
  induction l with
  | nil => intro v hv; exact hv
  | cons x xs ih =>
    intro v hv
    rw [List.foldl_cons]
    exact ih _ (by
      by_cases hx : j < x
      · rw [if_pos hx]; exact foldl_inner_length p j x _ v hv
      · rw [if_neg hx]; exact hv)

private theorem foldl_middle_getD {idx : ℕ} (hidx : idx < 6) (p : List ℕ) (j : ℕ)
    (l : List ℕ) (v : List ℕ) (hv : v.length = 6) :
    (l.foldl (fun w k => if j < k then
        (List.range p.length).foldl (fun u ll => if k < ll then
          WitnessData.bump3 u (WitnessData.getAt p j) (WitnessData.getAt p k)
            (WitnessData.getAt p ll) else u) w else w) v).getD idx 0 =
      v.getD idx 0 + (l.map (fun k => if j < k then
        (List.range p.length).countP (fun ll => k < ll ∧
          WitnessData.patIdx3 (WitnessData.getAt p j) (WitnessData.getAt p k)
            (WitnessData.getAt p ll) = idx) else 0)).sum := by
  induction l generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases hx : j < x
    · rw [if_pos hx, ih _ (foldl_inner_length p j x _ v hv),
        foldl_inner_getD hidx p j x (List.range p.length) v hv]
      simp only [List.map_cons, List.sum_cons, if_pos hx]; omega
    · rw [if_neg hx, ih v hv]
      simp only [List.map_cons, List.sum_cons, if_neg hx, Nat.zero_add]

private theorem foldl_outer_getD {idx : ℕ} (hidx : idx < 6) (p : List ℕ)
    (l : List ℕ) (v : List ℕ) (hv : v.length = 6) :
    (l.foldl (fun v j =>
        (List.range p.length).foldl (fun w k => if j < k then
          (List.range p.length).foldl (fun u ll => if k < ll then
            WitnessData.bump3 u (WitnessData.getAt p j) (WitnessData.getAt p k)
              (WitnessData.getAt p ll) else u) w else w) v) v).getD idx 0 =
      v.getD idx 0 + (l.map (fun j =>
        ((List.range p.length).map (fun k => if j < k then
          (List.range p.length).countP (fun ll => k < ll ∧
            WitnessData.patIdx3 (WitnessData.getAt p j) (WitnessData.getAt p k)
              (WitnessData.getAt p ll) = idx) else 0)).sum)).sum := by
  induction l generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    rw [ih _ (foldl_middle_length p x _ v hv),
      foldl_middle_getD hidx p x (List.range p.length) v hv]
    simp only [List.map_cons, List.sum_cons]; omega

theorem patIdx3_eq_iff {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i : Fin 6) :
    (WitnessData.patIdx3 a b c = i.1 ↔
      (a < b ↔ (pat3 i) 0 < (pat3 i) 1) ∧ (a < c ↔ (pat3 i) 0 < (pat3 i) 2) ∧
        (b < c ↔ (pat3 i) 1 < (pat3 i) 2)) := by
  constructor
  · intro h
    fin_cases i <;>
      (try rw [eq_true (by decide : (pat3 _) 0 < (pat3 _) 1), iff_true]) <;>
      (try rw [eq_false (by decide : ¬ (pat3 _) 0 < (pat3 _) 1), iff_false]) <;>
      (try rw [eq_true (by decide : (pat3 _) 0 < (pat3 _) 2), iff_true]) <;>
      (try rw [eq_false (by decide : ¬ (pat3 _) 0 < (pat3 _) 2), iff_false]) <;>
      (try rw [eq_true (by decide : (pat3 _) 1 < (pat3 _) 2), iff_true]) <;>
      (try rw [eq_false (by decide : ¬ (pat3 _) 1 < (pat3 _) 2), iff_false]) <;>
      simp only [WitnessData.patIdx3] at h <;> split_ifs at h <;> omega
  · rintro ⟨h01, h02, h12⟩
    exact patIdx3_pat3 i a b c (by simp [hab, hac, hbc]) h01 h02 h12

/-- The `i`-th entry of `WitnessData.countClassical3 (permList σ)` equals
`occClassical (pat3 i) σ`. -/
theorem countClassical3_getD_eq_occClassical {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin 6) :
    (WitnessData.countClassical3 (permList σ)).getD i.1 0 =
      occClassical (pat3 i) σ := by
  classical
  have hlen : (permList σ).length = n := permList_length σ
  have hzero : ([0, 0, 0, 0, 0, 0] : List ℕ).getD i.1 0 = 0 := by
    fin_cases i <;> rfl
  have hfold := foldl_outer_getD i.2 (permList σ) (List.range (permList σ).length)
    [0, 0, 0, 0, 0, 0] rfl
  rw [hzero, Nat.zero_add] at hfold
  change ((List.range (permList σ).length).foldl _ [0, 0, 0, 0, 0, 0]).getD i.1 0 = _
  rw [hfold, listSum_range_eq_finsetSum, hlen, sum_range_eq_sum_fin]
  rw [occClassical_eq_filter_card σ i, card_triple_eq_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [listSum_range_eq_finsetSum, sum_range_eq_sum_fin]
  apply Finset.sum_congr rfl; intro b _
  have hinner : (if a.1 < b.1 then
      (List.range n).countP (fun ll => b.1 < ll ∧
        WitnessData.patIdx3 (WitnessData.getAt (permList σ) a.1)
          (WitnessData.getAt (permList σ) b.1) (WitnessData.getAt (permList σ) ll) = i.1)
      else 0) =
      ∑ c : Fin n, if a < b ∧ b < c ∧
        (σ a < σ b ↔ (pat3 i) 0 < (pat3 i) 1) ∧
        (σ a < σ c ↔ (pat3 i) 0 < (pat3 i) 2) ∧
        (σ b < σ c ↔ (pat3 i) 1 < (pat3 i) 2) then 1 else 0 := by
    rw [countP_range_eq_card, Finset.card_filter, sum_range_eq_sum_fin]
    by_cases hab : a < b
    · have hab' : a.1 < b.1 := hab
      rw [if_pos hab']
      apply Finset.sum_congr rfl; intro c _
      rw [getAt_permList σ a.1 a.2, getAt_permList σ b.1 b.2, getAt_permList σ c.1 c.2]
      by_cases hbc : b < c
      · have hbc' : b.1 < c.1 := hbc
        have hd1 : (σ a).1 ≠ (σ b).1 := fun h => ne_of_lt hab (σ.injective (Fin.ext h))
        have hd2 : (σ a).1 ≠ (σ c).1 := fun h => ne_of_lt (lt_trans hab hbc) (σ.injective (Fin.ext h))
        have hd3 : (σ b).1 ≠ (σ c).1 := fun h => ne_of_lt hbc (σ.injective (Fin.ext h))
        have hiff := patIdx3_eq_iff hd1 hd2 hd3 i
        exact if_congr ⟨fun h => ⟨hab, hbc, hiff.mp h.2⟩,
          fun h => ⟨hbc', hiff.mpr h.2.2⟩⟩ rfl rfl
      · have hbc' : ¬ b.1 < c.1 := hbc
        exact if_congr ⟨fun h => absurd h.1 hbc', fun h => absurd h.2.1 hbc⟩ rfl rfl
    · have hab' : ¬ a.1 < b.1 := hab
      rw [if_neg hab']
      symm; apply Finset.sum_eq_zero; intro c _
      simp only [hab, false_and, ↓reduceIte]
  exact hinner

/-- `orbitPeriod 6 = 60`, by computation. -/
theorem orbitPeriod_six : orbitPeriod 6 = 60 := by decide

/-- The three `S_6` witness codes. -/
def code6_0 : LehmerCode 6 := fun _ => ⟨0, by omega⟩

def code6_1 : LehmerCode 6 :=
  fun j => ⟨if j.1 = 4 then 1 else 0, by have := j.2; split_ifs <;> omega⟩

def code6_2 : LehmerCode 6 :=
  fun j => ⟨if j.1 = 3 then 1 else 0, by have := j.2; split_ifs <;> omega⟩

theorem codeList_code6_0 : codeList code6_0 = [0, 0, 0, 0, 0, 0] := by decide
theorem codeList_code6_1 : codeList code6_1 = [0, 0, 0, 0, 1, 0] := by decide
theorem codeList_code6_2 : codeList code6_2 = [0, 0, 0, 1, 0, 0] := by decide

/-- Orbit sum of `occClassical (pat3 i)` over an `S_6` orbit. -/
theorem orbit6_sum (ck : LehmerCode 6) (i : Fin 6) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm ck), (occClassical (pat3 i) σ : ℤ)) =
      (((WitnessData.sumOverOrbit WitnessData.countClassical3
        (WitnessData.orbitPerms 6 60 (codeList ck))).getD i.1 0 : ℕ) : ℤ) := by
  rw [sum_orbitFinset_eq_sum_range, orbitPeriod_six]
  have h1 : (∑ j ∈ Finset.range 60,
        (occClassical (pat3 i) ((lehmerRot ^ j) ((lehmerEquiv 6).symm ck)) : ℤ)) =
      ∑ j ∈ Finset.range 60,
        ((WitnessData.countClassical3
          (permList ((lehmerRot ^ j) ((lehmerEquiv 6).symm ck)))).getD i.1 0 : ℤ) := by
    apply Finset.sum_congr rfl; intro j _
    rw [countClassical3_getD_eq_occClassical]
  rw [h1, ← Nat.cast_sum]
  exact congrArg Nat.cast (getD_sumOverOrbit WitnessData.countClassical3 ck 60 i.1
    (fun j _ => countClassical3_length _)).symm

theorem orbit6_O0 (i : Fin 6) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm code6_0),
      (occClassical (pat3 i) σ : ℤ)) =
      (([223, 177, 200, 200, 177, 223].getD i.1 0 : ℕ) : ℤ) := by
  rw [orbit6_sum, codeList_code6_0]
  have h : WitnessData.orbitPerms 6 60 [0, 0, 0, 0, 0, 0] = WitnessData.orb6c0 := rfl
  rw [h, WitnessData.classical3_O0]

theorem orbit6_O1 (i : Fin 6) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm code6_1),
      (occClassical (pat3 i) σ : ℤ)) =
      (([204, 196, 200, 200, 196, 204].getD i.1 0 : ℕ) : ℤ) := by
  rw [orbit6_sum, codeList_code6_1]
  have h : WitnessData.orbitPerms 6 60 [0, 0, 0, 0, 1, 0] = WitnessData.orb6c1 := rfl
  rw [h, WitnessData.classical3_O1]

theorem orbit6_O2 (i : Fin 6) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm code6_2),
      (occClassical (pat3 i) σ : ℤ)) =
      (([215, 185, 189, 211, 196, 204].getD i.1 0 : ℕ) : ℤ) := by
  rw [orbit6_sum, codeList_code6_2]
  have h : WitnessData.orbitPerms 6 60 [0, 0, 0, 1, 0, 0] = WitnessData.orb6c2 := rfl
  rw [h, WitnessData.classical3_O2]

/-- Weighted one-step fiber-diff scaling for `∑ i, α i * occClassical (pat3 i)`. -/
theorem weighted_fiber_diff_scaling {m n : ℕ} (h : m ≤ n) (α : Fin 6 → ℤ)
    (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₁),
        ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) -
      (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₂),
        ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) =
    ((n : ℤ) + 2) * ((∑ σ ∈ projPreimage h (orbitFinset τ₁),
        ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) -
      (∑ σ ∈ projPreimage h (orbitFinset τ₂),
        ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ))) := by
  have hswap : ∀ {k : ℕ} (h' : m ≤ k) (S : Finset (Equiv.Perm (Fin m))),
      (∑ σ ∈ projPreimage h' S, ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) =
        ∑ i : Fin 6, α i * (∑ σ ∈ projPreimage h' S, (occClassical (pat3 i) σ : ℤ)) := by
    intro k h' S
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
  rw [hswap (Nat.le_succ_of_le h), hswap (Nat.le_succ_of_le h), hswap h, hswap h,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [← mul_sub, ← mul_sub, occClassical_fiber_diff_scaling h i τ₁ τ₂]
  ring

/-- Iterated weighted fiber-diff scaling from level `6` to level `N`. -/
theorem weighted_fiber_diff_eq_prod {N : ℕ} (hN : 6 ≤ N) (α : Fin 6 → ℤ)
    (τ₁ τ₂ : Equiv.Perm (Fin 6)) :
    (∑ σ ∈ projPreimage hN (orbitFinset τ₁),
        ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) -
      (∑ σ ∈ projPreimage hN (orbitFinset τ₂),
        ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) =
    (∏ k ∈ Finset.Ico 6 N, ((k : ℤ) + 2)) *
      ((∑ σ ∈ orbitFinset τ₁, ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) -
        (∑ σ ∈ orbitFinset τ₂, ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ))) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [projPreimage_refl, Finset.Ico_self, Finset.prod_empty, one_mul]
  | succ N hN ih =>
    rw [weighted_fiber_diff_scaling hN α τ₁ τ₂, ih, Finset.prod_Ico_succ_top hN]
    ring

theorem weighted_orbit6_O0 (α : Fin 6 → ℤ) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm code6_0),
      ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) =
      α 0 * 223 + α 1 * 177 + α 2 * 200 + α 3 * 200 + α 4 * 177 + α 5 * 223 := by
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin 6, (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm code6_0),
      α i * (occClassical (pat3 i) σ : ℤ)) =
      α i * (([223, 177, 200, 200, 177, 223].getD i.1 0 : ℕ) : ℤ) :=
    fun i => by rw [← Finset.mul_sum, orbit6_O0 i]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Fin.sum_univ_six]
  norm_num

theorem weighted_orbit6_O1 (α : Fin 6 → ℤ) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm code6_1),
      ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) =
      α 0 * 204 + α 1 * 196 + α 2 * 200 + α 3 * 200 + α 4 * 196 + α 5 * 204 := by
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin 6, (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm code6_1),
      α i * (occClassical (pat3 i) σ : ℤ)) =
      α i * (([204, 196, 200, 200, 196, 204].getD i.1 0 : ℕ) : ℤ) :=
    fun i => by rw [← Finset.mul_sum, orbit6_O1 i]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Fin.sum_univ_six]
  norm_num

theorem weighted_orbit6_O2 (α : Fin 6 → ℤ) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm code6_2),
      ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) =
      α 0 * 215 + α 1 * 185 + α 2 * 189 + α 3 * 211 + α 4 * 196 + α 5 * 204 := by
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin 6, (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm code6_2),
      α i * (occClassical (pat3 i) σ : ℤ)) =
      α i * (([215, 185, 189, 211, 196, 204].getD i.1 0 : ℕ) : ℤ) :=
    fun i => by rw [← Finset.mul_sum, orbit6_O2 i]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Fin.sum_univ_six]
  norm_num

/-- Necessity in `classical3_linear_homomesic_iff`. -/
theorem classical3_linear_conditions_of {n : ℕ} (hn : 6 ≤ n) (α : Fin 6 → ℤ)
    (hf : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ))) :
    α 0 - α 1 = α 2 - α 3 ∧ α 2 - α 3 = α 4 - α 5 := by
  have hdiff : ∀ τ₁ τ₂ : Equiv.Perm (Fin 6),
      (∑ σ ∈ orbitFinset τ₁, ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) =
        (∑ σ ∈ orbitFinset τ₂, ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) := by
    intro τ₁ τ₂
    have hfib := homomesic_preimage_sum_eq hn
      (fun σ : Equiv.Perm (Fin n) => ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) hf τ₁ τ₂
    have hprod := weighted_fiber_diff_eq_prod hn α τ₁ τ₂
    have hne : (∏ k ∈ Finset.Ico 6 n, ((k : ℤ) + 2)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k _
      positivity
    have hzero : ((∑ σ ∈ projPreimage hn (orbitFinset τ₁),
          ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) -
        (∑ σ ∈ projPreimage hn (orbitFinset τ₂),
          ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ))) = 0 := by
      rw [hfib, sub_self]
    rw [hzero] at hprod
    have : ((∑ σ ∈ orbitFinset τ₁, ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) -
        (∑ σ ∈ orbitFinset τ₂, ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ))) = 0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left hne
    linarith [this]
  have e01 := hdiff ((lehmerEquiv 6).symm code6_0) ((lehmerEquiv 6).symm code6_1)
  have e02 := hdiff ((lehmerEquiv 6).symm code6_0) ((lehmerEquiv 6).symm code6_2)
  rw [weighted_orbit6_O0, weighted_orbit6_O1] at e01
  rw [weighted_orbit6_O0, weighted_orbit6_O2] at e02
  constructor <;> linarith [e01, e02]

theorem classical3_linear_homomesic_iff {n : ℕ} (hn : 6 ≤ n) (α : Fin 6 → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) ↔
    (α 0 - α 1 = α 2 - α 3 ∧ α 2 - α 3 = α 4 - α 5) :=
  ⟨classical3_linear_conditions_of hn α, fun ⟨h1, h2⟩ => classical3_linear_homomesic_of α h1 h2⟩

theorem classical3_single_not_homomesic {n : ℕ} (hn : 6 ≤ n)
    (pat : Equiv.Perm (Fin 3)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) := by
  obtain ⟨i, rfl⟩ := pat3_surjective pat
  intro hf
  have hf' : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ j : Fin 6, (if j = i then (1 : ℤ) else 0) * (occClassical (pat3 j) σ : ℤ)) := by
    refine isHomomesicZ_congr (fun σ => ?_) hf
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · simp
  have ⟨h1, h2⟩ := (classical3_linear_homomesic_iff hn
    (fun j => if j = i then (1 : ℤ) else 0)).mp hf'
  fin_cases i <;> simp_all

end LehmerHomomesy
