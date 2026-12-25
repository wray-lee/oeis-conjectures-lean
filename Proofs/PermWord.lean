import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Consecutive avoidance of 2134⋯m and inverse statistics

Conjectures 5.5 and 5.6 of Elizalde, Troyka and Zhuang (arXiv:2209.12436).
-/

open Finset

namespace Stir

variable {n : ℕ}

/-- `π` has an occurrence of the pattern `σ` in consecutive positions. -/
def Occurs {m : ℕ} (σ : Fin m → ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ i, ∃ h : i + m ≤ n, ∀ a b : Fin m,
    σ a < σ b ↔ π ⟨i + a, by omega⟩ < π ⟨i + b, by omega⟩

/-- The pattern `2134⋯m` (with letters `0, …, m - 1`). -/
def pat (m : ℕ) (a : Fin m) : ℕ := if (a : ℕ) = 0 then 1 else if (a : ℕ) = 1 then 0 else a

/-- The number of descents. -/
def des (τ : Equiv.Perm (Fin n)) : ℕ :=
  #{i : Fin n | ∃ h : (i : ℕ) + 1 < n, τ ⟨i + 1, h⟩ < τ i}

/-- The number of peaks (at interior positions). -/
def pk (τ : Equiv.Perm (Fin n)) : ℕ :=
  #{i : Fin n | ∃ h : (i : ℕ) + 2 < n, τ i < τ ⟨i + 1, by omega⟩ ∧ τ ⟨i + 2, h⟩ < τ ⟨i + 1, by omega⟩}

/-- A permutation is determined by the comparisons of its values. -/
lemma perm_ext {π ρ : Equiv.Perm (Fin n)} (h : ∀ p q, p < q → (π p < π q ↔ ρ p < ρ q)) : π = ρ := by
  have h' : ∀ p q, π p < π q → ρ p < ρ q := by
    intro p q hpq
    rcases lt_trichotomy p q with h1 | h1 | h1
    · exact (h p q h1).1 hpq
    · subst h1; exact absurd hpq (lt_irrefl _)
    · have h2 : ¬ ρ q < ρ p := fun h3 => absurd ((h q p h1).2 h3) (not_lt.2 hpq.le)
      exact lt_of_le_of_ne (not_lt.1 h2) fun e => h1.ne (ρ.injective e).symm
  have hm : StrictMono (π.symm.trans ρ) := by
    intro a b hab
    exact h' _ _ (by simpa using hab)
  have : ⇑(π.symm.trans ρ) = id := by
    have h1 := (hm.orderIsoOfSurjective _ (π.symm.trans ρ).surjective)
    funext a
    have := congrArg (fun f : Fin n ≃o Fin n => f a) (Subsingleton.elim
      (hm.orderIsoOfSurjective _ (π.symm.trans ρ).surjective) (OrderIso.refl _))
    simpa using this
  ext a
  have := congrFun this (π a)
  simp at this
  rw [this]

/-! ### Counting subsets -/

/-- No element `i` of `s` with `i + l ≤ N` is followed by `l - 1` nonelements. -/
def Av (l N : ℕ) (s : Finset ℕ) : Prop := ∀ i ∈ s, i + l ≤ N → ∃ t, 1 ≤ t ∧ t < l ∧ i + t ∈ s

open Classical in
/-- The number of these subsets of `range N`. -/
noncomputable def cnt (l N : ℕ) : ℕ := #{s ∈ (range N).powerset | Av l N s}

lemma cnt_small {l N : ℕ} (h : N < l) : cnt l N = 2 ^ N := by
  classical
  rw [cnt, filter_true_of_mem, card_powerset, card_range]
  intro s _ i _ h'
  omega

lemma cnt_succ {l N : ℕ} (hl : 2 ≤ l) (h : l ≤ N + 1) :
    cnt l (N + 1) + cnt l (N + 1 - l) = 2 * cnt l N := by
  classical
  have hN : N ∉ range N := by simp
  have e1 : cnt l (N + 1) = #{s ∈ (range N).powerset | Av l (N + 1) s} +
      #{s ∈ (range N).powerset | Av l (N + 1) (insert N s)} := by
    rw [cnt, range_add_one, powerset_insert, filter_union, card_union_of_disjoint, filter_image,
      card_image_of_injOn]
    · intro s hs s' hs' e
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hs hs'
      have h1 : N ∉ s := fun h => hN (hs.1 h)
      have h2 : N ∉ s' := fun h => hN (hs'.1 h)
      rw [← erase_insert h1, ← erase_insert h2]
      exact congrArg (fun u => erase u N) e
    · rw [disjoint_left]
      intro s hs hs'
      simp only [mem_filter, mem_powerset, mem_image] at hs hs'
      obtain ⟨⟨u, -, rfl⟩, -⟩ := hs'
      exact hN (hs.1 (mem_insert_self _ _))
  have e2 : #{s ∈ (range N).powerset | Av l (N + 1) (insert N s)} = cnt l N := by
    rw [cnt]
    congr 1
    ext s
    simp only [mem_filter, mem_powerset, and_congr_right_iff]
    intro hs
    constructor
    · intro h' i hi h1
      obtain ⟨t, h2, h3, h4⟩ := h' i (mem_insert_of_mem hi) (by omega)
      rcases mem_insert.1 h4 with h5 | h5
      · omega
      · exact ⟨t, h2, h3, h5⟩
    · intro h' i hi h1
      rcases mem_insert.1 hi with rfl | hi
      · omega
      · rcases Nat.lt_or_ge N (i + l) with h2 | h2
        · exact ⟨l - 1, by omega, by omega, mem_insert.2 (Or.inl (by omega))⟩
        · obtain ⟨t, h3, h4, h5⟩ := h' i hi h2
          exact ⟨t, h3, h4, mem_insert_of_mem h5⟩
  have e3 : #{s ∈ (range N).powerset | Av l (N + 1) s} + cnt l (N + 1 - l) = cnt l N := by
    set i₀ := N + 1 - l with hi₀
    have hi : i₀ ∉ range i₀ := by simp
    have e4 : cnt l i₀ = #{s ∈ (range N).powerset | Av l N s ∧ ¬ Av l (N + 1) s} := by
      rw [cnt]
      refine card_bij (fun s _ => insert i₀ s) ?_ ?_ ?_
      · intro s hs
        simp only [mem_filter, mem_powerset] at hs ⊢
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · simp; omega
          · have := mem_range.1 (hs.1 hx); simp; omega
        · intro i hi' h1
          rcases mem_insert.1 hi' with rfl | hi'
          · omega
          · have h2 := mem_range.1 (hs.1 hi')
            by_cases h3 : i + l ≤ i₀
            · obtain ⟨t, h4, h5, h6⟩ := hs.2 i hi' h3
              exact ⟨t, h4, h5, mem_insert_of_mem h6⟩
            · exact ⟨i₀ - i, by omega, by omega, mem_insert.2 (Or.inl (by omega))⟩
        · intro h1
          obtain ⟨t, h4, h5, h6⟩ := h1 i₀ (mem_insert_self _ _) (by omega)
          rcases mem_insert.1 h6 with h7 | h7
          · omega
          · have := mem_range.1 (hs.1 h7); omega
      · intro s hs s' hs' e
        simp only [mem_filter, mem_powerset] at hs hs'
        have h1 : i₀ ∉ s := fun h => hi (hs.1 h)
        have h2 : i₀ ∉ s' := fun h => hi (hs'.1 h)
        rw [← erase_insert h1, ← erase_insert h2]
        exact congrArg (fun u => erase u i₀) e
      · intro s hs
        simp only [mem_filter, mem_powerset] at hs
        obtain ⟨h1, h2, h3⟩ := hs
        simp only [Av, not_forall, not_exists] at h3
        obtain ⟨i, h4, h5, h6⟩ := h3
        have h7 : i = i₀ := by
          by_contra h7
          obtain ⟨t, h8, h9, h10⟩ := h2 i h4 (by omega)
          exact h6 t ⟨h8, h9, h10⟩
        subst h7
        refine ⟨s.erase i₀, ?_, insert_erase h4⟩
        simp only [mem_filter, mem_powerset]
        constructor
        · intro x hx
          rw [mem_erase] at hx
          rw [mem_range]
          by_contra h8
          have h9 := mem_range.1 (h1 hx.2)
          exact h6 (x - i₀) ⟨by omega, by omega, by rw [Nat.add_sub_cancel' (by omega)]; exact hx.2⟩
        · intro i hi' h8
          rw [mem_erase] at hi'
          obtain ⟨t, h9, h10, h11⟩ := h2 i hi'.2 (by omega)
          exact ⟨t, h9, h10, mem_erase.2 ⟨by omega, h11⟩⟩
    have e5 : #{s ∈ (range N).powerset | Av l (N + 1) s} =
        #{s ∈ (range N).powerset | Av l N s ∧ Av l (N + 1) s} := by
      congr 1
      ext s
      simp only [mem_filter, mem_powerset, and_congr_right_iff]
      exact fun _ => ⟨fun h => ⟨fun i hi h1 => h i hi (by omega), h⟩, fun h => h.2⟩
    rw [e4, e5, cnt, ← filter_filter, ← filter_filter, card_filter_add_card_filter_not]
  omega

/-- The terms of the alternating sum. -/
def altTerm (l N j : ℕ) : ℤ := (-1) ^ j * ((N - (l - 1) * j).choose j : ℤ) * 2 ^ (N - l * j)

lemma altTerm_eq_zero {l N j : ℕ} (hl : 1 ≤ l) (h : N < l * j) : altTerm l N j = 0 := by
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h'
    · simp at h
    · exact h'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have h2 : (l + 1) * j = l * j + j := by ring
  rw [altTerm, Nat.choose_eq_zero_of_lt (by rw [Nat.add_sub_cancel]; omega)]
  simp

lemma alt_ext {l N B : ℕ} (hl : 1 ≤ l) (h : N / l ≤ B) :
    ∑ j ∈ range (N / l + 1), altTerm l N j = ∑ j ∈ range (B + 1), altTerm l N j := by
  refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj => altTerm_eq_zero hl ?_
  rw [mem_range, not_lt] at hj
  have := Nat.lt_mul_of_div_lt (Nat.lt_of_succ_le hj) (by omega : 0 < l)
  rwa [mul_comm] at this

lemma altTerm_succ {l M j : ℕ} (hl : 2 ≤ l) (h : l ≤ M + 1) :
    altTerm l (M + 1) (j + 1) = 2 * altTerm l M (j + 1) - altTerm l (M + 1 - l) j := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ l)
  have e1 : (l + 1) * (j + 1) = l * j + j + l + 1 := by ring
  have e2 : l * (j + 1) = l * j + l := by ring
  have e3 : (l + 1) * j = l * j + j := by ring
  rcases Nat.lt_or_ge (M + 1) ((l + 1) * (j + 1)) with h1 | h1
  · rw [altTerm_eq_zero (by omega) h1, altTerm_eq_zero (by omega) (by omega),
      altTerm_eq_zero (by omega) (by omega)]
    ring
  · have h2 : M + 1 - l * (j + 1) = (M - l * (j + 1)) + 1 := by omega
    have h3 : M + 1 - (l + 1) - l * j = M - l * (j + 1) := by omega
    have h4 : M + 1 - (l + 1) - (l + 1) * j = M + 1 - (l + 1) * (j + 1) := by omega
    simp only [altTerm, Nat.add_sub_cancel]
    rw [h2, h3, h4, Nat.choose_succ_succ']
    rcases Nat.lt_or_ge M ((l + 1) * (j + 1)) with h5 | h5
    · rw [Nat.choose_eq_zero_of_lt (by omega : M - l * (j + 1) < j + 1)]
      push_cast
      ring
    · have h6 : M + 1 - (l + 1) * (j + 1) = (M - (l + 1) * (j + 1)) + 1 := by omega
      rw [h6]
      push_cast
      ring

lemma cnt_alt {l : ℕ} (hl : 2 ≤ l) (N : ℕ) :
    (cnt l N : ℤ) = ∑ j ∈ range (N / l + 1), altTerm l N j := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N l with h | h
    · rw [cnt_small h, Nat.div_eq_of_lt h]
      simp [altTerm]
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ N)
      have h1 : (cnt l (M + 1) : ℤ) + cnt l (M + 1 - l) = 2 * cnt l M := by
        exact_mod_cast cnt_succ hl h
      have h0 : altTerm l (M + 1) 0 = 2 * altTerm l M 0 := by simp [altTerm, pow_succ']
      rw [ih M (by omega), ih (M + 1 - l) (by omega),
        alt_ext (N := M + 1 - l) (B := M) (by omega) ((Nat.div_le_self _ _).trans (by omega)),
        alt_ext (N := M) (B := M + 1) (by omega) ((Nat.div_le_self _ _).trans (by omega)),
        sum_range_succ' _ (M + 1)] at h1
      rw [alt_ext (B := M + 1) (by omega) (Nat.div_le_self _ _), sum_range_succ' _ (M + 1), h0]
      simp only [altTerm_succ hl h, sum_sub_distrib, ← mul_sum]
      linear_combination h1

lemma cnt_fib (N : ℕ) : cnt 3 N + 1 = Nat.fib (N + 3) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 3 with h | h
    · rw [cnt_small h]
      interval_cases N <;> rfl
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' h
      have h1 := cnt_succ (l := 3) (N := M + 2) (by omega) (by omega)
      have h2 := ih (M + 2) (by omega)
      have h3 := ih M (by omega)
      have e1 : Nat.fib (M + 6) = Nat.fib (M + 4) + Nat.fib (M + 5) := Nat.fib_add_two
      have e2 : Nat.fib (M + 5) = Nat.fib (M + 3) + Nat.fib (M + 4) := Nat.fib_add_two
      have e3 : M + 2 + 1 - 3 = M := by omega
      rw [e3] at h1
      change cnt 3 (M + 2 + 1) + 1 = Nat.fib (M + 6)
      change cnt 3 (M + 2) + 1 = Nat.fib (M + 5) at h2
      omega

/-! ### Permutations as functions on the natural numbers -/

/-- The values of a permutation, extended by `0`. -/
def tv (τ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ := if h : i < n then τ ⟨i, h⟩ else 0

lemma tv_of_lt (τ : Equiv.Perm (Fin n)) {i : ℕ} (h : i < n) : tv τ i = τ ⟨i, h⟩ := dif_pos h

lemma tv_lt (τ : Equiv.Perm (Fin n)) {i : ℕ} (h : i < n) : tv τ i < n := by
  rw [tv_of_lt τ h]; exact (τ _).2

lemma tv_inv (τ : Equiv.Perm (Fin n)) {i : ℕ} (h : i < n) : tv τ⁻¹ (tv τ i) = i := by
  rw [tv_of_lt τ⁻¹ (tv_lt τ h)]
  have : (⟨tv τ i, tv_lt τ h⟩ : Fin n) = τ ⟨i, h⟩ := Fin.ext (tv_of_lt τ h)
  rw [this]; simp

lemma tv_inv' (τ : Equiv.Perm (Fin n)) {i : ℕ} (h : i < n) : tv τ (tv τ⁻¹ i) = i := by
  simpa using tv_inv τ⁻¹ h

lemma tv_ne (τ : Equiv.Perm (Fin n)) {i j : ℕ} (hi : i < n) (hj : j < n) (h : i ≠ j) :
    tv τ i ≠ tv τ j := by
  intro e
  exact h (by rw [← tv_inv τ hi, e, tv_inv τ hj])

lemma tv_ext {π ρ : Equiv.Perm (Fin n)}
    (h : ∀ p q, p < q → q < n → (tv π p < tv π q ↔ tv ρ p < tv ρ q)) : π = ρ := by
  refine perm_ext fun p q hpq => ?_
  have := h p q hpq q.2
  rwa [tv_of_lt π p.2, tv_of_lt π q.2, tv_of_lt ρ p.2, tv_of_lt ρ q.2] at this

lemma exists_asc (f : ℕ → ℕ) {a b : ℕ} (h : a < b) (hf : f a < f b) :
    ∃ i, a ≤ i ∧ i < b ∧ f i < f (i + 1) := by
  by_contra hc
  push Not at hc
  have : ∀ k, a ≤ k → k ≤ b → f k ≤ f a := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk ih => exact fun hb => (hc k hk (by omega)).trans (ih (by omega))
  exact absurd (this b h.le le_rfl) (not_le.2 hf)

lemma exists_peak (f : ℕ → ℕ) {a b c : ℕ} (hab : a < b) (hbc : b < c) (h1 : f a < f b)
    (h2 : f c < f b) (hne : ∀ i j, i < j → j ≤ c → f i ≠ f j) :
    ∃ i, i + 2 ≤ c ∧ f i < f (i + 1) ∧ f (i + 2) < f (i + 1) := by
  obtain ⟨x, hx, hm⟩ := exists_max_image (Icc a c) f ⟨b, by simp; omega⟩
  have hb := hm b (by simp; omega)
  rw [mem_Icc] at hx
  have hxa : x ≠ a := by rintro rfl; omega
  have hxc : x ≠ c := by rintro rfl; omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ x)
  have h3 := hm i (by simp; omega)
  have h4 := hm (i + 2) (by simp; omega)
  have h5 := hne i (i + 1) (by omega) (by omega)
  have h6 := hne (i + 1) (i + 2) (by omega) (by omega)
  exact ⟨i, by omega, by omega, by omega⟩

/-- Standardization. -/
lemma exists_perm (g : ℕ → ℤ) (hg : ∀ p q, p < q → q < n → g p ≠ g q) :
    ∃ π : Equiv.Perm (Fin n), ∀ p q, p < n → q < n → (tv π p < tv π q ↔ g p < g q) := by
  classical
  have hr : ∀ p : Fin n, #{q : Fin n | g q < g p} < n := by
    intro p
    have : #{q : Fin n | g q < g p} < #(univ : Finset (Fin n)) := by
      refine card_lt_card ⟨subset_univ _, fun h => ?_⟩
      have := h (mem_univ p)
      simp at this
    simpa using this
  let r : Fin n → Fin n := fun p => ⟨_, hr p⟩
  have hm : ∀ p q : Fin n, g p < g q → r p < r q := by
    intro p q h
    change #{x : Fin n | g x < g p} < #{x : Fin n | g x < g q}
    refine card_lt_card ⟨fun x hx => ?_, fun h' => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hx.trans h
    · have := h' (mem_filter.2 ⟨mem_univ p, h⟩)
      simp at this
  have hinj : Function.Injective r := by
    intro p q h
    by_contra hpq
    have h1 : g p ≠ g q := by
      rcases lt_or_gt_of_ne hpq with h2 | h2
      · exact hg _ _ h2 q.2
      · exact (hg _ _ h2 p.2).symm
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · exact absurd h (hm _ _ h2).ne
    · exact absurd h (hm _ _ h2).ne'
  refine ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.1 hinj), fun p q hp hq => ?_⟩
  rw [tv_of_lt _ hp, tv_of_lt _ hq]
  change r ⟨p, hp⟩ < r ⟨q, hq⟩ ↔ _
  constructor
  · intro h
    by_contra h'
    rcases (not_lt.1 h').lt_or_eq with h2 | h2
    · exact absurd (hm ⟨q, hq⟩ ⟨p, hp⟩ h2) (not_lt.2 h.le)
    · rcases Nat.lt_trichotomy p q with h3 | h3 | h3
      · exact hg p q h3 hq h2.symm
      · subst h3; exact lt_irrefl _ h
      · exact hg q p h3 hp h2
  · exact hm ⟨p, hp⟩ ⟨q, hq⟩

lemma occurs_iff {m : ℕ} {π : Equiv.Perm (Fin n)} (hm : 2 ≤ m) :
    Occurs (pat m) π ↔ ∃ i, i + m ≤ n ∧ tv π (i + 1) < tv π i ∧
      ∀ a b, a < b → 2 ≤ b → b < m → tv π (i + a) < tv π (i + b) := by
  constructor
  · rintro ⟨i, h, H⟩
    have H' : ∀ a b, ∀ (ha : a < m) (hb : b < m),
        pat m ⟨a, ha⟩ < pat m ⟨b, hb⟩ → tv π (i + a) < tv π (i + b) := by
      intro a b ha hb h1
      rw [tv_of_lt π (by omega), tv_of_lt π (by omega)]
      exact (H ⟨a, ha⟩ ⟨b, hb⟩).1 h1
    refine ⟨i, h, H' 1 0 (by omega) (by omega) (by simp [pat]), fun a b hab hb hbm => ?_⟩
    refine H' a b (by omega) hbm ?_
    simp only [pat]
    split_ifs <;> omega
  · rintro ⟨i, h, h1, h2⟩
    have H : ∀ a b : Fin m, pat m a < pat m b → tv π (i + a) < tv π (i + b) := by
      intro a b hab
      simp only [pat] at hab
      by_cases hb : (b : ℕ) = 0
      · have ha : (a : ℕ) = 1 := by split_ifs at hab <;> omega
        rw [hb, ha]; exact h1
      · refine h2 a b ?_ ?_ b.2 <;> split_ifs at hab <;> omega
    have hinj : ∀ a b : Fin m, pat m a = pat m b → a = b := by
      intro a b hab
      simp only [pat] at hab
      apply Fin.ext
      split_ifs at hab <;> omega
    refine ⟨i, h, fun a b => ?_⟩
    have e : ∀ c : Fin m, tv π (i + c) = π ⟨i + c, by omega⟩ := fun c => tv_of_lt π (by omega)
    rw [Fin.lt_def, ← e, ← e]
    refine ⟨H a b, fun h3 => ?_⟩
    by_contra h4
    rcases (not_lt.1 h4).lt_or_eq with h5 | h5
    · exact absurd (H b a h5) (not_lt.2 h3.le)
    · rw [hinj _ _ h5] at h3; exact lt_irrefl _ h3


lemma card_eq_of_rel {S : Finset (Finset ℕ)} {T : Finset (Equiv.Perm (Fin n))}
    (Good : Finset ℕ → Equiv.Perm (Fin n) → Prop)
    (h1 : ∀ s ∈ S, ∃ π ∈ T, Good s π) (h2 : ∀ π ∈ T, ∃ s ∈ S, Good s π)
    (h3 : ∀ s π ρ, Good s π → Good s ρ → π = ρ)
    (h4 : ∀ s ∈ S, ∀ s' ∈ S, ∀ π, Good s π → Good s' π → s = s') : #S = #T := by
  choose f hf hg using h1
  refine card_bij f hf ?_ ?_
  · intro s hs s' hs' e
    exact h4 s hs s' hs' _ (hg s hs) (e ▸ hg s' hs')
  · intro π hπ
    obtain ⟨s, hs, h⟩ := h2 π hπ
    exact ⟨s, hs, h3 s _ _ (hg s hs) h⟩

lemma pk_eq_zero {τ : Equiv.Perm (Fin n)} :
    pk τ = 0 ↔ ∀ i, i + 2 < n → ¬ (tv τ i < tv τ (i + 1) ∧ tv τ (i + 2) < tv τ (i + 1)) := by
  rw [pk, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h i hi hp
    refine h (mem_univ (⟨i, by omega⟩ : Fin n)) ⟨hi, ?_, ?_⟩
    · have := hp.1; rwa [tv_of_lt τ (by omega), tv_of_lt τ (by omega)] at this
    · have := hp.2; rwa [tv_of_lt τ hi, tv_of_lt τ (by omega)] at this
  · rintro h i - ⟨hi, h1, h2⟩
    refine h i hi ⟨?_, ?_⟩
    · rw [tv_of_lt τ (by omega), tv_of_lt τ (by omega)]; exact h1
    · rw [tv_of_lt τ hi, tv_of_lt τ (by omega)]; exact h2

/-! ### Conjecture 5.6 -/

/-- Position `q` carries a new minimum if `q - 1 ∈ s`, and a new maximum otherwise. -/
def VRel (s : Finset ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ p q, p < q → q < n → (tv π p < tv π q ↔ q - 1 ∉ s)

lemma exists_VRel (s : Finset ℕ) : ∃ π : Equiv.Perm (Fin n), VRel s π := by
  have H : ∀ p q : ℕ, p < q →
      ((if p = 0 then (0 : ℤ) else if p - 1 ∈ s then -p else p) <
        (if q = 0 then (0 : ℤ) else if q - 1 ∈ s then -q else q) ↔ q - 1 ∉ s) := by
    intro p q h
    by_cases h1 : q - 1 ∈ s
    · simp only [h1, not_true, iff_false, if_true]
      split_ifs <;> omega
    · simp only [h1, not_false_iff, iff_true, if_false]
      split_ifs <;> omega
  obtain ⟨π, hπ⟩ := exists_perm (n := n)
    (fun p => if p = 0 then (0 : ℤ) else if p - 1 ∈ s then -p else p) (by
      intro p q h _
      split_ifs <;> omega)
  exact ⟨π, fun p q h hq => (hπ p q (h.trans hq) hq).trans (H p q h)⟩

lemma VRel.pk {s : Finset ℕ} {π : Equiv.Perm (Fin n)} (h : VRel s π) : pk π⁻¹ = 0 := by
  rw [pk_eq_zero]
  rintro i hi ⟨h1, h2⟩
  have e0 := tv_inv' π (i := i) (by omega)
  have e1 := tv_inv' π (i := i + 1) (by omega)
  have e2 := tv_inv' π (i := i + 2) (by omega)
  have hb := tv_lt π⁻¹ (i := i + 1) (by omega)
  have h3 := h _ _ h1 hb
  have h4 := h _ _ h2 hb
  rw [e0, e1] at h3
  rw [e2, e1] at h4
  have h5 := h4.2 (h3.1 (by omega))
  omega

lemma VRel.of_pk {N : ℕ} {π : Equiv.Perm (Fin (N + 1))} (h : Stir.pk π⁻¹ = 0) :
    ∃ s ⊆ range N, VRel s π := by
  rw [pk_eq_zero] at h
  have key : ∀ a b c, a < N + 1 → b < N + 1 → c < N + 1 → a < b → c < b →
      tv π a < tv π b → tv π b < tv π c → False := by
    intro a b c ha hb hc hab hcb h1 h2
    obtain ⟨i, h3, h4, h5⟩ := exists_peak (tv π⁻¹) h1 h2
      (by rw [tv_inv π ha, tv_inv π hb]; exact hab) (by rw [tv_inv π hc, tv_inv π hb]; exact hcb)
      (fun i j hij hj => tv_ne π⁻¹ (by have := tv_lt π hc; omega)
        (by have := tv_lt π hc; omega) hij.ne)
    exact h i (by have := tv_lt π hc; omega) ⟨h4, h5⟩
  refine ⟨(range N).filter fun i => tv π (i + 1) < tv π 0, filter_subset _ _, fun p q hpq hq => ?_⟩
  have e : q - 1 + 1 = q := by omega
  simp only [mem_filter, mem_range, e, not_and, not_lt]
  constructor
  · intro h1 _
    by_contra h2
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · omega
    · exact key p q 0 (by omega) hq (by omega) hpq (by omega) h1 (not_le.1 h2)
  · intro h1
    have h1 := h1 (by omega)
    have h2 := tv_ne π (by omega : 0 < N + 1) hq (by omega)
    by_contra h3
    have h4 := tv_ne π (by omega : p < N + 1) hq (by omega)
    exact key 0 q p (by omega) hq (by omega) (by omega) hpq (by omega) (by omega)

lemma VRel.occurs {N l : ℕ} (hl : 2 ≤ l) {s : Finset ℕ} {π : Equiv.Perm (Fin (N + 1))}
    (h : VRel s π) : ¬ Occurs (pat (l + 1)) π ↔ Av l N s := by
  rw [occurs_iff (by omega)]
  constructor
  · intro h1 i hi hN
    by_contra h2
    push Not at h2
    refine h1 ⟨i, by omega, ?_, fun a b hab hb hbl => ?_⟩
    · have h3 := h i (i + 1) (by omega) (by omega)
      have h4 := tv_ne π (by omega : i < N + 1) (by omega : i + 1 < N + 1) (by omega)
      rw [Nat.add_sub_cancel] at h3
      have h5 : ¬ tv π i < tv π (i + 1) := fun h6 => h3.1 h6 hi
      omega
    · refine (h (i + a) (i + b) (by omega) (by omega)).2 ?_
      have := h2 (b - 1) (by omega) (by omega)
      rwa [show i + (b - 1) = i + b - 1 by omega] at this
  · rintro h1 ⟨i, h2, h3, h4⟩
    have h5 := h i (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h5
    have hi : i ∈ s := by
      by_contra h6
      have := h5.2 h6
      omega
    obtain ⟨t, ht1, ht2, ht3⟩ := h1 i hi (by omega)
    have h6 := (h (i + 0) (i + (t + 1)) (by omega) (by omega)).1
      (h4 0 (t + 1) (by omega) (by omega) (by omega))
    exact h6 (by rwa [show i + (t + 1) - 1 = i + t by omega])

open Classical in
lemma card_V {l : ℕ} (hl : 2 ≤ l) (N : ℕ) :
    #{π : Equiv.Perm (Fin (N + 1)) | ¬ Occurs (pat (l + 1)) π ∧ pk π⁻¹ = 0} = cnt l N := by
  symm
  rw [cnt]
  refine card_eq_of_rel VRel ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨π, hπ⟩ := exists_VRel (n := N + 1) s
    exact ⟨π, mem_filter.2 ⟨mem_univ _, (hπ.occurs hl).2 (mem_filter.1 hs).2, hπ.pk⟩, hπ⟩
  · intro π hπ
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hπ
    obtain ⟨s, hs, h⟩ := VRel.of_pk h2
    exact ⟨s, mem_filter.2 ⟨mem_powerset.2 hs, (h.occurs hl).1 h1⟩, h⟩
  · intro s π ρ h1 h2
    exact tv_ext fun p q hpq hq => (h1 p q hpq hq).trans (h2 p q hpq hq).symm
  · intro s hs s' hs' π h1 h2
    have hs := mem_powerset.1 (mem_filter.1 hs).1
    have hs' := mem_powerset.1 (mem_filter.1 hs').1
    ext x
    by_cases hx : x < N
    · have := (h1 0 (x + 1) (by omega) (by omega)).symm.trans (h2 0 (x + 1) (by omega) (by omega))
      rw [Nat.add_sub_cancel] at this
      exact not_iff_not.1 this
    · exact ⟨fun h => absurd (mem_range.1 (hs h)) hx, fun h => absurd (mem_range.1 (hs' h)) hx⟩

/-- **Conjecture 5.6** of Elizalde, Troyka and Zhuang. -/
theorem conjecture_5_6 {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ({π : Equiv.Perm (Fin n) | ¬ Occurs (pat m) π ∧ pk π⁻¹ = 0}.ncard : ℤ) =
      ∑ j ∈ range ((n - 1) / (m - 1) + 1), (-1) ^ j *
        ((n - (m - 2) * j - 1).choose (n - (m - 1) * j - 1) : ℤ) * 2 ^ (n - (m - 1) * j - 1) := by
  classical
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have h1 : {π : Equiv.Perm (Fin (N + 1)) | ¬ Occurs (pat (l + 1)) π ∧ pk π⁻¹ = 0} =
      (({π | ¬ Occurs (pat (l + 1)) π ∧ pk π⁻¹ = 0} : Finset (Equiv.Perm (Fin (N + 1)))) :
        Set (Equiv.Perm (Fin (N + 1)))) := by
    ext; simp
  rw [h1, Set.ncard_coe_finset, card_V (by omega), cnt_alt (by omega)]
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun j hj => ?_
  have hj' : l * j ≤ N := by
    have := Nat.lt_succ_iff.1 (mem_range.1 hj)
    calc l * j ≤ l * (N / l) := Nat.mul_le_mul_left _ this
      _ ≤ N := Nat.mul_div_le _ _
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ l)
  have e : (l + 1) * j = l * j + j := by ring
  have e1 : l + 1 + 1 - 2 = l := by omega
  rw [altTerm, Nat.add_sub_cancel, e1, show N + 1 - (l + 1) * j - 1 = N - (l + 1) * j by omega,
    show N + 1 - l * j - 1 = N - l * j by omega,
    ← Nat.choose_symm_of_eq_add (by omega : N - l * j = (N - (l + 1) * j) + j)]

/-! ### Conjecture 5.5 -/

lemma des_eq (τ : Equiv.Perm (Fin n)) :
    des τ = #{i ∈ range (n - 1) | tv τ (i + 1) < tv τ i} := by
  rw [des]
  refine card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨-, h, h1⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
    rw [tv_of_lt τ h, tv_of_lt τ i.2]; exact h1
  · exact fun i _ j _ h => Fin.ext h
  · intro i hi
    obtain ⟨h, h1⟩ := mem_filter.1 hi
    have h := mem_range.1 h
    refine ⟨⟨i, by omega⟩, mem_filter.2 ⟨mem_univ _, by simp only; omega, ?_⟩, rfl⟩
    rw [tv_of_lt τ (by omega), tv_of_lt τ (by omega)] at h1; exact h1

lemma des_add_asc (τ : Equiv.Perm (Fin n)) :
    des τ + #{i ∈ range (n - 1) | tv τ i < tv τ (i + 1)} = n - 1 := by
  have : #{i ∈ range (n - 1) | tv τ i < tv τ (i + 1)} =
      #{i ∈ range (n - 1) | ¬ tv τ (i + 1) < tv τ i} := by
    congr 1
    refine filter_congr fun i hi => ?_
    have hi := mem_range.1 hi
    have := tv_ne τ (by omega : i < n) (by omega : i + 1 < n) (by omega)
    omega
  rw [des_eq, this, card_filter_add_card_filter_not, card_range]

lemma des_iff (τ : Equiv.Perm (Fin n)) :
    des τ + 2 = n ↔ ∃ v, v + 1 < n ∧ tv τ v < tv τ (v + 1) ∧
      ∀ w, w + 1 < n → tv τ w < tv τ (w + 1) → w = v := by
  have h := des_add_asc τ
  constructor
  · intro h1
    obtain ⟨v, hv⟩ := card_eq_one.1 (by omega : #{i ∈ range (n - 1) | tv τ i < tv τ (i + 1)} = 1)
    have h2 := mem_filter.1 (hv ▸ mem_singleton_self v)
    have h3 := mem_range.1 h2.1
    refine ⟨v, by omega, h2.2, fun w hw h4 => ?_⟩
    have : w ∈ ({v} : Finset ℕ) := hv ▸ mem_filter.2 ⟨mem_range.2 (by omega), h4⟩
    exact mem_singleton.1 this
  · rintro ⟨v, hv, h1, h2⟩
    have : #{i ∈ range (n - 1) | tv τ i < tv τ (i + 1)} = 1 := by
      rw [card_eq_one]
      refine ⟨v, ?_⟩
      ext w
      rw [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h3, h4⟩; exact h2 w (by omega) h4
      · rintro rfl; exact ⟨by omega, h1⟩
    omega

/-- Position `p` is small if `n - 1 - p ∉ s` and big otherwise; both kinds of values decrease, and
small values are smaller than big values. -/
def WRel (s : Finset ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ p q, p < q → q < n → (tv π p < tv π q ↔ n - 1 - p ∉ s ∧ n - 1 - q ∈ s)

/-- A small position precedes a big position. -/
def Mixed (n : ℕ) (s : Finset ℕ) : Prop := ∃ x y, x < y ∧ y < n ∧ x ∈ s ∧ y ∉ s

lemma exists_WRel (s : Finset ℕ) : ∃ π : Equiv.Perm (Fin n), WRel s π := by
  obtain ⟨π, hπ⟩ := exists_perm (n := n)
    (fun p => if n - 1 - p ∈ s then -(p : ℤ) else -(n : ℤ) - p) (by
      intro p q h hq
      split_ifs <;> omega)
  refine ⟨π, fun p q h hq => (hπ p q (h.trans hq) hq).trans ?_⟩
  by_cases h1 : n - 1 - p ∈ s <;> by_cases h2 : n - 1 - q ∈ s <;> simp [h1, h2] <;> omega

lemma WRel.lt {s : Finset ℕ} {π : Equiv.Perm (Fin n)} (h : WRel s π) {p q : ℕ} (hp : p < n)
    (hq : q < n) (h1 : n - 1 - p ∉ s) (h2 : n - 1 - q ∈ s) : tv π p < tv π q := by
  rcases Nat.lt_trichotomy p q with h3 | h3 | h3
  · exact (h p q h3 hq).2 ⟨h1, h2⟩
  · subst h3; exact absurd h2 h1
  · have h4 : ¬ tv π q < tv π p := fun h5 => h1 ((h q p h3 hp).1 h5).2
    have h5 := tv_ne π hq hp h3.ne
    omega

lemma WRel.asc {s : Finset ℕ} {π : Equiv.Perm (Fin n)} (h : WRel s π) {w : ℕ} (hw : w + 1 < n)
    (h1 : tv π⁻¹ w < tv π⁻¹ (w + 1)) {p : ℕ} (hp : p < n) : n - 1 - p ∈ s ↔ w < tv π p := by
  have e0 := tv_inv' π (i := w) (by omega)
  have e1 := tv_inv' π (i := w + 1) hw
  have b0 := tv_lt π⁻¹ (i := w) (by omega)
  have b1 := tv_lt π⁻¹ (i := w + 1) hw
  have h2 := (h _ _ h1 b1).1 (by rw [e0, e1]; omega)
  constructor
  · intro h3
    have := h.lt b0 hp h2.1 h3
    rwa [e0] at this
  · intro h3
    by_contra h4
    have := h.lt hp b1 h4 h2.2
    rw [e1] at this
    omega

lemma WRel.exists_asc {s : Finset ℕ} {π : Equiv.Perm (Fin n)} (h : WRel s π) (hs : Mixed n s) :
    ∃ v, v + 1 < n ∧ tv π⁻¹ v < tv π⁻¹ (v + 1) := by
  obtain ⟨x, y, hxy, hy, h1, h2⟩ := hs
  have h3 : tv π (n - 1 - y) < tv π (n - 1 - x) := by
    refine (h _ _ (by omega) (by omega)).2 ⟨?_, ?_⟩
    · rwa [show n - 1 - (n - 1 - y) = y by omega]
    · rwa [show n - 1 - (n - 1 - x) = x by omega]
  obtain ⟨i, -, h4, h5⟩ := Stir.exists_asc (tv π⁻¹) h3
    (by rw [tv_inv π (by omega), tv_inv π (by omega)]; omega)
  have := tv_lt π (by omega : n - 1 - x < n)
  exact ⟨i, by omega, h5⟩

lemma WRel.des {s : Finset ℕ} {π : Equiv.Perm (Fin n)} (h : WRel s π) (hs : Mixed n s) :
    des π⁻¹ + 2 = n := by
  rw [des_iff]
  obtain ⟨v, hv, h1⟩ := h.exists_asc hs
  refine ⟨v, hv, h1, fun w hw h2 => ?_⟩
  have key : ∀ a b, a + 1 < n → b + 1 < n → tv π⁻¹ a < tv π⁻¹ (a + 1) →
      tv π⁻¹ b < tv π⁻¹ (b + 1) → a ≤ b := by
    intro a b ha hb h3 h4
    by_contra h5
    have b1 := tv_lt π⁻¹ (i := a) (by omega)
    have h6 := h.asc ha h3 b1
    have h7 := h.asc hb h4 b1
    rw [tv_inv' π (by omega)] at h6 h7
    exact absurd (h6.1 (h7.2 (by omega))) (lt_irrefl _)
  exact le_antisymm (key w v hw hv h2 h1) (key v w hv hw h1 h2)

lemma WRel.of_des {π : Equiv.Perm (Fin n)} (h : Stir.des π⁻¹ + 2 = n) :
    ∃ s ⊆ range n, Mixed n s ∧ WRel s π := by
  obtain ⟨v, hv, h1, h2⟩ := (des_iff _).1 h
  have hm : ∀ p < n, (n - 1 - p ∈ (range n).filter (fun x => v < tv π (n - 1 - x)) ↔
      v < tv π p) := by
    intro p hp
    rw [mem_filter, mem_range, show n - 1 - (n - 1 - p) = p by omega]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  refine ⟨(range n).filter fun x => v < tv π (n - 1 - x), filter_subset _ _, ?_, ?_⟩
  · have b0 := tv_lt π⁻¹ (i := v) (by omega)
    have b1 := tv_lt π⁻¹ (i := v + 1) hv
    refine ⟨n - 1 - tv π⁻¹ (v + 1), n - 1 - tv π⁻¹ v, by omega, by omega, ?_, ?_⟩
    · rw [hm _ b1, tv_inv' π hv]; omega
    · rw [hm _ b0, tv_inv' π (by omega)]; omega
  · intro p q hpq hq
    rw [hm p (by omega), hm q hq]
    constructor
    · intro h3
      obtain ⟨i, h4, h5, h6⟩ := Stir.exists_asc (tv π⁻¹) h3
        (by rw [tv_inv π (by omega), tv_inv π hq]; exact hpq)
      have := h2 i (by have := tv_lt π hq; omega) h6
      omega
    · omega

lemma WRel.occurs {s : Finset ℕ} {π : Equiv.Perm (Fin n)} (h : WRel s π) :
    ¬ Occurs (pat 3) π ↔ Av 3 n s := by
  rw [occurs_iff (by omega)]
  constructor
  · intro h1 j hj hN
    by_contra h2
    push Not at h2
    have a1 := h2 1 (by omega) (by omega)
    have a2 := h2 2 (by omega) (by omega)
    refine h1 ⟨n - 3 - j, by omega, ?_, fun a b hab hb hbl => ?_⟩
    · have h3 := h (n - 3 - j) (n - 3 - j + 1) (by omega) (by omega)
      have h4 := tv_ne π (by omega : n - 3 - j < n) (by omega : n - 3 - j + 1 < n) (by omega)
      have h5 : ¬ tv π (n - 3 - j) < tv π (n - 3 - j + 1) := fun h6 => by
        have := (h3.1 h6).2
        rw [show n - 1 - (n - 3 - j + 1) = j + 1 by omega] at this
        exact a1 this
      omega
    · obtain rfl : b = 2 := by omega
      refine (h _ _ (by omega) (by omega)).2 ⟨?_, ?_⟩
      · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
        · rwa [show n - 1 - (n - 3 - j + 0) = j + 2 by omega]
        · rwa [show n - 1 - (n - 3 - j + 1) = j + 1 by omega]
      · rwa [show n - 1 - (n - 3 - j + 2) = j by omega]
  · rintro h1 ⟨i, h2, h3, h4⟩
    have h5 := (h _ _ (by omega) (by omega)).1 (h4 0 2 (by omega) (by omega) (by omega))
    have h6 := (h _ _ (by omega) (by omega)).1 (h4 1 2 (by omega) (by omega) (by omega))
    obtain ⟨t, ht1, ht2, ht3⟩ := h1 _ h5.2 (by omega)
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · exact h6.1 (by rwa [show n - 1 - (i + 1) = n - 1 - (i + 2) + 1 by omega])
    · exact h5.1 (by rwa [show n - 1 - (i + 0) = n - 1 - (i + 2) + 2 by omega])

open Classical in
lemma card_W (n : ℕ) :
    #{π : Equiv.Perm (Fin n) | ¬ Occurs (pat 3) π ∧ des π⁻¹ + 2 = n} =
      #{s ∈ (range n).powerset | Av 3 n s ∧ Mixed n s} := by
  symm
  refine card_eq_of_rel WRel ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hs
    obtain ⟨π, hπ⟩ := exists_WRel (n := n) s
    exact ⟨π, mem_filter.2 ⟨mem_univ _, hπ.occurs.2 h1, hπ.des h2⟩, hπ⟩
  · intro π hπ
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hπ
    obtain ⟨s, hs, h3, h⟩ := WRel.of_des h2
    exact ⟨s, mem_filter.2 ⟨mem_powerset.2 hs, h.occurs.1 h1, h3⟩, h⟩
  · intro s π ρ h1 h2
    exact tv_ext fun p q hpq hq => (h1 p q hpq hq).trans (h2 p q hpq hq).symm
  · intro s hs s' hs' π h1 h2
    obtain ⟨hs, -, hm⟩ := mem_filter.1 hs
    have hs := mem_powerset.1 hs
    have hs' := mem_powerset.1 (mem_filter.1 hs').1
    obtain ⟨v, hv, h3⟩ := h1.exists_asc hm
    ext x
    by_cases hx : x < n
    · have := (h1.asc hv h3 (p := n - 1 - x) (by omega)).trans
        (h2.asc hv h3 (p := n - 1 - x) (by omega)).symm
      rwa [show n - 1 - (n - 1 - x) = x by omega] at this
    · exact ⟨fun h => absurd (mem_range.1 (hs h)) hx, fun h => absurd (mem_range.1 (hs' h)) hx⟩

open Classical in
lemma card_not_mixed (n : ℕ) :
    #{s ∈ (range n).powerset | Av 3 n s ∧ ¬ Mixed n s} = n + 1 := by
  have : ({s ∈ (range n).powerset | Av 3 n s ∧ ¬ Mixed n s} : Finset (Finset ℕ)) =
      (range (n + 1)).image fun a => Ico a n := by
    ext s
    simp only [mem_filter, mem_powerset, mem_image, mem_range]
    constructor
    · rintro ⟨hs, -, h⟩
      by_cases h0 : s = ∅
      · exact ⟨n, by omega, by simp [h0]⟩
      · have h1 := nonempty_iff_ne_empty.2 h0
        have h2 := mem_range.1 (hs (min'_mem s h1))
        refine ⟨s.min' h1, by omega, ?_⟩
        ext x
        rw [mem_Ico]
        constructor
        · rintro ⟨h3, h4⟩
          by_contra h5
          refine h ⟨s.min' h1, x, lt_of_le_of_ne h3 ?_, h4, min'_mem s h1, h5⟩
          rintro rfl
          exact h5 (min'_mem s h1)
        · exact fun h3 => ⟨min'_le s x h3, mem_range.1 (hs h3)⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun x hx => mem_range.2 (mem_Ico.1 hx).2, fun i hi h => ?_, ?_⟩
      · exact ⟨1, by omega, by omega, mem_Ico.2 ⟨by have := (mem_Ico.1 hi).1; omega, by omega⟩⟩
      · rintro ⟨x, y, h1, h2, h3, h4⟩
        exact h4 (mem_Ico.2 ⟨by have := (mem_Ico.1 h3).1; omega, h2⟩)
  rw [this, card_image_of_injOn, card_range]
  intro a ha b hb e
  have e := congrArg card e
  simp only [Nat.card_Ico] at e
  have ha := mem_range.1 (mem_coe.1 ha)
  have hb := mem_range.1 (mem_coe.1 hb)
  omega

/-- **Conjecture 5.5** of Elizalde, Troyka and Zhuang. -/
theorem conjecture_5_5 (n : ℕ) :
    {π : Equiv.Perm (Fin n) | ¬ Occurs (pat 3) π ∧ des π⁻¹ + 2 = n}.ncard + n + 2 =
      Nat.fib (n + 3) := by
  classical
  have h1 : {π : Equiv.Perm (Fin n) | ¬ Occurs (pat 3) π ∧ des π⁻¹ + 2 = n} =
      (({π | ¬ Occurs (pat 3) π ∧ des π⁻¹ + 2 = n} : Finset (Equiv.Perm (Fin n))) :
        Set (Equiv.Perm (Fin n))) := by
    ext; simp
  have h2 := card_filter_add_card_filter_not (s := (range n).powerset.filter (Av 3 n)) (Mixed n)
  rw [filter_filter, filter_filter, card_not_mixed] at h2
  have h3 := cnt_fib n
  rw [cnt, ← h2] at h3
  rw [h1, Set.ncard_coe_finset, card_W]
  omega

end Stir
