import Proofs.ParityPairs
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.FinRange

/-!
# Statements for permutations of `Fin n`

* `symmetric_iff`: for disjoint `X` and `E`, the triple `(T1, T2, T3)` has the same distribution
  as `(T2, T1, T3)` on every symmetric group iff below every element of `X` there are as many
  elements of `E` as of `X`.
* `conjecture11`, `conjecture12`: the conjectures of Deutsch, Kitaev and Remmel, first
  proved by Poddar, Sawant and Shankar (arXiv:2603.14508).
-/

namespace ParityPairs

open Finset

/-- The one-line notation of a permutation, with letters `1, ..., n`. -/
def word {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i : ℕ) + 1

lemma word_injective (n : ℕ) : Function.Injective (word (n := n)) := by
  intro σ τ h
  ext i
  have := congrFun (List.ofFn_injective h) i
  simpa using this

lemma word_mem (n : ℕ) (σ : Equiv.Perm (Fin n)) : word σ ∈ words n := by
  rw [mem_words]
  have h1 : word σ = ((List.finRange n).map σ).map (fun i : Fin n => (i : ℕ) + 1) := by
    simp [word, List.ofFn_eq_map, Function.comp_def]
  have h2 : List.range' 1 n = (List.finRange n).map (fun i : Fin n => (i : ℕ) + 1) := by
    apply List.ext_getElem <;> simp [Nat.add_comm]
  rw [h1, h2]
  exact (Equiv.Perm.map_finRange_perm σ).map _

lemma length_words (n : ℕ) : (words n).length = n.factorial := by
  rw [words_eq, ← (List.permutations_perm_permutations' _).length_eq, List.length_permutations]
  simp

lemma sum_word (n : ℕ) (f : List ℕ → ℤ) :
    ∑ σ : Equiv.Perm (Fin n), f (word σ) = ((words n).map f).sum := by
  have h : (univ : Finset (Equiv.Perm (Fin n))).image word = (words n).toFinset := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro l hl
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hl
      exact List.mem_toFinset.2 (word_mem n σ)
    · rw [card_image_of_injective _ (word_injective n), List.toFinset_card_of_nodup
        (nodup_words n), length_words, card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← List.sum_toFinset f (nodup_words n), ← h, sum_image fun _ _ _ _ e => word_injective n e]

section
variable {X E : ℕ → Prop} [DecidablePred X] [DecidablePred E]

/-- Functional form of the symmetry, with the two additional statistics. -/
theorem sum_symm (hXE : ∀ v, X v → ¬ E v) (hb : Balanced X E) (n : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    ∑ σ : Equiv.Perm (Fin n), F (T1 X E (word σ)) (T2 X (word σ)) (T3 X (word σ))
        (T4 X E (word σ)) (pre (word σ)) =
    ∑ σ : Equiv.Perm (Fin n), F (T2 X (word σ)) (T1 X E (word σ)) (T3 X (word σ))
        (T4 X E (word σ)) (pre (word σ)) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have h := sum_antisymm hXE hb n (fun a b c d s =>
    F a.toNat b.toNat c.toNat d.toNat s - F b.toNat a.toNat c.toNat d.toNat s)
    (fun a b c d s => by ring)
  simp only [Int.toNat_natCast] at h
  rw [← h, ← sum_word]

/-- The symmetry, jointly with `T4` and with the prefix statistic. -/
theorem card_symm (hXE : ∀ v, X v → ¬ E v) (hb : Balanced X E) (n a b c d s : ℕ) :
    #{σ : Equiv.Perm (Fin n) | T1 X E (word σ) = a ∧ T2 X (word σ) = b ∧ T3 X (word σ) = c ∧
      T4 X E (word σ) = d ∧ pre (word σ) = s} =
    #{σ : Equiv.Perm (Fin n) | T1 X E (word σ) = b ∧ T2 X (word σ) = a ∧ T3 X (word σ) = c ∧
      T4 X E (word σ) = d ∧ pre (word σ) = s} := by
  have h := sum_symm hXE hb n
    (fun a' b' c' d' s' => if a' = a ∧ b' = b ∧ c' = c ∧ d' = d ∧ s' = s then 1 else 0)
  rw [sum_boole, sum_boole] at h
  rw [Int.natCast_inj.1 h]
  exact congrArg card (filter_congr fun σ _ => by tauto)

/-- **Main theorem.**  The balance condition is necessary and sufficient. -/
theorem symmetric_iff (hXE : ∀ v, X v → ¬ E v) :
    Balanced X E ↔ ∀ n a b c : ℕ,
      #{σ : Equiv.Perm (Fin n) | T1 X E (word σ) = a ∧ T2 X (word σ) = b ∧ T3 X (word σ) = c} =
      #{σ : Equiv.Perm (Fin n) | T1 X E (word σ) = b ∧ T2 X (word σ) = a ∧ T3 X (word σ) = c}
    := by
  constructor
  · intro hb n a b c
    have h := sum_symm hXE hb n
      (fun a' b' c' _ _ => if a' = a ∧ b' = b ∧ c' = c then 1 else 0)
    rw [sum_boole, sum_boole] at h
    rw [Int.natCast_inj.1 h]
    exact congrArg card (filter_congr fun σ _ => by tauto)
  · intro h
    refine balanced_of_moments hXE fun n => ?_
    have hM : (univ : Finset (Equiv.Perm (Fin n))).val.map
          (fun σ => (T1 X E (word σ), T2 X (word σ), T3 X (word σ))) =
        (univ : Finset (Equiv.Perm (Fin n))).val.map
          (fun σ => (T2 X (word σ), T1 X E (word σ), T3 X (word σ))) := by
      ext ⟨a, b, c⟩
      rw [Multiset.count_map, Multiset.count_map, ← filter_val, ← filter_val, card_val, card_val]
      have h1 := h n a b c
      convert h1 using 2 <;> ext σ <;> simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
        <;> constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, by omega⟩
    have hs := congrArg (fun M => (M.map fun t : ℕ × ℕ × ℕ => (t.1 : ℤ)).sum) hM
    simp only [Multiset.map_map, Function.comp_def] at hs
    have h2 := sum_word n (fun l => (T1 X E l : ℤ) - T2 X l)
    rw [← h2, sum_sub_distrib, sub_eq_zero]
    exact hs

/-- A shift from `X` to `E` that fits between consecutive elements of `X` gives balance. -/
lemma balanced_of_shift (d : ℕ) (h1 : ∀ x y, 1 ≤ x → X x → X y → x < y → x + d < y)
    (h2 : ∀ x, 1 ≤ x → X x → E (x + d)) (h3 : ∀ e, 1 ≤ e → E e → d < e ∧ X (e - d)) :
    Balanced X E := by
  intro x _ hX
  symm
  refine card_nbij' (fun v => v + d) (fun v => v - d) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [coe_filter, mem_Ico, Set.mem_setOf_eq] at hv ⊢
    exact ⟨⟨by omega, h1 v x hv.1.1 hv.2 hX hv.1.2⟩, h2 v hv.1.1 hv.2⟩
  · intro v hv
    simp only [coe_filter, mem_Ico, Set.mem_setOf_eq] at hv ⊢
    have := h3 v hv.1.1 hv.2
    exact ⟨⟨by omega, by omega⟩, this.2⟩
  · intro v _; simp
  · intro v hv
    simp only [coe_filter, mem_Ico, Set.mem_setOf_eq] at hv
    have := h3 v hv.1.1 hv.2
    simp only; omega

end

/-- Two residue classes `r < s` in `{1, ..., k}` are balanced. -/
theorem balanced_mod {k r s : ℕ} (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k) :
    Balanced (fun v => v ≡ r [MOD k]) (fun v => v ≡ s [MOD k]) := by
  refine balanced_of_shift (s - r) ?_ ?_ ?_
  · intro x y _ hx hy hxy
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hxy.le).1 (hx.trans hy.symm))
    omega
  · intro x _ hx
    have := hx.add_right (s - r)
    rwa [Nat.add_sub_cancel' hrs.le] at this
  · intro e he h
    have hes : s ≤ e := by
      by_contra hlt
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega : e ≤ s)).1 h)
      omega
    refine ⟨by omega, ?_⟩
    refine Nat.ModEq.add_right_cancel' (s - r) ?_
    rwa [Nat.sub_add_cancel (by omega), Nat.add_sub_cancel' hrs.le]

theorem balanced_odd_even : Balanced Odd Even := by
  refine balanced_of_shift 1 ?_ ?_ ?_ <;>
    simp only [Nat.odd_iff, Nat.even_iff] <;> intros <;> omega

/-! ### The conjectures of Deutsch, Kitaev and Remmel -/

/-- Number of odd descent tops. -/
def S10 (l : List ℕ) : ℕ := cnt (fun u v => Odd u ∧ v < u) l

/-- Number of adjacent pairs of odd letters. -/
def S12 (l : List ℕ) : ℕ := cnt (fun u v => Odd u ∧ Odd v) l

lemma S10_eq (l : List ℕ) : S10 l = T1 Odd Even l + T3 Odd l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    cases l with
    | nil => rfl
    | cons v l =>
      simp only [S10, T1, T3, cnt] at ih ⊢
      rw [ih]
      rcases Nat.even_or_odd v with h | h
      · simp [h, Nat.not_odd_iff_even.2 h]; ring
      · simp [h, Nat.not_even_iff_odd.2 h]; ring

lemma S12_eq (l : List ℕ) (hl : l.Nodup) : S12 l = T2 Odd l + T3 Odd l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    cases l with
    | nil => rfl
    | cons v l =>
      have huv : u ≠ v := by rintro rfl; simp at hl
      have ih := ih hl.of_cons
      simp only [S12, T2, T3, cnt] at ih ⊢
      rw [ih]
      rcases lt_or_gt_of_ne huv with h | h <;> simp [h, not_lt_of_gt h] <;> ring

/-- Conjecture 12: `(T1, T2, T3, S17)` and `(T2, T1, T3, S17)` are equidistributed. -/
theorem conjecture12 (n a b c s : ℕ) :
    #{σ : Equiv.Perm (Fin n) | T1 Odd Even (word σ) = a ∧ T2 Odd (word σ) = b ∧
      T3 Odd (word σ) = c ∧ pre (word σ) = s} =
    #{σ : Equiv.Perm (Fin n) | T2 Odd (word σ) = a ∧ T1 Odd Even (word σ) = b ∧
      T3 Odd (word σ) = c ∧ pre (word σ) = s} := by
  have h := sum_symm (fun _ h => Nat.not_even_iff_odd.2 h) balanced_odd_even n
    (fun a' b' c' _ s' => if a' = a ∧ b' = b ∧ c' = c ∧ s' = s then 1 else 0)
  rw [sum_boole, sum_boole] at h
  exact Int.natCast_inj.1 h

/-- Conjecture 11: `(S10, S12, S17)` and `(S12, S10, S17)` are equidistributed. -/
theorem conjecture11 (n a b s : ℕ) :
    #{σ : Equiv.Perm (Fin n) | S10 (word σ) = a ∧ S12 (word σ) = b ∧ pre (word σ) = s} =
    #{σ : Equiv.Perm (Fin n) | S12 (word σ) = a ∧ S10 (word σ) = b ∧ pre (word σ) = s} := by
  have h := sum_symm (fun _ h => Nat.not_even_iff_odd.2 h) balanced_odd_even n
    (fun a' b' c' _ s' => if a' + c' = a ∧ b' + c' = b ∧ s' = s then 1 else 0)
  rw [sum_boole, sum_boole] at h
  simp only [S10_eq, S12_eq _ (words_nodup (word_mem n _))]
  exact Int.natCast_inj.1 h

/-- Two residue classes modulo `k`. -/
theorem card_symm_mod {k r s : ℕ} (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k) (n a b c : ℕ) :
    #{σ : Equiv.Perm (Fin n) | T1 (fun v => v ≡ r [MOD k]) (fun v => v ≡ s [MOD k]) (word σ) = a ∧
      T2 (fun v => v ≡ r [MOD k]) (word σ) = b ∧ T3 (fun v => v ≡ r [MOD k]) (word σ) = c} =
    #{σ : Equiv.Perm (Fin n) | T1 (fun v => v ≡ r [MOD k]) (fun v => v ≡ s [MOD k]) (word σ) = b ∧
      T2 (fun v => v ≡ r [MOD k]) (word σ) = a ∧ T3 (fun v => v ≡ r [MOD k]) (word σ) = c} := by
  refine (symmetric_iff fun v h1 h2 => ?_).1 (balanced_mod hr hrs hs) n a b c
  have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hrs.le).1 (h1.symm.trans h2))
  omega

end ParityPairs
