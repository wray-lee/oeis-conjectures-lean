import Proofs.KmMachine

/-! The fertility of a permutation for the consecutive patterns 213 and 231 equals `Km.fert` of
its word (complemented in the case of 231). -/

namespace Km

theorem sc_perm : ∀ l : List ℕ, (sc l).Perm l
  | [] => by simp [sc_nil]
  | [r] => by simp [sc_one]
  | [r, x] => by rw [sc_two]; exact List.Perm.swap _ _ _
  | r :: x :: y :: ys => by
    rw [sc_cons]
    split_ifs
    · exact ((sc_perm (r :: y :: ys)).cons x).trans (List.Perm.swap _ _ _)
    · exact ((sc_perm (x :: y :: ys)).append_right [r]).trans (List.perm_append_singleton _ _)
termination_by l => l.length

section
variable {α : Type*} [LinearOrder α]

theorem aux_eq (P : Finset PatternPerm) (g : α → ℕ)
    (h1 : ∀ x a : α, ¬ List.HasConsecutiveTopSet P x [a])
    (h2 : ∀ (x a b : α) (s : List α),
      List.HasConsecutiveTopSet P x (a :: b :: s) ↔ g a < g x ∧ g x < g b) :
    ∀ (inp stack out : List α) (k : ℕ), 2 * inp.length + stack.length ≤ k →
      ((List.consecutiveStackSortAux P k (inp, stack, out)).2.2.reverse).map g =
        out.reverse.map g ++ run (stack.map g) (inp.map g) := by
  intro inp
  induction inp with
  | nil =>
    intro stack
    induction stack with
    | nil => intro out k _; simp [run]
    | cons a s ih =>
      intro out k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
      rw [List.consecutiveStackSortAux_succ, List.consecutiveStackSortStep_nil_cons,
        ih _ _ (by simp at hk ⊢; omega)]
      simp [run]
  | cons x xs ih =>
    intro stack out k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.consecutiveStackSortAux_succ]
    match stack, hk with
    | [], hk =>
      rw [List.consecutiveStackSortStep_cons_nil, ih _ _ _ (by simp at hk ⊢; omega)]
      simp [run]
    | [a], hk =>
      rw [List.consecutiveStackSortStep_cons_cons_neg _ (h1 x a),
        ih _ _ _ (by simp at hk ⊢; omega)]
      simp [run]
    | a :: b :: s, hk =>
      by_cases hc : g a < g x ∧ g x < g b
      · have hb : ¬ List.HasConsecutiveTopSet P x (b :: s) := by
          cases s with
          | nil => exact h1 x b
          | cons c s => rw [h2]; rintro ⟨h, -⟩; exact absurd hc.2 h.asymm
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
        rw [List.consecutiveStackSortStep_cons_cons_pos _ ((h2 x a b s).2 hc),
          List.consecutiveStackSortAux_succ, List.consecutiveStackSortStep_cons_cons_neg _ hb,
          ih _ _ _ (by simp at hk ⊢; omega)]
        simp [run, hc]
      · rw [List.consecutiveStackSortStep_cons_cons_neg _ (fun h => hc ((h2 x a b s).1 h)),
          ih _ _ _ (by simp at hk ⊢; omega)]
        simp only [List.map_cons, run]
        rw [ite_eq_right hc]

theorem map_sort (P : Finset PatternPerm) (g : α → ℕ)
    (h1 : ∀ x a : α, ¬ List.HasConsecutiveTopSet P x [a])
    (h2 : ∀ (x a b : α) (s : List α),
      List.HasConsecutiveTopSet P x (a :: b :: s) ↔ g a < g x ∧ g x < g b) (l : List α) :
    (l.consecutiveStackSort P).map g = sc (l.map g) := by
  rw [List.consecutiveStackSort_def, aux_eq P g h1 h2 l [] [] _ (by simp)]
  simp [sc]

end

theorem fertility_eq (P : Finset PatternPerm) {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℕ)
    (hg : Function.Injective g) (h1 : ∀ x a : Fin n, ¬ List.HasConsecutiveTopSet P x [a])
    (h2 : ∀ (x a b : Fin n) (s : List (Fin n)),
      List.HasConsecutiveTopSet P x (a :: b :: s) ↔ g a < g x ∧ g x < g b)
    (π : Equiv.Perm (Fin n)) : π.consecutiveFertility P = fert (π.toWord.map g) := by
  have hinj : Function.Injective fun τ : Equiv.Perm (Fin n) => τ.toWord.map g :=
    (List.map_injective_iff.2 hg).comp Equiv.Perm.toWord_injective
  have key := encard_preimage (π.toWord.map g) (by simpa using hn) (π.nodup_toWord.map hg)
  have e : {t | sc t = π.toWord.map g} = (fun τ : Equiv.Perm (Fin n) => τ.toWord.map g) ''
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) => τ.consecutiveStackSort P = π :
        Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))) := by
    ext t
    constructor
    · intro ht
      have hp : t.Perm (π.toWord.map g) := by
        rw [← show sc t = _ from ht]; exact (sc_perm t).symm
      obtain ⟨w, rfl⟩ : t ∈ Set.range (List.map g) := by
        rw [Set.range_list_map]
        intro x hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hx)
        exact ⟨y, rfl⟩
      have hw : w.Perm (List.finRange n) :=
        ((List.map_perm_map_iff hg).1 hp).trans π.perm_toWord_finRange
      refine ⟨Equiv.Perm.ofWord w hw, ?_, by simp⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      apply Equiv.Perm.toWord_injective
      apply List.map_injective_iff.2 hg
      rw [Equiv.Perm.toWord_consecutiveStackSort, map_sort P g h1 h2, Equiv.Perm.toWord_ofWord]
      exact ht
    · rintro ⟨τ, hτ, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hτ
      change sc (τ.toWord.map g) = _
      rw [← map_sort P g h1 h2, ← Equiv.Perm.toWord_consecutiveStackSort, hτ]
  rw [e, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard] at key
  exact_mod_cast key

theorem fertility_213 {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    π.consecutiveFertility {PatternPerm.perm213} = fert (π.toWord.map Fin.val) := by
  refine fertility_eq _ hn _ Fin.val_injective (fun x a => ?_) (fun x a b s => ?_) π
  · rw [List.hasConsecutiveTopSet_singleton_iff]
    exact List.hasConsecutiveTop_of_length_lt (show 1 < 3 - 1 by decide)
  · rw [List.hasConsecutiveTopSet_singleton_iff, List.hasConsecutiveTop_perm213_iff]
    rfl

theorem fertility_231 {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    π.consecutiveFertility {PatternPerm.perm231} =
      fert (π.toWord.map fun i => (Fin.rev i).val) := by
  refine fertility_eq _ hn _ (Fin.val_injective.comp Fin.rev_injective) (fun x a => ?_)
    (fun x a b s => ?_) π
  · rw [List.hasConsecutiveTopSet_singleton_iff]
    exact List.hasConsecutiveTop_of_length_lt (show 1 < 3 - 1 by decide)
  · rw [List.hasConsecutiveTopSet_singleton_iff, List.hasConsecutiveTop_perm231_iff]
    change b < x ∧ x < a ↔ Fin.rev a < Fin.rev x ∧ Fin.rev x < Fin.rev b
    rw [Fin.rev_lt_rev, Fin.rev_lt_rev]
    exact and_comm

/-- Every fertility on `n` letters, for either pattern, is `fert` of a word with `n` distinct
letters. -/
theorem exists_word {n : ℕ} (hn : 2 ≤ n) (σ : PatternPerm)
    (hσ : σ ∈ ({PatternPerm.perm213, PatternPerm.perm231} : Finset PatternPerm))
    (π : Equiv.Perm (Fin n)) :
    ∃ l : List ℕ, l.length = n ∧ l.Nodup ∧ π.consecutiveFertility {σ} = fert l := by
  rcases Finset.mem_insert.1 hσ with rfl | h
  · exact ⟨_, by simp, π.nodup_toWord.map Fin.val_injective, fertility_213 hn π⟩
  · rw [Finset.mem_singleton.1 h]
    exact ⟨_, by simp, π.nodup_toWord.map (Fin.val_injective.comp Fin.rev_injective),
      fertility_231 hn π⟩

end Km
