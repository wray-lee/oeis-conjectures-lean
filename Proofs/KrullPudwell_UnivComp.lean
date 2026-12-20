import Proofs.KrullPudwell_Layered
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Compositions and layered permutations for Krull-Pudwell 1423 packing

Maps integer compositions to layered permutations and extracts an optimal
composition attaining the maximum `occ1423 (rdl q)` over all layered
permutations of `[1, ..., n]`.
-/

namespace KrullPudwell

def compPerm (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs => (List.range' s b).reverse ++ compPerm (s + b) bs

theorem compPerm_perm (s : ℕ) (c : List ℕ) :
    (compPerm s c).Perm (List.range' s c.sum) := by
  induction c generalizing s with
  | nil => simp [compPerm]
  | cons b bs ih =>
    have h := List.range'_append (s := s) (m := b) (n := bs.sum) (step := 1)
    rw [one_mul] at h
    rw [compPerm, List.sum_cons, ← h]
    exact (List.reverse_perm _).append (ih _)

theorem compPerm_length (s : ℕ) (c : List ℕ) : (compPerm s c).length = c.sum := by
  simpa using (compPerm_perm s c).length_eq

theorem comp_of_mem {s n : ℕ} {q : List ℕ} (h : q ∈ layeredFrom s n) :
    ∃ c : List ℕ, (∀ b ∈ c, 1 ≤ b) ∧ c.sum = n ∧ q = compPerm s c := by
  induction n using Nat.strong_induction_on generalizing s q with
  | _ n ih =>
    cases n with
    | zero =>
      simp [layeredFrom, wordsAux] at h
      exact ⟨[], by simp, rfl, h⟩
    | succ n =>
      rw [layeredFrom_succ] at h
      obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp h
      obtain ⟨t,hm,rfl⟩ := List.mem_map.mp ht
      have hb' := List.mem_range'_1.mp hb
      obtain ⟨c,hc,hs,rfl⟩ := ih (n+1-b) (by omega) hm
      refine ⟨b :: c, ?_, by rw [List.sum_cons, hs]; omega, rfl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hc x hx

private theorem bestWord (w : List (List ℕ)) (hw : w ≠ []) :
    ∃ p ∈ w, ∀ q ∈ w, occ1423 (rdl q) ≤ occ1423 (rdl p) := by
  induction w with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : xs = []
    · subst xs; exact ⟨x, by simp, by simp⟩
    obtain ⟨p,hp,hmax⟩ := ih he
    by_cases h : occ1423 (rdl x) ≤ occ1423 (rdl p)
    · refine ⟨p, List.mem_cons_of_mem _ hp, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h
      · exact hmax q hq
    · refine ⟨x, List.mem_cons_self, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_rfl
      · exact (hmax q hq).trans (by omega)

theorem bestComposition (n : ℕ) :
    ∃ c : List ℕ, (∀ b ∈ c, 1 ≤ b) ∧ c.sum = n ∧
      ∀ q : List ℕ, q.Perm (List.range' 1 n) → Layered q →
        occ1423 (rdl q) ≤ occ1423 (rdl (compPerm 1 c)) := by
  have hn : layeredFrom 1 n ≠ [] := by
    cases n with
    | zero => simp [layeredFrom, wordsAux]
    | succ n =>
      apply List.ne_nil_of_mem (a := (List.range' 1 (n+1)).reverse)
      rw [layeredFrom_succ]
      exact List.mem_flatMap.mpr ⟨n+1, List.mem_range'_1.mpr (by omega),
        List.mem_map.mpr ⟨[], by simp [layeredFrom, wordsAux], by simp⟩⟩
  obtain ⟨p,hp,hm⟩ := bestWord _ hn
  obtain ⟨c,hc,hs,rfl⟩ := comp_of_mem hp
  exact ⟨c,hc,hs,fun q h l => hm q (layered_mem_layeredFrom n 1 q h l)⟩

end KrullPudwell
