import Proofs.WoMain
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi

/-!
# Depth is not always realized by a reduced factorization

E. Bagno, R. Biagioli, M. Novick, A. Woo, "Depth in classical Coxeter groups", J. Algebraic Combin. 44
(2016), arXiv:1507.01180, Question 6.5.  The example is in the affine symmetric group with three
generators.
-/

namespace GoodWord
open Finset

/-- The Cartan matrix of the affine symmetric group with three generators. -/
def A2 : Matrix (Fin 3) (Fin 3) ℤ := fun i j => if i = j then 2 else -1

theorem A2_cartan : Cartan A2 fun _ => 1 := ⟨by decide,
  fun i j h => by simp [A2, h], by decide, by decide⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℤ}

/-- If only the last letter of every beginning of `w` is a descent, then `w` is the only reduced word
for its element. -/
theorem unique_red (h : Cartan A d) (w : List ι)
    (H : ∀ p y q, w = p ++ [y] ++ q → ∀ x, act A (p ++ [y]) (al x) ≤ 0 ↔ x = y) :
    ∀ v, act A v = act A w → Red A v → v = w := by
  induction w using List.reverseRecOn with
  | nil =>
    intro v hv hr
    have := hr [] hv.symm
    exact List.length_eq_zero_iff.1 (Nat.le_zero.1 this)
  | append_singleton p y ih =>
    intro v hv hr
    have H1 := H p y [] (by simp)
    rcases List.eq_nil_or_concat v with rfl | ⟨v, x, rfl⟩
    · have := (H1 y).2 rfl
      rw [← hv, act_nil] at this
      have := this y
      rw [al_self] at this
      exact absurd this (by simp)
    rw [List.concat_eq_append] at hv hr ⊢
    have hx : x = y := by
      refine (H1 x).1 ?_
      rw [← hv, act_append, act_cons, act_nil, rf_al h, act_neg]
      exact neg_nonpos.2 (red_nonneg h _ v x rfl hr)
    subst hx
    rw [ih (fun p' y' q e => H p' y' (q ++ [x]) (by rw [e]; simp)) v ?_ hr.left]
    rw [← act_cancel h v x, ← act_cancel h p x]
    funext z
    rw [act_append (v ++ [x]), act_append (p ++ [x]), hv]

/-- The example. -/
def w7 : List (Fin 3) := [0, 1, 2, 0, 1, 2, 0]

theorem w7_unique (v : List (Fin 3)) (hv : act A2 v = act A2 w7) (hr : Red A2 v) : v = w7 := by
  refine unique_red A2_cartan w7 (fun p y q e => ?_) v hv hr
  have key : ∀ k < 7, ∀ y, w7[k]? = some y → ∀ x, act A2 (w7.take k ++ [y]) (al x) ≤ 0 ↔ x = y := by
    decide
  have l : p.length < 7 := by
    have := congrArg List.length e
    simp [w7] at this; omega
  have := key p.length l y (by rw [e]; simp)
  rwa [show w7.take p.length = p by rw [e]; simp] at this

theorem w7_red : Red A2 w7 := by
  obtain ⟨v, h1, h2⟩ := exists_red (A := A2) w7
  rwa [w7_unique v h1 h2] at h2

/-- The reduced words of the example contain no factor `s r s`. -/
theorem w7_avoid (v : List (Fin 3)) (hv : act A2 v = act A2 w7) (hr : Red A2 v) (a b : List (Fin 3))
    (s r : Fin 3) : v ≠ a ++ [s, r, s] ++ b := by
  rw [w7_unique v hv hr]
  intro e
  have key : ∀ k < 7, ∀ s r, ¬ (w7[k]? = some s ∧ w7[k + 1]? = some r ∧ w7[k + 2]? = some s) := by
    decide
  have l : a.length < 7 := by
    have := congrArg List.length e
    simp [w7] at this; omega
  refine key a.length l s r ⟨?_, ?_, ?_⟩ <;> rw [e] <;> simp

/-- The depth of the reflection with the word `u i u⁻¹` is at most `u.length + 1`.  The example is a
product of reflections with the depths at most 2, 1, and 3, and its length is 7. -/
theorem w7_depth : act A2 ([0] ++ 1 :: [0]) ∘ act A2 ([] ++ 2 :: []) ∘
    act A2 ([0, 1] ++ 2 :: [1, 0]) = act A2 w7 := by
  have : act A2 ([0, 1, 0] ++ [2] ++ [0, 1, 2, 1, 0]) = act A2 w7 := by
    have key : ∀ i, act A2 ([0, 1, 0] ++ [2] ++ [0, 1, 2, 1, 0]) (al i) = act A2 w7 (al i) := by
      decide
    funext x
    have e : x = x 0 • al 0 + x 1 • al 1 + x 2 • al 2 := by
      funext j; fin_cases j <;> simp [al]
    rw [e]
    simp only [act_add, act_smul, key]
  rw [← this]
  funext x
  rw [act_append, act_append]; rfl

/-- **The answer to Question 6.5 of Bagno, Biagioli, Novick, and Woo is no.**  The length of the
element `w7` is 7.  It is a product of three reflections `u i u⁻¹` with `∑ (|u| + 1) = 6`, so its depth is
at most 6.  But if it is a product of reflections with reduced words `v` such that the lengths of
these words sum up to 7, then the sum of the depths `(|v| + 1) / 2` is 7. -/
theorem depth_not_reduced : Red A2 w7 ∧ w7.length = 7 ∧
    (∃ l : List (List (Fin 3) × Fin 3),
      act A2 (l.map fun p => p.1 ++ p.2 :: p.1.reverse).flatten = act A2 w7 ∧
        (l.map fun p => p.1.length + 1).sum = 6) ∧
    ∀ l : List (List (Fin 3)), (∀ v ∈ l, Red A2 v ∧ ∃ u i, act A2 v = act A2 (u ++ i :: u.reverse)) →
      act A2 l.flatten = act A2 w7 → (l.map List.length).sum = 7 →
        (l.map fun v => (v.length + 1) / 2).sum = 7 := by
  refine ⟨w7_red, rfl, ⟨[([0], 1), ([], 2), ([0, 1], 2)], ?_, rfl⟩, ?_⟩
  · rw [← w7_depth]
    funext x
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      act_append, Function.comp_apply]
    rfl
  intro l hl e1 e2
  have e3 : l.flatten = w7 := by
    refine w7_unique _ e1 (w7_red.of_eq e1 ?_)
    rw [List.length_flatten, e2]; rfl
  have key : ∀ k < 8, ∀ j < 8, j = 0 ∨ j = 1 ∨ 7 < k + j ∨
      ¬ ∀ i, act A2 ((w7.drop k).take j) (act A2 ((w7.drop k).take j) (al i)) = al i := by
    decide
  have one : ∀ v ∈ l, v.length = 1 := by
    intro v hv
    obtain ⟨_, u, i, e4⟩ := hl v hv
    have inv : ∀ x, act A2 v (act A2 v x) = x := by
      intro x
      rw [e4]
      simp only [act_append, act_cons, act_rev A2_cartan, rf_rf A2_cartan, act_rev' A2_cartan]
    have p := parity A2_cartan e4
    simp only [List.length_append, List.length_cons, List.length_reverse] at p
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hv
    rw [List.flatten_append, List.flatten_cons] at e3
    by_contra hc
    have l7 : a.flatten.length + v.length + b.flatten.length = 7 := by
      have := congrArg List.length e3
      simp only [List.length_append] at this
      rw [show w7.length = 7 from rfl] at this; omega
    rcases key a.flatten.length (by omega) v.length (by omega) with c | c | c | c
    · omega
    · omega
    · omega
    refine c fun i => ?_
    have : (w7.drop a.flatten.length).take v.length = v := by rw [← e3]; simp
    rw [this]; exact inv _
  have : ∀ l : List (List (Fin 3)), (∀ v ∈ l, v.length = 1) →
      (l.map fun v => (v.length + 1) / 2).sum = (l.map List.length).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons v l ih =>
      intro h
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, h v (by simp),
        ih fun u hu => h u (by simp [hu])]
  rw [this l one, e2]

end GoodWord
