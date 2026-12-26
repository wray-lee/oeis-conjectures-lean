import Proofs.WoPos
import Mathlib.Tactic.LinearCombination

/-!
# Deletion of letters, reflections and their roots
-/

namespace GoodWord
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℤ}

/-! ### The invariant form -/

/-- The invariant bilinear form. -/
def bf (A : Matrix ι ι ℤ) (d x y : ι → ℤ) : ℤ := ∑ r, x r * (d r * pr A r y)

theorem bf_add (x x' y : ι → ℤ) : bf A d (x + x') y = bf A d x y + bf A d x' y := by
  simp only [bf, Pi.add_apply, add_mul, sum_add_distrib]

theorem bf_smul (c : ℤ) (x y : ι → ℤ) : bf A d (c • x) y = c * bf A d x y := by
  simp only [bf, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem bf_al (s : ι) (y : ι → ℤ) : bf A d (al s) y = d s * pr A s y := by
  simp [bf, al, Pi.single_apply]

theorem bf_symm (h : Cartan A d) (x y : ι → ℤ) : bf A d x y = bf A d y x := by
  simp only [bf, pr, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  have := h.sym s r
  linear_combination x s * y r * this

theorem bf_rf (h : Cartan A d) (s : ι) (x y : ι → ℤ) :
    bf A d (rf A s x) (rf A s y) = bf A d x y := by
  have e : ∀ z, rf A s z = z + (- pr A s z) • al s := fun z => by
    rw [neg_smul, ← sub_eq_add_neg]; rfl
  rw [e x, e y, bf_add, bf_smul, bf_symm h x, bf_add, bf_smul, bf_al, bf_al, pr_add, pr_smul, pr_al,
    h.diag, bf_symm h y x]
  ring

theorem bf_act (h : Cartan A d) (w : List ι) (x y : ι → ℤ) :
    bf A d (act A w x) (act A w y) = bf A d x y := by
  induction w with
  | nil => rfl
  | cons s w ih => rw [act_cons, act_cons, bf_rf h, ih]

/-! ### Reflections -/

/-- A nonnegative root that is a multiple of a simple root is this simple root. -/
theorem root_simple (h : Cartan A d) {u : List ι} {i s : ι} (h0 : 0 ≤ act A u (al i))
    (h1 : ∀ r, r ≠ s → act A u (al i) r = 0) : act A u (al i) = al s := by
  have e : act A u (al i) = (act A u (al i) s) • al s := by
    funext r
    by_cases hr : r = s
    · subst hr; simp [al_self]
    · simp [h1 r hr, al_ne hr]
  have e2 := act_rev h u (al i)
  rw [e, act_smul] at e2
  have e3 := congrFun e2 i
  rw [al_self, Pi.smul_apply, smul_eq_mul] at e3
  have : act A u (al i) s = 1 := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ e3) with c | c
    · exact c
    · have := h0 s; simp only [Pi.zero_apply] at this; omega
  rw [e, this, one_smul]

/-- A reflection with a simple root is the simple reflection. -/
theorem refl_simple (h : Cartan A d) {u : List ι} {i s : ι} (h1 : act A u (al i) = al s) :
    act A (u ++ i :: u.reverse) = rf A s := by
  funext x
  have a1 := bf_act h u (al i) (al i)
  rw [h1, bf_al, bf_al, pr_al, pr_al, h.diag, h.diag] at a1
  have a2 := bf_act h u (al i) (act A u.reverse x)
  rw [h1, act_rev' h, bf_al, bf_al] at a2
  have a3 : d s = d i := by omega
  rw [a3] at a2
  have a4 := mul_left_cancel₀ (h.pos i).ne' a2
  rw [act_append, act_cons]
  rw [show rf A i (act A u.reverse x) = act A u.reverse x + (- pr A i (act A u.reverse x)) • al i by
    rw [neg_smul, ← sub_eq_add_neg]; rfl, act_add, act_smul, act_rev' h, h1, ← a4, neg_smul,
    ← sub_eq_add_neg]
  rfl

theorem move (h : Cartan A d) {b : List ι} {x s : ι} (h1 : act A b (al x) = al s) :
    act A (s :: b) = act A (b ++ [x]) := by
  funext y
  rw [act_cons, ← refl_simple h h1, act_append, act_cons, act_rev h, act_append]
  rfl

/-! ### Deletion -/

/-- A word that makes a simple root nonpositive has a letter where the sign changes. -/
theorem crossing (h : Cartan A d) (x : ι) (z : List ι) (hz : act A z (al x) ≤ 0) :
    ∃ a s b, z = a ++ s :: b ∧ act A b (al x) = al s := by
  induction z with
  | nil =>
    have := hz x
    rw [act_nil, al_self] at this
    exact absurd this (by simp)
  | cons s z ih =>
    rcases nonneg_or h z x with c | c
    · refine ⟨[], s, z, rfl, root_simple h c fun r hr => le_antisymm ?_ (c r)⟩
      have := hz r
      rwa [act_cons, rf_ne hr] at this
    · obtain ⟨a, s', b, rfl, e⟩ := ih c
      exact ⟨s :: a, s', b, rfl, e⟩

/-- Every word contains a reduced word for the same element as a subword. -/
theorem red_sublist (h : Cartan A d) (w : List ι) :
    ∃ z, z.Sublist w ∧ act A z = act A w ∧ Red A z := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], List.Sublist.refl _, rfl, fun v _ => Nat.zero_le _⟩
  | append_singleton w x ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    have e : act A (z ++ [x]) = act A (w ++ [x]) := by
      funext y; rw [act_append, act_append, h2]
    by_cases hr : Red A (z ++ [x])
    · exact ⟨z ++ [x], h1.append (List.Sublist.refl _), e, hr⟩
    obtain ⟨a, s, b, rfl, c⟩ := crossing h x z (not_red_nonpos h h3 hr)
    have e2 : act A (a ++ b) = act A (a ++ s :: b ++ [x]) := by
      funext y
      rw [List.append_assoc, act_append, act_append, List.cons_append, act_cons, ← move h c,
        act_cons, rf_rf h]
    obtain ⟨v, a1, a2, a3, _⟩ := drop_red h h3 hr
    refine ⟨a ++ b, ?_, e2.trans e, a3.left.of_eq (e2.trans a1.symm) ?_⟩
    · exact ((List.Sublist.refl a).append (List.sublist_cons_self s b)).trans
        (h1.trans (List.sublist_append_left _ _))
    · simp only [List.length_append, List.length_cons] at a2 ⊢; omega

end GoodWord
