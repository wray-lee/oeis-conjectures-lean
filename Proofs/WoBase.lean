import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Words in simple reflections acting on the root lattice

`A` is a symmetrizable generalized Cartan matrix, `A s r` is the value of the simple root `r` on the
simple coroot `s`.  The simple reflection `s` maps `x` to `x - (∑ r, A s r * x r) α_s`.
-/

namespace GoodWord
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A generalized Cartan matrix with a symmetrizer. -/
structure Cartan (A : Matrix ι ι ℤ) (d : ι → ℤ) : Prop where
  diag : ∀ i, A i i = 2
  off : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∀ i, 0 < d i
  sym : ∀ i j, d i * A i j = d j * A j i

/-- The simple root `i`. -/
def al (i : ι) : ι → ℤ := Pi.single i 1

/-- The value of `x` on the simple coroot `s`. -/
def pr (A : Matrix ι ι ℤ) (s : ι) (x : ι → ℤ) : ℤ := ∑ r, A s r * x r

/-- The simple reflection `s`. -/
def rf (A : Matrix ι ι ℤ) (s : ι) (x : ι → ℤ) : ι → ℤ := x - pr A s x • al s

/-- The action of a word. -/
def act (A : Matrix ι ι ℤ) (w : List ι) (x : ι → ℤ) : ι → ℤ := w.foldr (rf A) x

/-- No shorter word acts in the same way. -/
def Red (A : Matrix ι ι ℤ) (w : List ι) : Prop :=
  ∀ v : List ι, act A v = act A w → w.length ≤ v.length

variable {A : Matrix ι ι ℤ} {d : ι → ℤ}

theorem al_self (i : ι) : al i i = 1 := by simp [al]
theorem al_ne {i j : ι} (h : j ≠ i) : al i j = 0 := by simp [al, h]
theorem al_nonneg (i : ι) : 0 ≤ al i := fun j => by
  by_cases h : j = i
  · subst h; rw [al_self]; exact zero_le_one
  · rw [al_ne h]; exact le_rfl

theorem pr_add (s : ι) (x y : ι → ℤ) : pr A s (x + y) = pr A s x + pr A s y := by
  simp only [pr, Pi.add_apply, mul_add, sum_add_distrib]

theorem pr_smul (s : ι) (c : ℤ) (x : ι → ℤ) : pr A s (c • x) = c * pr A s x := by
  simp only [pr, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun r _ => by ring

theorem pr_al (s r : ι) : pr A s (al r) = A s r := by
  simp [pr, al, Pi.single_apply]

theorem rf_add (s : ι) (x y : ι → ℤ) : rf A s (x + y) = rf A s x + rf A s y := by
  funext i; simp only [rf, pr_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem rf_smul (s : ι) (c : ℤ) (x : ι → ℤ) : rf A s (c • x) = c • rf A s x := by
  funext i; simp only [rf, pr_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem rf_ne {s r : ι} (h : r ≠ s) (x : ι → ℤ) : rf A s x r = x r := by
  simp [rf, al_ne h]

theorem rf_at (s : ι) (x : ι → ℤ) : rf A s x s = x s - pr A s x := by
  simp [rf, al_self]

theorem rf_al (h : Cartan A d) (s : ι) : rf A s (al s) = -al s := by
  funext i; simp only [rf, pr_al, h.diag, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

theorem rf_rf (h : Cartan A d) (s : ι) (x : ι → ℤ) : rf A s (rf A s x) = x := by
  have : pr A s (rf A s x) = - pr A s x := by
    rw [rf, sub_eq_add_neg, ← neg_smul, pr_add, pr_smul, pr_al, h.diag]; ring
  funext i
  rw [rf, this]; simp only [rf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem act_nil (x : ι → ℤ) : act A [] x = x := rfl
theorem act_cons (s : ι) (w : List ι) (x : ι → ℤ) : act A (s :: w) x = rf A s (act A w x) := rfl
theorem act_append (u v : List ι) (x : ι → ℤ) : act A (u ++ v) x = act A u (act A v x) := by
  simp [act, List.foldr_append]

theorem act_add (w : List ι) (x y : ι → ℤ) : act A w (x + y) = act A w x + act A w y := by
  induction w with
  | nil => rfl
  | cons s w ih => rw [act_cons, act_cons, act_cons, ih, rf_add]

theorem act_smul (w : List ι) (c : ℤ) (x : ι → ℤ) : act A w (c • x) = c • act A w x := by
  induction w with
  | nil => rfl
  | cons s w ih => rw [act_cons, act_cons, ih, rf_smul]

theorem act_neg (w : List ι) (x : ι → ℤ) : act A w (-x) = - act A w x := by
  have := act_smul (A := A) w (-1) x
  simpa using this

theorem act_rev (h : Cartan A d) (w : List ι) (x : ι → ℤ) : act A w.reverse (act A w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [List.reverse_cons, act_append, act_cons, act_nil, act_cons, rf_rf h, ih]

theorem act_rev' (h : Cartan A d) (w : List ι) (x : ι → ℤ) : act A w (act A w.reverse x) = x := by
  have := act_rev h w.reverse x
  rwa [List.reverse_reverse] at this

/-- Replacing a factor of a word. -/
theorem act_mid {u u' : List ι} (h : act A u = act A u') (a b : List ι) :
    act A (a ++ u ++ b) = act A (a ++ u' ++ b) := by
  funext x; rw [act_append, act_append, act_append, act_append, h]

theorem act_cancel (h : Cartan A d) (w : List ι) (s : ι) : act A (w ++ [s] ++ [s]) = act A w := by
  funext x; rw [act_append, act_append]; exact congrArg _ (rf_rf h s x)

/-! ### Parity -/

theorem rf_mat (s : ι) (x : ι → ℤ) :
    rf A s x = (1 - Matrix.replicateCol Unit (al s) * Matrix.replicateRow Unit (A s)).mulVec x := by
  funext i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  simp only [rf, pr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.replicateCol_apply, Matrix.replicateRow_apply, univ_unique, sum_singleton]
  ring

theorem act_mat (h : Cartan A d) (w : List ι) : ∃ M : Matrix ι ι ℤ,
    (∀ x, act A w x = M.mulVec x) ∧ M.det = (-1) ^ w.length := by
  induction w with
  | nil => exact ⟨1, fun x => (Matrix.one_mulVec x).symm, by simp⟩
  | cons s w ih =>
    obtain ⟨M, h1, h2⟩ := ih
    refine ⟨(1 - Matrix.replicateCol Unit (al s) * Matrix.replicateRow Unit (A s)) * M,
      fun x => ?_, ?_⟩
    · rw [act_cons, h1, rf_mat, Matrix.mulVec_mulVec]
    · have : (1 - Matrix.replicateCol Unit (al s) * Matrix.replicateRow Unit (A s)).det = -1 := by
        rw [Matrix.det_one_sub_mul_comm]
        have := h.diag s
        simp [Matrix.mul_apply, al, Pi.single_apply, this]
      rw [Matrix.det_mul, this, h2, List.length_cons, pow_succ]; ring

theorem parity (h : Cartan A d) {u v : List ι} (e : act A u = act A v) :
    u.length % 2 = v.length % 2 := by
  obtain ⟨M, a1, a2⟩ := act_mat h u
  obtain ⟨M', b1, b2⟩ := act_mat h v
  have : M = M' := by
    ext i j
    have := congrFun (congrFun e (Pi.single j 1)) i
    rw [a1, b1] at this
    simpa using this
  rw [this, b2] at a2
  rcases Nat.even_or_odd u.length with p | p <;> rcases Nat.even_or_odd v.length with q | q
  · rw [Nat.even_iff] at p q; omega
  · rw [p.neg_one_pow, q.neg_one_pow] at a2; norm_num at a2
  · rw [p.neg_one_pow, q.neg_one_pow] at a2; norm_num at a2
  · rw [Nat.odd_iff] at p q; omega

/-! ### Reduced words -/

theorem exists_red (w : List ι) : ∃ v, act A v = act A w ∧ Red A v := by
  classical
  have ex : ∃ k, ∃ v : List ι, act A v = act A w ∧ v.length = k := ⟨_, w, rfl, rfl⟩
  obtain ⟨v, h1, h2⟩ := Nat.find_spec ex
  exact ⟨v, h1, fun u hu => by rw [h2]; exact Nat.find_min' ex ⟨u, hu.trans h1, rfl⟩⟩

theorem Red.of_eq {u v : List ι} (h : Red A u) (e : act A v = act A u)
    (hl : v.length ≤ u.length) : Red A v := fun x hx => hl.trans (h x (hx.trans e))

theorem Red.mid {a u b : List ι} (h : Red A (a ++ u ++ b)) : Red A u := fun v hv => by
  have := h (a ++ v ++ b) (act_mid hv a b)
  simp only [List.length_append] at this
  omega

theorem Red.left {a b : List ι} (h : Red A (a ++ b)) : Red A a := by
  apply Red.mid (a := []) (b := b); simpa using h

theorem Red.right {a b : List ι} (h : Red A (a ++ b)) : Red A b := by
  apply Red.mid (a := a) (b := []); simpa using h

theorem not_red_twice (h : Cartan A d) {w : List ι} {s : ι} : ¬ Red A (w ++ [s] ++ [s]) := by
  intro hr
  have := hr w (act_cancel h w s).symm
  simp at this

/-- If `v` is reduced and `v s` is not, then `v s` has a reduced word `v'` that is shorter than `v`, and
`v' s` is a reduced word for `v`. -/
theorem drop_red (h : Cartan A d) {v : List ι} (hv : Red A v) {s : ι} (hn : ¬ Red A (v ++ [s])) :
    ∃ v', act A v' = act A (v ++ [s]) ∧ v'.length + 1 = v.length ∧ Red A (v' ++ [s]) ∧
      act A (v' ++ [s]) = act A v := by
  obtain ⟨v', h1, h2⟩ := exists_red (A := A) (v ++ [s])
  have h3 : act A (v' ++ [s]) = act A v := by
    rw [← act_cancel h v s]; funext x; rw [act_append, act_append (v ++ [s]), h1]
  have a1 := hv _ h3
  have a2 := parity h h1
  have a3 : v'.length < (v ++ [s]).length := by
    by_contra hc
    exact hn (h2.of_eq h1.symm (by omega))
  simp only [List.length_append, List.length_singleton] at a1 a2 a3
  have : v'.length + 1 = v.length := by omega
  exact ⟨v', h1, this, hv.of_eq h3 (by simp [this]), h3⟩

end GoodWord
