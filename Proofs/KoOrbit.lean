import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Ring

/-!
# Orbits of run-length expansion (two conjectures of B. Shen)

The two letters are `true` and `false`, with the integer values `V true` and `V false`.
`act V k c` is the map `t ↦ C(c, t)` of Shen on sequences `t` (first `k` terms).
-/

namespace Kolakoski

open Equiv Function

/-- The map `t ↦ C(c, t)`: the first term is replaced by the other letter, and the map of the
old first term, raised to the power `c`, is applied to the rest. Only `k` terms are changed. -/
def act (V : Bool → ℤ) : ℕ → ℤ → Perm (List Bool)
  | 0, _ => 1
  | k + 1, c =>
    { toFun := fun t => match t with
        | [] => []
        | x :: t => (!x) :: (act V k (V x) ^ c) t
      invFun := fun t => match t with
        | [] => []
        | x :: t => (!x) :: (act V k (V (!x)) ^ (-c)) t
      left_inv := by rintro (_ | ⟨x, t⟩) <;> simp
      right_inv := by rintro (_ | ⟨x, t⟩) <;> simp }

variable (V : Bool → ℤ)

/-- A word is a list of values with a sign; the sign `false` means the inverse map. -/
abbrev Word := List (ℤ × Bool)

def lt (k : ℕ) (l : ℤ × Bool) : Perm (List Bool) := if l.2 then act V k l.1 else (act V k l.1)⁻¹

/-- The maps of the letters of `w` are applied from left to right. -/
def ev (k : ℕ) (w : Word) (t : List Bool) : List Bool := w.foldl (fun t l => lt V k l t) t

/-- The `c`-th power of the letter `y`. -/
def rep (y : Bool) (c : ℤ) : Word := List.replicate c.natAbs (V y, decide (0 ≤ c))

/-- The signed expansion of a word with starting letter `x`. -/
def S : Bool → Word → Word
  | _, [] => []
  | x, (c, e) :: w => rep V (if e then x else !x) (if e then c else -c) ++ S (!x) w

lemma ev_append (k : ℕ) (u v : Word) (t : List Bool) :
    ev V k (u ++ v) t = ev V k v (ev V k u t) := List.foldl_append

lemma ev_replicate (k n : ℕ) (l : ℤ × Bool) (t : List Bool) :
    ev V k (List.replicate n l) t = (lt V k l ^ n) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, pow_succ, Perm.mul_apply, ← ih]
    rfl

lemma ev_rep (k : ℕ) (y : Bool) (c : ℤ) (t : List Bool) :
    ev V k (rep V y c) t = (act V k (V y) ^ c) t := by
  unfold rep
  rw [ev_replicate]
  cases c with
  | ofNat n => simp [lt]
  | negSucc n =>
    have h : ¬ (0 ≤ Int.negSucc n) := by simp
    simp [lt, zpow_negSucc]

lemma lt_cons (k : ℕ) (c : ℤ) (e x : Bool) (t : List Bool) :
    lt V (k + 1) (c, e) (x :: t)
      = (!x) :: ev V k (rep V (if e then x else !x) (if e then c else -c)) t := by
  rw [ev_rep]
  cases e <;> rfl

lemma ev_cons (k : ℕ) (w : Word) (x : Bool) (t : List Bool) :
    ev V (k + 1) w (x :: t) = (x ^^ w.length.bodd) :: ev V k (S V x w) t := by
  induction w generalizing x t with
  | nil => simp [ev, S]
  | cons l w ih =>
    obtain ⟨c, e⟩ := l
    have h : ev V (k + 1) ((c, e) :: w) (x :: t)
        = ev V (k + 1) w (lt V (k + 1) (c, e) (x :: t)) := rfl
    rw [h, lt_cons, ih, S, ev_append]
    congr 1
    simp [Nat.bodd_succ]

lemma S_append (x : Bool) (u v : Word) :
    S V x (u ++ v) = S V x u ++ S V (x ^^ u.length.bodd) v := by
  induction u generalizing x with
  | nil => simp [S]
  | cons l u ih =>
    obtain ⟨c, e⟩ := l
    simp only [List.cons_append, S, ih, List.append_assoc, List.length_cons, Nat.bodd_succ]
    congr 3
    cases x <;> cases u.length.bodd <;> rfl

lemma rep_reverse (y : Bool) (c : ℤ) : (rep V y c).reverse = rep V y c := List.reverse_replicate ..

lemma S_reverse (x : Bool) (w : Word) :
    S V x w.reverse = (S V (x ^^ !w.length.bodd) w).reverse := by
  induction w generalizing x with
  | nil => simp [S]
  | cons l w ih =>
    obtain ⟨c, e⟩ := l
    have h1 : (x ^^ !(w.length + 1).bodd) = (x ^^ w.length.bodd) := by simp [Nat.bodd_succ]
    have h2 : (!(x ^^ w.length.bodd)) = (x ^^ !w.length.bodd) := by
      cases x <;> cases w.length.bodd <;> rfl
    rw [List.reverse_cons, S_append, ih, List.length_cons, h1, List.length_reverse]
    simp only [S, List.append_nil, List.reverse_append, rep_reverse, h2]

/-- The parity of the number of odd values in a word. -/
def od : Word → Bool
  | [] => false
  | (c, _) :: w => c.natAbs.bodd ^^ od w

lemma od_append (u v : Word) : od (u ++ v) = (od u ^^ od v) := by
  induction u with
  | nil => simp [od]
  | cons l u ih => obtain ⟨c, e⟩ := l; simp [od, ih]

lemma od_reverse (w : Word) : od w.reverse = od w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨c, e⟩ := l
    rw [List.reverse_cons, od_append, ih]
    simp [od, Bool.xor_comm]

lemma length_S (x : Bool) (w : Word) : (S V x w).length.bodd = od w := by
  induction w generalizing x with
  | nil => simp [S, od]
  | cons l w ih =>
    obtain ⟨c, e⟩ := l
    rw [S, List.length_append, Nat.bodd_add, ih, od]
    cases e <;> simp [rep]

/-- One step of the induction. If `q` is a palindrome of even length and `V true = ±1`, then the
square of the word `(V true) q` fixes the first two terms `true, y`, and it acts on the rest as
a word of the same form. -/
lemma step (hm : V true = 1 ∨ V true = -1) (hn : (V false).natAbs.bodd = false) (q : Word)
    (hq : q.reverse = q) (hl : q.length.bodd = false) :
    ∃ q' : Word, q'.reverse = q' ∧ q'.length.bodd = false ∧ ∀ k t,
      ev V (k + 2) (((V true, true) :: q) ++ ((V true, true) :: q))
        (true :: decide (V true = 1) :: t)
      = true :: decide (V true = 1) :: ev V k ((V true, true) :: q') t := by
  have hS : S V true q = (S V false q).reverse := by
    have h := S_reverse V true q
    rw [hq, hl] at h
    exact h
  have key : ∀ (z s : Bool), let W := S V false q ++ (V false, s) :: (S V false q).reverse
      (S V z W).reverse = S V z W ∧ (S V z W).length.bodd = false := by
    intro z s W
    have hW : W.reverse = W := by simp [W]
    have hWl : W.length.bodd = true := by
      simp [W, Nat.bodd_add, Nat.bodd_succ]
    constructor
    · have h := S_reverse V z W
      rw [hW, hWl] at h
      simpa using h.symm
    · rw [length_S, od_append, od, od_reverse, hn]
      simp
  have hlen : (((V true, true) :: q) ++ ((V true, true) :: q)).length.bodd = false := by
    simp [Nat.bodd_add]
  have hodd : (true ^^ ((V true, true) :: q).length.bodd) = false := by
    simp [Nat.bodd_succ, hl]
  rcases hm with hm | hm
  · refine ⟨_, (key false true).1, (key false true).2, fun k t => ?_⟩
    have hu : S V true (((V true, true) :: q) ++ ((V true, true) :: q))
        = (V true, true) :: (S V false q ++ (V false, true) :: (S V false q).reverse) := by
      rw [S_append, hodd]
      simp [S, rep, hm, hS]
    rw [ev_cons, hlen, hu, ev_cons]
    have h2 : ((V true, true) :: (S V false q ++ (V false, true) ::
        (S V false q).reverse)).length.bodd = false := by
      simp [Nat.bodd_add, Nat.bodd_succ]
    rw [h2]
    simp [S, rep, hm]
  · refine ⟨_, (key true false).1, (key true false).2, fun k t => ?_⟩
    have hu : S V true (((V true, true) :: q) ++ ((V true, true) :: q))
        = (V true, false) :: (S V false q ++ (V false, false) :: (S V false q).reverse) := by
      rw [S_append, hodd]
      simp [S, rep, hm, hS]
    rw [ev_cons, hlen, hu, ev_cons]
    have h2 : ((V true, false) :: (S V false q ++ (V false, false) ::
        (S V false q).reverse)).length.bodd = false := by
      simp [Nat.bodd_add, Nat.bodd_succ]
    rw [h2]
    simp [S, rep, hm]

/-- If `f` changes the first term and `f²` fixes the first two terms of `true, y, t` and acts as
`g` on the rest, then the period doubles. -/
lemma period_double (f g : List Bool → List Bool) (y : Bool) (t : List Bool)
    (h1 : ∀ x s, ∃ s', f (x :: s) = (!x) :: s')
    (h2 : ∀ s, f (f (true :: y :: s)) = true :: y :: g s) :
    minimalPeriod f (true :: y :: t) = 2 * minimalPeriod g t := by
  have head : ∀ k x s, ∃ s', f^[k] (x :: s) = (x ^^ k.bodd) :: s' := by
    intro k
    induction k with
    | zero => intro x s; exact ⟨s, by simp⟩
    | succ k ih =>
      intro x s
      obtain ⟨s', hs⟩ := h1 x s
      obtain ⟨s'', hs'⟩ := ih (!x) s'
      refine ⟨s'', ?_⟩
      rw [iterate_succ_apply, hs, hs', Nat.bodd_succ]
      cases x <;> cases k.bodd <;> rfl
  have even : ∀ l s, f^[2 * l] (true :: y :: s) = true :: y :: g^[l] s := by
    intro l
    induction l with
    | zero => intro s; rfl
    | succ l ih =>
      intro s
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, iterate_succ_apply, iterate_succ_apply, h2, ih,
        iterate_succ_apply]
  apply Nat.dvd_antisymm
  · apply IsPeriodicPt.minimalPeriod_dvd
    have h : g^[minimalPeriod g t] t = t := isPeriodicPt_minimalPeriod g t
    change f^[_] _ = _
    rw [even, h]
  · have h : f^[minimalPeriod f (true :: y :: t)] (true :: y :: t) = true :: y :: t :=
      isPeriodicPt_minimalPeriod f _
    obtain ⟨s', hs⟩ := head (minimalPeriod f (true :: y :: t)) true (y :: t)
    have hb : (minimalPeriod f (true :: y :: t)).bodd = false := by
      rw [h] at hs
      have := (List.cons.inj hs).1
      revert this
      cases (minimalPeriod f (true :: y :: t)).bodd <;> simp
    obtain ⟨l, hl⟩ : ∃ l, minimalPeriod f (true :: y :: t) = 2 * l := by
      refine ⟨(minimalPeriod f (true :: y :: t)).div2, ?_⟩
      have := Nat.bodd_add_div2 (minimalPeriod f (true :: y :: t))
      rw [hb] at this
      simpa using this.symm
    rw [hl] at h ⊢
    rw [even] at h
    refine Nat.mul_dvd_mul_left 2 (IsPeriodicPt.minimalPeriod_dvd ?_)
    exact (List.cons.inj (List.cons.inj h).2).2

/-- The sequence `true, y, true, y, ..., true` with `2 * j + 1` terms. -/
def tt (y : Bool) : ℕ → List Bool
  | 0 => [true]
  | j + 1 => true :: y :: tt y j

/-- **Main theorem.** The orbit of `tt` with `2 * j + 1` terms has length `2 ^ (j + 1)`. -/
theorem period_ev (hm : V true = 1 ∨ V true = -1) (hn : Even (V false)) (j : ℕ) (q : Word)
    (hq : q.reverse = q) (hl : Even q.length) :
    minimalPeriod (ev V (2 * j + 1) ((V true, true) :: q)) (tt (decide (V true = 1)) j)
      = 2 ^ (j + 1) := by
  have hn' : (V false).natAbs.bodd = false := by
    obtain ⟨r, hr⟩ := hn.natAbs
    rw [hr, Nat.bodd_add]; simp
  have hl' : q.length.bodd = false := by
    obtain ⟨r, hr⟩ := hl
    rw [hr, Nat.bodd_add]; simp
  clear hn hl
  have flip : ∀ (q : Word), q.length.bodd = false → ∀ k x s, ∃ s',
      ev V (k + 1) ((V true, true) :: q) (x :: s) = (!x) :: s' := by
    intro q hl k x s
    refine ⟨ev V k (S V x ((V true, true) :: q)) s, (ev_cons V k _ x s).trans ?_⟩
    rw [List.length_cons, Nat.bodd_succ, hl]
    cases x <;> rfl
  induction j generalizing q with
  | zero =>
    have h1 := ev_cons V 0 ((V true, true) :: q) true []
    have h2 := ev_cons V 0 ((V true, true) :: q) false []
    have e0 : ∀ w : Word, ev V 0 w [] = [] := by
      intro w
      induction w with
      | nil => rfl
      | cons l w ih =>
        have : lt V 0 l [] = [] := by unfold lt; split <;> rfl
        change ev V 0 w (lt V 0 l []) = []
        rw [this, ih]
    rw [e0, List.length_cons, Nat.bodd_succ, hl'] at h1 h2
    change minimalPeriod (ev V 1 _) [true] = 2
    have hp : IsPeriodicPt (ev V 1 ((V true, true) :: q)) 2 [true] := by
      change ev V 1 _ (ev V 1 _ [true]) = [true]
      rw [h1]; exact h2
    rcases (Nat.dvd_prime Nat.prime_two).1 hp.minimalPeriod_dvd with h | h
    · rw [minimalPeriod_eq_one_iff_isFixedPt] at h
      have h' : ev V 1 ((V true, true) :: q) [true] = [true] := h
      rw [h1] at h'
      simp at h'
    · exact h
  | succ j ih =>
    obtain ⟨q', h1, h2, h3⟩ := step V hm hn' q hq hl'
    have := period_double (ev V (2 * j + 1 + 2) ((V true, true) :: q))
      (ev V (2 * j + 1) ((V true, true) :: q')) (decide (V true = 1)) (tt (decide (V true = 1)) j)
      (flip q hl' (2 * j + 1 + 1)) (fun s => by rw [← ev_append]; exact h3 (2 * j + 1) s)
    rw [ih q' h1 h2] at this
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, tt, this]
    ring

end Kolakoski
