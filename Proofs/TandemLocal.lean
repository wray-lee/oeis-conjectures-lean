import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.SplitIfs

/-!
# Double-tandem walks: the local rule

A walk with steps `N, W, SE` (class `S`) and `E, S, NW` (class `T`) is recorded by the quadruple
`(a, b, c, d)` where `a, b` are the distances of the starting point, and `c, d` those of the end
point, from the smallest abscissa and the smallest ordinate.
-/

namespace Tandem

/-- The quadruple `(a, b, c, d)`. -/
abbrev Quad := ℕ × ℕ × ℕ × ℕ

/-- Effect of a new first step with increment `+1` on the pair (start, end), in one coordinate. -/
def up (u : ℕ × ℕ) : ℕ × ℕ := if u.1 = 0 then (0, u.2 + 1) else (u.1 - 1, u.2)

/-- Effect of a new first step with increment `-1`. -/
def down (u : ℕ × ℕ) : ℕ × ℕ := (u.1 + 1, u.2)

/-- The six steps. -/
inductive Step
  | N | W | SE | E | S | NW
  deriving DecidableEq, Repr

namespace Step

/-- `true` for the class `{N, W, SE}` and `false` for the class `{E, S, NW}`. -/
def cls : Step → Bool
  | N | W | SE => true
  | E | S | NW => false

/-- The increment of the abscissa. -/
def dx : Step → ℤ
  | N => 0 | W => -1 | SE => 1 | E => 1 | S => 0 | NW => -1

/-- The increment of the ordinate. -/
def dy : Step → ℤ
  | N => 1 | W => 0 | SE => -1 | E => 0 | S => -1 | NW => 1

/-- Effect of a new first step on the quadruple. -/
def act (s : Step) (v : Quad) : Quad :=
  let x := (v.1, v.2.2.1)
  let y := (v.2.1, v.2.2.2)
  let x' := match s with
    | N | S => x
    | W | NW => down x
    | SE | E => up x
  let y' := match s with
    | W | E => y
    | SE | S => down y
    | N | NW => up y
  (x'.1, y'.1, x'.2, y'.2)

end Step

/-- The quadruples occurring in the component with parameters `(p, q)`. -/
def Comp (p q : ℕ) (v : Quad) : Prop :=
  (v.1 + v.2.2.2 ≤ p ∧ 2 * p + q = 2 * (v.1 + v.2.2.2) + (v.2.1 + v.2.2.1) ∧
      p ≤ v.1 + v.2.2.2 + v.2.1 ∧ p ≤ v.1 + v.2.2.2 + v.2.2.1) ∨
    (p < v.1 + v.2.2.2 ∧ p + 2 * q = (v.1 + v.2.2.2) + 2 * (v.2.1 + v.2.2.1) ∧
      q ≤ v.2.1 + v.2.2.1 + v.1 ∧ q ≤ v.2.1 + v.2.2.1 + v.2.2.2)

instance (p q : ℕ) (v : Quad) : Decidable (Comp p q v) := by unfold Comp; infer_instance

/-- The indicator function of a component. -/
def ind (p q : ℕ) (v : Quad) : ℕ := if Comp p q v then 1 else 0

theorem ind_swap_ad (p q a b c d : ℕ) : ind p q (a, b, c, d) = ind p q (d, b, c, a) := by
  unfold ind; congr 1; simp only [Comp, eq_iff_iff]; omega

theorem ind_swap_bc (p q a b c d : ℕ) : ind p q (a, b, c, d) = ind p q (a, c, b, d) := by
  unfold ind; congr 1; simp only [Comp, eq_iff_iff]; omega

/-- Sum of `D` over the preimages of `(a, c)` under `up`. -/
def preUp (D : ℕ → ℕ → ℕ) (a c : ℕ) : ℕ :=
  D (a + 1) c + if a = 0 ∧ 0 < c then D 0 (c - 1) else 0

/-- Sum of `D` over the preimages of `(a, c)` under `down`. -/
def preDown (D : ℕ → ℕ → ℕ) (a c : ℕ) : ℕ := if 0 < a then D (a - 1) c else 0

/-- The transfer operator of a step: the sum of `D` over the preimages under `Step.act`. -/
def trans (s : Step) (D : Quad → ℕ) (v : Quad) : ℕ :=
  match s with
  | .N => preUp (fun b d => D (v.1, b, v.2.2.1, d)) v.2.1 v.2.2.2
  | .W => preDown (fun a c => D (a, v.2.1, c, v.2.2.2)) v.1 v.2.2.1
  | .SE => preUp (fun a c => preDown (fun b d => D (a, b, c, d)) v.2.1 v.2.2.2) v.1 v.2.2.1
  | .E => preUp (fun a c => D (a, v.2.1, c, v.2.2.2)) v.1 v.2.2.1
  | .S => preDown (fun b d => D (v.1, b, v.2.2.1, d)) v.2.1 v.2.2.2
  | .NW => preDown (fun a c => preUp (fun b d => D (a, b, c, d)) v.2.1 v.2.2.2) v.1 v.2.2.1

/-- Decide the indicator functions one after the other, branching only when necessary. -/
local macro "decide_ites" : tactic => `(tactic|
  (repeat' (first | (rw [if_neg]; on_goal 2 => omega) | (rw [if_pos]; on_goal 2 => omega) | split |
    omega)))

private theorem local_true_zz0 (p q c d : ℕ) (h3 : p < 0 + d) :
    trans .N (ind p q) (0, 0, c, d) + trans .W (ind p q) (0, 0, c, d) + trans .SE (ind p q) (0, 0, c, d) =
      ind (p + 1) q (0, 0, c, d) + (if 0 < p then ind (p - 1) (q + 1) (0, 0, c, d) else 0) +
        if 0 < q then ind p (q - 1) (0, 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + (0 + c) = 2 * p + q + 2 ∨ 2 * (0 + d) + (0 + c) + 1 = 2 * p + q ∨
      (2 * (0 + d) + (0 + c) ≠ 2 * p + q + 2 ∧ 2 * (0 + d) + (0 + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * (0 + c) = p + 2 * q + 1 ∨ (0 + d) + 2 * (0 + c) + 2 = p + 2 * q ∨
      ((0 + d) + 2 * (0 + c) ≠ p + 2 * q + 1 ∧ (0 + d) + 2 * (0 + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_zz1 (p q c d : ℕ) (h3 : p = 0 + d) :
    trans .N (ind p q) (0, 0, c, d) + trans .W (ind p q) (0, 0, c, d) + trans .SE (ind p q) (0, 0, c, d) =
      ind (p + 1) q (0, 0, c, d) + (if 0 < p then ind (p - 1) (q + 1) (0, 0, c, d) else 0) +
        if 0 < q then ind p (q - 1) (0, 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + (0 + c) = 2 * p + q + 2 ∨ 2 * (0 + d) + (0 + c) + 1 = 2 * p + q ∨
      (2 * (0 + d) + (0 + c) ≠ 2 * p + q + 2 ∧ 2 * (0 + d) + (0 + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * (0 + c) = p + 2 * q + 1 ∨ (0 + d) + 2 * (0 + c) + 2 = p + 2 * q ∨
      ((0 + d) + 2 * (0 + c) ≠ p + 2 * q + 1 ∧ (0 + d) + 2 * (0 + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_zz2 (p q c d : ℕ) (h3 : 0 + d < p) :
    trans .N (ind p q) (0, 0, c, d) + trans .W (ind p q) (0, 0, c, d) + trans .SE (ind p q) (0, 0, c, d) =
      ind (p + 1) q (0, 0, c, d) + (if 0 < p then ind (p - 1) (q + 1) (0, 0, c, d) else 0) +
        if 0 < q then ind p (q - 1) (0, 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + (0 + c) = 2 * p + q + 2 ∨ 2 * (0 + d) + (0 + c) + 1 = 2 * p + q ∨
      (2 * (0 + d) + (0 + c) ≠ 2 * p + q + 2 ∧ 2 * (0 + d) + (0 + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * (0 + c) = p + 2 * q + 1 ∨ (0 + d) + 2 * (0 + c) + 2 = p + 2 * q ∨
      ((0 + d) + 2 * (0 + c) ≠ p + 2 * q + 1 ∧ (0 + d) + 2 * (0 + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_zz (p q c d : ℕ) :
    trans .N (ind p q) (0, 0, c, d) + trans .W (ind p q) (0, 0, c, d) + trans .SE (ind p q) (0, 0, c, d) =
      ind (p + 1) q (0, 0, c, d) + (if 0 < p then ind (p - 1) (q + 1) (0, 0, c, d) else 0) +
        if 0 < q then ind p (q - 1) (0, 0, c, d) else 0 := by
  rcases lt_trichotomy p (0 + d) with h3 | h3 | h3
  · exact local_true_zz0 p q c d h3
  · exact local_true_zz1 p q c d h3
  · exact local_true_zz2 p q c d h3

private theorem local_true_zs0 (p q b c d : ℕ) (h3 : p < 0 + d) :
    trans .N (ind p q) (0, (b + 1), c, d) + trans .W (ind p q) (0, (b + 1), c, d) + trans .SE (ind p q) (0, (b + 1), c, d) =
      ind (p + 1) q (0, (b + 1), c, d) + (if 0 < p then ind (p - 1) (q + 1) (0, (b + 1), c, d) else 0) +
        if 0 < q then ind p (q - 1) (0, (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + ((b + 1) + c) = 2 * p + q + 2 ∨ 2 * (0 + d) + ((b + 1) + c) + 1 = 2 * p + q ∨
      (2 * (0 + d) + ((b + 1) + c) ≠ 2 * p + q + 2 ∧ 2 * (0 + d) + ((b + 1) + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * ((b + 1) + c) = p + 2 * q + 1 ∨ (0 + d) + 2 * ((b + 1) + c) + 2 = p + 2 * q ∨
      ((0 + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 1 ∧ (0 + d) + 2 * ((b + 1) + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_zs1 (p q b c d : ℕ) (h3 : p = 0 + d) :
    trans .N (ind p q) (0, (b + 1), c, d) + trans .W (ind p q) (0, (b + 1), c, d) + trans .SE (ind p q) (0, (b + 1), c, d) =
      ind (p + 1) q (0, (b + 1), c, d) + (if 0 < p then ind (p - 1) (q + 1) (0, (b + 1), c, d) else 0) +
        if 0 < q then ind p (q - 1) (0, (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + ((b + 1) + c) = 2 * p + q + 2 ∨ 2 * (0 + d) + ((b + 1) + c) + 1 = 2 * p + q ∨
      (2 * (0 + d) + ((b + 1) + c) ≠ 2 * p + q + 2 ∧ 2 * (0 + d) + ((b + 1) + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * ((b + 1) + c) = p + 2 * q + 1 ∨ (0 + d) + 2 * ((b + 1) + c) + 2 = p + 2 * q ∨
      ((0 + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 1 ∧ (0 + d) + 2 * ((b + 1) + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_zs2 (p q b c d : ℕ) (h3 : 0 + d < p) :
    trans .N (ind p q) (0, (b + 1), c, d) + trans .W (ind p q) (0, (b + 1), c, d) + trans .SE (ind p q) (0, (b + 1), c, d) =
      ind (p + 1) q (0, (b + 1), c, d) + (if 0 < p then ind (p - 1) (q + 1) (0, (b + 1), c, d) else 0) +
        if 0 < q then ind p (q - 1) (0, (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + ((b + 1) + c) = 2 * p + q + 2 ∨ 2 * (0 + d) + ((b + 1) + c) + 1 = 2 * p + q ∨
      (2 * (0 + d) + ((b + 1) + c) ≠ 2 * p + q + 2 ∧ 2 * (0 + d) + ((b + 1) + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * ((b + 1) + c) = p + 2 * q + 1 ∨ (0 + d) + 2 * ((b + 1) + c) + 2 = p + 2 * q ∨
      ((0 + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 1 ∧ (0 + d) + 2 * ((b + 1) + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_zs (p q b c d : ℕ) :
    trans .N (ind p q) (0, (b + 1), c, d) + trans .W (ind p q) (0, (b + 1), c, d) + trans .SE (ind p q) (0, (b + 1), c, d) =
      ind (p + 1) q (0, (b + 1), c, d) + (if 0 < p then ind (p - 1) (q + 1) (0, (b + 1), c, d) else 0) +
        if 0 < q then ind p (q - 1) (0, (b + 1), c, d) else 0 := by
  rcases lt_trichotomy p (0 + d) with h3 | h3 | h3
  · exact local_true_zs0 p q b c d h3
  · exact local_true_zs1 p q b c d h3
  · exact local_true_zs2 p q b c d h3

private theorem local_true_sz0 (p q a c d : ℕ) (h3 : p < (a + 1) + d) :
    trans .N (ind p q) ((a + 1), 0, c, d) + trans .W (ind p q) ((a + 1), 0, c, d) + trans .SE (ind p q) ((a + 1), 0, c, d) =
      ind (p + 1) q ((a + 1), 0, c, d) + (if 0 < p then ind (p - 1) (q + 1) ((a + 1), 0, c, d) else 0) +
        if 0 < q then ind p (q - 1) ((a + 1), 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + (0 + c) = 2 * p + q + 2 ∨ 2 * ((a + 1) + d) + (0 + c) + 1 = 2 * p + q ∨
      (2 * ((a + 1) + d) + (0 + c) ≠ 2 * p + q + 2 ∧ 2 * ((a + 1) + d) + (0 + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * (0 + c) = p + 2 * q + 1 ∨ ((a + 1) + d) + 2 * (0 + c) + 2 = p + 2 * q ∨
      (((a + 1) + d) + 2 * (0 + c) ≠ p + 2 * q + 1 ∧ ((a + 1) + d) + 2 * (0 + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_sz1 (p q a c d : ℕ) (h3 : p = (a + 1) + d) :
    trans .N (ind p q) ((a + 1), 0, c, d) + trans .W (ind p q) ((a + 1), 0, c, d) + trans .SE (ind p q) ((a + 1), 0, c, d) =
      ind (p + 1) q ((a + 1), 0, c, d) + (if 0 < p then ind (p - 1) (q + 1) ((a + 1), 0, c, d) else 0) +
        if 0 < q then ind p (q - 1) ((a + 1), 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + (0 + c) = 2 * p + q + 2 ∨ 2 * ((a + 1) + d) + (0 + c) + 1 = 2 * p + q ∨
      (2 * ((a + 1) + d) + (0 + c) ≠ 2 * p + q + 2 ∧ 2 * ((a + 1) + d) + (0 + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * (0 + c) = p + 2 * q + 1 ∨ ((a + 1) + d) + 2 * (0 + c) + 2 = p + 2 * q ∨
      (((a + 1) + d) + 2 * (0 + c) ≠ p + 2 * q + 1 ∧ ((a + 1) + d) + 2 * (0 + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_sz2 (p q a c d : ℕ) (h3 : (a + 1) + d < p) :
    trans .N (ind p q) ((a + 1), 0, c, d) + trans .W (ind p q) ((a + 1), 0, c, d) + trans .SE (ind p q) ((a + 1), 0, c, d) =
      ind (p + 1) q ((a + 1), 0, c, d) + (if 0 < p then ind (p - 1) (q + 1) ((a + 1), 0, c, d) else 0) +
        if 0 < q then ind p (q - 1) ((a + 1), 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + (0 + c) = 2 * p + q + 2 ∨ 2 * ((a + 1) + d) + (0 + c) + 1 = 2 * p + q ∨
      (2 * ((a + 1) + d) + (0 + c) ≠ 2 * p + q + 2 ∧ 2 * ((a + 1) + d) + (0 + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * (0 + c) = p + 2 * q + 1 ∨ ((a + 1) + d) + 2 * (0 + c) + 2 = p + 2 * q ∨
      (((a + 1) + d) + 2 * (0 + c) ≠ p + 2 * q + 1 ∧ ((a + 1) + d) + 2 * (0 + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_sz (p q a c d : ℕ) :
    trans .N (ind p q) ((a + 1), 0, c, d) + trans .W (ind p q) ((a + 1), 0, c, d) + trans .SE (ind p q) ((a + 1), 0, c, d) =
      ind (p + 1) q ((a + 1), 0, c, d) + (if 0 < p then ind (p - 1) (q + 1) ((a + 1), 0, c, d) else 0) +
        if 0 < q then ind p (q - 1) ((a + 1), 0, c, d) else 0 := by
  rcases lt_trichotomy p ((a + 1) + d) with h3 | h3 | h3
  · exact local_true_sz0 p q a c d h3
  · exact local_true_sz1 p q a c d h3
  · exact local_true_sz2 p q a c d h3

private theorem local_true_ss0 (p q a b c d : ℕ) (h3 : p < (a + 1) + d) :
    trans .N (ind p q) ((a + 1), (b + 1), c, d) + trans .W (ind p q) ((a + 1), (b + 1), c, d) + trans .SE (ind p q) ((a + 1), (b + 1), c, d) =
      ind (p + 1) q ((a + 1), (b + 1), c, d) + (if 0 < p then ind (p - 1) (q + 1) ((a + 1), (b + 1), c, d) else 0) +
        if 0 < q then ind p (q - 1) ((a + 1), (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + ((b + 1) + c) = 2 * p + q + 2 ∨ 2 * ((a + 1) + d) + ((b + 1) + c) + 1 = 2 * p + q ∨
      (2 * ((a + 1) + d) + ((b + 1) + c) ≠ 2 * p + q + 2 ∧ 2 * ((a + 1) + d) + ((b + 1) + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * ((b + 1) + c) = p + 2 * q + 1 ∨ ((a + 1) + d) + 2 * ((b + 1) + c) + 2 = p + 2 * q ∨
      (((a + 1) + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 1 ∧ ((a + 1) + d) + 2 * ((b + 1) + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_ss1 (p q a b c d : ℕ) (h3 : p = (a + 1) + d) :
    trans .N (ind p q) ((a + 1), (b + 1), c, d) + trans .W (ind p q) ((a + 1), (b + 1), c, d) + trans .SE (ind p q) ((a + 1), (b + 1), c, d) =
      ind (p + 1) q ((a + 1), (b + 1), c, d) + (if 0 < p then ind (p - 1) (q + 1) ((a + 1), (b + 1), c, d) else 0) +
        if 0 < q then ind p (q - 1) ((a + 1), (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + ((b + 1) + c) = 2 * p + q + 2 ∨ 2 * ((a + 1) + d) + ((b + 1) + c) + 1 = 2 * p + q ∨
      (2 * ((a + 1) + d) + ((b + 1) + c) ≠ 2 * p + q + 2 ∧ 2 * ((a + 1) + d) + ((b + 1) + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * ((b + 1) + c) = p + 2 * q + 1 ∨ ((a + 1) + d) + 2 * ((b + 1) + c) + 2 = p + 2 * q ∨
      (((a + 1) + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 1 ∧ ((a + 1) + d) + 2 * ((b + 1) + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_ss2 (p q a b c d : ℕ) (h3 : (a + 1) + d < p) :
    trans .N (ind p q) ((a + 1), (b + 1), c, d) + trans .W (ind p q) ((a + 1), (b + 1), c, d) + trans .SE (ind p q) ((a + 1), (b + 1), c, d) =
      ind (p + 1) q ((a + 1), (b + 1), c, d) + (if 0 < p then ind (p - 1) (q + 1) ((a + 1), (b + 1), c, d) else 0) +
        if 0 < q then ind p (q - 1) ((a + 1), (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + ((b + 1) + c) = 2 * p + q + 2 ∨ 2 * ((a + 1) + d) + ((b + 1) + c) + 1 = 2 * p + q ∨
      (2 * ((a + 1) + d) + ((b + 1) + c) ≠ 2 * p + q + 2 ∧ 2 * ((a + 1) + d) + ((b + 1) + c) + 1 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * ((b + 1) + c) = p + 2 * q + 1 ∨ ((a + 1) + d) + 2 * ((b + 1) + c) + 2 = p + 2 * q ∨
      (((a + 1) + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 1 ∧ ((a + 1) + d) + 2 * ((b + 1) + c) + 2 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_true_ss (p q a b c d : ℕ) :
    trans .N (ind p q) ((a + 1), (b + 1), c, d) + trans .W (ind p q) ((a + 1), (b + 1), c, d) + trans .SE (ind p q) ((a + 1), (b + 1), c, d) =
      ind (p + 1) q ((a + 1), (b + 1), c, d) + (if 0 < p then ind (p - 1) (q + 1) ((a + 1), (b + 1), c, d) else 0) +
        if 0 < q then ind p (q - 1) ((a + 1), (b + 1), c, d) else 0 := by
  rcases lt_trichotomy p ((a + 1) + d) with h3 | h3 | h3
  · exact local_true_ss0 p q a b c d h3
  · exact local_true_ss1 p q a b c d h3
  · exact local_true_ss2 p q a b c d h3

/-- The local rule for the class `{N, W, SE}`. -/
theorem local_true (p q : ℕ) (v : Quad) :
    trans .N (ind p q) v + trans .W (ind p q) v + trans .SE (ind p q) v =
      ind (p + 1) q v + (if 0 < p then ind (p - 1) (q + 1) v else 0) +
        if 0 < q then ind p (q - 1) v else 0 := by
  obtain ⟨_ | a, _ | b, c, d⟩ := v
  · exact local_true_zz p q c d
  · exact local_true_zs p q b c d
  · exact local_true_sz p q a c d
  · exact local_true_ss p q a b c d

private theorem local_false_zz0 (p q c d : ℕ) (h3 : p < 0 + d) :
    trans .E (ind p q) (0, 0, c, d) + trans .S (ind p q) (0, 0, c, d) + trans .NW (ind p q) (0, 0, c, d) =
      ind p (q + 1) (0, 0, c, d) + (if 0 < q then ind (p + 1) (q - 1) (0, 0, c, d) else 0) +
        if 0 < p then ind (p - 1) q (0, 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + (0 + c) = 2 * p + q + 1 ∨ 2 * (0 + d) + (0 + c) + 2 = 2 * p + q ∨
      (2 * (0 + d) + (0 + c) ≠ 2 * p + q + 1 ∧ 2 * (0 + d) + (0 + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * (0 + c) = p + 2 * q + 2 ∨ (0 + d) + 2 * (0 + c) + 1 = p + 2 * q ∨
      ((0 + d) + 2 * (0 + c) ≠ p + 2 * q + 2 ∧ (0 + d) + 2 * (0 + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_zz1 (p q c d : ℕ) (h3 : p = 0 + d) :
    trans .E (ind p q) (0, 0, c, d) + trans .S (ind p q) (0, 0, c, d) + trans .NW (ind p q) (0, 0, c, d) =
      ind p (q + 1) (0, 0, c, d) + (if 0 < q then ind (p + 1) (q - 1) (0, 0, c, d) else 0) +
        if 0 < p then ind (p - 1) q (0, 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + (0 + c) = 2 * p + q + 1 ∨ 2 * (0 + d) + (0 + c) + 2 = 2 * p + q ∨
      (2 * (0 + d) + (0 + c) ≠ 2 * p + q + 1 ∧ 2 * (0 + d) + (0 + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * (0 + c) = p + 2 * q + 2 ∨ (0 + d) + 2 * (0 + c) + 1 = p + 2 * q ∨
      ((0 + d) + 2 * (0 + c) ≠ p + 2 * q + 2 ∧ (0 + d) + 2 * (0 + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_zz2 (p q c d : ℕ) (h3 : 0 + d < p) :
    trans .E (ind p q) (0, 0, c, d) + trans .S (ind p q) (0, 0, c, d) + trans .NW (ind p q) (0, 0, c, d) =
      ind p (q + 1) (0, 0, c, d) + (if 0 < q then ind (p + 1) (q - 1) (0, 0, c, d) else 0) +
        if 0 < p then ind (p - 1) q (0, 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + (0 + c) = 2 * p + q + 1 ∨ 2 * (0 + d) + (0 + c) + 2 = 2 * p + q ∨
      (2 * (0 + d) + (0 + c) ≠ 2 * p + q + 1 ∧ 2 * (0 + d) + (0 + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * (0 + c) = p + 2 * q + 2 ∨ (0 + d) + 2 * (0 + c) + 1 = p + 2 * q ∨
      ((0 + d) + 2 * (0 + c) ≠ p + 2 * q + 2 ∧ (0 + d) + 2 * (0 + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_zz (p q c d : ℕ) :
    trans .E (ind p q) (0, 0, c, d) + trans .S (ind p q) (0, 0, c, d) + trans .NW (ind p q) (0, 0, c, d) =
      ind p (q + 1) (0, 0, c, d) + (if 0 < q then ind (p + 1) (q - 1) (0, 0, c, d) else 0) +
        if 0 < p then ind (p - 1) q (0, 0, c, d) else 0 := by
  rcases lt_trichotomy p (0 + d) with h3 | h3 | h3
  · exact local_false_zz0 p q c d h3
  · exact local_false_zz1 p q c d h3
  · exact local_false_zz2 p q c d h3

private theorem local_false_zs0 (p q b c d : ℕ) (h3 : p < 0 + d) :
    trans .E (ind p q) (0, (b + 1), c, d) + trans .S (ind p q) (0, (b + 1), c, d) + trans .NW (ind p q) (0, (b + 1), c, d) =
      ind p (q + 1) (0, (b + 1), c, d) + (if 0 < q then ind (p + 1) (q - 1) (0, (b + 1), c, d) else 0) +
        if 0 < p then ind (p - 1) q (0, (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + ((b + 1) + c) = 2 * p + q + 1 ∨ 2 * (0 + d) + ((b + 1) + c) + 2 = 2 * p + q ∨
      (2 * (0 + d) + ((b + 1) + c) ≠ 2 * p + q + 1 ∧ 2 * (0 + d) + ((b + 1) + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * ((b + 1) + c) = p + 2 * q + 2 ∨ (0 + d) + 2 * ((b + 1) + c) + 1 = p + 2 * q ∨
      ((0 + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 2 ∧ (0 + d) + 2 * ((b + 1) + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_zs1 (p q b c d : ℕ) (h3 : p = 0 + d) :
    trans .E (ind p q) (0, (b + 1), c, d) + trans .S (ind p q) (0, (b + 1), c, d) + trans .NW (ind p q) (0, (b + 1), c, d) =
      ind p (q + 1) (0, (b + 1), c, d) + (if 0 < q then ind (p + 1) (q - 1) (0, (b + 1), c, d) else 0) +
        if 0 < p then ind (p - 1) q (0, (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + ((b + 1) + c) = 2 * p + q + 1 ∨ 2 * (0 + d) + ((b + 1) + c) + 2 = 2 * p + q ∨
      (2 * (0 + d) + ((b + 1) + c) ≠ 2 * p + q + 1 ∧ 2 * (0 + d) + ((b + 1) + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * ((b + 1) + c) = p + 2 * q + 2 ∨ (0 + d) + 2 * ((b + 1) + c) + 1 = p + 2 * q ∨
      ((0 + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 2 ∧ (0 + d) + 2 * ((b + 1) + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_zs2 (p q b c d : ℕ) (h3 : 0 + d < p) :
    trans .E (ind p q) (0, (b + 1), c, d) + trans .S (ind p q) (0, (b + 1), c, d) + trans .NW (ind p q) (0, (b + 1), c, d) =
      ind p (q + 1) (0, (b + 1), c, d) + (if 0 < q then ind (p + 1) (q - 1) (0, (b + 1), c, d) else 0) +
        if 0 < p then ind (p - 1) q (0, (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * (0 + d) + ((b + 1) + c) = 2 * p + q + 1 ∨ 2 * (0 + d) + ((b + 1) + c) + 2 = 2 * p + q ∨
      (2 * (0 + d) + ((b + 1) + c) ≠ 2 * p + q + 1 ∧ 2 * (0 + d) + ((b + 1) + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : (0 + d) + 2 * ((b + 1) + c) = p + 2 * q + 2 ∨ (0 + d) + 2 * ((b + 1) + c) + 1 = p + 2 * q ∨
      ((0 + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 2 ∧ (0 + d) + 2 * ((b + 1) + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_zs (p q b c d : ℕ) :
    trans .E (ind p q) (0, (b + 1), c, d) + trans .S (ind p q) (0, (b + 1), c, d) + trans .NW (ind p q) (0, (b + 1), c, d) =
      ind p (q + 1) (0, (b + 1), c, d) + (if 0 < q then ind (p + 1) (q - 1) (0, (b + 1), c, d) else 0) +
        if 0 < p then ind (p - 1) q (0, (b + 1), c, d) else 0 := by
  rcases lt_trichotomy p (0 + d) with h3 | h3 | h3
  · exact local_false_zs0 p q b c d h3
  · exact local_false_zs1 p q b c d h3
  · exact local_false_zs2 p q b c d h3

private theorem local_false_sz0 (p q a c d : ℕ) (h3 : p < (a + 1) + d) :
    trans .E (ind p q) ((a + 1), 0, c, d) + trans .S (ind p q) ((a + 1), 0, c, d) + trans .NW (ind p q) ((a + 1), 0, c, d) =
      ind p (q + 1) ((a + 1), 0, c, d) + (if 0 < q then ind (p + 1) (q - 1) ((a + 1), 0, c, d) else 0) +
        if 0 < p then ind (p - 1) q ((a + 1), 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + (0 + c) = 2 * p + q + 1 ∨ 2 * ((a + 1) + d) + (0 + c) + 2 = 2 * p + q ∨
      (2 * ((a + 1) + d) + (0 + c) ≠ 2 * p + q + 1 ∧ 2 * ((a + 1) + d) + (0 + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * (0 + c) = p + 2 * q + 2 ∨ ((a + 1) + d) + 2 * (0 + c) + 1 = p + 2 * q ∨
      (((a + 1) + d) + 2 * (0 + c) ≠ p + 2 * q + 2 ∧ ((a + 1) + d) + 2 * (0 + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_sz1 (p q a c d : ℕ) (h3 : p = (a + 1) + d) :
    trans .E (ind p q) ((a + 1), 0, c, d) + trans .S (ind p q) ((a + 1), 0, c, d) + trans .NW (ind p q) ((a + 1), 0, c, d) =
      ind p (q + 1) ((a + 1), 0, c, d) + (if 0 < q then ind (p + 1) (q - 1) ((a + 1), 0, c, d) else 0) +
        if 0 < p then ind (p - 1) q ((a + 1), 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + (0 + c) = 2 * p + q + 1 ∨ 2 * ((a + 1) + d) + (0 + c) + 2 = 2 * p + q ∨
      (2 * ((a + 1) + d) + (0 + c) ≠ 2 * p + q + 1 ∧ 2 * ((a + 1) + d) + (0 + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * (0 + c) = p + 2 * q + 2 ∨ ((a + 1) + d) + 2 * (0 + c) + 1 = p + 2 * q ∨
      (((a + 1) + d) + 2 * (0 + c) ≠ p + 2 * q + 2 ∧ ((a + 1) + d) + 2 * (0 + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_sz2 (p q a c d : ℕ) (h3 : (a + 1) + d < p) :
    trans .E (ind p q) ((a + 1), 0, c, d) + trans .S (ind p q) ((a + 1), 0, c, d) + trans .NW (ind p q) ((a + 1), 0, c, d) =
      ind p (q + 1) ((a + 1), 0, c, d) + (if 0 < q then ind (p + 1) (q - 1) ((a + 1), 0, c, d) else 0) +
        if 0 < p then ind (p - 1) q ((a + 1), 0, c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + (0 + c) = 2 * p + q + 1 ∨ 2 * ((a + 1) + d) + (0 + c) + 2 = 2 * p + q ∨
      (2 * ((a + 1) + d) + (0 + c) ≠ 2 * p + q + 1 ∧ 2 * ((a + 1) + d) + (0 + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * (0 + c) = p + 2 * q + 2 ∨ ((a + 1) + d) + 2 * (0 + c) + 1 = p + 2 * q ∨
      (((a + 1) + d) + 2 * (0 + c) ≠ p + 2 * q + 2 ∧ ((a + 1) + d) + 2 * (0 + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_sz (p q a c d : ℕ) :
    trans .E (ind p q) ((a + 1), 0, c, d) + trans .S (ind p q) ((a + 1), 0, c, d) + trans .NW (ind p q) ((a + 1), 0, c, d) =
      ind p (q + 1) ((a + 1), 0, c, d) + (if 0 < q then ind (p + 1) (q - 1) ((a + 1), 0, c, d) else 0) +
        if 0 < p then ind (p - 1) q ((a + 1), 0, c, d) else 0 := by
  rcases lt_trichotomy p ((a + 1) + d) with h3 | h3 | h3
  · exact local_false_sz0 p q a c d h3
  · exact local_false_sz1 p q a c d h3
  · exact local_false_sz2 p q a c d h3

private theorem local_false_ss0 (p q a b c d : ℕ) (h3 : p < (a + 1) + d) :
    trans .E (ind p q) ((a + 1), (b + 1), c, d) + trans .S (ind p q) ((a + 1), (b + 1), c, d) + trans .NW (ind p q) ((a + 1), (b + 1), c, d) =
      ind p (q + 1) ((a + 1), (b + 1), c, d) + (if 0 < q then ind (p + 1) (q - 1) ((a + 1), (b + 1), c, d) else 0) +
        if 0 < p then ind (p - 1) q ((a + 1), (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + ((b + 1) + c) = 2 * p + q + 1 ∨ 2 * ((a + 1) + d) + ((b + 1) + c) + 2 = 2 * p + q ∨
      (2 * ((a + 1) + d) + ((b + 1) + c) ≠ 2 * p + q + 1 ∧ 2 * ((a + 1) + d) + ((b + 1) + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * ((b + 1) + c) = p + 2 * q + 2 ∨ ((a + 1) + d) + 2 * ((b + 1) + c) + 1 = p + 2 * q ∨
      (((a + 1) + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 2 ∧ ((a + 1) + d) + 2 * ((b + 1) + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_ss1 (p q a b c d : ℕ) (h3 : p = (a + 1) + d) :
    trans .E (ind p q) ((a + 1), (b + 1), c, d) + trans .S (ind p q) ((a + 1), (b + 1), c, d) + trans .NW (ind p q) ((a + 1), (b + 1), c, d) =
      ind p (q + 1) ((a + 1), (b + 1), c, d) + (if 0 < q then ind (p + 1) (q - 1) ((a + 1), (b + 1), c, d) else 0) +
        if 0 < p then ind (p - 1) q ((a + 1), (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + ((b + 1) + c) = 2 * p + q + 1 ∨ 2 * ((a + 1) + d) + ((b + 1) + c) + 2 = 2 * p + q ∨
      (2 * ((a + 1) + d) + ((b + 1) + c) ≠ 2 * p + q + 1 ∧ 2 * ((a + 1) + d) + ((b + 1) + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * ((b + 1) + c) = p + 2 * q + 2 ∨ ((a + 1) + d) + 2 * ((b + 1) + c) + 1 = p + 2 * q ∨
      (((a + 1) + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 2 ∧ ((a + 1) + d) + 2 * ((b + 1) + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_ss2 (p q a b c d : ℕ) (h3 : (a + 1) + d < p) :
    trans .E (ind p q) ((a + 1), (b + 1), c, d) + trans .S (ind p q) ((a + 1), (b + 1), c, d) + trans .NW (ind p q) ((a + 1), (b + 1), c, d) =
      ind p (q + 1) ((a + 1), (b + 1), c, d) + (if 0 < q then ind (p + 1) (q - 1) ((a + 1), (b + 1), c, d) else 0) +
        if 0 < p then ind (p - 1) q ((a + 1), (b + 1), c, d) else 0 := by
  simp only [trans, preUp, preDown, ind, Comp, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
    if_false, Nat.succ_pos, if_true, true_and, lt_irrefl]
  have h1 : 2 * ((a + 1) + d) + ((b + 1) + c) = 2 * p + q + 1 ∨ 2 * ((a + 1) + d) + ((b + 1) + c) + 2 = 2 * p + q ∨
      (2 * ((a + 1) + d) + ((b + 1) + c) ≠ 2 * p + q + 1 ∧ 2 * ((a + 1) + d) + ((b + 1) + c) + 2 ≠ 2 * p + q) := by omega
  have h2 : ((a + 1) + d) + 2 * ((b + 1) + c) = p + 2 * q + 2 ∨ ((a + 1) + d) + 2 * ((b + 1) + c) + 1 = p + 2 * q ∨
      (((a + 1) + d) + 2 * ((b + 1) + c) ≠ p + 2 * q + 2 ∧ ((a + 1) + d) + 2 * ((b + 1) + c) + 1 ≠ p + 2 * q) := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> decide_ites

private theorem local_false_ss (p q a b c d : ℕ) :
    trans .E (ind p q) ((a + 1), (b + 1), c, d) + trans .S (ind p q) ((a + 1), (b + 1), c, d) + trans .NW (ind p q) ((a + 1), (b + 1), c, d) =
      ind p (q + 1) ((a + 1), (b + 1), c, d) + (if 0 < q then ind (p + 1) (q - 1) ((a + 1), (b + 1), c, d) else 0) +
        if 0 < p then ind (p - 1) q ((a + 1), (b + 1), c, d) else 0 := by
  rcases lt_trichotomy p ((a + 1) + d) with h3 | h3 | h3
  · exact local_false_ss0 p q a b c d h3
  · exact local_false_ss1 p q a b c d h3
  · exact local_false_ss2 p q a b c d h3

/-- The local rule for the class `{E, S, NW}`. -/
theorem local_false (p q : ℕ) (v : Quad) :
    trans .E (ind p q) v + trans .S (ind p q) v + trans .NW (ind p q) v =
      ind p (q + 1) v + (if 0 < q then ind (p + 1) (q - 1) v else 0) +
        if 0 < p then ind (p - 1) q v else 0 := by
  obtain ⟨_ | a, _ | b, c, d⟩ := v
  · exact local_false_zz p q c d
  · exact local_false_zs p q b c d
  · exact local_false_sz p q a c d
  · exact local_false_ss p q a b c d

end Tandem
