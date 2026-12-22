import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Ring

/-!
Definitions for the trapezoid poset `T(4, b)`: ideals, profiles, down-degree, antichain
toggles, rowmotion, and toggle-symmetric distributions (Dao, Wellman, Yost-Wolff, Zhang,
Electronic Journal of Combinatorics 29(2) (2022), P2.29).
-/

namespace TrapezoidA4

/-- An element of the trapezoid poset `T(a, b)`: a pair `(r, c)` with
`1 ≤ r ≤ a` and `r ≤ c ≤ a + b - r` (EJC trapezoid poset definition). -/
structure TrapElem (a b : ℕ) where
  row : ℕ
  col : ℕ
  hrow : 1 ≤ row ∧ row ≤ a
  hcol : row ≤ col ∧ col ≤ a + b - row

instance {a b : ℕ} : DecidableEq (TrapElem a b) := fun x y =>
  decidable_of_iff (x.row = y.row ∧ x.col = y.col) (by
    cases x; cases y; simp)

/-- `T(a, b)` is finite: its elements are the valid pairs in a bounded box. -/
instance {a b : ℕ} : Fintype (TrapElem a b) :=
  Fintype.ofEquiv
    {p : Fin (a + 1) × Fin (a + b + 1) //
      (1 ≤ p.1.1 ∧ p.1.1 ≤ a) ∧ (p.1.1 ≤ p.2.1 ∧ p.2.1 ≤ a + b - p.1.1)}
    { toFun := fun p => ⟨p.1.1.1, p.1.2.1, p.2.1, p.2.2⟩
      invFun := fun e => ⟨(⟨e.row, by have := e.hrow; omega⟩, ⟨e.col, by have := e.hcol; omega⟩),
        e.hrow, e.hcol⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The product order on elements of `T(a, b)`. -/
def TrapElem.LE {a b : ℕ} (x y : TrapElem a b) : Prop :=
  x.row ≤ y.row ∧ x.col ≤ y.col

instance {a b : ℕ} (x y : TrapElem a b) : Decidable (x.LE y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Row length of row `r` in `T(4, b)`: `5 + b - 2r` (for `4 ≥ r ≥ 1`). -/
def rowLen4 (b r : ℕ) : ℕ := 5 + b - 2 * r

/-- Profiles of order ideals of `T(4, b)`: `p : Fin 4 → ℕ` with
`p r ≤ rowLen4 b (r + 1)` and `p (r+1) > 0 → p r ≥ p (r+1) + 1`.
An order ideal is determined by its profile. -/
def IsIdealProfile (b : ℕ) (p : Fin 4 → ℕ) : Prop :=
  (∀ r : Fin 4, p r ≤ rowLen4 b (r.1 + 1)) ∧
  (∀ r : Fin 3,
    p ⟨r.1 + 1, by omega⟩ > 0 →
    p ⟨r.1, by omega⟩ ≥ p ⟨r.1 + 1, by omega⟩ + 1)

/-- Down-degree in profile coordinates:
`#{r : p_r > 0 ∧ (r = 4 ∨ p_{r+1} = 0 ∨ p_{r+1} ≤ p_r − 2)}`
(counts right-end cells of each row that are maximal).
The inner `dite` guards the `Fin` index `r.1 + 1` (invalid at `r.1 = 3`);
the `else True` branch is the `r = 4` convention `r = 4 ∨ …`. -/
def ddegProfile (p : Fin 4 → ℕ) : ℤ :=
  ∑ r : Fin 4, if p r > 0 ∧ (if h : r.1 < 3 then
      p ⟨r.1 + 1, by omega⟩ = 0 ∨ p ⟨r.1 + 1, by omega⟩ ≤ p r - 2
      else True) then 1 else 0

/-- Column offset `off = c - r` of an element. -/
def off {a b : ℕ} (e : TrapElem a b) : ℕ := e.col - e.row

/-- `tminus` toggle indicator: `T⁻_A(I) = 1` iff `A ⊆ I` and `I \ A`
is an order ideal (EJC §6.1).  In profile coordinates: each
`p_r = off + 1` for `(r, c) ∈ A`, and `p_s ≤ c - s` for rows below. -/
def tminusProfile {b : ℕ} (p : Fin 4 → ℕ) (A : Finset (TrapElem 4 b)) : ℕ :=
  if (∀ e ∈ A,
      p ⟨e.row - 1, by have := e.hrow.2; omega⟩ = off e + 1 ∧
      ∀ s : Fin 4, e.row < s.1 + 1 → e.col ≥ s.1 + 1 →
        p s ≤ e.col - (s.1 + 1)) then 1 else 0

/-- `tplus` toggle indicator: `T⁺_A(I) = 1` iff `A ∩ I = ∅` and
`I ∪ A` is an order ideal (EJC §6.1).  In profile coordinates: each
`p_r = off` for `(r, c) ∈ A`, and `p_t ≥ c - t + 1` for rows above. -/
def tplusProfile {b : ℕ} (p : Fin 4 → ℕ) (A : Finset (TrapElem 4 b)) : ℕ :=
  if (∀ e ∈ A,
      p ⟨e.row - 1, by have := e.hrow.2; omega⟩ = off e ∧
      ∀ t : Fin 4, t.1 + 1 < e.row →
        p t ≥ e.col - (t.1 + 1) + 1) then 1 else 0

/-- Toggle difference `T_A = T⁺_A − T⁻_A` (integers). -/
def tdiff {b : ℕ} (p : Fin 4 → ℕ) (A : Finset (TrapElem 4 b)) : ℤ :=
  (tplusProfile p A : ℤ) - (tminusProfile p A : ℤ)

/-- The order ideals of `T(4, b)`, as finsets of elements. -/
def ideals (b : ℕ) : Finset (Finset (TrapElem 4 b)) :=
  Finset.univ.filter fun I =>
    ∀ x ∈ I, ∀ y : TrapElem 4 b, y.LE x → y ∈ I

/-- The profile of an ideal (row lengths). -/
def profileOf {b : ℕ} (I : Finset (TrapElem 4 b)) : Fin 4 → ℕ :=
  fun r => (I.filter fun e => e.row = r.1 + 1).card

/-- Maximal elements of an ideal `I ⊆ T(4, b)`. -/
def maximalElems {b : ℕ} (I : Finset (TrapElem 4 b)) : Finset (TrapElem 4 b) :=
  I.filter fun x => ∀ y ∈ I, x.LE y → x = y

/-- Down-degree `ddeg(I)`: the number of maximal elements of `I`. -/
def ddeg {b : ℕ} (I : Finset (TrapElem 4 b)) : ℕ :=
  (maximalElems I).card

/-- An antichain in `T(a, b)`: pairwise incomparable distinct elements. -/
def IsAntichain {a b : ℕ} (A : Finset (TrapElem a b)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x.LE y ∧ ¬ y.LE x

instance {a b : ℕ} (A : Finset (TrapElem a b)) : Decidable (IsAntichain A) :=
  inferInstanceAs (Decidable (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x.LE y ∧ ¬ y.LE x))

/-- `D = {(r, c) : r < c ≤ 4}` for `a = 4`: the six off-diagonal cells
with column `c ≤ 4`. -/
def diagCells {b : ℕ} : Finset (TrapElem 4 b) :=
  Finset.univ.filter fun e => e.row < e.col ∧ e.col ≤ 4

/-- Right-end elements `m_r = (r, 4 + b − r)`. Requires `4 ≤ b`:
`r ≤ 4 + b - r` is false without it (e.g. `b = 0`, `r = 4`). -/
def mElem (b : ℕ) (hb : 4 ≤ b) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 4) : TrapElem 4 b :=
  ⟨r, 4 + b - r, hr, by have h1 := hr.1; have h2 := hr.2; omega⟩

/-- Rowmotion on `J(T(4, b))`: `Φ(I)` is the order ideal generated by the
minimal elements of the complement of `I`. -/
def rowmotion (b : ℕ) (I : Finset (TrapElem 4 b)) : Finset (TrapElem 4 b) :=
  Finset.univ.filter fun x =>
    ∃ y : TrapElem 4 b, y ∉ I ∧ x.LE y ∧
      (∀ z : TrapElem 4 b, z.LE y → z ≠ y → z ∈ I)

/-- The rowmotion orbit of `I` (as a finset; cardinality is the orbit size). -/
noncomputable def orbitOf (b : ℕ) (I : Finset (TrapElem 4 b)) :
    Finset (Finset (TrapElem 4 b)) :=
  (Finset.range (Nat.factorial (4 * b))).image fun k => (rowmotion b)^[k] I

/-- A rational distribution `ν` on `J(T(4, b))` (weights indexed by ideals)
is *toggle-on-antichains-symmetric* iff `E_ν[T_A] = 0` for every antichain
`A` (EJC §6.1). -/
def IsToggleSymmetric (b : ℕ) (ν : Finset (TrapElem 4 b) → ℚ) : Prop :=
  (∀ I, 0 ≤ ν I) ∧
  (∑ I ∈ ideals b, ν I = 1) ∧
  (∀ A : Finset (TrapElem 4 b), IsAntichain A →
    ∑ I ∈ ideals b, ν I * (tdiff (profileOf I) A : ℚ) = 0)

/-- Expected value of a statistic under `ν`. -/
def expect {b : ℕ} (ν : Finset (TrapElem 4 b) → ℚ)
    (f : Finset (TrapElem 4 b) → ℚ) : ℚ :=
  ∑ I ∈ ideals b, ν I * f I

/-- Ideal-valued toggle indicators (EJC §6.1, verbatim):
`T⁻_A(I) = 1` iff `A ⊆ I` and `I \ A` is an order ideal. -/
def tminusIdeal {b : ℕ} (I A : Finset (TrapElem 4 b)) : ℕ :=
  if A ⊆ I ∧ (∀ x ∈ I \ A, ∀ y : TrapElem 4 b, y.LE x → y ∈ I \ A)
    then 1 else 0

/-- Ideal-valued toggle indicators (EJC §6.1, verbatim):
`T⁺_A(I) = 1` iff `A ∩ I = ∅` and `I ∪ A` is an order ideal. -/
def tplusIdeal {b : ℕ} (I A : Finset (TrapElem 4 b)) : ℕ :=
  if Disjoint A I ∧ (∀ x ∈ I ∪ A, ∀ y : TrapElem 4 b, y.LE x → y ∈ I ∪ A)
    then 1 else 0

end TrapezoidA4
