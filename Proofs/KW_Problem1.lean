import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Kinyon–Wanless Problem 1: a positive answer at order 27

Kinyon & Wanless, "Loops with exponent three in all isotopes",
Int. J. Algebra Comput. 25(7) (2015), 1159–1177 (arXiv:1103.0054), Problem 1
asks whether there is a loop satisfying

* (vR1)  `x(y \ (xz)) = y(x \ (yz))`,
* exponent three: `(xx)x = x(xx) = e` for all `x`,

but not

* (vR2)  `((xy)/z)y = ((xz)/y)z`.

We give an explicit loop of order 27 on `ZMod 3 × ZMod 3 × ZMod 3`:
for `x = (x₁, x₂, x₃)`, `y = (y₁, y₂, y₃)`, set
`g(x) = (x₂ + x₂²)(1 + 2x₁²)` (depends only on `x₁, x₂`) and

`x · y = (x₁ + y₁, x₂ + y₂, x₃ + y₃ + g(x)·y₁)`, with identity `e = (0, 0, 0)`.

The left and right divisions are

* `x \ z = (z₁ − x₁, z₂ − x₂, z₃ − x₃ − g(x)·(z₁ − x₁))`,
* `z / y = (z₁ − y₁, z₂ − y₂, z₃ − y₃ − g(z₁ − y₁, z₂ − y₂)·y₁)`

where in the second line `g` is evaluated at the recovered
first two coordinates of the quotient.  All claims are proved by
componentwise `ring` (the identities reduce to polynomial identities
over `ZMod 3`), except exponent three, a 27-case `decide`, and the
explicit (vR2) witness `x = (0,1,0)`, `y = (0,0,0)`, `z = (1,0,0)`,
on which the two sides are `(2,1,0)` and `(2,1,2)`.
No `native_decide` is used. -/

/-- The cocycle: `g(x) = (x₂ + x₂²)(1 + 2x₁²)`, depending only on `x₁, x₂`. -/
def KWg (x : ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 :=
  (x.2.1 + x.2.1 ^ 2) * (1 + 2 * x.1 ^ 2)

/-- Multiplication: `((x₁,x₂),a) · ((y₁,y₂),b) = ((x₁+y₁, x₂+y₂), a + b + g(x)·y₁)`
written with right-nested triples. -/
def KWmul (x y : ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + KWg x * y.1)

/-- Left division `x \ z`: the element `w` with `x · w = z`. -/
def KWldiv (x z : ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 :=
  (z.1 - x.1, z.2.1 - x.2.1, z.2.2 - x.2.2 - KWg x * (z.1 - x.1))

/-- Right division `z / y`: the element `w` with `w · y = z`; here `g` is
evaluated at `(z₁ − y₁, z₂ − y₂)`, the first two coordinates of `w`. -/
def KWrdiv (z y : ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 :=
  (z.1 - y.1, z.2.1 - y.2.1,
    z.2.2 - y.2.2 - ((z.2.1 - y.2.1) + (z.2.1 - y.2.1) ^ 2) * (1 + 2 * (z.1 - y.1) ^ 2) * y.1)

/-- The identity element `e = (0, 0, 0)`. -/
def KW_e : ZMod 3 × ZMod 3 × ZMod 3 := (0, 0, 0)

theorem kw_ldiv_mul (x y : ZMod 3 × ZMod 3 × ZMod 3) : KWldiv x (KWmul x y) = y := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [KWldiv, KWmul, KWg, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem kw_mul_ldiv (x y : ZMod 3 × ZMod 3 × ZMod 3) : KWmul x (KWldiv x y) = y := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [KWldiv, KWmul, KWg, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem kw_rdiv_mul (x y : ZMod 3 × ZMod 3 × ZMod 3) : KWrdiv (KWmul x y) y = x := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [KWrdiv, KWmul, KWg, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem kw_mul_rdiv (x y : ZMod 3 × ZMod 3 × ZMod 3) : KWmul (KWrdiv x y) y = x := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [KWmul, KWrdiv, KWg, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem kw_identity (x : ZMod 3 × ZMod 3 × ZMod 3) :
    KWmul KW_e x = x ∧ KWmul x KW_e = x := by
  obtain ⟨x1, x2, x3⟩ := x
  simp only [KWmul, KWg, KW_e, Prod.mk.injEq]
  exact ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

/-- (vR1): `x(y \ (xz)) = y(x \ (yz))`. Componentwise the two sides differ by
an integer polynomial multiple of `3`, so each component is closed by
`linear_combination` with `(3 : ZMod 3) = 0`. -/
theorem kw_vR1 (x y z : ZMod 3 × ZMod 3 × ZMod 3) :
    KWmul x (KWldiv y (KWmul x z)) = KWmul y (KWldiv x (KWmul y z)) := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨z1, z2, z3⟩ := z
  simp only [KWmul, KWldiv, KWg, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (x1 - y1) * (ZMod.natCast_self 3)
  · linear_combination (x2 - y2) * (ZMod.natCast_self 3)
  · linear_combination ((2) * x1 ^ 2 * x2 ^ 2 * z1 + (2) * x1 ^ 2 * x2 * z1 + (1) * x2 ^ 2 * z1 +
        (1) * x2 * z1 + (1) * x3 + (-2) * y1 ^ 2 * y2 ^ 2 * z1 + (-2) * y1 ^ 2 * y2 * z1 +
        (-1) * y2 ^ 2 * z1 + (-1) * y2 * z1 + (-1) * y3) * (ZMod.natCast_self 3)

/-- Exponent three: `(xx)x = x(xx) = e` for all `x` (27 cases, kernel `decide`). -/
theorem kw_exp3 (x : ZMod 3 × ZMod 3 × ZMod 3) :
    KWmul (KWmul x x) x = KW_e ∧ KWmul x (KWmul x x) = KW_e := by
  obtain ⟨x1, x2, x3⟩ := x
  simp only [KWmul, KWg, KW_e, Prod.mk.injEq]
  revert x1 x2 x3
  decide

/-- Explicit witness that (vR2) fails: for `x = (0,1,0)`, `y = (0,0,0)`, `z = (1,0,0)`,
`((xy)/z)y = (2,1,0)` but `((xz)/y)z = (2,1,2)`. -/
theorem kw_vR2_witness :
    KWmul (KWrdiv (KWmul (0, 1, 0) (0, 0, 0)) (1, 0, 0)) (0, 0, 0) ≠
      KWmul (KWrdiv (KWmul (0, 1, 0) (1, 0, 0)) (0, 0, 0)) (1, 0, 0) := by
  decide

/-- **Problem 1 answer**: the loop above (order 27) is a quasigroup loop
satisfying (vR1) and exponent three, but not (vR2). -/
theorem kw_problem1 :
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3, KWldiv x (KWmul x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3, KWmul x (KWldiv x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3, KWrdiv (KWmul x y) y = x) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3, KWmul (KWrdiv x y) y = x) ∧
    (∀ x : ZMod 3 × ZMod 3 × ZMod 3, KWmul KW_e x = x ∧ KWmul x KW_e = x) ∧
    (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3,
      KWmul x (KWldiv y (KWmul x z)) = KWmul y (KWldiv x (KWmul y z))) ∧
    (∀ x : ZMod 3 × ZMod 3 × ZMod 3,
      KWmul (KWmul x x) x = KW_e ∧ KWmul x (KWmul x x) = KW_e) ∧
    ¬ (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3,
      KWmul (KWrdiv (KWmul x y) z) y = KWmul (KWrdiv (KWmul x z) y) z) := by
  refine ⟨kw_ldiv_mul, kw_mul_ldiv, kw_rdiv_mul, kw_mul_rdiv, kw_identity, kw_vR1, kw_exp3, ?_⟩
  intro h
  exact kw_vR2_witness (h (0, 1, 0) (0, 0, 0) (1, 0, 0))
