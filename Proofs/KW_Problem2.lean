import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Kinyon–Wanless Problem 2: a loop of order 81

Kinyon & Wanless, "Loops with exponent three in all isotopes",
Int. J. Algebra Comput. 25(7) (2015), 1159–1177 (arXiv:1103.0054), Problem 2
asks whether there is a loop satisfying

* (vRL1)  `x(x(xy)) = y`,
* (vRL2)  `((xy)y)y = x`,
* (vRL3)  `x(y(y(xz))) = y(x(x(yz)))`,

but not

* (vRL4)  `(((xy)z)z)y = (((xz)y)y)z`.

We give an explicit loop of order 81 on `ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3`:
for `x = (x₁, x₂, x₃, x₄)`, `y = (y₁, y₂, y₃, y₄)`, set

`g(x, y) = x₁*y₂`, `f(x, y) = x₃*y₃ + x₃*y₁*y₂ + x₁*x₃*y₂`, and

`x · y = (x₁ + y₁, x₂ + y₂, x₃ + y₃ + g(x, y), x₄ + y₄ + f(x, y))`,
with identity `e = (0, 0, 0, 0)`.

The universal identities hold componentwise: each component difference is
either a `ring` identity or `3` times an explicit integer polynomial, closed by
`linear_combination` with `(3 : ZMod 3) = 0`.  (vRL4) fails on the
explicit witness `x = (0,0,0,0)`, `y = (0,1,0,0)`, `z = (1,0,0,0)`, where the two
sides are `(2,2,2,0)` and `(2,2,2,1)`. -/

/-- Multiplication on `(ZMod 3)^4`: `x · y = (x₁+y₁, x₂+y₂, x₃+y₃+x₁y₂,
x₄+y₄+x₃y₃+x₃y₁y₂+x₁x₃y₂)`. -/
def KW2mul (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  (x.1 + y.1, x.2.1 + y.2.1,
    x.2.2.1 + y.2.2.1 + x.1 * y.2.1,
    x.2.2.2 + y.2.2.2 + (x.2.2.1 * y.2.2.1 + x.2.2.1 * y.1 * y.2.1 + x.1 * x.2.2.1 * y.2.1))

/-- The identity element `e = (0, 0, 0, 0)`. -/
def KW2_e : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 := (0, 0, 0, 0)

/-- Left division `x \ z := x(xz)`: the element `w` with `x · w = z`
(this is the solving operation for (vRL1)). -/
def KW2ldiv (x z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  KW2mul x (KW2mul x z)

/-- Right division `z / y := (zy)y`: the element `w` with `w · y = z`
(this is the solving operation for (vRL2)). -/
def KW2rdiv (z y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  KW2mul (KW2mul z y) y

theorem kw2_ldiv_mul (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW2ldiv x (KW2mul x y) = y := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only [KW2ldiv, KW2mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (x1) * (ZMod.natCast_self 3)
  · linear_combination (x2) * (ZMod.natCast_self 3)
  · linear_combination (x3 + x1 * y2 + x1 * x2) * (ZMod.natCast_self 3)
  · linear_combination
      (x4 + x3 * y3 + x3 ^ 2 + x3 * y1 * y2 + x2 * x3 * y1 + 3 * x1 * x3 * y2 + 3 * x1 * x2 * x3) *
        (ZMod.natCast_self 3)

theorem kw2_mul_ldiv (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW2mul x (KW2ldiv x y) = y := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only [KW2ldiv, KW2mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (x1) * (ZMod.natCast_self 3)
  · linear_combination (x2) * (ZMod.natCast_self 3)
  · linear_combination (x3 + x1 * y2 + x1 * x2) * (ZMod.natCast_self 3)
  · linear_combination
      (x4 + x3 * y3 + x3 ^ 2 + x3 * y1 * y2 + x2 * x3 * y1 + 3 * x1 * x3 * y2 + 3 * x1 * x2 * x3) *
        (ZMod.natCast_self 3)

theorem kw2_rdiv_mul (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW2rdiv (KW2mul x y) y = x := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only [KW2rdiv, KW2mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (y1) * (ZMod.natCast_self 3)
  · linear_combination (y2) * (ZMod.natCast_self 3)
  · linear_combination (y3 + y1 * y2 + x1 * y2) * (ZMod.natCast_self 3)
  · linear_combination
      (y4 + y3 ^ 2 + x3 * y3 + 3 * y1 * y2 * y3 + 2 * x3 * y1 * y2 + 2 * x1 * y2 * y3 +
        x1 * x3 * y2 + y1 ^ 2 * y2 ^ 2 + 3 * x1 * y1 * y2 ^ 2 + x1 ^ 2 * y2 ^ 2) *
        (ZMod.natCast_self 3)

theorem kw2_mul_rdiv (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW2mul (KW2rdiv x y) y = x := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only [KW2rdiv, KW2mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (y1) * (ZMod.natCast_self 3)
  · linear_combination (y2) * (ZMod.natCast_self 3)
  · linear_combination (y3 + y1 * y2 + x1 * y2) * (ZMod.natCast_self 3)
  · linear_combination
      (y4 + y3 ^ 2 + x3 * y3 + 3 * y1 * y2 * y3 + 2 * x3 * y1 * y2 + 2 * x1 * y2 * y3 +
        x1 * x3 * y2 + y1 ^ 2 * y2 ^ 2 + 3 * x1 * y1 * y2 ^ 2 + x1 ^ 2 * y2 ^ 2) *
        (ZMod.natCast_self 3)

theorem kw2_identity (x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW2mul KW2_e x = x ∧ KW2mul x KW2_e = x := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  simp only [KW2mul, KW2_e, Prod.mk.injEq]
  exact ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩

/-- (vRL3): `x(y(y(xz))) = y(x(x(yz)))`.  Components 1–3 are exact `ring`
identities; component 4 differs by `3 * A`. -/
theorem kw2_vRL3 (x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW2mul x (KW2mul y (KW2mul y (KW2mul x z))) =
      KW2mul y (KW2mul x (KW2mul x (KW2mul y z))) := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  obtain ⟨z1, z2, z3, z4⟩ := z
  simp only [KW2mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, ?_⟩
  linear_combination
    (x3 * y1 * y2 + x2 * x3 * y1 - x1 * y2 * y3 - x1 * x2 * y3) *
      (ZMod.natCast_self 3)

/-- Exponent three: `x(xx) = e` and `(xx)x = e` for all `x`.  Same
componentwise `3 * A` certificates as (vRL1)/(vRL2). -/
theorem kw2_exp3 (x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW2mul x (KW2mul x x) = KW2_e ∧ KW2mul (KW2mul x x) x = KW2_e := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  simp only [KW2mul, KW2_e, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · linear_combination (x1) * (ZMod.natCast_self 3)
  · linear_combination (x2) * (ZMod.natCast_self 3)
  · linear_combination (x3 + x1 * x2) * (ZMod.natCast_self 3)
  · linear_combination (x4 + x3 ^ 2 + 3 * x1 * x2 * x3) * (ZMod.natCast_self 3)
  · linear_combination (x1) * (ZMod.natCast_self 3)
  · linear_combination (x2) * (ZMod.natCast_self 3)
  · linear_combination (x3 + x1 * x2) * (ZMod.natCast_self 3)
  · linear_combination (x4 + x3 ^ 2 + 3 * x1 * x2 * x3 + x1 ^ 2 * x2 ^ 2) *
      (ZMod.natCast_self 3)

/-- Explicit witness that (vRL4) fails: for `x = (0,0,0,0)`, `y = (0,1,0,0)`,
`z = (1,0,0,0)`, `(((xy)z)z)y = (2,2,2,0)` but `(((xz)y)y)z = (2,2,2,1)`. -/
theorem kw2_vRL4_witness :
    KW2mul (KW2mul (KW2mul (KW2mul (0, 0, 0, 0) (0, 1, 0, 0)) (1, 0, 0, 0)) (1, 0, 0, 0))
        (0, 1, 0, 0) ≠
      KW2mul (KW2mul (KW2mul (KW2mul (0, 0, 0, 0) (1, 0, 0, 0)) (0, 1, 0, 0)) (0, 1, 0, 0))
        (1, 0, 0, 0) := by
  decide

/-- **Problem 2 answer**: the structure above (order 81) is a loop (both
divisions solve the equations, `e` is a two-sided identity) satisfying (vRL1),
(vRL2) and (vRL3) but not (vRL4).  Exponent three is `kw2_exp3`. -/
theorem kw_problem2 :
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW2ldiv x (KW2mul x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW2mul x (KW2ldiv x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW2rdiv (KW2mul x y) y = x) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW2mul (KW2rdiv x y) y = x) ∧
    (∀ x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW2mul KW2_e x = x ∧ KW2mul x KW2_e = x) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW2mul x (KW2mul x (KW2mul x y)) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW2mul (KW2mul (KW2mul x y) y) y = x) ∧
    (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW2mul x (KW2mul y (KW2mul y (KW2mul x z))) =
        KW2mul y (KW2mul x (KW2mul x (KW2mul y z)))) ∧
    ¬ (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW2mul (KW2mul (KW2mul (KW2mul x y) z) z) y =
        KW2mul (KW2mul (KW2mul (KW2mul x z) y) y) z) := by
  refine ⟨kw2_ldiv_mul, kw2_mul_ldiv, kw2_rdiv_mul, kw2_mul_rdiv, kw2_identity,
    fun x y => kw2_ldiv_mul x y, fun x y => kw2_rdiv_mul x y, kw2_vRL3, ?_⟩
  intro h
  exact kw2_vRL4_witness (h (0, 0, 0, 0) (0, 1, 0, 0) (1, 0, 0, 0))
