import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Kinyon–Wanless Problem 6: a van Rees loop whose Steiner quasigroups are not van Rees

Kinyon & Wanless, "Loops with exponent three in all isotopes",
Int. J. Algebra Comput. 25(7) (2015), 1159–1177 (arXiv:1103.0054), Problem 6 asks:

Let `(Q, ·)` be a van Rees loop and fix `c ∈ Q`. Is `(Q, o_c)` a van Rees quasigroup?

where `x o_c y = (x/c)[(y/c)\x]` (Theorem 11 of the paper: `(Q, o_c)` is a Steiner
quasigroup). A Steiner quasigroup is van Rees iff it satisfies
`x o (y o (x o z)) = y o (x o (y o z))` (the identity displayed after Theorem 10).

We give a negative answer: an explicit van Rees loop of order 81 on
`ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3` whose Steiner operation `o_c` fails both
van Rees identities (vR1) and (vR2). The Lean statement below proves the failure
at `c = (0,0,0,0)`; a computer check of the full table (not part of this file)
shows that it fails for every `c`.

For `x = (x₁, x₂, x₃, x₄)`, `y = (y₁, y₂, y₃, y₄)` set

`f(x, y) = x₂y₁ + x₁y₂ + 2x₂y₁²y₂ + 2x₁y₁y₂² + 2x₁x₂²y₁ + 2x₁²x₂y₂` (6 terms),

`g(x, y) = x₃y₂² + 2x₂y₂y₃ + x₂x₃y₂ + 2x₂²y₃ + x₂y₁y₂² + x₂y₁²y₂ + x₂²y₁y₂
        + 2x₂²y₁² + 2x₁x₂y₂² + x₁x₂y₁y₂ + 2x₁x₂²y₂ + x₁x₂²y₁` (12 terms),

`x · y = (x₁ + y₁, x₂ + y₂, x₃ + y₃ + f(x, y), x₄ + y₄ + g(x, y))`,

with identity `e = (0, 0, 0, 0)`. The loop is a central extension of `Z₃²` by
`Z₃` (via `f`) and then of the resulting order-27 loop by `Z₃` (via `g`).

Division is triangular: `x \ z` (the unique `w` with `x · w = z`) has
`w₁ = z₁ - x₁`, `w₂ = z₂ - x₂`, `w₃ = z₃ - x₃ - f(x₁,x₂,w₁,w₂)`,
`w₄ = z₄ - x₄ - g(x₁,x₂,x₃,w₁,w₂,w₃)`, and similarly for `z / y`.
In this file we define the divisions in the *solving* form (as in
`KW2ldiv`/`KW2rdiv` of `KW_Problem2`): `x \ z := x(xz)` and `z / y := (zy)y`,
which agree with the triangular formulas by the division laws proved below.

Why the proofs close: on `ZMod 3` every element satisfies `t³ = t`
(`kw6_cube`) and `((3 : ℕ) : ZMod 3) = 0` (`kw6_three`). The four loop
identities (vRL1)–(vRL4) and the Steiner laws for `o_c` are, componentwise,
ring identities or characteristic-3 identities in components 1–3, and in
component 4 the difference is an explicit combination
`Σ Aᵢ·(vᵢ³ - vᵢ) + 3B` (only the second coordinates `x₂, y₂, z₂, c₂` occur in
the `Aᵢ`), closed by `linear_combination` with `kw6_cube` and `kw6_three`.
The failure of (vR1) for `o_c` is shown at the explicit witness
`x = (0,0,0,0)`, `y = (0,1,0,0)`, `z = (1,0,0,0)`, which works for the 54 values
of `c` with `c₁ = 0`; in particular for `c = (0,0,0,0)` the two sides are
`(2,1,0,0)` and `(2,1,0,1)` (checked by `decide`, no `native_decide`; the same
triple witnesses the failure of (vR2), with sides `(1,1,2,2)` and `(1,1,2,1)`). -/

/-- Multiplication on `(ZMod 3)^4`:
`x · y = (x₁+y₁, x₂+y₂, x₃+y₃+f(x,y), x₄+y₄+g(x,y))` with `f`, `g` as above. -/
def KW6mul (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  (x.1 + y.1, x.2.1 + y.2.1,
    x.2.2.1 + y.2.2.1 +
      (x.2.1 * y.1 + x.1 * y.2.1 + 2 * x.2.1 * y.1 ^ 2 * y.2.1 + 2 * x.1 * y.1 * y.2.1 ^ 2 +
        2 * x.1 * x.2.1 ^ 2 * y.1 + 2 * x.1 ^ 2 * x.2.1 * y.2.1),
    x.2.2.2 + y.2.2.2 +
      (x.2.2.1 * y.2.1 ^ 2 + 2 * x.2.1 * y.2.1 * y.2.2.1 + x.2.1 * x.2.2.1 * y.2.1 +
        2 * x.2.1 ^ 2 * y.2.2.1 + x.2.1 * y.1 * y.2.1 ^ 2 + x.2.1 * y.1 ^ 2 * y.2.1 +
        x.2.1 ^ 2 * y.1 * y.2.1 + 2 * x.2.1 ^ 2 * y.1 ^ 2 + 2 * x.1 * x.2.1 * y.2.1 ^ 2 +
        x.1 * x.2.1 * y.1 * y.2.1 + 2 * x.1 * x.2.1 ^ 2 * y.2.1 + x.1 * x.2.1 ^ 2 * y.1))

/-- The identity element `e = (0, 0, 0, 0)`. -/
def KW6_e : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 := (0, 0, 0, 0)

/-- Left division `x \ z := x(xz)`: the element `w` with `x · w = z`. -/
def KW6ldiv (x z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  KW6mul x (KW6mul x z)

/-- Right division `z / y := (zy)y`: the element `w` with `w · y = z`. -/
def KW6rdiv (z y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  KW6mul (KW6mul z y) y

theorem kw6_cube (t : ZMod 3) : t ^ 3 = t := by
  fin_cases t <;> rfl

theorem kw6_three : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3

theorem kw6_ldiv_mul (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW6ldiv x (KW6mul x y) = y := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only [KW6ldiv, KW6rdiv, KW6mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (x1) * kw6_three
  · linear_combination (x2) * kw6_three
  · linear_combination (x3 + x2*y1 + x1*y2 + (2) * (x1*x2) + (2) * (x2*y1 ^ 2*y2) + (2) * (x2 ^ 2*y1 ^ 2) + (2) * (x1*y1*y2 ^ 2) + (8) * (x1*x2*y1*y2) + (12) * (x1*x2 ^ 2*y1) + (2) * (x1 ^ 2*y2 ^ 2) + (12) * (x1 ^ 2*x2*y2) + (16) * (x1 ^ 2*x2 ^ 2)) * kw6_three
  · linear_combination (2 * (x1*x2*y1)) * kw6_cube x2 +
      (x1 ^ 2*x2) * kw6_cube y2 +
      (x4 + x3*y2 ^ 2 + (2) * (x2*y2*y3) + (5) * (x2*x3*y2) + (4) * (x2 ^ 2*y3) + (8) * (x2 ^ 2*x3) + x2*y1*y2 ^ 2 + x2*y1 ^ 2*y2 + (5) * (x2 ^ 2*y1*y2) + (3) * (x2 ^ 2*y1 ^ 2) + (8) * (x2 ^ 3*y1) + (5) * (x1*x2*y2 ^ 2) + (3) * (x1*x2*y1*y2) + (17) * (x1*x2 ^ 2*y2) + (10) * (x1*x2 ^ 2*y1) + (14) * (x1*x2 ^ 3) + (3) * (x1 ^ 2*x2*y2) + (9) * (x1 ^ 2*x2 ^ 2) + (4) * (x2 ^ 2*y1 ^ 2*y2 ^ 2) + (12) * (x2 ^ 3*y1 ^ 2*y2) + (4) * (x2 ^ 4*y1 ^ 2) + (4) * (x1*x2*y1*y2 ^ 3) + (16) * (x1*x2 ^ 2*y1*y2 ^ 2) + (24) * (x1*x2 ^ 3*y1*y2) + (22) * (x1*x2 ^ 4*y1) + x1 ^ 2*x2*y2 ^ 3 + (12) * (x1 ^ 2*x2 ^ 2*y2 ^ 2) + (28) * (x1 ^ 2*x2 ^ 3*y2) + (16) * (x1 ^ 2*x2 ^ 4)) * kw6_three

theorem kw6_mul_ldiv (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW6mul x (KW6ldiv x y) = y := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only [KW6ldiv, KW6rdiv, KW6mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (x1) * kw6_three
  · linear_combination (x2) * kw6_three
  · linear_combination (x3 + x2*y1 + x1*y2 + (2) * (x1*x2) + (2) * (x2*y1 ^ 2*y2) + (2) * (x2 ^ 2*y1 ^ 2) + (2) * (x1*y1*y2 ^ 2) + (8) * (x1*x2*y1*y2) + (12) * (x1*x2 ^ 2*y1) + (2) * (x1 ^ 2*y2 ^ 2) + (12) * (x1 ^ 2*x2*y2) + (16) * (x1 ^ 2*x2 ^ 2)) * kw6_three
  · linear_combination (2 * (x1*x2*y1)) * kw6_cube x2 +
      (x1 ^ 2*x2) * kw6_cube y2 +
      (x4 + x3*y2 ^ 2 + (2) * (x2*y2*y3) + (5) * (x2*x3*y2) + (4) * (x2 ^ 2*y3) + (8) * (x2 ^ 2*x3) + x2*y1*y2 ^ 2 + x2*y1 ^ 2*y2 + (5) * (x2 ^ 2*y1*y2) + (3) * (x2 ^ 2*y1 ^ 2) + (8) * (x2 ^ 3*y1) + (5) * (x1*x2*y2 ^ 2) + (3) * (x1*x2*y1*y2) + (17) * (x1*x2 ^ 2*y2) + (10) * (x1*x2 ^ 2*y1) + (14) * (x1*x2 ^ 3) + (3) * (x1 ^ 2*x2*y2) + (9) * (x1 ^ 2*x2 ^ 2) + (4) * (x2 ^ 2*y1 ^ 2*y2 ^ 2) + (12) * (x2 ^ 3*y1 ^ 2*y2) + (4) * (x2 ^ 4*y1 ^ 2) + (4) * (x1*x2*y1*y2 ^ 3) + (16) * (x1*x2 ^ 2*y1*y2 ^ 2) + (24) * (x1*x2 ^ 3*y1*y2) + (22) * (x1*x2 ^ 4*y1) + x1 ^ 2*x2*y2 ^ 3 + (12) * (x1 ^ 2*x2 ^ 2*y2 ^ 2) + (28) * (x1 ^ 2*x2 ^ 3*y2) + (16) * (x1 ^ 2*x2 ^ 4)) * kw6_three

theorem kw6_rdiv_mul (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW6rdiv (KW6mul x y) y = x := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only [KW6ldiv, KW6rdiv, KW6mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (y1) * kw6_three
  · linear_combination (y2) * kw6_three
  · linear_combination (y3 + (2) * (y1*y2) + x2*y1 + x1*y2 + (16) * (y1 ^ 2*y2 ^ 2) + (12) * (x2*y1 ^ 2*y2) + (2) * (x2 ^ 2*y1 ^ 2) + (12) * (x1*y1*y2 ^ 2) + (8) * (x1*x2*y1*y2) + (2) * (x1*x2 ^ 2*y1) + (2) * (x1 ^ 2*y2 ^ 2) + (2) * (x1 ^ 2*x2*y2)) * kw6_three
  · linear_combination (2 * (y1 ^ 2*y2)) * kw6_cube x2 +
      (x1*y1*y2) * kw6_cube y2 +
      (y4 + (8) * (y2 ^ 2*y3) + (2) * (x3*y2 ^ 2) + (7) * (x2*y2*y3) + x2*x3*y2 + (2) * (x2 ^ 2*y3) + (14) * (y1*y2 ^ 3) + (9) * (y1 ^ 2*y2 ^ 2) + (15) * (x2*y1*y2 ^ 2) + (10) * (x2*y1 ^ 2*y2) + (4) * (x2 ^ 2*y1*y2) + (3) * (x2 ^ 2*y1 ^ 2) + (8) * (x1*y2 ^ 3) + (3) * (x1*y1*y2 ^ 2) + (7) * (x1*x2*y2 ^ 2) + (3) * (x1*x2*y1*y2) + (2) * (x1*x2 ^ 2*y2) + x1*x2 ^ 2*y1 + (8) * (y1 ^ 2*y2 ^ 4) + (14) * (x2*y1 ^ 2*y2 ^ 3) + (6) * (x2 ^ 2*y1 ^ 2*y2 ^ 2) + (11) * (x1*y1*y2 ^ 4) + (12) * (x1*x2*y1*y2 ^ 3) + (8) * (x1*x2 ^ 2*y1*y2 ^ 2) + (2) * (x1*x2 ^ 3*y1*y2) + (2) * (x1 ^ 2*y2 ^ 4) + (6) * (x1 ^ 2*x2*y2 ^ 3) + (2) * (x1 ^ 2*x2 ^ 2*y2 ^ 2)) * kw6_three

theorem kw6_mul_rdiv (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW6mul (KW6rdiv x y) y = x := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only [KW6ldiv, KW6rdiv, KW6mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (y1) * kw6_three
  · linear_combination (y2) * kw6_three
  · linear_combination (y3 + (2) * (y1*y2) + x2*y1 + x1*y2 + (16) * (y1 ^ 2*y2 ^ 2) + (12) * (x2*y1 ^ 2*y2) + (2) * (x2 ^ 2*y1 ^ 2) + (12) * (x1*y1*y2 ^ 2) + (8) * (x1*x2*y1*y2) + (2) * (x1*x2 ^ 2*y1) + (2) * (x1 ^ 2*y2 ^ 2) + (2) * (x1 ^ 2*x2*y2)) * kw6_three
  · linear_combination (2 * (y1 ^ 2*y2)) * kw6_cube x2 +
      (x1*y1*y2) * kw6_cube y2 +
      (y4 + (8) * (y2 ^ 2*y3) + (2) * (x3*y2 ^ 2) + (7) * (x2*y2*y3) + x2*x3*y2 + (2) * (x2 ^ 2*y3) + (14) * (y1*y2 ^ 3) + (9) * (y1 ^ 2*y2 ^ 2) + (15) * (x2*y1*y2 ^ 2) + (10) * (x2*y1 ^ 2*y2) + (4) * (x2 ^ 2*y1*y2) + (3) * (x2 ^ 2*y1 ^ 2) + (8) * (x1*y2 ^ 3) + (3) * (x1*y1*y2 ^ 2) + (7) * (x1*x2*y2 ^ 2) + (3) * (x1*x2*y1*y2) + (2) * (x1*x2 ^ 2*y2) + x1*x2 ^ 2*y1 + (8) * (y1 ^ 2*y2 ^ 4) + (14) * (x2*y1 ^ 2*y2 ^ 3) + (6) * (x2 ^ 2*y1 ^ 2*y2 ^ 2) + (11) * (x1*y1*y2 ^ 4) + (12) * (x1*x2*y1*y2 ^ 3) + (8) * (x1*x2 ^ 2*y1*y2 ^ 2) + (2) * (x1*x2 ^ 3*y1*y2) + (2) * (x1 ^ 2*y2 ^ 4) + (6) * (x1 ^ 2*x2*y2 ^ 3) + (2) * (x1 ^ 2*x2 ^ 2*y2 ^ 2)) * kw6_three

theorem kw6_identity (x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW6mul KW6_e x = x ∧ KW6mul x KW6_e = x := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  simp only [KW6mul, KW6_e, Prod.mk.injEq]
  exact ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩

/-- (vRL3): `x(y(y(xz))) = y(x(x(yz)))`. -/
theorem kw6_vRL3 (x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW6mul x (KW6mul y (KW6mul y (KW6mul x z))) =
      KW6mul y (KW6mul x (KW6mul x (KW6mul y z))) := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  obtain ⟨z1, z2, z3, z4⟩ := z
  simp only [KW6mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · linear_combination ((2) * (x2*y1 ^ 2*y2) + (2) * (x1*y1*y2 ^ 2) + (-2) * (x1*x2 ^ 2*y1) + (-2) * (x1 ^ 2*x2*y2)) * kw6_three
  · linear_combination (2 * (y1*y2*z1) + 2 * (y1 ^ 2*y2) + x2*y1*z1 + 2 * (x2*y1 ^ 2) + x1*y2*z1 + 2 * (x1*y1*y2) + 2 * (x1*x2*y1)) * kw6_cube x2 +
      (2 * (x2*y1*z1) + 2 * (x1*y2*z1) + x1*y1*y2 + x1*x2*z1 + x1*x2*y1 + x1 ^ 2*y2 + x1 ^ 2*x2) * kw6_cube y2 +
      (x2*y1 ^ 2 + 2 * (x1*y1*y2) + x1*x2*y1 + 2 * (x1 ^ 2*y2)) * kw6_cube z2 +
      ((2) * (x2*y1*y2*z2) + (2) * (x2*y1*y2*z1) + x2*y1*y2 ^ 2 + x2*y1 ^ 2*z2 + (2) * (x2*y1 ^ 2*y2) + (2) * (x2 ^ 2*y1*z2) + x2 ^ 2*y1*z1 + (3) * (x2 ^ 2*y1*y2) + (3) * (x2 ^ 2*y1 ^ 2) + (2) * (x2 ^ 3*y1) + (-2) * (x1*y2 ^ 2*z2) + (-2) * (x1*y2 ^ 3) + (-2) * (x1*y1*y2 ^ 2) + (-2) * (x1*x2*y2*z2) + (-3) * (x1*x2*y2 ^ 2) + x1*x2*y1*z2 + x1*x2*y1*y2 - (x1*x2 ^ 2*y2) + (3) * (x1*x2 ^ 2*y1) + (-2) * (x1 ^ 2*y2 ^ 2) - (x1 ^ 2*x2*y2) + (4) * (x2*y1*y2*z1*z2 ^ 2) + (4) * (x2*y1*y2 ^ 2*z1*z2) + (-2) * (x2*y1*y2 ^ 3*z1) + x2*y1 ^ 2*z2 ^ 3 + (4) * (x2*y1 ^ 2*y2*z2 ^ 2) + (8) * (x2*y1 ^ 2*y2 ^ 2*z2) + (8) * (x2*y1 ^ 2*y2 ^ 3) + (4) * (x2 ^ 2*y1*z1*z2 ^ 2) + (12) * (x2 ^ 2*y1*y2*z1*z2) + (4) * (x2 ^ 2*y1*y2 ^ 2*z1) + (4) * (x2 ^ 2*y1 ^ 2*z2 ^ 2) + (12) * (x2 ^ 2*y1 ^ 2*y2*z2) + (16) * (x2 ^ 2*y1 ^ 2*y2 ^ 2) + (8) * (x2 ^ 3*y1*z1*z2) + (6) * (x2 ^ 3*y1*y2*z1) + (4) * (x2 ^ 3*y1 ^ 2*z2) + (10) * (x2 ^ 3*y1 ^ 2*y2) + (5) * (x2 ^ 4*y1*z1) + (2) * (x2 ^ 4*y1 ^ 2) + (-4) * (x1*y2 ^ 2*z1*z2 ^ 2) + (-8) * (x1*y2 ^ 3*z1*z2) + (-6) * (x1*y2 ^ 4*z1) + (-2) * (x1*y1*y2*z2 ^ 3) + (-8) * (x1*y1*y2 ^ 2*z2 ^ 2) + (-12) * (x1*y1*y2 ^ 3*z2) + (-3) * (x1*y1*y2 ^ 4) + (-4) * (x1*x2*y2*z1*z2 ^ 2) + (-12) * (x1*x2*y2 ^ 2*z1*z2) + (-7) * (x1*x2*y2 ^ 3*z1) + x1*x2*y1*z2 ^ 3 + (-8) * (x1*x2*y1*y2 ^ 2*z2) + (-3) * (x1*x2*y1*y2 ^ 3) + (-4) * (x1*x2 ^ 2*y2*z1*z2) + (-4) * (x1*x2 ^ 2*y2 ^ 2*z1) + (8) * (x1*x2 ^ 2*y1*z2 ^ 2) + (8) * (x1*x2 ^ 2*y1*y2*z2) + x1*x2 ^ 3*y2*z1 + (12) * (x1*x2 ^ 3*y1*z2) + (2) * (x1*x2 ^ 3*y1*y2) + (2) * (x1*x2 ^ 4*y1) + (-2) * (x1 ^ 2*y2*z2 ^ 3) + (-4) * (x1 ^ 2*y2 ^ 2*z2 ^ 2) + (-4) * (x1 ^ 2*y2 ^ 3*z2) + (-3) * (x1 ^ 2*y2 ^ 4) + (-4) * (x1 ^ 2*x2*y2*z2 ^ 2) + (-12) * (x1 ^ 2*x2*y2 ^ 2*z2) + (-11) * (x1 ^ 2*x2*y2 ^ 3) + (-8) * (x1 ^ 2*x2 ^ 2*y2*z2) + (-16) * (x1 ^ 2*x2 ^ 2*y2 ^ 2) + (-8) * (x1 ^ 2*x2 ^ 3*y2)) * kw6_three

/-- (vRL4): `(((xy)z)z)y = (((xz)y)y)z`. -/
theorem kw6_vRL4 (x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW6mul (KW6mul (KW6mul (KW6mul x y) z) z) y =
      KW6mul (KW6mul (KW6mul (KW6mul x z) y) y) z := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  obtain ⟨z1, z2, z3, z4⟩ := z
  simp only [KW6mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · linear_combination ((2) * (y2*z1 ^ 2*z2) + (2) * (y1*z1*z2 ^ 2) + (-2) * (y1*y2 ^ 2*z1) + (-2) * (y1 ^ 2*y2*z2)) * kw6_three
  · linear_combination (2 * (y2*z1 ^ 2) + y1*z1*z2 + 2 * (y1*y2*z1) + y1 ^ 2*z2) * kw6_cube x2 +
      (z1 ^ 2*z2 + y2*z1 ^ 2 + y1*z1*z2 + y1*y2*z1 + x1*z1*z2 + 2 * (x1*y2*z1) + 2 * (x1*y1*z2)) * kw6_cube y2 +
      (2 * (y1*z1*z2) + 2 * (y1*y2*z1) + 2 * (y1 ^ 2*z2) + 2 * (y1 ^ 2*y2) + x1*y2*z1 + x1*y1*z2 + 2 * (x1*y1*y2)) * kw6_cube z2 +
      (y3*z2 ^ 2 - (y2*z2*z3) + y2*y3*z2 - (y2 ^ 2*z3) + (2) * (y2*z1*z2 ^ 2) + (-2) * (y2*z1 ^ 2*z2) + (4) * (y2 ^ 2*z1*z2) + (-2) * (y2 ^ 2*z1 ^ 2) + (2) * (y2 ^ 3*z1) + (-2) * (y1*z2 ^ 3) + (2) * (y1*z1*z2 ^ 2) + (-4) * (y1*y2*z2 ^ 2) + y1*y2*z1*z2 + (-2) * (y1*y2 ^ 2*z2) - (y1*y2 ^ 2*z1) + (3) * (y1 ^ 2*z2 ^ 2) + (3) * (y1 ^ 2*y2*z2) + (2) * (x2*y2*z1*z2) + (2) * (x2*y2 ^ 2*z1) + (-2) * (x2*y1*z2 ^ 2) + x2*y1*z1*z2 + (-2) * (x2*y1*y2*z2) + x2*y1 ^ 2*z2 + x1*y1*z2 ^ 2 + (2) * (x1*y1*y2*z2) + (4) * (y2*z1 ^ 2*z2 ^ 3) + (8) * (y2 ^ 2*z1 ^ 2*z2 ^ 2) + (5) * (y2 ^ 3*z1 ^ 2*z2) + y2 ^ 4*z1 ^ 2 + (-2) * (y1*z1*z2 ^ 4) + (-2) * (y1*y2*z1*z2 ^ 3) + y1*y2 ^ 3*z1*z2 + y1*y2 ^ 4*z1 + (-2) * (y1 ^ 2*z2 ^ 4) + (-6) * (y1 ^ 2*y2*z2 ^ 3) + (-8) * (y1 ^ 2*y2 ^ 2*z2 ^ 2) + (-4) * (y1 ^ 2*y2 ^ 3*z2) + (4) * (x2*y2*z1 ^ 2*z2 ^ 2) + (6) * (x2*y2 ^ 2*z1 ^ 2*z2) + (2) * (x2*y2 ^ 3*z1 ^ 2) + (-6) * (x2*y1*z1*z2 ^ 3) + (-4) * (x2*y1*y2*z1*z2 ^ 2) + (4) * (x2*y1*y2 ^ 2*z1*z2) + (6) * (x2*y1*y2 ^ 3*z1) + (-2) * (x2*y1 ^ 2*z2 ^ 3) + (-6) * (x2*y1 ^ 2*y2*z2 ^ 2) + (-4) * (x2*y1 ^ 2*y2 ^ 2*z2) + (2) * (x2 ^ 2*y2*z1 ^ 2*z2) + (2) * (x2 ^ 2*y2 ^ 2*z1 ^ 2) + (-4) * (x2 ^ 2*y1*z1*z2 ^ 2) + (4) * (x2 ^ 2*y1*y2 ^ 2*z1) + (-2) * (x2 ^ 2*y1 ^ 2*z2 ^ 2) + (-2) * (x2 ^ 2*y1 ^ 2*y2*z2) - (x2 ^ 3*y1*z1*z2) - (x2 ^ 3*y1 ^ 2*z2) - (x1*y2*z1*z2 ^ 3) + (2) * (x1*y2 ^ 2*z1*z2 ^ 2) + (3) * (x1*y2 ^ 3*z1*z2) + (2) * (x1*y2 ^ 4*z1) + (-3) * (x1*y1*z2 ^ 4) + (-4) * (x1*y1*y2*z2 ^ 3) + (-2) * (x1*y1*y2 ^ 2*z2 ^ 2) + (2) * (x1*x2*y2*z1*z2 ^ 2) + (6) * (x1*x2*y2 ^ 2*z1*z2) + (4) * (x1*x2*y2 ^ 3*z1) + (-4) * (x1*x2*y1*z2 ^ 3) + (-6) * (x1*x2*y1*y2*z2 ^ 2) + (-2) * (x1*x2*y1*y2 ^ 2*z2) + (2) * (x1*x2 ^ 2*y2*z1*z2) + (2) * (x1*x2 ^ 2*y2 ^ 2*z1) + (-2) * (x1*x2 ^ 2*y1*z2 ^ 2) + (-2) * (x1*x2 ^ 2*y1*y2*z2)) * kw6_three

/-- The Steiner operation of Theorem 11: `x o_c y = (x/c)[(y/c)\x]`,
with divisions in solving form. -/
def KW6st (c x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  KW6mul (KW6rdiv x c) (KW6ldiv (KW6rdiv y c) x)

/-- `(Q, o_c)` is commutative, for every `c`. -/
theorem kw6_st_comm (c x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW6st c x y = KW6st c y x := by
  obtain ⟨c1, c2, c3, c4⟩ := c
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only [KW6st, KW6ldiv, KW6rdiv, KW6mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · linear_combination ((14) * (y2*c1 ^ 2*c2) + (6) * (y2 ^ 2*c1 ^ 2) + (14) * (y1*c1*c2 ^ 2) + (24) * (y1*y2*c1*c2) + (4) * (y1*y2 ^ 2*c1) + (6) * (y1 ^ 2*c2 ^ 2) + (4) * (y1 ^ 2*y2*c2) + (-14) * (x2*c1 ^ 2*c2) + (8) * (x2*y1*y2*c1) + (4) * (x2*y1 ^ 2*c2) + (2) * (x2*y1 ^ 2*y2) + (-6) * (x2 ^ 2*c1 ^ 2) + (-4) * (x2 ^ 2*y1*c1) + (-14) * (x1*c1*c2 ^ 2) + (4) * (x1*y2 ^ 2*c1) + (8) * (x1*y1*y2*c2) + (2) * (x1*y1*y2 ^ 2) + (-24) * (x1*x2*c1*c2) + (-8) * (x1*x2*y2*c1) + (-8) * (x1*x2*y1*c2) + (-4) * (x1*x2 ^ 2*c1) + (-2) * (x1*x2 ^ 2*y1) + (-6) * (x1 ^ 2*c2 ^ 2) + (-4) * (x1 ^ 2*y2*c2) + (-4) * (x1 ^ 2*x2*c2) + (-2) * (x1 ^ 2*x2*y2)) * kw6_three
  · linear_combination (y2*c1 ^ 2 + 2 * (y1*y2*c1) + 2 * (y1 ^ 2*c2) + 2 * (y1 ^ 2*y2) + x2*y1*c1 + 2 * (x2*y1 ^ 2) + 2 * (x1*y2*c1) + 2 * (x1*y1*c2) + 2 * (x1*y1*y2) + x1*x2*c1 + 2 * (x1*x2*y1)) * kw6_cube x2 +
      (2 * (y1*y2*c1) + 2 * (x2*c1 ^ 2) + x2*y1*c1 + 2 * (x1*y2*c1) + x1*y1*c2 + x1*y1*y2 + x1*x2*c1 + x1*x2*y1 + x1 ^ 2*c2 + x1 ^ 2*y2 + x1 ^ 2*x2) * kw6_cube y2 +
      (y1 ^ 2*y2 + x2*y1*c1 + 2 * (x2*y1 ^ 2) + 2 * (x1*y2*c1) + 2 * (x1*y1*y2) + x1*x2*y1 + x1 ^ 2*y2 + 2 * (x1 ^ 2*x2)) * kw6_cube c2 +
      (y3*c2 ^ 2 - (y2*c2*c3) - (x3*c2 ^ 2) + x2*c2*c3 + (-24) * (y2*c1*c2 ^ 2) + (-45) * (y2*c1 ^ 2*c2) + (-21) * (y2 ^ 2*c1*c2) + (-13) * (y2 ^ 2*c1 ^ 2) + (-4) * (y2 ^ 3*c1) + (18) * (y1*c2 ^ 3) + (38) * (y1*c1*c2 ^ 2) + (11) * (y1*y2*c2 ^ 2) + (-8) * (y1*y2*c1*c2) + (2) * (y1*y2 ^ 2*c2) + (-4) * (y1*y2 ^ 2*c1) + (12) * (y1 ^ 2*c2 ^ 2) + (3) * (y1 ^ 2*y2*c2) + (24) * (x2*c1*c2 ^ 2) + (45) * (x2*c1 ^ 2*c2) + x2*y2*c1 ^ 2 + (-4) * (x2*y2 ^ 2*c1) + (28) * (x2*y1*c2 ^ 2) + (51) * (x2*y1*c1*c2) + (12) * (x2*y1*y2*c2) + (5) * (x2*y1*y2*c1) + x2*y1*y2 ^ 2 + (12) * (x2*y1 ^ 2*c2) + (2) * (x2*y1 ^ 2*y2) + (21) * (x2 ^ 2*c1*c2) + (13) * (x2 ^ 2*c1 ^ 2) + (4) * (x2 ^ 2*y2*c1) + (14) * (x2 ^ 2*y1*c2) + (13) * (x2 ^ 2*y1*c1) + (3) * (x2 ^ 2*y1*y2) + (3) * (x2 ^ 2*y1 ^ 2) + (4) * (x2 ^ 3*c1) + (2) * (x2 ^ 3*y1) + (-18) * (x1*c2 ^ 3) + (-38) * (x1*c1*c2 ^ 2) + (-28) * (x1*y2*c2 ^ 2) + (-50) * (x1*y2*c1*c2) + (-14) * (x1*y2 ^ 2*c2) + (-12) * (x1*y2 ^ 2*c1) + (-2) * (x1*y2 ^ 3) + (-7) * (x1*y1*y2*c2) + (-2) * (x1*y1*y2 ^ 2) + (-11) * (x1*x2*c2 ^ 2) + (8) * (x1*x2*c1*c2) + (-12) * (x1*x2*y2*c2) + (-3) * (x1*x2*y2*c1) + (-3) * (x1*x2*y2 ^ 2) + (9) * (x1*x2*y1*c2) + x1*x2*y1*y2 + (-2) * (x1*x2 ^ 2*c2) + (5) * (x1*x2 ^ 2*c1) - (x1*x2 ^ 2*y2) + (3) * (x1*x2 ^ 2*y1) + (-12) * (x1 ^ 2*c2 ^ 2) + (-10) * (x1 ^ 2*y2*c2) + (-2) * (x1 ^ 2*y2 ^ 2) + (-2) * (x1 ^ 2*x2*c2) - (x1 ^ 2*x2*y2) + (-68) * (y2*c1 ^ 2*c2 ^ 3) + (-78) * (y2 ^ 2*c1 ^ 2*c2 ^ 2) + (-44) * (y2 ^ 3*c1 ^ 2*c2) + (-8) * (y2 ^ 4*c1 ^ 2) + (460) * (y1*c1*c2 ^ 4) + (770) * (y1*y2*c1*c2 ^ 3) + (340) * (y1*y2 ^ 2*c1*c2 ^ 2) + (30) * (y1*y2 ^ 3*c1*c2) + (-6) * (y1*y2 ^ 4*c1) + (224) * (y1 ^ 2*c2 ^ 4) + (285) * (y1 ^ 2*y2*c2 ^ 3) + (118) * (y1 ^ 2*y2 ^ 2*c2 ^ 2) + (16) * (y1 ^ 2*y2 ^ 3*c2) + (68) * (x2*c1 ^ 2*c2 ^ 3) + (-4) * (x2*y2 ^ 2*c1 ^ 2*c2) + (-6) * (x2*y2 ^ 3*c1 ^ 2) + (661) * (x2*y1*c1*c2 ^ 3) + (912) * (x2*y1*y2*c1*c2 ^ 2) + (320) * (x2*y1*y2 ^ 2*c1*c2) + (29) * (x2*y1*y2 ^ 3*c1) + (330) * (x2*y1 ^ 2*c2 ^ 3) + (320) * (x2*y1 ^ 2*y2*c2 ^ 2) + (96) * (x2*y1 ^ 2*y2 ^ 2*c2) + (8) * (x2*y1 ^ 2*y2 ^ 3) + (78) * (x2 ^ 2*c1 ^ 2*c2 ^ 2) + (4) * (x2 ^ 2*y2*c1 ^ 2*c2) + (308) * (x2 ^ 2*y1*c1*c2 ^ 2) + (304) * (x2 ^ 2*y1*y2*c1*c2) + (56) * (x2 ^ 2*y1*y2 ^ 2*c1) + (164) * (x2 ^ 2*y1 ^ 2*c2 ^ 2) + (104) * (x2 ^ 2*y1 ^ 2*y2*c2) + (16) * (x2 ^ 2*y1 ^ 2*y2 ^ 2) + (44) * (x2 ^ 3*c1 ^ 2*c2) + (5) * (x2 ^ 3*y2*c1 ^ 2) + (64) * (x2 ^ 3*y1*c1*c2) + (34) * (x2 ^ 3*y1*y2*c1) + (34) * (x2 ^ 3*y1 ^ 2*c2) + (10) * (x2 ^ 3*y1 ^ 2*y2) + (8) * (x2 ^ 4*c1 ^ 2) + (5) * (x2 ^ 4*y1*c1) + (2) * (x2 ^ 4*y1 ^ 2) + (-460) * (x1*c1*c2 ^ 4) + (-662) * (x1*y2*c1*c2 ^ 3) + (-308) * (x1*y2 ^ 2*c1*c2 ^ 2) + (-64) * (x1*y2 ^ 3*c1*c2) + (-6) * (x1*y2 ^ 4*c1) + (106) * (x1*y1*y2*c2 ^ 3) + (48) * (x1*y1*y2 ^ 2*c2 ^ 2) + (-3) * (x1*y1*y2 ^ 3*c2) + (-3) * (x1*y1*y2 ^ 4) + (-770) * (x1*x2*c1*c2 ^ 3) + (-912) * (x1*x2*y2*c1*c2 ^ 2) + (-304) * (x1*x2*y2 ^ 2*c1*c2) + (-35) * (x1*x2*y2 ^ 3*c1) + (-107) * (x1*x2*y1*c2 ^ 3) + (-3) * (x1*x2*y1*y2 ^ 3) + (-340) * (x1*x2 ^ 2*c1*c2 ^ 2) + (-320) * (x1*x2 ^ 2*y2*c1*c2) + (-56) * (x1*x2 ^ 2*y2 ^ 2*c1) + (-48) * (x1*x2 ^ 2*y1*c2 ^ 2) + (-30) * (x1*x2 ^ 3*c1*c2) + (-30) * (x1*x2 ^ 3*y2*c1) + (2) * (x1*x2 ^ 3*y1*c2) + (2) * (x1*x2 ^ 3*y1*y2) + (5) * (x1*x2 ^ 4*c1) + (2) * (x1*x2 ^ 4*y1) + (-224) * (x1 ^ 2*c2 ^ 4) + (-331) * (x1 ^ 2*y2*c2 ^ 3) + (-164) * (x1 ^ 2*y2 ^ 2*c2 ^ 2) + (-35) * (x1 ^ 2*y2 ^ 3*c2) + (-3) * (x1 ^ 2*y2 ^ 4) + (-286) * (x1 ^ 2*x2*c2 ^ 3) + (-320) * (x1 ^ 2*x2*y2*c2 ^ 2) + (-104) * (x1 ^ 2*x2*y2 ^ 2*c2) + (-11) * (x1 ^ 2*x2*y2 ^ 3) + (-118) * (x1 ^ 2*x2 ^ 2*c2 ^ 2) + (-96) * (x1 ^ 2*x2 ^ 2*y2*c2) + (-16) * (x1 ^ 2*x2 ^ 2*y2 ^ 2) + (-16) * (x1 ^ 2*x2 ^ 3*c2) + (-8) * (x1 ^ 2*x2 ^ 3*y2)) * kw6_three

/-- `(Q, o_c)` is idempotent, for every `c`: `x o_c x = x`. -/
theorem kw6_st_idem (c x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW6st c x x = x := by
  obtain ⟨c1, c2, c3, c4⟩ := c
  obtain ⟨x1, x2, x3, x4⟩ := x
  simp only [KW6st, KW6ldiv, KW6rdiv, KW6mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination ((2) * (c1) + x1) * kw6_three
  · linear_combination ((2) * (c2) + x2) * kw6_three
  · linear_combination ((2) * (c3) + x3 + (10) * (c1*c2) + (8) * (x2*c1) + (8) * (x1*c2) + (4) * (x1*x2) + (264) * (c1 ^ 2*c2 ^ 2) + (362) * (x2*c1 ^ 2*c2) + (122) * (x2 ^ 2*c1 ^ 2) + (362) * (x1*c1*c2 ^ 2) + (488) * (x1*x2*c1*c2) + (168) * (x1*x2 ^ 2*c1) + (122) * (x1 ^ 2*c2 ^ 2) + (168) * (x1 ^ 2*x2*c2) + (56) * (x1 ^ 2*x2 ^ 2)) * kw6_three
  · linear_combination (2 * (c1 ^ 2*c2) + x2*c1 ^ 2 + x1*c1*c2 + 2 * (x1*x2*c1)) * kw6_cube x2 +
      (x1*c1*c2 + 2 * (x1*x2*c1) + 2 * (x1 ^ 2*c2) + x1 ^ 2*x2) * kw6_cube c2 +
      ((2) * (c4) + x4 + (70) * (c2 ^ 2*c3) + (51) * (x3*c2 ^ 2) + (93) * (x2*c2*c3) + (64) * (x2*x3*c2) + (32) * (x2 ^ 2*c3) + (20) * (x2 ^ 2*x3) + (294) * (c1*c2 ^ 3) + (149) * (c1 ^ 2*c2 ^ 2) + (632) * (x2*c1*c2 ^ 2) + (175) * (x2*c1 ^ 2*c2) + (441) * (x2 ^ 2*c1*c2) + (52) * (x2 ^ 2*c1 ^ 2) + (100) * (x2 ^ 3*c1) + (246) * (x1*c2 ^ 3) + (221) * (x1*c1*c2 ^ 2) + (445) * (x1*x2*c2 ^ 2) + (257) * (x1*x2*c1*c2) + (264) * (x1*x2 ^ 2*c2) + (74) * (x1*x2 ^ 2*c1) + (50) * (x1*x2 ^ 3) + (86) * (x1 ^ 2*c2 ^ 2) + (99) * (x1 ^ 2*x2*c2) + (28) * (x1 ^ 2*x2 ^ 2) + (1280) * (c1 ^ 2*c2 ^ 4) + (3604) * (x2*c1 ^ 2*c2 ^ 3) + (3670) * (x2 ^ 2*c1 ^ 2*c2 ^ 2) + (1610) * (x2 ^ 3*c1 ^ 2*c2) + (257) * (x2 ^ 4*c1 ^ 2) + (2073) * (x1*c1*c2 ^ 4) + (5456) * (x1*x2*c1*c2 ^ 3) + (5472) * (x1*x2 ^ 2*c1*c2 ^ 2) + (2463) * (x1*x2 ^ 3*c1*c2) + (418) * (x1*x2 ^ 4*c1) + (746) * (x1 ^ 2*c2 ^ 4) + (2093) * (x1 ^ 2*x2*c2 ^ 3) + (2118) * (x1 ^ 2*x2 ^ 2*c2 ^ 2) + (920) * (x1 ^ 2*x2 ^ 3*c2) + (144) * (x1 ^ 2*x2 ^ 4)) * kw6_three

/-- `(Q, o_c)` is a quasigroup with both divisions equal to `o_c` itself:
`x o_c (x o_c y) = y` for every `c`. -/
theorem kw6_st_inv1 (c x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW6st c x (KW6st c x y) = y := by
  obtain ⟨c1, c2, c3, c4⟩ := c
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only [KW6st, KW6ldiv, KW6rdiv, KW6mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination ((6) * (c1) + y1 + (2) * (x1)) * kw6_three
  · linear_combination ((6) * (c2) + y2 + (2) * (x2)) * kw6_three
  · linear_combination ((6) * (c3) + y3 + (2) * (x3) + (102) * (c1*c2) + (24) * (y2*c1) + (24) * (y1*c2) + (4) * (y1*y2) + (36) * (x2*c1) + (8) * (x2*y1) + (36) * (x1*c2) + (8) * (x1*y2) + (10) * (x1*x2) + (24072) * (c1 ^ 2*c2 ^ 2) + (10640) * (y2*c1 ^ 2*c2) + (1160) * (y2 ^ 2*c1 ^ 2) + (10640) * (y1*c1*c2 ^ 2) + (4640) * (y1*y2*c1*c2) + (496) * (y1*y2 ^ 2*c1) + (1160) * (y1 ^ 2*c2 ^ 2) + (496) * (y1 ^ 2*y2*c2) + (48) * (y1 ^ 2*y2 ^ 2) + (16210) * (x2*c1 ^ 2*c2) + (3600) * (x2*y2*c1 ^ 2) + (7200) * (x2*y1*c1*c2) + (1584) * (x2*y1*y2*c1) + (792) * (x2*y1 ^ 2*c2) + (172) * (x2*y1 ^ 2*y2) + (2698) * (x2 ^ 2*c1 ^ 2) + (1200) * (x2 ^ 2*y1*c1) + (132) * (x2 ^ 2*y1 ^ 2) + (16210) * (x1*c1*c2 ^ 2) + (7200) * (x1*y2*c1*c2) + (792) * (x1*y2 ^ 2*c1) + (3600) * (x1*y1*c2 ^ 2) + (1584) * (x1*y1*y2*c2) + (172) * (x1*y1*y2 ^ 2) + (10792) * (x1*x2*c1*c2) + (2400) * (x1*x2*y2*c1) + (2400) * (x1*x2*y1*c2) + (528) * (x1*x2*y1*y2) + (1796) * (x1*x2 ^ 2*c1) + (400) * (x1*x2 ^ 2*y1) + (2698) * (x1 ^ 2*c2 ^ 2) + (1200) * (x1 ^ 2*y2*c2) + (132) * (x1 ^ 2*y2 ^ 2) + (1796) * (x1 ^ 2*x2*c2) + (400) * (x1 ^ 2*x2*y2) + (296) * (x1 ^ 2*x2 ^ 2)) * kw6_three
  · linear_combination (2 * (c1 ^ 2*c2) + y2*c1 ^ 2 + 2 * (y1*c1*c2) + y1 ^ 2*y2 + 2 * (x2*c1 ^ 2) + x2*y1*c1 + 2 * (x2*y1 ^ 2) + 2 * (x1*c1*c2) + 2 * (x1*y2*c1) + 2 * (x1*y1*c2) + 2 * (x1*y1*y2) + 2 * (x1*x2*c1) + 2 * (x1*x2*y1)) * kw6_cube x2 +
      (c1 ^ 2*c2 + 2 * (x1*c1*c2) + 2 * (x1*y1*y2) + x1*x2*c1 + x1*x2*y1 + x1 ^ 2*c2 + x1 ^ 2*y2 + x1 ^ 2*x2) * kw6_cube y2 +
      (2 * (y1*c1*c2) + x1*c1*c2 + 2 * (x1*y2*c1) + 2 * (x1*y1*c2) + x1*x2*c1 + x1*x2*y1 + x1 ^ 2*c2 + x1 ^ 2*y2 + x1 ^ 2*x2) * kw6_cube c2 +
      ((6) * (c4) + y4 + (2) * (x4) + (1938) * (c2 ^ 2*c3) + (424) * (y3*c2 ^ 2) + (872) * (y2*c2*c3) + (184) * (y2*y3*c2) + (104) * (y2 ^ 2*c3) + (20) * (y2 ^ 2*y3) + (671) * (x3*c2 ^ 2) + (304) * (x3*y2*c2) + (36) * (x3*y2 ^ 2) + (1273) * (x2*c2*c3) + (280) * (x2*y3*c2) + (280) * (x2*y2*c3) + (60) * (x2*y2*y3) + (432) * (x2*x3*c2) + (96) * (x2*x3*y2) + (216) * (x2 ^ 2*c3) + (48) * (x2 ^ 2*y3) + (70) * (x2 ^ 2*x3) + (27030) * (c1*c2 ^ 3) + (11475) * (c1 ^ 2*c2 ^ 2) + (17856) * (y2*c1*c2 ^ 2) + (4627) * (y2*c1 ^ 2*c2) + (3868) * (y2 ^ 2*c1*c2) + (492) * (y2 ^ 2*c1 ^ 2) + (272) * (y2 ^ 3*c1) + (7056) * (y1*c2 ^ 3) + (5606) * (y1*c1*c2 ^ 2) + (4232) * (y1*y2*c2 ^ 2) + (2256) * (y1*y2*c1*c2) + (832) * (y1*y2 ^ 2*c2) + (240) * (y1*y2 ^ 2*c1) + (52) * (y1*y2 ^ 3) + (696) * (y1 ^ 2*c2 ^ 2) + (280) * (y1 ^ 2*y2*c2) + (30) * (y1 ^ 2*y2 ^ 2) + (28080) * (x2*c1*c2 ^ 2) + (7515) * (x2*c1 ^ 2*c2) + (12424) * (x2*y2*c1*c2) + (1451) * (x2*y2*c1 ^ 2) + (1356) * (x2*y2 ^ 2*c1) + (7096) * (x2*y1*c2 ^ 2) + (3670) * (x2*y1*c1*c2) + (2848) * (x2*y1*y2*c2) + (704) * (x2*y1*y2*c1) + (282) * (x2*y1*y2 ^ 2) + (456) * (x2*y1 ^ 2*c2) + (87) * (x2*y1 ^ 2*y2) + (9637) * (x2 ^ 2*c1*c2) + (1267) * (x2 ^ 2*c1 ^ 2) + (2140) * (x2 ^ 2*y2*c1) + (2364) * (x2 ^ 2*y1*c2) + (619) * (x2 ^ 2*y1*c1) + (474) * (x2 ^ 2*y1*y2) + (78) * (x2 ^ 2*y1 ^ 2) + (1092) * (x2 ^ 3*c1) + (260) * (x2 ^ 3*y1) + (9198) * (x1*c2 ^ 3) + (7709) * (x1*c1*c2 ^ 2) + (5904) * (x1*y2*c2 ^ 2) + (3132) * (x1*y2*c1*c2) + (1240) * (x1*y2 ^ 2*c2) + (332) * (x1*y2 ^ 2*c1) + (84) * (x1*y2 ^ 3) + (1902) * (x1*y1*c2 ^ 2) + (776) * (x1*y1*y2*c2) + (84) * (x1*y1*y2 ^ 2) + (8757) * (x1*x2*c2 ^ 2) + (5009) * (x1*x2*c1*c2) + (3760) * (x1*x2*y2*c2) + (977) * (x1*x2*y2*c1) + (396) * (x1*x2*y2 ^ 2) + (1233) * (x1*x2*y1*c2) + (241) * (x1*x2*y1*y2) + (2762) * (x1*x2 ^ 2*c2) + (836) * (x1*x2 ^ 2*c1) + (596) * (x1*x2 ^ 2*y2) + (206) * (x1*x2 ^ 2*y1) + (286) * (x1*x2 ^ 3) + (1343) * (x1 ^ 2*c2 ^ 2) + (558) * (x1 ^ 2*y2*c2) + (61) * (x1 ^ 2*y2 ^ 2) + (859) * (x1 ^ 2*x2*c2) + (171) * (x1 ^ 2*x2*y2) + (141) * (x1 ^ 2*x2 ^ 2) + (1344496) * (c1 ^ 2*c2 ^ 4) + (1093304) * (y2*c1 ^ 2*c2 ^ 3) + (320944) * (y2 ^ 2*c1 ^ 2*c2 ^ 2) + (39485) * (y2 ^ 3*c1 ^ 2*c2) + (1640) * (y2 ^ 4*c1 ^ 2) + (683906) * (y1*c1*c2 ^ 4) + (556968) * (y1*y2*c1*c2 ^ 3) + (164008) * (y1*y2 ^ 2*c1*c2 ^ 2) + (20280) * (y1*y2 ^ 3*c1*c2) + (848) * (y1*y2 ^ 4*c1) + (86920) * (y1 ^ 2*c2 ^ 4) + (71104) * (y1 ^ 2*y2*c2 ^ 3) + (20048) * (y1 ^ 2*y2 ^ 2*c2 ^ 2) + (2192) * (y1 ^ 2*y2 ^ 3*c2) + (64) * (y1 ^ 2*y2 ^ 4) + (1917208) * (x2*c1 ^ 2*c2 ^ 3) + (1189040) * (x2*y2*c1 ^ 2*c2 ^ 2) + (238488) * (x2*y2 ^ 2*c1 ^ 2*c2) + (15256) * (x2*y2 ^ 3*c1 ^ 2) + (968736) * (x2*y1*c1*c2 ^ 3) + (601976) * (x2*y1*y2*c1*c2 ^ 2) + (121152) * (x2*y1*y2 ^ 2*c1*c2) + (7792) * (x2*y1*y2 ^ 3*c1) + (122712) * (x2*y1 ^ 2*c2 ^ 3) + (76636) * (x2*y1 ^ 2*y2*c2 ^ 2) + (14848) * (x2*y1 ^ 2*y2 ^ 2*c2) + (864) * (x2*y1 ^ 2*y2 ^ 3) + (1003194) * (x2 ^ 2*c1 ^ 2*c2 ^ 2) + (419872) * (x2 ^ 2*y2*c1 ^ 2*c2) + (42832) * (x2 ^ 2*y2 ^ 2*c1 ^ 2) + (503544) * (x2 ^ 2*y1*c1*c2 ^ 2) + (211264) * (x2 ^ 2*y1*y2*c1*c2) + (21632) * (x2 ^ 2*y1*y2 ^ 2*c1) + (63380) * (x2 ^ 2*y1 ^ 2*c2 ^ 2) + (26736) * (x2 ^ 2*y1 ^ 2*y2*c2) + (2640) * (x2 ^ 2*y1 ^ 2*y2 ^ 2) + (229462) * (x2 ^ 3*c1 ^ 2*c2) + (48477) * (x2 ^ 3*y2*c1 ^ 2) + (114378) * (x2 ^ 3*y1*c1*c2) + (24240) * (x2 ^ 3*y1*y2*c1) + (14264) * (x2 ^ 3*y1 ^ 2*c2) + (3041) * (x2 ^ 3*y1 ^ 2*y2) + (19418) * (x2 ^ 4*c1 ^ 2) + (9605) * (x2 ^ 4*y1*c1) + (1182) * (x2 ^ 4*y1 ^ 2) + (886397) * (x1*c1*c2 ^ 4) + (723146) * (x1*y2*c1*c2 ^ 3) + (213992) * (x1*y2 ^ 2*c1*c2 ^ 2) + (26762) * (x1*y2 ^ 3*c1*c2) + (1152) * (x1*y2 ^ 4*c1) + (222938) * (x1*y1*c2 ^ 4) + (182672) * (x1*y1*y2*c2 ^ 3) + (54404) * (x1*y1*y2 ^ 2*c2 ^ 2) + (6864) * (x1*y1*y2 ^ 3*c2) + (298) * (x1*y1*y2 ^ 4) + (1224843) * (x1*x2*c1*c2 ^ 3) + (757416) * (x1*x2*y2*c1*c2 ^ 2) + (151744) * (x1*x2*y2 ^ 2*c1*c2) + (9717) * (x1*x2*y2 ^ 3*c1) + (305333) * (x1*x2*y1*c2 ^ 3) + (189008) * (x1*x2*y1*y2*c2 ^ 2) + (37952) * (x1*x2*y1*y2 ^ 2*c2) + (2437) * (x1*x2*y1*y2 ^ 3) + (630484) * (x1*x2 ^ 2*c1*c2 ^ 2) + (262176) * (x1*x2 ^ 2*y2*c1*c2) + (26600) * (x1*x2 ^ 2*y2 ^ 2*c1) + (155992) * (x1*x2 ^ 2*y1*c2 ^ 2) + (64752) * (x1*x2 ^ 2*y1*y2*c2) + (6564) * (x1*x2 ^ 2*y1*y2 ^ 2) + (143444) * (x1*x2 ^ 3*c1*c2) + (30026) * (x1*x2 ^ 3*y2*c1) + (35258) * (x1*x2 ^ 3*y1*c2) + (7346) * (x1*x2 ^ 3*y1*y2) + (12186) * (x1*x2 ^ 4*c1) + (2978) * (x1*x2 ^ 4*y1) + (138953) * (x1 ^ 2*c2 ^ 4) + (112341) * (x1 ^ 2*y2*c2 ^ 3) + (32772) * (x1 ^ 2*y2 ^ 2*c2 ^ 2) + (4005) * (x1 ^ 2*y2 ^ 3*c2) + (165) * (x1 ^ 2*y2 ^ 4) + (192501) * (x1 ^ 2*x2*c2 ^ 3) + (118112) * (x1 ^ 2*x2*y2*c2 ^ 2) + (23376) * (x1 ^ 2*x2*y2 ^ 2*c2) + (1469) * (x1 ^ 2*x2*y2 ^ 3) + (98538) * (x1 ^ 2*x2 ^ 2*c2 ^ 2) + (40672) * (x1 ^ 2*x2 ^ 2*y2*c2) + (4076) * (x1 ^ 2*x2 ^ 2*y2 ^ 2) + (22128) * (x1 ^ 2*x2 ^ 3*c2) + (4600) * (x1 ^ 2*x2 ^ 3*y2) + (1840) * (x1 ^ 2*x2 ^ 4)) * kw6_three

/-- `(Q, o_c)` is a quasigroup with both divisions equal to `o_c` itself:
`(y o_c x) o_c x = y` for every `c`. -/
theorem kw6_st_inv2 (c x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW6st c (KW6st c y x) x = y := by
  obtain ⟨c1, c2, c3, c4⟩ := c
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only [KW6st, KW6ldiv, KW6rdiv, KW6mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination ((6) * (c1) + y1 + (2) * (x1)) * kw6_three
  · linear_combination ((6) * (c2) + y2 + (2) * (x2)) * kw6_three
  · linear_combination ((6) * (c3) + y3 + (2) * (x3) + (102) * (c1*c2) + (24) * (y2*c1) + (24) * (y1*c2) + (4) * (y1*y2) + (36) * (x2*c1) + (8) * (x2*y1) + (36) * (x1*c2) + (8) * (x1*y2) + (10) * (x1*x2) + (20880) * (c1 ^ 2*c2 ^ 2) + (9288) * (y2*c1 ^ 2*c2) + (1028) * (y2 ^ 2*c1 ^ 2) + (9288) * (y1*c1*c2 ^ 2) + (4112) * (y1*y2*c1*c2) + (456) * (y1*y2 ^ 2*c1) + (1028) * (y1 ^ 2*c2 ^ 2) + (456) * (y1 ^ 2*y2*c2) + (48) * (y1 ^ 2*y2 ^ 2) + (14064) * (x2*c1 ^ 2*c2) + (3120) * (x2*y2*c1 ^ 2) + (6240) * (x2*y1*c1*c2) + (1376) * (x2*y1*y2*c1) + (688) * (x2*y1 ^ 2*c2) + (152) * (x2*y1 ^ 2*y2) + (2380) * (x2 ^ 2*c1 ^ 2) + (1056) * (x2 ^ 2*y1*c1) + (116) * (x2 ^ 2*y1 ^ 2) + (14064) * (x1*c1*c2 ^ 2) + (6240) * (x1*y2*c1*c2) + (688) * (x1*y2 ^ 2*c1) + (3120) * (x1*y1*c2 ^ 2) + (1376) * (x1*y1*y2*c2) + (152) * (x1*y1*y2 ^ 2) + (9520) * (x1*x2*c1*c2) + (2112) * (x1*x2*y2*c1) + (2112) * (x1*x2*y1*c2) + (464) * (x1*x2*y1*y2) + (1620) * (x1*x2 ^ 2*c1) + (360) * (x1*x2 ^ 2*y1) + (2380) * (x1 ^ 2*c2 ^ 2) + (1056) * (x1 ^ 2*y2*c2) + (116) * (x1 ^ 2*y2 ^ 2) + (1620) * (x1 ^ 2*x2*c2) + (360) * (x1 ^ 2*x2*y2) + (272) * (x1 ^ 2*x2 ^ 2)) * kw6_three
  · linear_combination (2 * (c1 ^ 2*c2) + 2 * (y1*c1*c2) + 2 * (y1*y2*c1) + 2 * (y1 ^ 2*y2) + 2 * (x2*c1 ^ 2) + 2 * (x2*y1*c1) + x2*y1 ^ 2 + 2 * (x1*c1*c2) + x1*y2*c1 + x1*y1*c2 + x1*y1*y2 + x1*x2*y1) * kw6_cube x2 +
      (c1 ^ 2*c2 + y1*y2*c1 + x2*c1 ^ 2 + 2 * (x2*y1*c1) + 2 * (x1*c1*c2) + 2 * (x1*y2*c1) + x1*y1*y2 + 2 * (x1*x2*c1) + 2 * (x1*x2*y1) + 2 * (x1 ^ 2*c2) + 2 * (x1 ^ 2*y2) + 2 * (x1 ^ 2*x2)) * kw6_cube y2 +
      (2 * (y1*c1*c2) + 2 * (y1 ^ 2*y2) + 2 * (x2*y1*c1) + x2*y1 ^ 2 + x1*c1*c2 + 2 * (x1*y1*c2) + 2 * (x1*y1*y2) + x1*x2*c1 + 2 * (x1*x2*y1) + x1 ^ 2*c2 + 2 * (x1 ^ 2*y2)) * kw6_cube c2 +
      ((6) * (c4) + y4 + (2) * (x4) + (1938) * (c2 ^ 2*c3) + (420) * (y3*c2 ^ 2) + (876) * (y2*c2*c3) + (184) * (y2*y3*c2) + (104) * (y2 ^ 2*c3) + (20) * (y2 ^ 2*y3) + (672) * (x3*c2 ^ 2) + (304) * (x3*y2*c2) + (36) * (x3*y2 ^ 2) + (1272) * (x2*c2*c3) + (280) * (x2*y3*c2) + (280) * (x2*y2*c3) + (60) * (x2*y2*y3) + (432) * (x2*x3*c2) + (96) * (x2*x3*y2) + (216) * (x2 ^ 2*c3) + (48) * (x2 ^ 2*y3) + (70) * (x2 ^ 2*x3) + (27828) * (c1*c2 ^ 3) + (12273) * (c1 ^ 2*c2 ^ 2) + (18888) * (y2*c1*c2 ^ 2) + (5695) * (y2*c1 ^ 2*c2) + (4234) * (y2 ^ 2*c1*c2) + (682) * (y2 ^ 2*c1 ^ 2) + (312) * (y2 ^ 3*c1) + (6696) * (y1*c2 ^ 3) + (5214) * (y1*c1*c2 ^ 2) + (4068) * (y1*y2*c2 ^ 2) + (2400) * (y1*y2*c1*c2) + (812) * (y1*y2 ^ 2*c2) + (287) * (y1*y2 ^ 2*c1) + (52) * (y1*y2 ^ 3) + (560) * (y1 ^ 2*c2 ^ 2) + (254) * (y1 ^ 2*y2*c2) + (30) * (y1 ^ 2*y2 ^ 2) + (28320) * (x2*c1*c2 ^ 2) + (7238) * (x2*c1 ^ 2*c2) + (12880) * (x2*y2*c1*c2) + (1635) * (x2*y2*c1 ^ 2) + (1452) * (x2*y2 ^ 2*c1) + (6624) * (x2*y1*c2 ^ 2) + (3100) * (x2*y1*c1*c2) + (2696) * (x2*y1*y2*c2) + (692) * (x2*y1*y2*c1) + (272) * (x2*y1*y2 ^ 2) + (339) * (x2*y1 ^ 2*c2) + (74) * (x2*y1 ^ 2*y2) + (9490) * (x2 ^ 2*c1*c2) + (1088) * (x2 ^ 2*c1 ^ 2) + (2168) * (x2 ^ 2*y2*c1) + (2160) * (x2 ^ 2*y1*c2) + (470) * (x2 ^ 2*y1*c1) + (440) * (x2 ^ 2*y1*y2) + (53) * (x2 ^ 2*y1 ^ 2) + (1048) * (x2 ^ 3*c1) + (232) * (x2 ^ 3*y1) + (10032) * (x1*c2 ^ 3) + (9059) * (x1*c1*c2 ^ 2) + (6640) * (x1*y2*c2 ^ 2) + (4198) * (x1*y2*c1*c2) + (1452) * (x1*y2 ^ 2*c2) + (502) * (x1*y2 ^ 2*c1) + (104) * (x1*y2 ^ 3) + (1942) * (x1*y1*c2 ^ 2) + (894) * (x1*y1*y2*c2) + (107) * (x1*y1*y2 ^ 2) + (9380) * (x1*x2*c2 ^ 2) + (5329) * (x1*x2*c1*c2) + (4152) * (x1*x2*y2*c2) + (1201) * (x1*x2*y2*c1) + (454) * (x1*x2*y2 ^ 2) + (1153) * (x1*x2*y1*c2) + (257) * (x1*x2*y1*y2) + (2894) * (x1*x2 ^ 2*c2) + (798) * (x1*x2 ^ 2*c1) + (644) * (x1*x2 ^ 2*y2) + (175) * (x1*x2 ^ 2*y1) + (292) * (x1*x2 ^ 3) + (1679) * (x1 ^ 2*c2 ^ 2) + (780) * (x1 ^ 2*y2*c2) + (94) * (x1 ^ 2*y2 ^ 2) + (984) * (x1 ^ 2*x2*c2) + (222) * (x1 ^ 2*x2*y2) + (147) * (x1 ^ 2*x2 ^ 2) + (918424) * (c1 ^ 2*c2 ^ 4) + (821746) * (y2*c1 ^ 2*c2 ^ 3) + (272878) * (y2 ^ 2*c1 ^ 2*c2 ^ 2) + (39829) * (y2 ^ 3*c1 ^ 2*c2) + (2152) * (y2 ^ 4*c1 ^ 2) + (409516) * (y1*c1*c2 ^ 4) + (359924) * (y1*y2*c1*c2 ^ 3) + (118332) * (y1*y2 ^ 2*c1*c2 ^ 2) + (17212) * (y1*y2 ^ 3*c1*c2) + (933) * (y1*y2 ^ 4*c1) + (44482) * (y1 ^ 2*c2 ^ 4) + (39414) * (y1 ^ 2*y2*c2 ^ 3) + (12236) * (y1 ^ 2*y2 ^ 2*c2 ^ 2) + (1552) * (y1 ^ 2*y2 ^ 3*c2) + (64) * (y1 ^ 2*y2 ^ 4) + (1250604) * (x2*c1 ^ 2*c2 ^ 3) + (841880) * (x2*y2*c1 ^ 2*c2 ^ 2) + (187000) * (x2*y2 ^ 2*c1 ^ 2*c2) + (13701) * (x2*y2 ^ 3*c1 ^ 2) + (556946) * (x2*y1*c1*c2 ^ 3) + (368272) * (x2*y1*y2*c1*c2 ^ 2) + (81024) * (x2*y1*y2 ^ 2*c1*c2) + (5914) * (x2*y1*y2 ^ 3*c1) + (60381) * (x2*y1 ^ 2*c2 ^ 3) + (40324) * (x2*y1 ^ 2*y2*c2 ^ 2) + (8416) * (x2*y1 ^ 2*y2 ^ 2*c2) + (544) * (x2*y1 ^ 2*y2 ^ 3) + (633816) * (x2 ^ 2*c1 ^ 2*c2 ^ 2) + (285348) * (x2 ^ 2*y2*c1 ^ 2*c2) + (31788) * (x2 ^ 2*y2 ^ 2*c1 ^ 2) + (282584) * (x2 ^ 2*y1*c1*c2 ^ 2) + (124880) * (x2 ^ 2*y1*y2*c1*c2) + (13784) * (x2 ^ 2*y1*y2 ^ 2*c1) + (30558) * (x2 ^ 2*y1 ^ 2*c2 ^ 2) + (13656) * (x2 ^ 2*y1 ^ 2*y2*c2) + (1432) * (x2 ^ 2*y1 ^ 2*y2 ^ 2) + (141630) * (x2 ^ 3*c1 ^ 2*c2) + (31984) * (x2 ^ 3*y2*c1 ^ 2) + (63370) * (x2 ^ 3*y1*c1*c2) + (14026) * (x2 ^ 3*y1*y2*c1) + (6832) * (x2 ^ 3*y1 ^ 2*c2) + (1530) * (x2 ^ 3*y1 ^ 2*y2) + (11766) * (x2 ^ 4*c1 ^ 2) + (5298) * (x2 ^ 4*y1*c1) + (569) * (x2 ^ 4*y1 ^ 2) + (675665) * (x1*c1*c2 ^ 4) + (603480) * (x1*y2*c1*c2 ^ 3) + (200128) * (x1*y2 ^ 2*c1*c2 ^ 2) + (29194) * (x1*y2 ^ 3*c1*c2) + (1578) * (x1*y2 ^ 4*c1) + (148962) * (x1*y1*c2 ^ 4) + (130650) * (x1*y1*y2*c2 ^ 3) + (42932) * (x1*y1*y2 ^ 2*c2 ^ 2) + (6256) * (x1*y1*y2 ^ 3*c2) + (341) * (x1*y1*y2 ^ 4) + (923017) * (x1*x2*c1*c2 ^ 3) + (621400) * (x1*x2*y2*c1*c2 ^ 2) + (138048) * (x1*x2*y2 ^ 2*c1*c2) + (10122) * (x1*x2*y2 ^ 3*c1) + (204530) * (x1*x2*y1*c2 ^ 3) + (134888) * (x1*x2*y1*y2*c2 ^ 2) + (29632) * (x1*x2*y1*y2 ^ 2*c2) + (2162) * (x1*x2*y1*y2 ^ 3) + (470284) * (x1*x2 ^ 2*c1*c2 ^ 2) + (212160) * (x1*x2 ^ 2*y2*c1*c2) + (23680) * (x1*x2 ^ 2*y2 ^ 2*c1) + (104698) * (x1*x2 ^ 2*y1*c2 ^ 2) + (46128) * (x1*x2 ^ 2*y1*y2*c2) + (5080) * (x1*x2 ^ 2*y1*y2 ^ 2) + (105790) * (x1*x2 ^ 3*c1*c2) + (23989) * (x1*x2 ^ 3*y2*c1) + (23669) * (x1*x2 ^ 3*y1*c2) + (5221) * (x1*x2 ^ 3*y1*y2) + (8856) * (x1*x2 ^ 4*c1) + (1993) * (x1*x2 ^ 4*y1) + (126473) * (x1 ^ 2*c2 ^ 4) + (113454) * (x1 ^ 2*y2*c2 ^ 3) + (37730) * (x1 ^ 2*y2 ^ 2*c2 ^ 2) + (5514) * (x1 ^ 2*y2 ^ 3*c2) + (298) * (x1 ^ 2*y2 ^ 4) + (174216) * (x1 ^ 2*x2*c2 ^ 3) + (117738) * (x1 ^ 2*x2*y2*c2 ^ 2) + (26208) * (x1 ^ 2*x2*y2 ^ 2*c2) + (1922) * (x1 ^ 2*x2*y2 ^ 3) + (87992) * (x1 ^ 2*x2 ^ 2*c2 ^ 2) + (39848) * (x1 ^ 2*x2 ^ 2*y2*c2) + (4452) * (x1 ^ 2*x2 ^ 2*y2 ^ 2) + (19320) * (x1 ^ 2*x2 ^ 3*c2) + (4404) * (x1 ^ 2*x2 ^ 3*y2) + (1552) * (x1 ^ 2*x2 ^ 4)) * kw6_three

/-- For `c = (0,0,0,0)`, the van Rees identity (vR1) for `o_c` fails at
`x = (0,0,0,0)`, `y = (0,1,0,0)`, `z = (1,0,0,0)`:
`x o_c (y o_c (x o_c z)) = (2,1,0,0)` but `y o_c (x o_c (y o_c z)) = (2,1,0,1)`.
(Checked by `decide`; more generally the same triple witnesses the failure for
the 54 values of `c` with `c₁ = 0`.) -/
theorem kw6_st_vR1_witness :
    KW6st (0, 0, 0, 0) (0, 0, 0, 0)
        (KW6st (0, 0, 0, 0) (0, 1, 0, 0)
          (KW6st (0, 0, 0, 0) (0, 0, 0, 0) (1, 0, 0, 0))) ≠
      KW6st (0, 0, 0, 0) (0, 1, 0, 0)
        (KW6st (0, 0, 0, 0) (0, 0, 0, 0)
          (KW6st (0, 0, 0, 0) (0, 1, 0, 0) (1, 0, 0, 0))) := by
  decide

/-- For `c = (0,0,0,0)`, (vR2) for `o_c` fails at the same triple:
`((x o y) o z) o y = (1,1,2,2)` but `((x o z) o y) o z = (1,1,2,1)`. -/
theorem kw6_st_vR2_witness :
    KW6st (0, 0, 0, 0)
        (KW6st (0, 0, 0, 0)
          (KW6st (0, 0, 0, 0) (0, 0, 0, 0) (0, 1, 0, 0)) (1, 0, 0, 0)) (0, 1, 0, 0) ≠
      KW6st (0, 0, 0, 0)
        (KW6st (0, 0, 0, 0)
          (KW6st (0, 0, 0, 0) (0, 0, 0, 0) (1, 0, 0, 0)) (0, 1, 0, 0)) (1, 0, 0, 0) := by
  decide

/-- **Problem 6 answer**: the structure above (order 81) is a loop (both
divisions solve the equations, `e` is a two-sided identity) satisfying
(vRL1)–(vRL4), hence a van Rees loop; for every `c`, `(Q, o_c)` is a Steiner
quasigroup (commutative, idempotent, and `x o (x o y) = (y o x) o x = y`), but
(vR1) and (vR2) for `o_c` fail already at `c = (0,0,0,0)`. So `(Q, o_c)` is not
a van Rees quasigroup, answering Problem 6 negatively. -/
theorem kw_problem6 :
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW6ldiv x (KW6mul x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW6mul x (KW6ldiv x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW6rdiv (KW6mul x y) y = x) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW6mul (KW6rdiv x y) y = x) ∧
    (∀ x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW6mul KW6_e x = x ∧ KW6mul x KW6_e = x) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6mul x (KW6mul x (KW6mul x y)) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6mul (KW6mul (KW6mul x y) y) y = x) ∧
    (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6mul x (KW6mul y (KW6mul y (KW6mul x z))) =
        KW6mul y (KW6mul x (KW6mul x (KW6mul y z)))) ∧
    (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6mul (KW6mul (KW6mul (KW6mul x y) z) z) y =
        KW6mul (KW6mul (KW6mul (KW6mul x z) y) y) z) ∧
    (∀ c x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6st c x (KW6st c x y) = y ∧ KW6st c (KW6st c y x) x = y ∧
        KW6st c x y = KW6st c y x ∧ KW6st c x x = x) ∧
    ¬ (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6st (0, 0, 0, 0) x
          (KW6st (0, 0, 0, 0) y (KW6st (0, 0, 0, 0) x z)) =
        KW6st (0, 0, 0, 0) y
          (KW6st (0, 0, 0, 0) x (KW6st (0, 0, 0, 0) y z))) ∧
    ¬ (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6st (0, 0, 0, 0)
          (KW6st (0, 0, 0, 0) (KW6st (0, 0, 0, 0) x y) z) y =
        KW6st (0, 0, 0, 0)
          (KW6st (0, 0, 0, 0) (KW6st (0, 0, 0, 0) x z) y) z) := by
  refine ⟨kw6_ldiv_mul, kw6_mul_ldiv, kw6_rdiv_mul, kw6_mul_rdiv, kw6_identity,
    fun x y => kw6_ldiv_mul x y, fun x y => kw6_rdiv_mul x y, kw6_vRL3, kw6_vRL4,
    fun c x y => ⟨kw6_st_inv1 c x y, kw6_st_inv2 c x y, kw6_st_comm c x y,
      kw6_st_idem c x⟩, ?_, ?_⟩
  · intro h
    exact kw6_st_vR1_witness (h (0, 0, 0, 0) (0, 1, 0, 0) (1, 0, 0, 0))
  · intro h
    exact kw6_st_vR2_witness (h (0, 0, 0, 0) (0, 1, 0, 0) (1, 0, 0, 0))
