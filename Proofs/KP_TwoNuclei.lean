import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod

/-! # Kinyon–Phillips, “Loops with squares in two nuclei”, Problems 5.6, 5.8, 5.11

Paper notation: juxtaposition binds tighter than the displayed product, `x^r := x\1`
is the right inverse, so `x·x^r = 1`.

* LNS (left nuclear squares): `x x * y z = (x x * y) z`, i.e.
  `(x*x)*(y*z) = ((x*x)*y)*z`.
* MNS (middle nuclear squares): `(x * y y) z = x (y y * z)`.
* CS (commuting squares): `(x*x)*y = y*(x*x)`.
* ES (endomorphic squaring): `(x*y)*(x*y) = (x*x)*(y*y)`.
* AIP: `(x*y)^r = x^r * y^r`.

Each example below is a central extension `E = A × Z_p`,
`(a,s)·(b,t) = (a+b, s+t+f(a,b))`, with the explicit finite cocycle `f` from
`.scratch/r144-kp/simplify/report.txt`.  The `f` actually defined here is the
`f_nonzero` table of `examples.json` (verified against its Cayley tables);
all identity statements are proved by kernel `decide` over the finite types.
-/

/-! ## Problem 5.6: AIP + LNS + CS, without ES. Order 24.

`A = ZMod 4 × ZMod 2`, `p = 3`.
`f(a,b) = 2` at `((0,1),(1,0))`, `((2,1),(1,0))`;
`f(a,b) = 1` at `((0,1),(3,0))`, `((2,1),(3,0))`; `0` elsewhere.
ES fails at `x = ((0,1),0)`, `y = ((1,0),0)`:
`(x*x)*(y*y) = ((2,0),0)` but `(x*y)*(x*y) = ((2,0),1)`. -/

abbrev KP56 := ZMod 4 × ZMod 2 × ZMod 3

/-- Cocycle for Problem 5.6, as the explicit `f_nonzero` table. -/
def kp56f (a b : ZMod 4 × ZMod 2) : ZMod 3 :=
  if a.2 = 1 ∧ (a.1 = 0 ∨ a.1 = 2) ∧ b.2 = 0 ∧ b.1 = 1 then 2
  else if a.2 = 1 ∧ (a.1 = 0 ∨ a.1 = 2) ∧ b.2 = 0 ∧ b.1 = 3 then 1
  else 0

/-- Multiplication on `ZMod 4 × ZMod 2 × ZMod 3` for Problem 5.6. -/
def kp56mul (x y : KP56) : KP56 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + kp56f (x.1, x.2.1) (y.1, y.2.1))

/-- The identity element `((0,0),0)`. -/
def kp56_one : KP56 := (0, 0, 0)

/-- Left division `x \ z`: the element `w` with `x·w = z`. -/
def kp56ldiv (x z : KP56) : KP56 :=
  (-x.1 + z.1, -x.2.1 + z.2.1,
    z.2.2 - x.2.2 - kp56f (x.1, x.2.1) (-x.1 + z.1, -x.2.1 + z.2.1))

/-- Right division `z / y`: the element `w` with `w·y = z`. -/
def kp56rdiv (z y : KP56) : KP56 :=
  (z.1 - y.1, z.2.1 - y.2.1,
    z.2.2 - y.2.2 - kp56f (z.1 - y.1, z.2.1 - y.2.1) (y.1, y.2.1))

/-- Right inverse `x^r = x \ 1`: the element with `x·x^r = 1`. -/
def kp56rinv (x : KP56) : KP56 := kp56ldiv x kp56_one

/-- Explicit witness that ES fails for Problem 5.6. -/
theorem kp56_es_witness :
    kp56mul (kp56mul (0, 1, 0) (0, 1, 0)) (kp56mul (1, 0, 0) (1, 0, 0)) ≠
      kp56mul (kp56mul (0, 1, 0) (1, 0, 0)) (kp56mul (0, 1, 0) (1, 0, 0)) := by
  decide

set_option maxHeartbeats 1600000 in
/-- **Problem 5.6 answer**: this loop of order 24 has LNS, CS and AIP, but not ES. -/
theorem kp_problem56 :
    (∀ x y : KP56, kp56ldiv x (kp56mul x y) = y) ∧
    (∀ x y : KP56, kp56mul x (kp56ldiv x y) = y) ∧
    (∀ x y : KP56, kp56rdiv (kp56mul x y) y = x) ∧
    (∀ x y : KP56, kp56mul (kp56rdiv x y) y = x) ∧
    (∀ x : KP56, kp56mul kp56_one x = x ∧ kp56mul x kp56_one = x) ∧
    (∀ x y z : KP56,
      kp56mul (kp56mul x x) (kp56mul y z) = kp56mul (kp56mul (kp56mul x x) y) z) ∧
    (∀ x y : KP56, kp56mul (kp56mul x x) y = kp56mul y (kp56mul x x)) ∧
    (∀ x y : KP56,
      kp56rinv (kp56mul x y) = kp56mul (kp56rinv x) (kp56rinv y)) ∧
    ¬ (∀ x y : KP56,
      kp56mul (kp56mul x y) (kp56mul x y) =
        kp56mul (kp56mul x x) (kp56mul y y)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  intro h
  exact kp56_es_witness (h (0, 1, 0) (1, 0, 0)).symm

/-! ## Problem 5.8: LNS + ES, without AIP. Order 12.

`A = ZMod 6`, `p = 2`, `f(a,b) = 1` iff `a ∈ {1,3,5}` and `b = 4`.
AIP fails at `x = (1,0)`, `y = (2,0)`:
`(x*y)^r = (3,0)` but `x^r*y^r = (3,1)`. -/

abbrev KP58 := ZMod 6 × ZMod 2

/-- Cocycle for Problem 5.8: `f(a,b) = [a odd][b=4]`. -/
def kp58f (a b : ZMod 6) : ZMod 2 :=
  if (a = 1 ∨ a = 3 ∨ a = 5) ∧ b = 4 then 1 else 0

/-- Multiplication on `ZMod 6 × ZMod 2` for Problem 5.8. -/
def kp58mul (x y : KP58) : KP58 :=
  (x.1 + y.1, x.2 + y.2 + kp58f x.1 y.1)

/-- The identity element `(0,0)`. -/
def kp58_one : KP58 := (0, 0)

/-- Left division `x \ z`: the element `w` with `x·w = z`. -/
def kp58ldiv (x z : KP58) : KP58 :=
  (-x.1 + z.1, z.2 - x.2 - kp58f x.1 (-x.1 + z.1))

/-- Right division `z / y`: the element `w` with `w·y = z`. -/
def kp58rdiv (z y : KP58) : KP58 :=
  (z.1 - y.1, z.2 - y.2 - kp58f (z.1 - y.1) y.1)

/-- Right inverse `x^r = x \ 1`: the element with `x·x^r = 1`. -/
def kp58rinv (x : KP58) : KP58 := kp58ldiv x kp58_one

/-- Explicit witness that AIP fails for Problem 5.8. -/
theorem kp58_aip_witness :
    kp58rinv (kp58mul (1, 0) (2, 0)) ≠ kp58mul (kp58rinv (1, 0)) (kp58rinv (2, 0)) := by
  decide

set_option maxHeartbeats 1600000 in
/-- **Problem 5.8 answer**: this loop of order 12 has LNS and ES, but not AIP. -/
theorem kp_problem58 :
    (∀ x y : KP58, kp58ldiv x (kp58mul x y) = y) ∧
    (∀ x y : KP58, kp58mul x (kp58ldiv x y) = y) ∧
    (∀ x y : KP58, kp58rdiv (kp58mul x y) y = x) ∧
    (∀ x y : KP58, kp58mul (kp58rdiv x y) y = x) ∧
    (∀ x : KP58, kp58mul kp58_one x = x ∧ kp58mul x kp58_one = x) ∧
    (∀ x y z : KP58,
      kp58mul (kp58mul x x) (kp58mul y z) = kp58mul (kp58mul (kp58mul x x) y) z) ∧
    (∀ x y : KP58,
      kp58mul (kp58mul x y) (kp58mul x y) =
        kp58mul (kp58mul x x) (kp58mul y y)) ∧
    ¬ (∀ x y : KP58,
      kp58rinv (kp58mul x y) = kp58mul (kp58rinv x) (kp58rinv y)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro h
  exact kp58_aip_witness (h (1, 0) (2, 0))

/-! ## Problem 5.11: LNS + CS + ES + AIP, without MNS. Order 16.

`A = ZMod 4 × ZMod 2`, `p = 2`.
`f(a,b) = 1` iff `a ∈ {(1,1),(3,1)}` and `b = (0,1)`.
MNS fails at `x = ((1,1),0)`, `y = ((1,0),0)`, `z = ((0,1),0)`:
`(x*(y*y))*z = ((3,0),1)` but `x*((y*y)*z) = ((3,0),0)`. -/

abbrev KP511 := ZMod 4 × ZMod 2 × ZMod 2

/-- Cocycle for Problem 5.11, as the explicit table. -/
def kp511f (a b : ZMod 4 × ZMod 2) : ZMod 2 :=
  if (a.1 = 1 ∨ a.1 = 3) ∧ a.2 = 1 ∧ b.1 = 0 ∧ b.2 = 1 then 1 else 0

/-- Multiplication on `ZMod 4 × ZMod 2 × ZMod 2` for Problem 5.11. -/
def kp511mul (x y : KP511) : KP511 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + kp511f (x.1, x.2.1) (y.1, y.2.1))

/-- The identity element `((0,0),0)`. -/
def kp511_one : KP511 := (0, 0, 0)

/-- Left division `x \ z`: the element `w` with `x·w = z`. -/
def kp511ldiv (x z : KP511) : KP511 :=
  (-x.1 + z.1, -x.2.1 + z.2.1,
    z.2.2 - x.2.2 - kp511f (x.1, x.2.1) (-x.1 + z.1, -x.2.1 + z.2.1))

/-- Right division `z / y`: the element `w` with `w·y = z`. -/
def kp511rdiv (z y : KP511) : KP511 :=
  (z.1 - y.1, z.2.1 - y.2.1,
    z.2.2 - y.2.2 - kp511f (z.1 - y.1, z.2.1 - y.2.1) (y.1, y.2.1))

/-- Right inverse `x^r = x \ 1`: the element with `x·x^r = 1`. -/
def kp511rinv (x : KP511) : KP511 := kp511ldiv x kp511_one

/-- Explicit witness that MNS fails for Problem 5.11. -/
theorem kp511_mns_witness :
    kp511mul (kp511mul (1, 1, 0) (kp511mul (1, 0, 0) (1, 0, 0))) (0, 1, 0) ≠
      kp511mul (1, 1, 0) (kp511mul (kp511mul (1, 0, 0) (1, 0, 0)) (0, 1, 0)) := by
  decide

set_option maxHeartbeats 1600000 in
/-- **Problem 5.11 answer**: this loop of order 16 has LNS, CS, ES and AIP, but not MNS. -/
theorem kp_problem511 :
    (∀ x y : KP511, kp511ldiv x (kp511mul x y) = y) ∧
    (∀ x y : KP511, kp511mul x (kp511ldiv x y) = y) ∧
    (∀ x y : KP511, kp511rdiv (kp511mul x y) y = x) ∧
    (∀ x y : KP511, kp511mul (kp511rdiv x y) y = x) ∧
    (∀ x : KP511, kp511mul kp511_one x = x ∧ kp511mul x kp511_one = x) ∧
    (∀ x y z : KP511,
      kp511mul (kp511mul x x) (kp511mul y z) =
        kp511mul (kp511mul (kp511mul x x) y) z) ∧
    (∀ x y : KP511, kp511mul (kp511mul x x) y = kp511mul y (kp511mul x x)) ∧
    (∀ x y : KP511,
      kp511mul (kp511mul x y) (kp511mul x y) =
        kp511mul (kp511mul x x) (kp511mul y y)) ∧
    (∀ x y : KP511,
      kp511rinv (kp511mul x y) = kp511mul (kp511rinv x) (kp511rinv y)) ∧
    ¬ (∀ x y z : KP511,
      kp511mul (kp511mul x (kp511mul y y)) z =
        kp511mul x (kp511mul (kp511mul y y) z)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  intro h
  exact kp511_mns_witness (h (1, 1, 0) (1, 0, 0) (0, 1, 0))
