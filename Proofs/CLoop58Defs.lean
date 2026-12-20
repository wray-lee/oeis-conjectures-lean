import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Prod

/-! # Kinyon–Phillips–Vojtěchovský Problem 5.8: an order-32 example

Problem 5.8 (Kinyon, Phillips, Vojtechovsky, "C-loops: extensions and
constructions", arXiv:math/0412390) asks: for which abelian groups `K`
and Steiner loops `Q` does there exist a nonflexible C-loop `C` with
nucleus `K` and `C/K = Q`? The paper's Theorem 5.7 and Corollary 5.10
settle every case except `K` an elementary abelian 2-group of order
`> 2` with `Q` a non-simple Steiner loop of order `> 2` (with `Q` Klein
settled by Lemma 5.9). A paper argument, not formalized here, indicates
that in the remaining case such a `C` exists iff there is a nonzero
homomorphism `h : Q → C₂`.

This file formalizes one example in the remaining case: the order-32
loop on
`Fin 8 × (ZMod 2 × ZMod 2)` with multiplication

`(x,a)(y,b) = (x·y, a + P^{h(x)} b + f(x,y))`,

where `·` on `Fin 8` is XOR (so `Q = Z₂³` as a group, which as a loop
is the order-8 Steiner loop associated with the Fano plane:
`x·x = 0`, `x·y = y·x`, `x·(x·y) = y`), `h(x)` is the parity of `x`
(modelled by `hpar`), `P` swaps the two coordinates of
`K = ZMod 2 × ZMod 2`, and `f` is given by the following block recipe:
`f = 0` if `x = 0` or `y = 0`; on the diagonal
`f(t,t) = (1,0)` if `t` is even and nonzero, else `0`; on each all-even
Steiner triple the forward edges carry `(1,0)` (see `fwdEven`); on
each mixed triple (one even `u`, two odd `v,w`) `f(u,w) = f(v,w) =
(1,0)` and `f(v,u) = (0,1)`, all other off-diagonal values `0`.

All properties are finite checks proved by `decide`, split per first
argument where a single `∀` would be too large. No `native_decide`
is used. -/


namespace CLoop58


/-- The quotient loop `Q = Z₂³` on `Fin 8`, written with XOR. -/
def qmul (x y : Fin 8) : Fin 8 :=
  ⟨(x.val ^^^ y.val) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- The homomorphism `h : Q → C₂`, given by parity of `x`. -/
def hpar (x : Fin 8) : ZMod 2 :=
  if x.val % 2 = 1 then 1 else 0

/-- The involution `P` swapping the two coordinates of `K`. -/
def pswap (b : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (b.2, b.1)

/-- `P^{h(x)}` applied to `b`. -/
def papply (x : Fin 8) (b : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if x.val % 2 = 1 then pswap b else b

/-- Whether `x` is a nonzero even point of `Q`. -/
def evenNz (x : Fin 8) : Bool :=
  (x.val % 2 == 0) && (0 < x.val)

/-- Cyclic orientation on an all-even triple `{p,q,r}`, `p < q < r`:
the edges `p→q→r→p` are forward. -/
def fwdEven (x y : Fin 8) : Bool :=
  (x.val < y.val && y.val < (x.val ^^^ y.val) % 8) ||
  (y.val < (x.val ^^^ y.val) % 8 && (x.val ^^^ y.val) % 8 < x.val) ||
  ((x.val ^^^ y.val) % 8 < x.val && x.val < y.val)

/-- The cocycle `f(x,y)`, by the block recipe. Values `A = (1,0)`,
`B = (0,1)`; `0` elsewhere. -/
def fcoc (x y : Fin 8) : ZMod 2 × ZMod 2 :=
  if x.val = 0 ∨ y.val = 0 then (0, 0)
  else if x.val = y.val then (if evenNz x then (1, 0) else (0, 0))
  else
    let z := (x.val ^^^ y.val) % 8
    if x.val % 2 = 0 ∧ y.val % 2 = 0 then
      (if fwdEven x y then (1, 0) else (0, 0))
    else if x.val % 2 = 0 then
      (if z < y.val then (1, 0) else (0, 0))
    else if y.val % 2 = 0 then
      (if x.val < z then (0, 1) else (0, 0))
    else (if x.val < y.val then (1, 0) else (0, 0))

/-- Multiplication on `C`: `(x,a)(y,b) = (x·y, a + P^{h(x)} b + f(x,y))`. -/
def cmul (p q : Fin 8 × (ZMod 2 × ZMod 2)) : Fin 8 × (ZMod 2 × ZMod 2) :=
  (qmul p.1 q.1, p.2 + papply p.1 q.2 + fcoc p.1 q.1)

/-- The identity element `(0,0)`. -/
def ce : Fin 8 × (ZMod 2 × ZMod 2) := (0, (0, 0))

/-- Membership in `K = {0} × (ZMod 2 × ZMod 2)`. -/
def inK (p : Fin 8 × (ZMod 2 × ZMod 2)) : Prop :=
  p.1 = 0

/-- Left nucleus membership: `(n u) v = n (u v)` for all `u v`. -/
def inLeftNuc (n : Fin 8 × (ZMod 2 × ZMod 2)) : Prop :=
  ∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul n u) v = cmul n (cmul u v)

/-- Middle nucleus membership: `(u n) v = u (n v)` for all `u v`. -/
def inMidNuc (n : Fin 8 × (ZMod 2 × ZMod 2)) : Prop :=
  ∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u n) v = cmul u (cmul n v)

/-- Right nucleus membership: `(u v) n = u (v n)` for all `u v`. -/
def inRightNuc (n : Fin 8 × (ZMod 2 × ZMod 2)) : Prop :=
  ∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) n = cmul u (cmul v n)

/-- The projection `C → Q`. -/
def cproj (p : Fin 8 × (ZMod 2 × ZMod 2)) : Fin 8 :=
  p.1

/-- `K` is normal in `C`: `pK ⊆ Kp`, `p(yK) ⊆ (py)K`, `(Kp)y ⊆ K(py)`
(each stated with an existential translate in `K`). -/
def normalK : Prop :=
  (∀ p k : Fin 8 × (ZMod 2 × ZMod 2), inK k →
    ∃ k' : Fin 8 × (ZMod 2 × ZMod 2), inK k' ∧ cmul p k = cmul k' p) ∧
  (∀ p k y : Fin 8 × (ZMod 2 × ZMod 2), inK k →
    ∃ k' : Fin 8 × (ZMod 2 × ZMod 2), inK k' ∧ cmul p (cmul y k) = cmul (cmul p y) k') ∧
  (∀ p k y : Fin 8 × (ZMod 2 × ZMod 2), inK k →
    ∃ k' : Fin 8 × (ZMod 2 × ZMod 2), inK k' ∧ cmul (cmul k p) y = cmul k' (cmul p y))

theorem qmul_val (x y : Fin 8) : (qmul x y).val = x.val ^^^ y.val := by
  revert x y
  decide

theorem q_self (x : Fin 8) : qmul x x = 0 := by
  apply Fin.ext
  simp [qmul_val]

theorem q_comm (x y : Fin 8) : qmul x y = qmul y x := by
  apply Fin.ext
  simp [qmul_val, Nat.xor_comm]

theorem q_identity_left (x : Fin 8) : qmul 0 x = x := by
  apply Fin.ext
  simp [qmul_val]

theorem q_identity_right (x : Fin 8) : qmul x 0 = x := by
  apply Fin.ext
  simp [qmul_val]

theorem q_left_alt (x y : Fin 8) : qmul x (qmul x y) = y := by
  apply Fin.ext
  rw [qmul_val, qmul_val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- `Q` is a Steiner loop: `x·x = e`, `x·y = y·x`, `x·(x·y) = y`. -/
theorem q_steiner (x y : Fin 8) :
    qmul x x = 0 ∧ qmul x y = qmul y x ∧ qmul x (qmul x y) = y :=
  ⟨q_self x, q_comm x y, q_left_alt x y⟩

theorem hpar_hom (x y : Fin 8) : hpar (qmul x y) = hpar x + hpar y := by
  revert x y
  decide

theorem hpar_nonzero : ∃ x : Fin 8, hpar x ≠ 0 :=
  ⟨1, by decide⟩

theorem c_identity_left (p : Fin 8 × (ZMod 2 × ZMod 2)) : cmul ce p = p := by
  revert p
  decide

theorem c_identity_right (p : Fin 8 × (ZMod 2 × ZMod 2)) : cmul p ce = p := by
  revert p
  decide

theorem qmul_inj_left (a b c : Fin 8) : qmul a b = qmul a c → b = c := by
  revert a b c
  decide

theorem qmul_inj_right (a b c : Fin 8) : qmul b a = qmul c a → b = c := by
  revert a b c
  decide


end CLoop58
