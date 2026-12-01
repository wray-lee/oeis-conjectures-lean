import Proofs.INT_20_A78.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

/-!
# `Φ₉` non-divisibility via `𝔽₂[q]/(Φ₉)`

We evaluate integer polynomials at the companion matrix `Cm` of `Φ₉ mod 2` (a `6 × 6`
matrix over `ZMod 2`) and apply the result to `e₀`. If `Φ₉ ∣ p` then this vector is `0`.
The vectors for `P N` and for its derivative are computed by a finite-state recursion whose
period (`252`, after the first `18` steps) is checked by the kernel.
-/

open Polynomial Matrix

namespace INT20A78
namespace Mod2

abbrev V := Fin 6 → ZMod 2

/-- Multiplication by `q` on coefficient vectors modulo `(2, 1 + q³ + q⁶)`. -/
def mulX (v : V) : V := ![v 5, v 0, v 1, v 2 + v 5, v 3, v 4]

def Cm : Matrix (Fin 6) (Fin 6) (ZMod 2) := Matrix.of fun i j => mulX (Pi.single j 1) i

lemma Cm_mulVec (v : V) : Cm *ᵥ v = mulX v := by
  revert v; decide +kernel

lemma mulX_iter_nine (v : V) : mulX^[9] v = v := by
  revert v; decide +kernel

lemma mulX_iter_mod (n : ℕ) (v : V) : mulX^[n] v = mulX^[n % 9] v :=
  (Function.IsPeriodicPt.iterate_mod_apply (f := mulX) (mulX_iter_nine v) n).symm

lemma Cm_pow_mulVec (n : ℕ) (v : V) : (Cm ^ n) *ᵥ v = mulX^[n % 9] v := by
  rw [← mulX_iter_mod]
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, Cm_mulVec, ih, Function.iterate_succ_apply]

lemma aeval_Φ9 : aeval Cm Φ9 = 0 := by
  have h : ∀ v : V, v + mulX^[3] v + mulX^[6] v = 0 := by decide +kernel
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simp only [Φ9, map_add, map_one, map_pow, aeval_X] at *
  have e : ∀ n : ℕ, (Cm ^ n) i j = ((Cm ^ n) *ᵥ (Pi.single j (1 : ZMod 2))) i := by
    intro n; simp [Matrix.mulVec_single]
  simp only [Matrix.add_apply, e, Cm_pow_mulVec, Matrix.zero_apply]
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

/-- the vector of `p` modulo `(2, Φ₉)` -/
noncomputable def ev (p : ℤ[X]) : V := aeval Cm p *ᵥ Pi.single 0 1

lemma ev_eq_zero_of_dvd {p : ℤ[X]} (h : Φ9 ∣ p) : ev p = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [ev, aeval_Φ9]

def Aop (N : ℕ) (v : V) : V := v + mulX^[N % 9] v + mulX^[2 * N % 9] v
def Bop (N : ℕ) (v : V) : V := mulX^[N % 9] v + mulX^[2 * N % 9] v
/-- derivative of `1 + q^N + q^{2N}` (and of `q^N + q^{2N}`) modulo 2: `N q^{N-1}` -/
def Dop (N : ℕ) (v : V) : V := (N : ZMod 2) • mulX^[(N - 1) % 9] v

/-- `(w_N, w_{N-1}, w_{N-2}, u_N, u_{N-1}, u_{N-2})`; `w` for `P`, `u` for its derivative -/
abbrev St := V × V × V × V × V × V

instance : DecidableEq V := inferInstanceAs (DecidableEq (Fin 6 → ZMod 2))
instance : DecidableEq St := inferInstance

def step (N : ℕ) : St → St
  | (w0, w1, w2, u0, u1, u2) =>
    (Aop N w0 - Bop N w2, w0, w1, Dop N w0 + Aop N u0 - Dop N w2 - Bop N u2, u0, u1)

def st0 : St :=
  ⟨![0, 1, 0, 0, 0, 1], ![1, 1, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0],
   ![1, 0, 1, 0, 1, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]⟩

def st : ℕ → St
  | 0 => st0
  | n + 1 => step (n + 3) (st n)

def iter : ℕ → St → ℕ → St
  | _, s, 0 => s
  | N, s, k + 1 => iter (N + 1) (step N s) k

lemma st_add (n k : ℕ) : st (n + k) = iter (n + 3) (st n) k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k + 1) = (n + 1) + k by omega, ih (n + 1)]
    rfl


/-! ### The recursion computes `P N` and its derivative modulo `(2, Φ₉)` -/

lemma ev_mul (p q : ℤ[X]) : ev (p * q) = aeval Cm p *ᵥ ev q := by
  rw [ev, ev, map_mul, Matrix.mulVec_mulVec]

lemma ev_add (p q : ℤ[X]) : ev (p + q) = ev p + ev q := by
  simp [ev, Matrix.add_mulVec]

lemma ev_sub (p q : ℤ[X]) : ev (p - q) = ev p - ev q := by
  simp [ev, Matrix.sub_mulVec]

lemma two_eq_zero : (2 : ZMod 2) = 0 := rfl

lemma ev_two_mul (q : ℤ[X]) : ev (2 * q) = 0 := by
  rw [ev_mul, map_ofNat, show (OfNat.ofNat 2 : Matrix (Fin 6) (Fin 6) (ZMod 2)) = ((2 : ℕ) : Matrix _ _ _) by
    norm_num, Matrix.natCast_mulVec]
  simp [two_eq_zero]

lemma A_mulVec (N : ℕ) (v : V) : aeval Cm (1 + X ^ N + X ^ (2 * N) : ℤ[X]) *ᵥ v = Aop N v := by
  simp [Aop, Matrix.add_mulVec, Cm_pow_mulVec]

lemma B_mulVec (N : ℕ) (v : V) : aeval Cm (X ^ N + X ^ (2 * N) : ℤ[X]) *ᵥ v = Bop N v := by
  simp [Bop, Matrix.add_mulVec, Cm_pow_mulVec]

lemma dB_mulVec (N : ℕ) (v : V) :
    aeval Cm (derivative (X ^ N + X ^ (2 * N) : ℤ[X])) *ᵥ v = Dop N v := by
  simp only [derivative_add, derivative_X_pow, map_add, map_mul, aeval_C, map_natCast,
    map_pow, aeval_X, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.natCast_mulVec,
    Cm_pow_mulVec, Dop]
  push_cast
  simp [two_eq_zero]

lemma dA_mulVec (N : ℕ) (v : V) :
    aeval Cm (derivative (1 + X ^ N + X ^ (2 * N) : ℤ[X])) *ᵥ v = Dop N v := by
  rw [add_assoc, derivative_add, derivative_one, zero_add, dB_mulVec]

noncomputable def evD (p : ℤ[X]) : V := ev (derivative p)

lemma ev_P_two : ev (P 2) = ![0, 1, 0, 0, 0, 1] := by
  have : P 2 = 1 + X + X ^ 3 + X ^ 5 + X ^ 6 + 2 * (X ^ 2 + X ^ 4) := by rw [P_two]; ring
  rw [this, ev_add, ev_two_mul, add_zero]
  simp only [ev, map_add, map_one, map_pow, aeval_X, Matrix.add_mulVec, Matrix.one_mulVec,
    Cm_pow_mulVec, Cm_mulVec]
  decide +kernel

lemma evD_P_two : evD (P 2) = ![1, 0, 1, 0, 1, 0] := by
  have : derivative (P 2) = 1 + X ^ 2 + X ^ 4 + 2 * (2 * X + X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5) := by
    rw [P_two]
    simp only [derivative_mul, derivative_add, derivative_one, derivative_X, derivative_X_pow]
    simp only [map_natCast]
    push_cast
    ring
  rw [evD, this, ev_add, ev_two_mul, add_zero]
  simp only [ev, map_add, map_one, map_pow, aeval_X, Matrix.add_mulVec, Matrix.one_mulVec,
    Cm_pow_mulVec]
  decide +kernel

lemma ev_P_one : ev (P 1) = ![1, 1, 1, 0, 0, 0] := by
  simp only [P_one, ev, map_add, map_one, map_pow, aeval_X, Matrix.add_mulVec, Matrix.one_mulVec,
    Cm_pow_mulVec, Cm_mulVec]
  decide +kernel

lemma evD_P_one : evD (P 1) = ![1, 0, 0, 0, 0, 0] := by
  have : derivative (P 1) = 1 + 2 * X := by
    rw [P_one]; simp only [derivative_add, derivative_one, derivative_X, derivative_X_pow]
    simp only [map_natCast]; push_cast; ring
  rw [evD, this, ev_add, ev_two_mul, add_zero]
  simp only [ev, map_one, Matrix.one_mulVec]
  decide +kernel

lemma ev_P_zero : ev (P 0) = ![1, 0, 0, 0, 0, 0] := by
  simp only [P_zero, ev, map_one, Matrix.one_mulVec]
  decide +kernel

lemma evD_P_zero : evD (P 0) = 0 := by
  simp [evD, P_zero, ev]

lemma st_eq (n : ℕ) : st n = (ev (P (n + 2)), ev (P (n + 1)), ev (P n),
    evD (P (n + 2)), evD (P (n + 1)), evD (P n)) := by
  induction n with
  | zero =>
    show st0 = _
    rw [ev_P_two, ev_P_one, ev_P_zero, evD_P_two, evD_P_one, evD_P_zero]
    decide +kernel
  | succ n ih =>
    rw [show st (n + 1) = step (n + 3) (st n) from rfl, ih]
    simp only [step]
    have h3 : n + 1 + 2 = n + 3 := by omega
    rw [h3, P_rec]
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))))
    · simp only [ev_sub, ev_mul, A_mulVec, B_mulVec]
    · simp only [evD, derivative_sub, derivative_mul, ev_sub, ev_add, ev_mul, A_mulVec,
        B_mulVec, dA_mulVec, dB_mulVec]
      abel

/-! ### Periodicity and the finite check -/

lemma step_add (N : ℕ) (hN : 1 ≤ N) : step (N + 252) = step N := by
  have h1 : (N + 252) % 9 = N % 9 := by omega
  have h2 : 2 * (N + 252) % 9 = 2 * N % 9 := by omega
  have h3 : (N + 252 - 1) % 9 = (N - 1) % 9 := by omega
  have h4 : ((N + 252 : ℕ) : ZMod 2) = N := by
    push_cast; rw [show (252 : ZMod 2) = 0 from rfl, add_zero]
  funext s
  obtain ⟨w0, w1, w2, u0, u1, u2⟩ := s
  simp only [step, Aop, Bop, Dop, h1, h2, h3, h4]

/-- the check at index `n`: `P n` is nonzero mod `(2, Φ₉)` unless `n ≡ 7 (mod 9)`, in which
case its derivative is. -/
def good (n : ℕ) (s : St) : Bool :=
  if n % 9 = 7 then decide (s.2.2.2.2.2 ≠ 0) else decide (s.2.2.1 ≠ 0)

def allGood : ℕ → St → ℕ → Bool
  | _, _, 0 => true
  | n, s, k + 1 => good n s && allGood (n + 1) (step (n + 3) s) k

lemma allGood_spec (n k : ℕ) (h : allGood n (st n) k = true) :
    ∀ i < k, good (n + i) (st (n + i)) = true := by
  induction k generalizing n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allGood, Bool.and_eq_true] at h
    intro i hi
    rcases i with _ | i
    · exact h.1
    · have := ih (n + 1) h.2 i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

lemma st_8 : st 8 = ⟨![0, 1, 1, 1, 0, 1], ![1, 1, 1, 0, 0, 1], ![1, 1, 1, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 0, 1]⟩ := by
  rw [st_add 0 8]; decide +kernel
lemma st_16 : st 16 = ⟨![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0], ![1, 1, 1, 0, 1, 0]⟩ := by
  rw [st_add 8 8, st_8]; decide +kernel
lemma st_24 : st 24 = ⟨![1, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0]⟩ := by
  rw [st_add 16 8, st_16]; decide +kernel
lemma st_32 : st 32 = ⟨![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 1], ![0, 0, 1, 0, 1, 1], ![1, 0, 0, 1, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0]⟩ := by
  rw [st_add 24 8, st_24]; decide +kernel
lemma st_40 : st 40 = ⟨![1, 1, 1, 0, 1, 0], ![1, 1, 0, 1, 1, 1], ![1, 0, 0, 1, 0, 1], ![1, 0, 1, 0, 0, 1], ![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 1, 1]⟩ := by
  rw [st_add 32 8, st_32]; decide +kernel
lemma st_48 : st 48 = ⟨![0, 1, 1, 0, 0, 0], ![1, 1, 0, 1, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![1, 1, 1, 1, 0, 1]⟩ := by
  rw [st_add 40 8, st_40]; decide +kernel
lemma st_56 : st 56 = ⟨![0, 1, 1, 1, 0, 1], ![0, 1, 1, 0, 0, 1], ![0, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 0], ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]⟩ := by
  rw [st_add 48 8, st_48]; decide +kernel
lemma st_64 : st 64 = ⟨![0, 1, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ![1, 1, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 0]⟩ := by
  rw [st_add 56 8, st_56]; decide +kernel
lemma st_72 : st 72 = ⟨![0, 0, 0, 1, 0, 0], ![0, 1, 1, 1, 0, 1], ![1, 1, 1, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 1], ![0, 0, 0, 0, 0, 0]⟩ := by
  rw [st_add 64 8, st_64]; decide +kernel
lemma st_80 : st 80 = ⟨![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 1], ![0, 1, 1, 1, 1, 0]⟩ := by
  rw [st_add 72 8, st_72]; decide +kernel
lemma st_88 : st 88 = ⟨![1, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0], ![0, 0, 1, 1, 1, 0], ![1, 0, 1, 0, 1, 1]⟩ := by
  rw [st_add 80 8, st_80]; decide +kernel
lemma st_96 : st 96 = ⟨![1, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 1], ![0, 1, 1, 0, 1, 0], ![1, 0, 0, 0, 1, 1], ![1, 0, 0, 1, 1, 0]⟩ := by
  rw [st_add 88 8, st_88]; decide +kernel
lemma st_104 : st 104 = ⟨![0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 1, 0], ![1, 1, 0, 1, 1, 1], ![1, 1, 1, 1, 1, 0], ![1, 0, 0, 0, 1, 1], ![0, 1, 0, 1, 0, 1]⟩ := by
  rw [st_add 96 8, st_96]; decide +kernel
lemma st_112 : st 112 = ⟨![1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![1, 1, 0, 1, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0], ![1, 1, 1, 1, 0, 0]⟩ := by
  rw [st_add 104 8, st_104]; decide +kernel
lemma st_120 : st 120 = ⟨![1, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 0, 1], ![0, 1, 1, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0]⟩ := by
  rw [st_add 112 8, st_112]; decide +kernel
lemma st_128 : st 128 = ⟨![0, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 1], ![0, 0, 1, 0, 1, 1]⟩ := by
  rw [st_add 120 8, st_120]; decide +kernel
lemma st_136 : st 136 = ⟨![1, 1, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 0], ![0, 1, 1, 1, 0, 1], ![1, 0, 1, 1, 0, 1], ![0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 1, 1]⟩ := by
  rw [st_add 128 8, st_128]; decide +kernel
lemma st_144 : st 144 = ⟨![0, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 1, 0, 0, 1, 0], ![1, 0, 1, 0, 1, 0], ![0, 0, 1, 0, 1, 1]⟩ := by
  rw [st_add 136 8, st_136]; decide +kernel
lemma st_152 : st 152 = ⟨![1, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 1, 1], ![0, 1, 1, 1, 1, 1], ![1, 1, 0, 0, 0, 1], ![1, 1, 1, 0, 0, 0]⟩ := by
  rw [st_add 144 8, st_144]; decide +kernel
lemma st_160 : st 160 = ⟨![1, 1, 1, 0, 1, 0], ![1, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 1]⟩ := by
  rw [st_add 152 8, st_152]; decide +kernel
lemma st_168 : st 168 = ⟨![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 1, 0], ![1, 1, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 1], ![0, 1, 1, 1, 0, 1]⟩ := by
  rw [st_add 160 8, st_160]; decide +kernel
lemma st_176 : st 176 = ⟨![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 1], ![0, 0, 1, 1, 1, 1]⟩ := by
  rw [st_add 168 8, st_168]; decide +kernel
lemma st_184 : st 184 = ⟨![0, 1, 1, 0, 0, 1], ![1, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 0, 1], ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0]⟩ := by
  rw [st_add 176 8, st_176]; decide +kernel
lemma st_192 : st 192 = ⟨![1, 0, 1, 1, 1, 1], ![0, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 1, 0], ![1, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1], ![0, 0, 1, 1, 1, 0]⟩ := by
  rw [st_add 184 8, st_184]; decide +kernel
lemma st_200 : st 200 = ⟨![1, 0, 1, 0, 0, 0], ![1, 1, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 0], ![1, 1, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 0, 0]⟩ := by
  rw [st_add 192 8, st_192]; decide +kernel
lemma st_208 : st 208 = ⟨![0, 0, 0, 0, 1, 1], ![0, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 1, 0], ![1, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 1]⟩ := by
  rw [st_add 200 8, st_200]; decide +kernel
lemma st_216 : st 216 = ⟨![0, 1, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 1], ![1, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1], ![1, 1, 1, 1, 0, 0]⟩ := by
  rw [st_add 208 8, st_208]; decide +kernel
lemma st_224 : st 224 = ⟨![0, 0, 1, 1, 0, 1], ![1, 1, 1, 0, 1, 0], ![1, 1, 1, 0, 1, 0], ![0, 1, 1, 1, 1, 0], ![0, 1, 1, 1, 0, 0], ![1, 0, 1, 1, 1, 0]⟩ := by
  rw [st_add 216 8, st_216]; decide +kernel
lemma st_232 : st 232 = ⟨![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 1, 1], ![1, 1, 1, 1, 1, 0]⟩ := by
  rw [st_add 224 8, st_224]; decide +kernel
lemma st_240 : st 240 = ⟨![0, 1, 1, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 0, 0], ![0, 1, 1, 0, 1, 1]⟩ := by
  rw [st_add 232 8, st_232]; decide +kernel
lemma st_248 : st 248 = ⟨![0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 1], ![1, 1, 1, 1, 0, 0], ![1, 1, 0, 1, 0, 0], ![0, 1, 1, 1, 0, 0], ![1, 1, 0, 1, 1, 0]⟩ := by
  rw [st_add 240 8, st_240]; decide +kernel
lemma st_256 : st 256 = ⟨![0, 1, 1, 0, 1, 0], ![1, 0, 1, 1, 1, 1], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 1, 0], ![1, 0, 0, 0, 1, 1], ![0, 1, 1, 0, 0, 0]⟩ := by
  rw [st_add 248 8, st_248]; decide +kernel
lemma st_264 : st 264 = ⟨![1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![1, 1, 1, 0, 0, 1], ![1, 1, 0, 0, 0, 1], ![1, 0, 1, 1, 0, 1], ![0, 1, 0, 0, 0, 0]⟩ := by
  rw [st_add 256 8, st_256]; decide +kernel
lemma st_268 : st 268 = st 16 := by
  rw [st_add 264 4, st_264, st_16]; decide +kernel

lemma ag_0 : allGood 0 (st 0) 8 = true := by
  rw [show st 0 = st0 from rfl]; decide +kernel
lemma ag_8 : allGood 8 (st 8) 8 = true := by
  rw [st_8]; decide +kernel
lemma ag_16 : allGood 16 (st 16) 8 = true := by
  rw [st_16]; decide +kernel
lemma ag_24 : allGood 24 (st 24) 8 = true := by
  rw [st_24]; decide +kernel
lemma ag_32 : allGood 32 (st 32) 8 = true := by
  rw [st_32]; decide +kernel
lemma ag_40 : allGood 40 (st 40) 8 = true := by
  rw [st_40]; decide +kernel
lemma ag_48 : allGood 48 (st 48) 8 = true := by
  rw [st_48]; decide +kernel
lemma ag_56 : allGood 56 (st 56) 8 = true := by
  rw [st_56]; decide +kernel
lemma ag_64 : allGood 64 (st 64) 8 = true := by
  rw [st_64]; decide +kernel
lemma ag_72 : allGood 72 (st 72) 8 = true := by
  rw [st_72]; decide +kernel
lemma ag_80 : allGood 80 (st 80) 8 = true := by
  rw [st_80]; decide +kernel
lemma ag_88 : allGood 88 (st 88) 8 = true := by
  rw [st_88]; decide +kernel
lemma ag_96 : allGood 96 (st 96) 8 = true := by
  rw [st_96]; decide +kernel
lemma ag_104 : allGood 104 (st 104) 8 = true := by
  rw [st_104]; decide +kernel
lemma ag_112 : allGood 112 (st 112) 8 = true := by
  rw [st_112]; decide +kernel
lemma ag_120 : allGood 120 (st 120) 8 = true := by
  rw [st_120]; decide +kernel
lemma ag_128 : allGood 128 (st 128) 8 = true := by
  rw [st_128]; decide +kernel
lemma ag_136 : allGood 136 (st 136) 8 = true := by
  rw [st_136]; decide +kernel
lemma ag_144 : allGood 144 (st 144) 8 = true := by
  rw [st_144]; decide +kernel
lemma ag_152 : allGood 152 (st 152) 8 = true := by
  rw [st_152]; decide +kernel
lemma ag_160 : allGood 160 (st 160) 8 = true := by
  rw [st_160]; decide +kernel
lemma ag_168 : allGood 168 (st 168) 8 = true := by
  rw [st_168]; decide +kernel
lemma ag_176 : allGood 176 (st 176) 8 = true := by
  rw [st_176]; decide +kernel
lemma ag_184 : allGood 184 (st 184) 8 = true := by
  rw [st_184]; decide +kernel
lemma ag_192 : allGood 192 (st 192) 8 = true := by
  rw [st_192]; decide +kernel
lemma ag_200 : allGood 200 (st 200) 8 = true := by
  rw [st_200]; decide +kernel
lemma ag_208 : allGood 208 (st 208) 8 = true := by
  rw [st_208]; decide +kernel
lemma ag_216 : allGood 216 (st 216) 8 = true := by
  rw [st_216]; decide +kernel
lemma ag_224 : allGood 224 (st 224) 8 = true := by
  rw [st_224]; decide +kernel
lemma ag_232 : allGood 232 (st 232) 8 = true := by
  rw [st_232]; decide +kernel
lemma ag_240 : allGood 240 (st 240) 8 = true := by
  rw [st_240]; decide +kernel
lemma ag_248 : allGood 248 (st 248) 8 = true := by
  rw [st_248]; decide +kernel
lemma ag_256 : allGood 256 (st 256) 8 = true := by
  rw [st_256]; decide +kernel
lemma ag_264 : allGood 264 (st 264) 8 = true := by
  rw [st_264]; decide +kernel

lemma good_lt (n : ℕ) (h : n < 272) : good n (st n) = true := by
  have key : ∀ q < 34, allGood (8 * q) (st (8 * q)) 8 = true := by
    intro q hq
    interval_cases q
    exacts [ag_0, ag_8, ag_16, ag_24, ag_32, ag_40, ag_48, ag_56, ag_64, ag_72, ag_80, ag_88, ag_96, ag_104, ag_112, ag_120, ag_128, ag_136, ag_144, ag_152, ag_160, ag_168, ag_176, ag_184, ag_192, ag_200, ag_208, ag_216, ag_224, ag_232, ag_240, ag_248, ag_256, ag_264]
  have := allGood_spec (8 * (n / 8)) 8 (key (n / 8) (by omega)) (n % 8) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at this


lemma st_period (n : ℕ) (hn : 16 ≤ n) : st (n + 252) = st n := by
  induction n, hn using Nat.le_induction with
  | base => exact st_268
  | succ n hn ih =>
    rw [show n + 1 + 252 = (n + 252) + 1 by omega]
    show step (n + 252 + 3) (st (n + 252)) = step (n + 3) (st n)
    rw [ih, show n + 252 + 3 = (n + 3) + 252 by omega, step_add _ (by omega)]

lemma good_all (n : ℕ) : good n (st n) = true := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 272
    · exact good_lt n h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 252 := ⟨n - 252, by omega⟩
      have hm := ih m (by omega)
      rw [st_period m (by omega)]
      simpa only [good, show (m + 252) % 9 = m % 9 by omega] using hm

lemma ev_ne (N : ℕ) (h : N % 9 ≠ 7) : ev (P N) ≠ 0 := by
  have := good_all N
  rw [st_eq] at this
  simpa [good, h] using this

lemma evD_ne (N : ℕ) (h : N % 9 = 7) : evD (P N) ≠ 0 := by
  have := good_all N
  rw [st_eq] at this
  simpa [good, h] using this

/-! ### Conclusions -/

theorem not_dvd (N : ℕ) (h : N % 9 ≠ 7) : ¬ Φ9 ∣ P N :=
  fun hd => ev_ne N h (ev_eq_zero_of_dvd hd)

theorem not_sq_dvd (N : ℕ) (h : N % 9 = 7) : ¬ Φ9 ^ 2 ∣ P N := by
  rintro ⟨q, hq⟩
  apply evD_ne N h
  apply ev_eq_zero_of_dvd
  refine Dvd.intro (2 * derivative Φ9 * q + Φ9 * derivative q) ?_
  rw [hq, derivative_mul, derivative_sq, show (C 2 : ℤ[X]) = 2 from map_ofNat C 2]
  ring

/-- `P 6 ≢ P 9 (mod Φ₉)`. -/
theorem not_dvd_six_nine : ¬ Φ9 ∣ P 6 - P 9 := by
  intro hd
  have h0 := ev_eq_zero_of_dvd hd
  rw [ev_sub] at h0
  have e4 := st_eq 4
  have e7 := st_eq 7
  rw [st_add 0 4] at e4
  rw [st_add 0 7] at e7
  have : (iter 3 (st 0) 4).1 - (iter 3 (st 0) 7).1 ≠ 0 := by decide +kernel
  rw [e4, e7] at this
  exact this h0

end Mod2
end INT20A78
