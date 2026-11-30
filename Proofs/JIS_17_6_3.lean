import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

/-!
# JIS 17.6.3: Davis's conjecture on `des_k - des_{n-k}`

Source: R. Davis, "Width-`k` generalizations of classical permutation statistics",
J. Integer Seq. 20 (2017), Article 17.6.3.

Definitions (source, Section 1-2): for `σ = a_1 ⋯ a_n ∈ S_n`,
`Des_k(σ) = {i ∈ [n-k] | a_i > a_{i+k}}`, `des_k(σ) = |Des_k(σ)|`; `A_n(q)` is the Eulerian
polynomial, equal to `F_n^{des}(q) = Σ_{σ ∈ S_n} q^{des(σ)}` (MacMahon, quoted in the source),
and `G_{n,k}(q) = Σ_{σ ∈ S_n} q^{des_k(σ) - des_{n-k}(σ)}`.

Conjecture (source, Section 2, checked there for `n ≤ 9`, `1 ≤ k < n`):
"If `gcd(k,n) = 1`, then `G_{n,k}(q) = n q^{1-k} A_{n-1}(q)`."

We prove it for all `n` and `1 ≤ k < n` with `gcd(k,n) = 1`, as an identity of Laurent
polynomials over `ℤ`. Permutations are `Perm (Fin n)` with positions and values `0, …, n-1`;
`a σ i` is the value at position `i`.

Proof outline:
1. `des_k(σ) - des_{n-k}(σ) = cyc_k(σ) - k`, where `cyc_k(σ) = |{i ∈ ℤ/n | a_{i+k} < a_i}|`:
   the cyclic comparisons at distance `k` are the `des_k` positions, plus `k` positions whose
   comparisons are the negations of the `des_{n-k}` ones.
2. If `gcd(k,n) = 1`, then `j ↦ jk` is a permutation `M` of `ℤ/n`, and
   `cyc_k(σ) = cdes(σ ∘ M)`, the number of cyclic descents.
3. `Σ_{w ∈ S_n} q^{cdes(w)} = n q A_{n-1}(q)`: `cdes` is invariant under rotating positions,
   and every `w` is uniquely a rotation of a permutation fixing `0` at position `0`, whose
   cyclic descents are the descents of the remaining word plus one.
-/

open Finset Equiv LaurentPolynomial Polynomial
open Fin.NatCast

namespace JIS1763

/-- The value of `σ` at position `i` (and `0` out of range). -/
def a {n : ℕ} (σ : Perm (Fin n)) (i : ℕ) : ℕ := if h : i < n then (σ ⟨i, h⟩ : ℕ) else 0

/-- Width-`k` descents: `|{i < n - k | a_i > a_{i+k}}|`. -/
def desK (n k : ℕ) (σ : Perm (Fin n)) : ℕ :=
  ((range (n - k)).filter fun i => a σ (i + k) < a σ i).card

/-- The Eulerian polynomial `A_m(q) = Σ_{σ ∈ S_m} q^{des σ}`. -/
noncomputable def eulerian (m : ℕ) : ℤ[X] := ∑ τ : Perm (Fin m), X ^ desK m 1 τ

/-- `G_{n,k}(q)`. -/
noncomputable def G (n k : ℕ) : ℤ[T;T⁻¹] :=
  ∑ σ : Perm (Fin n), T ((desK n k σ : ℤ) - desK n (n - k) σ)

def Conjecture : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n → Nat.gcd k n = 1 →
    G n k = (n : ℤ[T;T⁻¹]) * T (1 - k) * toLaurent (eulerian (n - 1))

/-- Sanity check against the source's example `σ = 4136572`: `Des_{\{2,3\}}(σ) = \{1,4,5\}`, so
`des_2(σ) + des_3(σ) = 3` (`Des_2 = \{1,5\}`, `Des_3 = \{4\}`). Positions and values are shifted
down by one. -/
example : desK 7 2 (Equiv.ofBijective (![3, 0, 2, 5, 4, 6, 1] : Fin 7 → Fin 7) (by decide)) = 2 ∧
    desK 7 3 (Equiv.ofBijective (![3, 0, 2, 5, 4, 6, 1] : Fin 7 → Fin 7) (by decide)) = 1 := by
  decide

section
variable {n : ℕ} [NeZero n]

theorem a_eq (σ : Perm (Fin n)) {i : ℕ} (h : i < n) : a σ i = (σ (i : Fin n) : ℕ) := by
  have : (i : Fin n) = ⟨i, h⟩ := Fin.ext (by simp [Fin.val_natCast, Nat.mod_eq_of_lt h])
  simp [a, h, this]

/-- Cyclic comparisons at distance `d`. -/
def cyc (σ : Perm (Fin n)) (d : Fin n) : ℕ := (univ.filter fun i : Fin n => σ (i + d) < σ i).card

theorem cyc_range (σ : Perm (Fin n)) (k : ℕ) :
    cyc σ (k : Fin n) = ∑ i ∈ range n, if σ ((i + k : ℕ) : Fin n) < σ (i : Fin n) then 1 else 0 := by
  rw [cyc, card_filter, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [Nat.cast_add, Fin.cast_val_eq_self]

/-- Step 1. -/
theorem cyc_add_des (σ : Perm (Fin n)) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    cyc σ (k : Fin n) + desK n (n - k) σ = desK n k σ + k := by
  rw [cyc_range, show range n = range ((n - k) + k) by rw [Nat.sub_add_cancel hkn.le],
    sum_range_add]
  have h1 : ∑ x ∈ range (n - k), (if σ ((x + k : ℕ) : Fin n) < σ (x : Fin n) then 1 else 0) =
      desK n k σ := by
    rw [desK, card_filter]
    refine sum_congr rfl fun i hi => ?_
    have hi : i < n - k := mem_range.mp hi
    rw [a_eq σ (by omega : i + k < n), a_eq σ (by omega : i < n)]
    simp only [Fin.lt_def]
  have h2 : desK n (n - k) σ =
      ∑ t ∈ range k, if σ ((t + (n - k) : ℕ) : Fin n) < σ (t : Fin n) then 1 else 0 := by
    rw [desK, card_filter, show n - (n - k) = k by omega]
    refine sum_congr rfl fun t ht => ?_
    have ht : t < k := mem_range.mp ht
    rw [a_eq σ (by omega : t + (n - k) < n), a_eq σ (by omega : t < n)]
    simp only [Fin.lt_def]
  have h3 : ∀ t ∈ range k,
      (if σ ((n - k + t + k : ℕ) : Fin n) < σ ((n - k + t : ℕ) : Fin n) then 1 else 0) +
      (if σ ((t + (n - k) : ℕ) : Fin n) < σ (t : Fin n) then 1 else 0) = 1 := by
    intro t ht
    have ht : t < k := mem_range.mp ht
    have e1 : ((n - k + t + k : ℕ) : Fin n) = (t : Fin n) := by
      rw [show n - k + t + k = t + n by omega, Nat.cast_add, Fin.natCast_self, add_zero]
    have e2 : ((n - k + t : ℕ) : Fin n) = ((t + (n - k) : ℕ) : Fin n) := by rw [Nat.add_comm]
    have hne : σ (t : Fin n) ≠ σ ((t + (n - k) : ℕ) : Fin n) := by
      intro h
      have := congrArg Fin.val (σ.injective h)
      rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      omega
    rw [e1, e2]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h, if_neg (lt_asymm h)]
    · rw [if_neg (lt_asymm h), if_pos h]
  rw [h1, h2, add_assoc, ← sum_add_distrib, sum_congr rfl h3]
  simp

/-- Cyclic descents. -/
def cdes (w : Perm (Fin n)) : ℕ := cyc w 1

/-- Step 2. -/
theorem cdes_mul (σ M : Perm (Fin n)) (d : Fin n) (hM : ∀ j, M (j + 1) = M j + d) :
    cdes (σ * M) = cyc σ d := by
  unfold cdes cyc
  rw [card_filter, card_filter]
  simp only [Perm.mul_apply, hM]
  exact Equiv.sum_comp M (fun i => if σ (i + d) < σ i then 1 else 0)

/-- Rotation invariance of `cdes`. -/
theorem cdes_rot (w : Perm (Fin n)) (r : Fin n) : cdes (w * Equiv.addRight r) = cdes w := by
  unfold cdes cyc
  rw [card_filter, card_filter]
  simp only [Perm.mul_apply, Equiv.coe_addRight, add_right_comm _ (1 : Fin n) r]
  exact Equiv.sum_comp (Equiv.addRight r) (fun i => if w (i + 1) < w i then 1 else 0)

/-- Multiplication by a unit mod `n`. -/
theorem mul_bijective {k : ℕ} (hk : k < n) (hc : Nat.gcd k n = 1) :
    Function.Bijective fun j : Fin n => j * (k : Fin n) := by
  rw [← Finite.injective_iff_bijective]
  intro x y hxy
  simp only at hxy
  have hv := congrArg Fin.val hxy
  simp only [Fin.val_mul, Fin.val_natCast, Nat.mod_eq_of_lt hk] at hv
  have hmod : x.val * k ≡ y.val * k [MOD n] := hv
  have hco : Nat.Coprime k n := hc
  have := Nat.ModEq.cancel_right_of_coprime (by simpa [Nat.gcd_comm] using hc) hmod
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this x.isLt y.isLt)

end

/-! ## Step 3: cyclic descents and Eulerian polynomials -/

/-- The permutation of `Fin (q+2)` fixing `0` and acting as `τ` on the rest. -/
def L {q : ℕ} (τ : Perm (Fin (q + 1))) : Perm (Fin (q + 2)) := Perm.decomposeFin.symm (0, τ)

theorem L_zero {q : ℕ} (τ : Perm (Fin (q + 1))) : L τ 0 = 0 := by simp [L]

theorem L_succ {q : ℕ} (τ : Perm (Fin (q + 1))) (x : Fin (q + 1)) : L τ x.succ = (τ x).succ := by
  simp [L]

theorem desK_one {q : ℕ} (τ : Perm (Fin (q + 1))) :
    desK (q + 1) 1 τ = ∑ i : Fin q, if τ i.succ < τ i.castSucc then 1 else 0 := by
  rw [desK, card_filter, show q + 1 - 1 = q by omega, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have e1 : a τ (i + 1) = (τ i.succ : ℕ) := by simp [a, Fin.succ]
  have e2 : a τ i = (τ i.castSucc : ℕ) := by
    simp only [a, dif_pos (by omega : (i : ℕ) < q + 1)]; rfl
  rw [e1, e2]
  simp only [Fin.lt_def]

theorem cdes_L {q : ℕ} (τ : Perm (Fin (q + 1))) : cdes (L τ) = desK (q + 1) 1 τ + 1 := by
  rw [cdes, cyc, card_filter, desK_one, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have z : (if L τ (0 + 1) < L τ 0 then 1 else 0) = 0 := by
    rw [L_zero]; simp
  have hl : (Fin.last q).succ + 1 = 0 := by
    ext; simp [Fin.val_add]
  have last : (if L τ ((Fin.last q).succ + 1) < L τ (Fin.last q).succ then 1 else 0) = 1 := by
    rw [hl, L_zero, L_succ]; simp [Fin.succ_pos]
  have mid : ∀ i : Fin q, (if L τ (i.castSucc.succ + 1) < L τ i.castSucc.succ then 1 else 0) =
      if τ i.succ < τ i.castSucc then 1 else 0 := by
    intro i
    have h : i.castSucc.succ + 1 = i.succ.succ := by
      ext; simp [Fin.val_add]
    simp only [h, L_succ, Fin.succ_lt_succ_iff]
  rw [z, last, sum_congr rfl fun i _ => mid i]
  ring

/-- `Φ (r, τ) = L τ ∘ (· + r)` is a bijection `ℤ/(q+2) × S_{q+1} → S_{q+2}`. -/
theorem phi_bijective (q : ℕ) :
    Function.Bijective fun p : Fin (q + 2) × Perm (Fin (q + 1)) => L p.2 * Equiv.addRight p.1 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  rintro ⟨r, τ⟩ ⟨r', τ'⟩ h
  simp only at h
  have h0 := congrArg (fun f : Perm (Fin (q + 2)) => f (-r)) h
  simp only [Perm.mul_apply, Equiv.coe_addRight, neg_add_cancel, L_zero] at h0
  have hr : -r + r' = 0 := (L τ').injective (by rw [L_zero]; exact h0.symm)
  have hrr : r = r' := by
    have := congrArg (· + r) hr
    simpa [add_comm, add_assoc] using this.symm
  subst hrr
  have hL : L τ = L τ' := mul_right_cancel h
  have := (Perm.decomposeFin.symm).injective hL
  simp only [Prod.mk.injEq, true_and] at this
  rw [this]

theorem sum_cdes (q : ℕ) (f : ℕ → ℤ[T;T⁻¹]) :
    ∑ w : Perm (Fin (q + 2)), f (cdes w) =
      ((q + 2 : ℕ) : ℤ[T;T⁻¹]) * ∑ τ : Perm (Fin (q + 1)), f (desK (q + 1) 1 τ + 1) := by
  rw [← (phi_bijective q).sum_comp, Fintype.sum_prod_type]
  simp only [cdes_rot, cdes_L, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The theorem -/

theorem conjecture : Conjecture := by
  intro n k hk1 hkn hc
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
  -- the permutation `M : j ↦ j k`
  let M : Perm (Fin (q + 2)) := Equiv.ofBijective _ (mul_bijective hkn hc)
  have hM : ∀ j, M (j + 1) = M j + (k : Fin (q + 2)) := by
    intro j
    let _ := Fin.instCommRing (q + 2)
    change (j + 1) * (k : Fin (q + 2)) = j * k + k
    ring
  have step1 : ∀ σ : Perm (Fin (q + 2)),
      (desK (q + 2) k σ : ℤ) - desK (q + 2) (q + 2 - k) σ = (cdes (σ * M) : ℤ) - k := by
    intro σ
    have := cyc_add_des σ hk1 hkn
    rw [cdes_mul σ M _ hM]
    omega
  unfold G
  simp only [step1]
  rw [Fintype.sum_equiv (Equiv.mulRight M) (fun x => T ((cdes (x * M) : ℤ) - k))
    (fun w => T ((cdes w : ℤ) - k)) (fun _ => rfl)]
  rw [sum_cdes q (fun c => T ((c : ℤ) - k))]
  rw [mul_assoc]
  congr 1
  rw [show q + 2 - 1 = q + 1 by omega, eulerian, map_sum, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [toLaurent_X_pow, ← T_add]
  congr 1
  push_cast
  ring

end JIS1763

#print axioms JIS1763.conjecture
