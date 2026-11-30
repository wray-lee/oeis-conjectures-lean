import Proofs.JIS_17_6_3
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# JIS 17.6.3: the formula for `G_{n,k}` for every `k`

After the conjecture (proved in `Proofs.JIS_17_6_3`) the source says: "This does not hold more
generally, and it would be interesting to determine if a general formula exists."

We prove, for all `1 ≤ k < n`, with `g = gcd(k,n)` and `m = n/g`,
`G_{n,k}(q) = (n! / (m!)^g) · m^g · q^{g-k} · A_{m-1}(q)^g`.

For `g = 1` this is the conjecture. It matches the source's table: e.g. `G_{6,2} = 180 A_2^2`,
`G_{6,3} = 6!`, `G_{9,3} = 45360 A_2^3`, `G_{6,4} = 180 q^{-2} A_2^2`.

Proof: `des_k - des_{n-k} = cyc_k - k` (as before). The map `(r,t) ↦ r + tk` identifies
`Fin g × ℤ/m` with `ℤ/n`, carrying `t ↦ t+1` to `i ↦ i+k`, so `cyc_k(σ)` is the sum of the
cyclic descents of the `g` words `t ↦ σ(r + tk)`. Permuting the positions inside each word
by `α ∈ (S_m)^g` is a bijection of `S_n`; averaging over `α` and using that the cyclic descents of
`w ∘ α` depend only on the relative order of `w`, each word contributes
`Σ_{β ∈ S_m} q^{cdes β} = m q A_{m-1}(q)`.
-/

open Finset Equiv LaurentPolynomial Polynomial
open Fin.NatCast

namespace JIS1763

section general
variable {n : ℕ}

/-- Cyclic descents of a word `w : ℤ/m → Fin n`. -/
def crow {m : ℕ} [NeZero m] (w : Fin m → Fin n) : ℕ :=
  (univ.filter fun t : Fin m => w (t + 1) < w t).card

theorem T_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (T (∑ i ∈ s, f i) : ℤ[T;T⁻¹]) = ∏ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, T_add, ih]

/-- The relative order of an injective word is a permutation. -/
theorem rank_perm {m : ℕ} (w : Fin m → Fin n) (hw : Function.Injective w) :
    ∃ R : Perm (Fin m), ∀ s t, w s < w t ↔ R s < R t := by
  classical
  have hS : (univ.image w).card = m := by
    rw [card_image_of_injective _ hw, card_univ, Fintype.card_fin]
  let e := (univ.image w).orderIsoOfFin hS
  let f : Fin m → Fin m := fun t => e.symm ⟨w t, mem_image_of_mem w (mem_univ t)⟩
  have hf : ∀ s t, w s < w t ↔ f s < f t := by
    intro s t
    simp only [f, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  have hinj : Function.Injective f := by
    intro s t h
    have := congrArg Subtype.val (e.symm.injective h)
    exact hw this
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

theorem sum_crow_comp [NeZero n] {m : ℕ} [NeZero m] (w : Fin m → Fin n) (hw : Function.Injective w) :
    ∑ β : Perm (Fin m), (T (crow (w ∘ β)) : ℤ[T;T⁻¹]) = ∑ β : Perm (Fin m), T (cdes β) := by
  obtain ⟨R, hR⟩ := rank_perm w hw
  have h : ∀ β : Perm (Fin m), crow (w ∘ β) = cdes (R * β) := by
    intro β
    unfold crow cdes cyc
    rw [card_filter, card_filter]
    refine sum_congr rfl fun t _ => ?_
    by_cases hc : R (β (t + 1)) < R (β t) <;> simp [Function.comp, Perm.mul_apply, hR, hc]
  simp only [h]
  exact Equiv.sum_comp (Equiv.mulLeft R) (fun β => (T (cdes β) : ℤ[T;T⁻¹]))

theorem cyc_rows {g m : ℕ} [NeZero m] (P : Fin g × Fin m ≃ Fin n) (d : Fin n)
    (hP : ∀ r t, P (r, t + 1) = P (r, t) + d) (σ : Perm (Fin n)) :
    cyc σ d = ∑ r : Fin g, crow (fun t => σ (P (r, t))) := by
  unfold cyc crow
  simp only [card_filter]
  rw [← Equiv.sum_comp P (fun i => if σ (i + d) < σ i then 1 else 0), Fintype.sum_prod_type]
  simp only [hP]

theorem avg [NeZero n] {g p : ℕ} (P : Fin g × Fin (p + 2) ≃ Fin n) (d : Fin n)
    (hP : ∀ r t, P (r, t + 1) = P (r, t) + d) :
    (((p + 2).factorial ^ g : ℕ) : ℤ[T;T⁻¹]) * ∑ σ : Perm (Fin n), T (cyc σ d) =
      (n.factorial : ℤ[T;T⁻¹]) * (∑ β : Perm (Fin (p + 2)), T (cdes β)) ^ g := by
  classical
  set S := ∑ β : Perm (Fin (p + 2)), (T (cdes β) : ℤ[T;T⁻¹])
  let Q : (Fin g → Perm (Fin (p + 2))) → Perm (Fin n) := fun α =>
    P.symm.trans ((Equiv.prodShear (Equiv.refl _) α).trans P)
  have hQ : ∀ α σ r t, (σ * Q α) (P (r, t)) = σ (P (r, α r t)) := by
    intro α σ r t
    simp [Q, Equiv.prodShear]
  have hrow : ∀ σ : Perm (Fin n), (T (cyc σ d) : ℤ[T;T⁻¹]) =
      ∏ r : Fin g, T (crow (fun t => σ (P (r, t)))) := by
    intro σ
    rw [cyc_rows P d hP, Nat.cast_sum, T_sum]
  have inv : ∀ α, ∑ σ : Perm (Fin n), (T (cyc σ d) : ℤ[T;T⁻¹]) =
      ∑ σ : Perm (Fin n), T (cyc (σ * Q α) d) := fun α =>
    (Equiv.sum_comp (Equiv.mulRight (Q α)) (fun σ => (T (cyc σ d) : ℤ[T;T⁻¹]))).symm
  have card : Fintype.card (Fin g → Perm (Fin (p + 2))) = (p + 2).factorial ^ g := by
    simp [Fintype.card_perm]
  have hinj : ∀ (σ : Perm (Fin n)) (r : Fin g), Function.Injective fun t => σ (P (r, t)) := by
    intro σ r t t' h
    have := P.injective (σ.injective h)
    simpa using this
  calc (((p + 2).factorial ^ g : ℕ) : ℤ[T;T⁻¹]) * ∑ σ : Perm (Fin n), T (cyc σ d)
      = ∑ α : Fin g → Perm (Fin (p + 2)), ∑ σ : Perm (Fin n), T (cyc (σ * Q α) d) := by
        rw [← card, ← nsmul_eq_mul, ← Finset.card_univ, ← sum_const]
        exact sum_congr rfl fun α _ => inv α
    _ = ∑ σ : Perm (Fin n), ∑ α : Fin g → Perm (Fin (p + 2)),
          ∏ r : Fin g, (T (crow ((fun t => σ (P (r, t))) ∘ α r)) : ℤ[T;T⁻¹]) := by
        rw [sum_comm]
        refine sum_congr rfl fun σ _ => sum_congr rfl fun α _ => ?_
        rw [hrow]
        refine prod_congr rfl fun r _ => ?_
        simp only [hQ, Function.comp_def]
    _ = ∑ σ : Perm (Fin n), S ^ g := by
        refine sum_congr rfl fun σ _ => ?_
        rw [← Fintype.prod_sum (fun (r : Fin g) (β : Perm (Fin (p + 2))) =>
          (T (crow ((fun t => σ (P (r, t))) ∘ β)) : ℤ[T;T⁻¹]))]
        rw [prod_congr rfl fun r _ => sum_crow_comp _ (hinj σ r)]
        simp [S]
    _ = (n.factorial : ℤ[T;T⁻¹]) * S ^ g := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end general

theorem natCast_ne_zero_laurent (c : ℕ) (hc : c ≠ 0) : (c : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have : toLaurent (c : ℤ[X]) = toLaurent 0 := by rw [map_natCast, h, map_zero]
  rw [Polynomial.toLaurent_inj] at this
  exact hc (by exact_mod_cast this)

theorem cancel_nat (c : ℕ) (hc : c ≠ 0) {x y : ℤ[T;T⁻¹]}
    (h : (c : ℤ[T;T⁻¹]) * x = (c : ℤ[T;T⁻¹]) * y) : x = y := by
  have h0 : (c : ℤ[T;T⁻¹]) * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 (natCast_ne_zero_laurent c hc)
  · exact sub_eq_zero.mp h1

/-- The general formula: `G_{n,k}(q) = (n!/(m!)^g) m^g q^{g-k} A_{m-1}(q)^g`, `g = gcd(k,n)`,
`m = n/g`. -/
theorem general (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    G n k = ((n.factorial / (n / Nat.gcd k n).factorial ^ Nat.gcd k n *
        (n / Nat.gcd k n) ^ Nat.gcd k n : ℕ) : ℤ[T;T⁻¹]) *
      T ((Nat.gcd k n : ℤ) - k) * toLaurent (eulerian (n / Nat.gcd k n - 1)) ^ Nat.gcd k n := by
  set g := Nat.gcd k n with hg
  set m := n / g with hm
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left n (by omega)
  have hgn : g ∣ n := Nat.gcd_dvd_right k n
  have hgk : g ∣ k := Nat.gcd_dvd_left k n
  have hnm : n = g * m := (Nat.mul_div_cancel' hgn).symm
  have hgle : g ≤ k := Nat.le_of_dvd (by omega) hgk
  have hm2 : 2 ≤ m := by
    by_contra hcon
    have : m ≤ 1 := by omega
    have : n ≤ g := by rw [hnm]; nlinarith
    omega
  obtain ⟨p, hp⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
  have : NeZero n := ⟨by omega⟩
  -- positions `(r, t) ↦ r + t k`
  let Pf : Fin g × Fin (p + 2) → Fin n := fun x => ((x.1.val + x.2.val * k : ℕ) : Fin n)
  have hnk : n ∣ (p + 2) * k := by
    obtain ⟨k', hk'⟩ := hgk
    exact ⟨k', by rw [hk', ← hp, hnm]; ring⟩
  have hPf : ∀ r t, Pf (r, t + 1) = Pf (r, t) + (k : Fin n) := by
    intro r t
    simp only [Pf]
    rw [← Nat.cast_add]
    apply Fin.ext
    rw [Fin.val_natCast, Fin.val_natCast]
    have ht : ((t + 1 : Fin (p + 2)) : ℕ) = (t.val + 1) % (p + 2) := by
      rw [Fin.val_add, Fin.val_one]
    rw [ht]
    have h1 : (t.val + 1) % (p + 2) * k ≡ (t.val + 1) * k [MOD n] :=
      ((Nat.mod_modEq (t.val + 1) (p + 2)).mul_right' k).of_dvd hnk
    have h2 : r.val + (t.val + 1) % (p + 2) * k ≡ r.val + t.val * k + k [MOD n] := by
      have := h1.add_left r.val
      rwa [show r.val + (t.val + 1) * k = r.val + t.val * k + k by ring] at this
    exact h2
  have hPinj : Function.Injective Pf := by
    rintro ⟨r, t⟩ ⟨r', t'⟩ h
    have hv := congrArg Fin.val h
    simp only [Pf, Fin.val_natCast] at hv
    have hmod : r.val + t.val * k ≡ r'.val + t'.val * k [MOD n] := hv
    have hmg := hmod.of_dvd hgn
    have e1 : ∀ (a : Fin g) (b : ℕ), (a.val + b * k) % g = a.val := by
      intro a b
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hgk b), add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt a.isLt]
    have hr : r = r' := by
      apply Fin.ext
      have : (r.val + t.val * k) % g = (r'.val + t'.val * k) % g := hmg
      rwa [e1, e1] at this
    subst hr
    have htk : t.val * k ≡ t'.val * k [MOD n] := Nat.ModEq.add_left_cancel' r.val hmod
    have htm := Nat.ModEq.cancel_right_div_gcd (by omega) htk
    rw [Nat.gcd_comm, ← hg, ← hm, hp] at htm
    rw [Prod.mk.injEq]
    exact ⟨rfl, Fin.ext (Nat.ModEq.eq_of_lt_of_lt htm t.isLt t'.isLt)⟩
  have hPbij : Function.Bijective Pf := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hPinj, ?_⟩
    simp [Fintype.card_prod, Fintype.card_fin, ← hp, hnm]
  let P : Fin g × Fin (p + 2) ≃ Fin n := Equiv.ofBijective Pf hPbij
  have hA := avg P (k : Fin n) hPf
  -- step 1 for every `k`
  have step1 : ∀ σ : Perm (Fin n),
      (desK n k σ : ℤ) - desK n (n - k) σ = (cyc σ (k : Fin n) : ℤ) - k := by
    intro σ
    have := cyc_add_des σ hk1 hkn
    omega
  have hG : G n k = T (-(k : ℤ)) * ∑ σ : Perm (Fin n), T (cyc σ (k : Fin n)) := by
    unfold G
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [step1, ← T_add]
    congr 1
    ring
  have hS : ∑ β : Perm (Fin (p + 2)), (T (cdes β) : ℤ[T;T⁻¹]) =
      ((p + 2 : ℕ) : ℤ[T;T⁻¹]) * T 1 * toLaurent (eulerian (p + 1)) := by
    rw [sum_cdes p (fun c : ℕ => (T (c : ℤ) : ℤ[T;T⁻¹])), mul_assoc]
    congr 1
    rw [eulerian, map_sum, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [toLaurent_X_pow, ← T_add]
    congr 1
    push_cast
    ring
  have hdvd : (p + 2).factorial ^ g ∣ n.factorial := by
    have := Nat.prod_factorial_dvd_factorial_sum (univ : Finset (Fin g)) (fun _ => p + 2)
    simpa [prod_const, sum_const, card_univ, Fintype.card_fin, hnm, hp] using this
  have hfac0 : (p + 2).factorial ^ g ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  rw [hp, show p + 2 - 1 = p + 1 by omega]
  apply cancel_nat _ hfac0
  rw [hG, mul_left_comm, hA, hS]
  rw [show (((n.factorial / (p + 2).factorial ^ g * (p + 2) ^ g : ℕ)) : ℤ[T;T⁻¹]) =
      ((n.factorial / (p + 2).factorial ^ g : ℕ) : ℤ[T;T⁻¹]) * ((p + 2 : ℕ) : ℤ[T;T⁻¹]) ^ g by
    push_cast; ring]
  have hcast : (((p + 2).factorial ^ g : ℕ) : ℤ[T;T⁻¹]) *
      ((n.factorial / (p + 2).factorial ^ g : ℕ) : ℤ[T;T⁻¹]) = (n.factorial : ℤ[T;T⁻¹]) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  have hTg : (T ((g : ℤ) - k) : ℤ[T;T⁻¹]) = T (-(k : ℤ)) * T 1 ^ g := by
    rw [T_pow, ← T_add]; congr 1; ring
  rw [hTg, mul_pow, mul_pow]
  calc T (-(k : ℤ)) * ((n.factorial : ℤ[T;T⁻¹]) *
        (((p + 2 : ℕ) : ℤ[T;T⁻¹]) ^ g * T 1 ^ g * toLaurent (eulerian (p + 1)) ^ g))
      = ((((p + 2).factorial ^ g : ℕ) : ℤ[T;T⁻¹]) *
          ((n.factorial / (p + 2).factorial ^ g : ℕ) : ℤ[T;T⁻¹])) *
        (((p + 2 : ℕ) : ℤ[T;T⁻¹]) ^ g * (T (-(k : ℤ)) * T 1 ^ g) *
          toLaurent (eulerian (p + 1)) ^ g) := by rw [hcast]; ring
    _ = _ := by ring

/-- The conjecture is the case `gcd(k,n) = 1` of `general`. -/
example (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (hc : Nat.gcd k n = 1) :
    G n k = (n : ℤ[T;T⁻¹]) * T (1 - k) * toLaurent (eulerian (n - 1)) := by
  rw [general n k hk1 hkn, hc]
  simp only [Nat.div_one, pow_one, Nat.cast_one, Nat.div_self (Nat.factorial_pos n), one_mul]

end JIS1763

#print axioms JIS1763.general
