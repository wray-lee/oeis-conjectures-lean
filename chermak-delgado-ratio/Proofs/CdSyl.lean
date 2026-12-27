import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Ring

/-!
# Groups of order `q * p ^ k` without elements of order `p * q`

Sylow counting for the quotient `Q = G / Z(G)`.
-/

namespace CdRatio

open Subgroup

variable {Q : Type*} [Group Q] [Finite Q] {p q k : ℕ}

/-- If there is no element of order `p * q`, then an element of order `q` has a centralizer of
order `q`. -/
theorem card_centralizer (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hQ : Nat.card Q = q * p ^ k) (hord : ∀ x : Q, orderOf x ≠ p * q) {r : Q}
    (hr : orderOf r = q) : Nat.card (centralizer {r} : Subgroup Q) = q := by
  have h1 : ¬ p ∣ Nat.card (centralizer {r} : Subgroup Q) := by
    intro h
    haveI := Fact.mk hp
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
    have hc : Commute (x : Q) r := (mem_centralizer_singleton_iff.1 x.2)
    have hx' : orderOf (x : Q) = p := by rw [orderOf_coe, hx]
    apply hord (x * r)
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime, hx', hr]
    rw [hx', hr]
    exact (Nat.coprime_primes hp hq).2 hpq
  apply Nat.dvd_antisymm
  · have h2 := card_subgroup_dvd_card (centralizer {r} : Subgroup Q)
    rw [hQ] at h2
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h2
    exact (Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).2 h1).symm)
  · rw [← hr, ← Nat.card_zpowers]
    refine card_dvd_of_le ?_
    rw [zpowers_le]
    exact mem_centralizer_singleton_iff.2 rfl

theorem card_sylow_q (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hQ : Nat.card Q = q * p ^ k) (R : Sylow q Q) : Nat.card R = q := by
  haveI := Fact.mk hq
  rw [R.card_eq_multiplicity, hQ, Nat.factorization_mul hq.ne_zero (pow_ne_zero _ hp.ne_zero),
    Finsupp.add_apply, hq.factorization_self, hp.factorization_pow]
  rw [Finsupp.single_apply, if_neg hpq, add_zero, pow_one]

/-- The number of Sylow `q`-subgroups is a power of `p`. -/
theorem card_sylow (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hQ : Nat.card Q = q * p ^ k) :
    ∃ i ≤ k, Nat.card (Sylow q Q) = p ^ i ∧ p ^ i ≡ 1 [MOD q] := by
  haveI := Fact.mk hq
  obtain ⟨R⟩ : Nonempty (Sylow q Q) := inferInstance
  have h1 := R.card_dvd_index
  have h2 := (R : Subgroup Q).card_mul_index
  have h3 : Nat.card (R : Subgroup Q) = q := card_sylow_q hp hq hpq hQ R
  rw [h3, hQ] at h2
  rw [Nat.eq_of_mul_eq_mul_left hq.pos h2] at h1
  obtain ⟨i, hi, h4⟩ := (Nat.dvd_prime_pow hp).1 h1
  exact ⟨i, hi, h4, h4 ▸ card_sylow_modEq_one q Q⟩

/-- If a Sylow `q`-subgroup is normal, then `p ^ k` divides `q - 1`. -/
theorem dvd_of_normal (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hQ : Nat.card Q = q * p ^ k) (hord : ∀ x : Q, orderOf x ≠ p * q)
    (h1 : Nat.card (Sylow q Q) = 1) : p ^ k ∣ q - 1 := by
  haveI := Fact.mk hq
  obtain ⟨R⟩ : Nonempty (Sylow q Q) := inferInstance
  have hR : Nat.card (R : Subgroup Q) = q := card_sylow_q hp hq hpq hQ R
  haveI : Subsingleton (Sylow q Q) := (Nat.card_eq_one_iff_unique.1 h1).1
  haveI hn : (R : Subgroup Q).Normal := R.normal_of_subsingleton
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := (R : Subgroup Q)) q (by rw [hR])
  have hr' : orderOf (r : Q) = q := by rw [orderOf_coe, hr]
  let f := MulAut.conjNormal (H := (R : Subgroup Q))
  have hker : f.ker ≤ centralizer {(r : Q)} := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have h2 := congrArg (fun g : MulAut (R : Subgroup Q) => ((g r : (R : Subgroup Q)) : Q)) hx
    simp only [f, MulAut.conjNormal_apply, MulAut.one_apply] at h2
    exact mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 h2)
  have h3 : Nat.card f.ker ∣ q := by
    have h := card_dvd_of_le hker
    rwa [card_centralizer hp hq hpq hQ hord hr'] at h
  have h4 : Nat.card f.range ∣ q - 1 := by
    haveI : IsCyclic (R : Subgroup Q) := isCyclic_of_prime_card hR
    have h5 := card_subgroup_dvd_card f.range
    rwa [IsCyclic.card_mulAut, hR, Nat.totient_prime hq] at h5
  have h5 : Nat.card f.ker * Nat.card f.range = q * p ^ k := by
    rw [← Subgroup.index_ker, card_mul_index, hQ]
  have h6 : p ^ k ∣ Nat.card f.range := by
    refine Nat.Coprime.dvd_of_dvd_mul_left (m := Nat.card f.ker) ?_ (h5 ▸ dvd_mul_left _ _)
    refine Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right h3 ?_)
    exact (Nat.coprime_primes hp hq).2 hpq
  exact h6.trans h4

/-- If there are `p ^ k` Sylow `q`-subgroups, then there is a normal subgroup of order `p ^ k`. -/
theorem exists_normal (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hQ : Nat.card Q = q * p ^ k) (h1 : Nat.card (Sylow q Q) = p ^ k) :
    ∃ N : Subgroup Q, N.Normal ∧ Nat.card N = p ^ k := by
  haveI := Fact.mk hq
  obtain ⟨R⟩ : Nonempty (Sylow q Q) := inferInstance
  have hR : Nat.card (R : Subgroup Q) = q := card_sylow_q hp hq hpq hQ R
  have h2 := (normalizer (R : Set Q)).card_mul_index
  rw [← R.card_eq_index_normalizer, h1, hQ] at h2
  have h3 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) h2
  have h4 : (R : Subgroup Q) = normalizer (R : Set Q) :=
    eq_of_le_of_card_ge le_normalizer (by rw [h3, hR])
  haveI : IsCyclic (R : Subgroup Q) := isCyclic_of_prime_card hR
  have h5 : normalizer (R : Set Q) ≤ centralizer (R : Set Q) := by
    rw [← h4]
    intro x hx y hy
    exact congrArg Subtype.val (IsCyclic.commGroup.mul_comm (⟨y, hy⟩ : (R : Subgroup Q)) ⟨x, hx⟩)
  have h6 := (MonoidHom.ker_transferSylow_isComplement' R h5).card_mul
  rw [hR, hQ, mul_comm] at h6
  exact ⟨_, MonoidHom.normal_ker _, Nat.eq_of_mul_eq_mul_left hq.pos h6⟩

/-- Part (a), necessity. -/
theorem dvd_sq_sub_one (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hQ : Nat.card Q = q * p ^ 2) (hord : ∀ x : Q, orderOf x ^ 2 ≤ Nat.card Q) :
    q ∣ p ^ 2 - 1 := by
  have h0 : ∀ x : Q, orderOf x ≠ p * q := by
    intro x hx
    have h1 := hord x
    rw [hx, hQ] at h1
    have h2 : q * (q * p ^ 2) ≤ 1 * (q * p ^ 2) := by nlinarith
    have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hq.pos (pow_pos hp.pos 2))
    exact absurd hq.two_le (by omega)
  obtain ⟨i, hi, h1, h2⟩ := card_sylow hp hq hpq hQ
  have h3 : ∀ j, p ^ j ≡ 1 [MOD q] → q ∣ p ^ j - 1 := fun j hj =>
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 hj.symm
  interval_cases i
  · exfalso
    have h4 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt)
      (dvd_of_normal hp hq hpq hQ h0 (by simpa using h1))
    haveI := Fact.mk hq
    obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := Q) q (by rw [hQ]; exact dvd_mul_right _ _)
    have h5 := hord r
    rw [hr, hQ, sq] at h5
    have h6 := Nat.le_of_mul_le_mul_left h5 hq.pos
    have := hq.pos
    omega
  · have h4 := h3 1 h2
    rw [pow_one] at h4
    refine h4.trans ⟨p + 1, ?_⟩
    have := Nat.sq_sub_sq p 1
    rw [one_pow] at this
    rw [this, mul_comm]
  · exact h3 2 h2

end CdRatio
