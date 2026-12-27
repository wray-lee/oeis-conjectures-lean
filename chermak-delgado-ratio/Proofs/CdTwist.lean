import Proofs.CdSmall
import Mathlib.FieldTheory.Finite.Basic

/-!
# Part (b), necessity, for `q < p`: the non-abelian case
-/

namespace CdRatio

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {p q : ℕ} {N : Subgroup (Qt G)}

/-- There is a generator `z` of the center of `N` that is a commutator. -/
theorem exists_center (hp : p.Prime) (hN : Nat.card N = p ^ 3)
    (hK : ∀ u ∈ N, u ≠ 1 → Nat.card (N ⊓ K u : Subgroup (Qt G)) = p) {h k : Qt G} (hh : h ∈ N)
    (hk : k ∈ N) (hhk : ⁅h, k⁆ ≠ 1) :
    (∀ x ∈ N, x * ⁅h, k⁆ = ⁅h, k⁆ * x) ∧ ∀ x ∈ N, ∀ y ∈ N, ⁅x, y⁆ ∈ zpowers ⁅h, k⁆ := by
  haveI := Fact.mk hp
  have hcN : ∀ x ∈ N, ∀ y ∈ N, ⁅x, y⁆ ∈ N := fun x hx y hy =>
    N.mul_mem (N.mul_mem (N.mul_mem hx hy) (N.inv_mem hx)) (N.inv_mem hy)
  haveI : Nontrivial N := by
    rw [← Finite.one_lt_card_iff_nontrivial, hN]
    exact Nat.one_lt_pow (by norm_num) hp.one_lt
  haveI := (IsPGroup.of_card hN).center_nontrivial
  obtain ⟨c, hc⟩ := exists_ne (1 : center N)
  have hc1 : ((c : N) : Qt G) ≠ 1 := fun h => hc (Subtype.ext (Subtype.ext h))
  have hcc : ∀ x ∈ N, x * ((c : N) : Qt G) = (c : N) * x := fun x hx =>
    congrArg Subtype.val (mem_center_iff.1 c.2 ⟨x, hx⟩)
  set z : Qt G := ((c : N) : Qt G) with hz
  have hzN : z ∈ N := (c : N).2
  have hzc : ∀ x ∈ N, ⁅z, x⁆ = 1 := fun x hx =>
    commutatorElement_eq_one_iff_mul_comm.2 (hcc x hx).symm
  have h1 : ∀ x ∈ N, ∀ y ∈ N, ⁅x, y⁆ ∈ zpowers z := by
    intro x hx y hy
    rw [← line hp hK hzN hc1]
    refine ⟨hcN x hx y hy, ?_⟩
    have h2 := map_commutatorElement (brHom N z hzc) ⟨x, hx⟩ ⟨y, hy⟩
    have h3 : br z y ∈ center G := by rw [← QuotientGroup.eq_one_iff, mk_br, hzc y hy]
    have h4 : ⁅br z x, br z y⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 h3 _)
    exact h2.trans h4
  have h2 : zpowers ⁅h, k⁆ = zpowers z := by
    refine zpowers_eq hp ?_ (h1 h hh k hk) hhk
    rw [← line hp hK hzN hc1, hK z hzN hc1]
  refine ⟨fun x hx => ?_, fun x hx y hy => h2 ▸ h1 x hx y hy⟩
  obtain ⟨i, hi⟩ := h1 h hh k hk
  have h3 : Commute x z := hcc x hx
  rw [← hi]
  exact h3.zpow_right i

/-- The non-abelian case. -/
theorem twist [hNn : N.Normal] (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hQ : Nat.card (Qt G) = q * p ^ 3) (hN : Nat.card N = p ^ 3)
    (hK : ∀ u ∈ N, u ≠ 1 → Nat.card (N ⊓ K u : Subgroup (Qt G)) = p)
    (ho : ∀ u ∈ N, u ≠ 1 → orderOf u = p) {r : Qt G} (hr : orderOf r = q) {h k : Qt G}
    (hh : h ∈ N) (hk : k ∈ N) (hhk : ⁅h, k⁆ ≠ 1) : q = 3 ∧ p % 3 = 1 := by
  haveI := Fact.mk hp
  obtain ⟨hzc, hcz⟩ := exists_center hp hN hK hh hk hhk
  set z := ⁅h, k⁆ with hz
  have hzN : z ∈ N :=
    N.mul_mem (N.mul_mem (N.mul_mem hh hk) (N.inv_mem hh)) (N.inv_mem hk)
  have hzo : orderOf z = p := ho z hzN hhk
  have hzx : ∀ x ∈ N, ⁅z, x⁆ = 1 := fun x hx =>
    commutatorElement_eq_one_iff_mul_comm.2 (hzc x hx).symm
  have hcj : ∀ x ∈ N, r * x * r⁻¹ ∈ N := fun x hx => hNn.conj_mem x hx r
  -- the action on the center
  obtain ⟨m, hm⟩ : r * z * r⁻¹ ∈ zpowers z := by
    have h1 : r * z * r⁻¹ = ⁅r * h * r⁻¹, r * k * r⁻¹⁆ := by
      rw [hz]; simp only [commutatorElement_def]; group
    rw [h1]
    exact hcz _ (hcj h hh) _ (hcj k hk)
  change z ^ m = _ at hm
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro h1
    rw [← hzo, orderOf_dvd_iff_zpow_eq_one, hm] at h1
    apply hhk
    have h2 : z = r⁻¹ * (r * z * r⁻¹) * r := by group
    rw [h2, h1]; group
  obtain ⟨a, l, hl⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 hpm
  have hml : (p : ℤ) ∣ m * l - 1 := ⟨-a, by linear_combination hl⟩
  -- the action modulo the center
  have hconj : ∀ x ∈ N, ∃ j : ℤ, r * x * r⁻¹ = x ^ l * z ^ j := by
    intro x hx
    by_cases hx1 : x = 1
    · exact ⟨0, by rw [hx1]; simp⟩
    have hx' := hcj x hx
    have h1 := br_conj r (hzx x hx)
    rw [← hm, br_zpow_left (hzx _ hx'), ← br_zpow (hzx _ hx')] at h1
    have h2 : br z (x * (x⁻¹ * (r * x * r⁻¹) ^ m)) = br z x * br z (x⁻¹ * (r * x * r⁻¹) ^ m) :=
      br_mul (hzx _ (N.mul_mem (N.inv_mem hx) (N.zpow_mem hx' m)))
    rw [mul_inv_cancel_left, h1] at h2
    have h3 : x⁻¹ * (r * x * r⁻¹) ^ m ∈ zpowers z := by
      rw [← line hp hK hzN hhk]
      exact ⟨N.mul_mem (N.inv_mem hx) (N.zpow_mem hx' m), mul_eq_left.1 h2.symm⟩
    obtain ⟨i, hi⟩ := h3
    change z ^ i = _ at hi
    have h4 : (r * x * r⁻¹) ^ m = x * z ^ i := by rw [hi, mul_inv_cancel_left]
    have h5 : r * x * r⁻¹ ≠ 1 := fun h => hx1 (by
      have h6 : x = r⁻¹ * (r * x * r⁻¹) * r := by group
      rw [h6, h]; group)
    refine ⟨i * l, ?_⟩
    have h6 : Commute x (z ^ i) := (show Commute x z from hzc x hx).zpow_right i
    rw [zpow_mul, ← h6.mul_zpow, ← h4, ← zpow_mul]
    exact (zpow_eq_self (ho _ hx' h5) hml).symm
  -- the relation `m = l ^ 2`
  have hcen : ∀ a ∈ N, ∀ x ∈ N, ∀ y ∈ N, x * ⁅a, y⁆ = ⁅a, y⁆ * x := by
    intro a ha x hx y hy
    obtain ⟨i, hi⟩ := hcz a ha y hy
    rw [← hi]
    exact (show Commute x z from hzc x hx).zpow_right i
  have hbil : ∀ a ∈ N, ∀ x ∈ N, ∀ j : ℤ, ⁅a, x ^ l * z ^ j⁆ = ⁅a, x⁆ ^ l := by
    intro a ha x hx j
    have h1 : ⁅a, z⁆ = 1 := by rw [← commutatorElement_inv, hzx a ha, inv_one]
    have h2 := map_mul (comHom N a (hcen a ha)) (⟨x, hx⟩ ^ l) (⟨z, hzN⟩ ^ j)
    rw [map_zpow, map_zpow] at h2
    have h3 : ⁅a, x ^ l * z ^ j⁆ = ⁅a, x⁆ ^ l * ⁅a, z⁆ ^ j := h2
    rw [h3, h1, one_zpow, mul_one]
  have hml2 : (p : ℤ) ∣ l * l - m := by
    obtain ⟨i, hi⟩ := hconj h hh
    obtain ⟨j, hj⟩ := hconj k hk
    have h1 : r * z * r⁻¹ = ⁅r * h * r⁻¹, r * k * r⁻¹⁆ := by
      rw [hz]; simp only [commutatorElement_def]; group
    rw [← hm, hi, hj, hbil _ (hi ▸ hcj h hh) k hk, ← commutatorElement_inv, hbil k hk h hh,
      ← commutatorElement_inv, ← hz, inv_zpow, inv_zpow, inv_zpow, inv_inv,
      ← zpow_mul] at h1
    rw [← hzo, orderOf_dvd_iff_zpow_eq_one, zpow_sub, h1, mul_inv_cancel]
  have hmq : (p : ℤ) ∣ m ^ q - 1 := by
    have h1 := iter_conj hm.symm q
    rw [← hr, pow_orderOf_eq_one, one_mul, inv_one, mul_one] at h1
    rw [← hzo, orderOf_dvd_iff_zpow_eq_one, zpow_sub_one, ← hr, ← h1, mul_inv_cancel]
  -- `m = 1` is impossible
  have hm1 : ¬ (p : ℤ) ∣ m - 1 := by
    intro h1
    have hl1 : (p : ℤ) ∣ l - 1 := by
      obtain ⟨s, hs⟩ := h1
      obtain ⟨t, ht⟩ := hml
      exact ⟨t - s * l, by linear_combination ht - l * hs⟩
    have hrz : r * z * r⁻¹ = z := by rw [← hm]; exact zpow_eq_self hzo h1
    refine comm_contra hp hq hqp.ne' hQ hN ho hr fun x hx => ?_
    by_cases hx1 : x = 1
    · rw [hx1]; group
    obtain ⟨j, hj⟩ := hconj x hx
    rw [zpow_eq_self (ho x hx hx1) hl1] at hj
    have hrj : r * z ^ j * r⁻¹ = z ^ j := by rw [← conj_zpow, hrz]
    have h2 := iter_conj' hrj hj q
    rw [← hr, pow_orderOf_eq_one, one_mul, inv_one, mul_one, hr] at h2
    have h3 : (z ^ j) ^ q = 1 := (mul_eq_left.1 h2.symm)
    have h4 : orderOf (z ^ j) ∣ p := by
      rw [← hzo]
      exact orderOf_dvd_of_mem_zpowers ⟨j, rfl⟩
    have h5 : orderOf (z ^ j) ∣ 1 := by
      rw [← (Nat.coprime_primes hq hp).2 hqp.ne]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) h4
    rw [hj, orderOf_eq_one_iff.1 (Nat.dvd_one.1 h5), mul_one]
  -- arithmetic modulo `p`
  have c1 : ((m : ℤ) : ZMod p) * (l : ZMod p) = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hml
    push_cast at this
    exact sub_eq_zero.1 this
  have c2 : (l : ZMod p) * (l : ZMod p) = (m : ZMod p) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hml2
    push_cast at this
    exact sub_eq_zero.1 this
  have c3 : (m : ZMod p) ^ q = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hmq
    push_cast at this
    exact sub_eq_zero.1 this
  have c4 : (m : ZMod p) ≠ 1 := fun h1 => hm1 (by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h1, sub_self])
  have c5 : (m : ZMod p) ^ 3 = 1 := by
    linear_combination (-(m : ZMod p) ^ 2) * c2 + ((m : ZMod p) * l + 1) * c1
  have c6 : orderOf (m : ZMod p) = 3 := by
    haveI := Fact.mk Nat.prime_three
    exact orderOf_eq_prime c5 c4
  have c7 : 3 ∣ q := c6 ▸ orderOf_dvd_of_pow_eq_one c3
  have c8 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 c7).symm
  have c9 : 3 ∣ p - 1 := by
    rw [← c6]
    refine ZMod.orderOf_dvd_card_sub_one ?_
    intro h0
    rw [h0, zero_mul] at c1
    exact zero_ne_one c1
  exact ⟨c8, by have := hp.two_le; omega⟩

/-- Part (b), necessity, for `q < p`. -/
theorem small (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hQ : Nat.card (Qt G) = q * p ^ 3)
    (hG : CD G) : q = 2 ∨ q = 3 ∧ p % 3 = 1 := by
  haveI := Fact.mk hp
  haveI := Fact.mk hq
  -- the normal Sylow subgroup
  obtain ⟨N, hNn, hN⟩ : ∃ N : Subgroup (Qt G), N.Normal ∧ Nat.card N = p ^ 3 := by
    obtain ⟨P⟩ : Nonempty (Sylow p (Qt G)) := inferInstance
    have h1 : Nat.card (P : Subgroup (Qt G)) = p ^ 3 := by
      rw [P.card_eq_multiplicity, hQ, Nat.factorization_mul hq.ne_zero (pow_ne_zero _ hp.ne_zero),
        Finsupp.add_apply, hq.factorization, hp.factorization_pow, Finsupp.single_apply,
        if_neg hqp.ne, Finsupp.single_eq_same, zero_add]
    have h2 := (P : Subgroup (Qt G)).card_mul_index
    rw [h1, hQ, mul_comm] at h2
    have h3 := P.card_dvd_index
    rw [Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) h2] at h3
    have h4 := card_sylow_modEq_one p (Qt G)
    have h5 : Nat.card (Sylow p (Qt G)) = 1 := by
      rcases (Nat.dvd_prime hq).1 h3 with h | h
      · exact h
      · rw [h] at h4
        have h6 : p ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_lt.le).1 h4.symm
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) h6
        omega
    haveI : Subsingleton (Sylow p (Qt G)) := (Nat.card_eq_one_iff_unique.1 h5).1
    exact ⟨P, P.normal_of_subsingleton, h1⟩
  -- subgroups of `N` with trivial pairing are small
  have hsmall : ∀ A : Subgroup (Qt G), A ≤ N → (∀ u ∈ A, ∀ v ∈ A, v ∈ K u) → A ≠ ⊥ →
      Nat.card A = p := by
    intro A hA hAA hA1
    obtain ⟨j, hj, hc⟩ := (Nat.dvd_prime_pow hp).1 (hN ▸ card_dvd_of_le hA)
    have h1 := hG A hAA
    rw [hc, hQ, ← pow_mul] at h1
    have h2 : p ^ (j * 2) < p ^ 4 := by
      refine h1.trans_lt ?_
      rw [pow_succ' p 3]
      exact Nat.mul_lt_mul_of_pos_right hqp (pow_pos hp.pos 3)
    have h3 := (Nat.pow_lt_pow_iff_right hp.one_lt).1 h2
    have h4 : j ≠ 0 := by
      rintro rfl
      exact hA1 (Subgroup.card_eq_one.1 (by simpa using hc))
    have h5 : j = 1 := by omega
    rw [hc, h5, pow_one]
  have ho : ∀ u ∈ N, u ≠ 1 → orderOf u = p := by
    intro u hu hu1
    rw [← Nat.card_zpowers]
    refine hsmall _ (zpowers_le.2 hu) (fun a ha b hb => ?_) (by rwa [Ne, zpowers_eq_bot])
    have h1 : a ∈ K u := (zpowers_le.2 (self_mem_K u)) ha
    exact (zpowers_le.2 (mem_K_symm.1 h1)) hb
  have hK : ∀ u ∈ N, u ≠ 1 → Nat.card (N ⊓ K u : Subgroup (Qt G)) = p := by
    intro u hu hu1
    have h1 : N ⊓ K u = zpowers u := by
      refine le_antisymm (fun v hv => ?_) (zpowers_le.2 ⟨hu, self_mem_K u⟩)
      have h2 : ∀ a, u ∈ K a → v ∈ K a → closure {u, v} ≤ K a := fun a h3 h4 => by
        rw [closure_le]
        rintro x (rfl | rfl)
        · exact h3
        · exact h4
      have h3 := h2 u (self_mem_K u) hv.2
      have h4 := h2 v (mem_K_symm.1 hv.2) (self_mem_K v)
      have h5 : u ∈ closure {u, v} := subset_closure (Or.inl rfl)
      have h6 : v ∈ closure {u, v} := subset_closure (Or.inr rfl)
      have h7 : Nat.card (closure {u, v}) = p := by
        refine hsmall _ ?_ (fun a ha b hb =>
          h2 a (mem_K_symm.1 (h3 ha)) (mem_K_symm.1 (h4 ha)) hb) fun h => hu1 ?_
        · rw [closure_le]
          rintro x (rfl | rfl)
          · exact hu
          · exact hv.1
        · rw [h, mem_bot] at h5
          exact h5
      rw [zpowers_eq hp h7 h5 hu1]
      exact h6
    rw [h1, Nat.card_zpowers, ho u hu hu1]
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := Qt G) q
    (by rw [hQ]; exact dvd_mul_right _ _)
  by_cases hab : ∀ s ∈ N, ∀ t ∈ N, ⁅s, t⁆ = 1
  · left
    by_contra hq2
    have hodd := hq.eq_two_or_odd.resolve_left hq2
    refine comm_contra hp hq hqp.ne' hQ hN ho hr fun u hu => ?_
    by_cases hu1 : u = 1
    · rw [hu1]; group
    have h1 := conj_sq hp hN hab hK ho r hu hu1
    have h2 : Commute (r * r) u := by
      change r * r * u = u * (r * r)
      calc r * r * u = r * (r * u * r⁻¹) * r⁻¹ * (r * r) := by group
        _ = u * (r * r) := by rw [h1]
    have h3 : (r * r) ^ (q / 2 + 1) = r := by
      rw [← sq, ← pow_mul, show 2 * (q / 2 + 1) = q + 1 by omega, pow_succ, ← hr,
        pow_orderOf_eq_one, one_mul]
    have h4 := h2.pow_left (q / 2 + 1)
    rw [h3] at h4
    exact mul_inv_eq_iff_eq_mul.2 h4
  · right
    push Not at hab
    obtain ⟨h, hh, k, hk, hhk⟩ := hab
    exact twist hp hq hqp hQ hN hK ho hr hh hk hhk

end CdRatio
