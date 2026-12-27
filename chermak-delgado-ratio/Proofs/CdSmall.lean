import Proofs.CdPlane
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Part (b), necessity, for `q < p`
-/

namespace CdRatio

open Subgroup
open scoped commutatorElement

section General

variable {Q : Type*} [Group Q] {p : ℕ}

theorem zpow_eq_self {x : Q} (h : orderOf x = p) {t : ℤ} (ht : (p : ℤ) ∣ t - 1) : x ^ t = x := by
  have h1 : x ^ (t - 1) = 1 := orderOf_dvd_iff_zpow_eq_one.1 (h ▸ ht)
  rw [zpow_sub_one] at h1
  exact mul_inv_eq_one.1 h1

/-- Iterated conjugation. -/
theorem iter_conj {r z : Q} {m : ℤ} (hz : r * z * r⁻¹ = z ^ m) (n : ℕ) :
    r ^ n * z * (r ^ n)⁻¹ = z ^ (m ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : r ^ (n + 1) * z * (r ^ (n + 1))⁻¹ = r * (r ^ n * z * (r ^ n)⁻¹) * r⁻¹ := by
      rw [pow_succ']; group
    rw [h1, ih, ← conj_zpow, hz, ← zpow_mul, pow_succ']

theorem iter_conj' {r x c : Q} (hc : r * c * r⁻¹ = c) (hx : r * x * r⁻¹ = x * c) (n : ℕ) :
    r ^ n * x * (r ^ n)⁻¹ = x * c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : r ^ (n + 1) * x * (r ^ (n + 1))⁻¹ = r * (r ^ n * x * (r ^ n)⁻¹) * r⁻¹ := by
      rw [pow_succ']; group
    have h2 : r * (x * c ^ n) * r⁻¹ = (r * x * r⁻¹) * (r * c ^ n * r⁻¹) := by group
    rw [h1, ih, h2, ← conj_pow, hc, hx, mul_assoc, pow_succ']

/-- The commutator with `a` as a homomorphism, if commutators are central in `N`. -/
def comHom (N : Subgroup Q) (a : Q) (h : ∀ x ∈ N, ∀ y ∈ N, x * ⁅a, y⁆ = ⁅a, y⁆ * x) : N →* Q where
  toFun x := ⁅a, (x : Q)⁆
  map_one' := commutatorElement_one_right a
  map_mul' x y := by
    have h1 := h x x.2 y y.2
    have h2 : ⁅a, (x : Q) * y⁆ = ⁅a, (x : Q)⁆ * (x * ⁅a, (y : Q)⁆ * (x : Q)⁻¹) := by
      simp only [commutatorElement_def]; group
    change ⁅a, (x : Q) * y⁆ = _
    rw [h2, h1, mul_inv_cancel_right]

end General

variable {G : Type*} [Group G] [Finite G] {p q : ℕ}

theorem br_zpow {x y : Qt G} (h : ⁅x, y⁆ = 1) (k : ℤ) : br x (y ^ k) = br x y ^ k := by
  have h1 : ∀ s ∈ zpowers y, ⁅x, s⁆ = 1 := by
    rintro _ ⟨i, rfl⟩
    exact commutatorElement_eq_one_iff_commute.2
      ((commutatorElement_eq_one_iff_commute.1 h).zpow_right i)
  exact map_zpow (brHom (zpowers y) x h1) ⟨y, mem_zpowers y⟩ k

theorem br_zpow_left {x y : Qt G} (h : ⁅x, y⁆ = 1) (k : ℤ) : br (x ^ k) y = br x y ^ k := by
  have h' : ⁅y, x⁆ = 1 := by rw [← commutatorElement_inv, h, inv_one]
  rw [br_symm y, br_zpow h', br_symm x y, inv_zpow, inv_inv]

/-- An element of order `q` does not commute with the normal subgroup of order `p ^ 3`. -/
theorem comm_contra (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hQ : Nat.card (Qt G) = q * p ^ 3) {N : Subgroup (Qt G)} (hN : Nat.card N = p ^ 3)
    (ho : ∀ u ∈ N, u ≠ 1 → orderOf u = p) {r : Qt G} (hr : orderOf r = q)
    (h : ∀ u ∈ N, r * u * r⁻¹ = u) : False := by
  have hcop : q.Coprime p := (Nat.coprime_primes hq hp).2 hpq.symm
  have h1 : N ≤ K r := by
    intro u hu
    by_cases hu1 : u = 1
    · rw [hu1]; exact one_mem _
    · refine mem_K_of_comm ?_ (by rw [hr, ho u hu hu1]; exact hcop)
      rw [commutatorElement_def, h u hu, mul_inv_cancel]
  have h2 : p ^ 3 ∣ Nat.card (K r) := hN ▸ card_dvd_of_le h1
  have h3 : q ∣ Nat.card (K r) := by
    rw [← hr, ← Nat.card_zpowers]
    exact card_dvd_of_le (zpowers_le.2 (self_mem_K r))
  have h4 := (hcop.pow_right 3).mul_dvd_of_dvd_of_dvd h3 h2
  have h5 : K r = ⊤ := eq_top_of_le_card _ (by rw [hQ]; exact Nat.le_of_dvd Nat.card_pos h4)
  have h6 : r = 1 := eq_one_of_K fun v => by rw [h5]; exact mem_top v
  rw [h6, orderOf_one] at hr
  exact hq.one_lt.ne hr

section Abelian

variable {N : Subgroup (Qt G)}

theorem line (hp : p.Prime)
    (hK : ∀ u ∈ N, u ≠ 1 → Nat.card (N ⊓ K u : Subgroup (Qt G)) = p) {u : Qt G} (hu : u ∈ N)
    (hu1 : u ≠ 1) : N ⊓ K u = zpowers u :=
  (zpowers_eq hp (hK u hu hu1) ⟨hu, self_mem_K u⟩ hu1).symm

/-- The plane through `u` and `v`. -/
theorem exists_plane (hp : p.Prime) (hab : ∀ s ∈ N, ∀ t ∈ N, ⁅s, t⁆ = 1)
    (ho : ∀ u ∈ N, u ≠ 1 → orderOf u = p) {u v : Qt G}
    (hu : u ∈ N) (hu1 : u ≠ 1) (hv : v ∈ N) (huv : v ∉ zpowers u) :
    ∃ U ≤ N, Nat.card U = p ^ 2 ∧ u ∈ U ∧ v ∈ U := by
  have hv1 : v ≠ 1 := by rintro rfl; exact huv (one_mem _)
  have hcu : Nat.card (zpowers u) = p := by rw [Nat.card_zpowers, ho u hu hu1]
  have hcv : Nat.card (zpowers v) = p := by rw [Nat.card_zpowers, ho v hv hv1]
  have hd : Disjoint (zpowers u) (zpowers v) := by
    rw [disjoint_def]
    intro x hx hy
    by_contra hx1
    apply huv
    rw [← zpowers_eq hp hcu hx hx1, zpowers_eq hp hcv hy hx1]
    exact mem_zpowers v
  have hle : ∀ x ∈ zpowers u, x ∈ N := fun x hx => (zpowers_le.2 hu) hx
  have hle' : ∀ x ∈ zpowers v, x ∈ N := fun x hx => (zpowers_le.2 hv) hx
  let f := (zpowers u).subtype.noncommCoprod (zpowers v).subtype fun a b =>
    commutatorElement_eq_one_iff_commute.1 (hab a (hle a a.2) b (hle' b b.2))
  have hf : Function.Injective f := mul_injective_of_disjoint hd
  refine ⟨f.range, ?_, ?_, ⟨(⟨u, mem_zpowers u⟩, 1), ?_⟩, ⟨(1, ⟨v, mem_zpowers v⟩), ?_⟩⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact N.mul_mem (hle a a.2) (hle' b b.2)
  · rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, Nat.card_prod, hcu, hcv, sq]
  · change u * 1 = u
    rw [mul_one]
  · change 1 * v = v
    rw [one_mul]

theorem exists_not_mem (hp : p.Prime) (hN : Nat.card N = p ^ 3) {U : Subgroup (Qt G)} {i : ℕ}
    (hi : i < 3) (hU : Nat.card U = p ^ i) : ∃ w ∈ N, w ∉ U := by
  by_contra h
  push Not at h
  have h1 := card_le_of_le (show N ≤ U from h)
  rw [hN, hU] at h1
  exact absurd ((Nat.pow_le_pow_iff_right hp.one_lt).1 h1) (by omega)

/-- In the abelian case the square of a conjugation is trivial on `N`. -/
theorem conj_sq [N.Normal] (hp : p.Prime) (hN : Nat.card N = p ^ 3)
    (hab : ∀ s ∈ N, ∀ t ∈ N, ⁅s, t⁆ = 1)
    (hK : ∀ u ∈ N, u ≠ 1 → Nat.card (N ⊓ K u : Subgroup (Qt G)) = p)
    (ho : ∀ u ∈ N, u ≠ 1 → orderOf u = p) (r : Qt G) {u : Qt G} (hu : u ∈ N) (hu1 : u ≠ 1) :
    r * (r * u * r⁻¹) * r⁻¹ = u := by
  have hline : ∀ x ∈ N, x ≠ 1 → ∃ a : ℤ, x ^ a = r * x * r⁻¹ := by
    intro x hx hx1
    have hcx : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, ho x hx hx1]
    obtain ⟨v, hv, hxv⟩ := exists_not_mem hp hN (i := 1) (by norm_num) (by rw [hcx, pow_one])
    obtain ⟨U, hUN, hU, hxU, hvU⟩ := exists_plane hp hab ho hx hx1 hv hxv
    obtain ⟨w, hw, hwU⟩ := exists_not_mem hp hN (i := 2) (by norm_num) hU
    obtain ⟨V, hVN, hV, hxV, hwV⟩ := exists_plane hp hab ho hx hx1 hw
      fun h => hwU ((zpowers_le.2 hxU) h)
    have h1 : r * x * r⁻¹ ∈ U := by
      have := mem_cj (r := r) hxU
      rwa [plane_invariant hp hN hab hK hU hUN r] at this
    have h2 : r * x * r⁻¹ ∈ V := by
      have := mem_cj (r := r) hxV
      rwa [plane_invariant hp hN hab hK hV hVN r] at this
    by_contra h3
    have h4 : zpowers x < U ⊓ V := by
      refine lt_of_le_of_ne (zpowers_le.2 ⟨hxU, hxV⟩) fun h => h3 ?_
      have h5 : r * x * r⁻¹ ∈ zpowers x := by rw [h]; exact ⟨h1, h2⟩
      exact h5
    have h5 := card_eq_of_lt hp hcx hU h4 inf_le_left
    have h6 := card_eq_of_lt hp hcx hV h4 inf_le_right
    exact hwU (h5 ▸ h6.symm ▸ hwV)
  have hpair : ∀ x ∈ N, ∀ y ∈ N, x ≠ 1 → y ∉ zpowers x → ∀ a b : ℤ, x ^ a = r * x * r⁻¹ →
      y ^ b = r * y * r⁻¹ → (p : ℤ) ∣ a * b - 1 := by
    intro x hx y hy hx1 hxy a b ha hb
    have hy1 : y ≠ 1 := by rintro rfl; exact hxy (one_mem _)
    have h1 := br_conj r (hab x hx y hy)
    rw [← ha, ← hb, br_zpow (hab _ (N.zpow_mem hx a) y hy), br_zpow_left (hab x hx y hy),
      ← zpow_mul] at h1
    have h2 : br x y ≠ 1 := fun h => hxy (by
      rw [← line hp hK hx hx1]; exact ⟨hy, h⟩)
    have h3 : orderOf (br x y) = p := by
      haveI := Fact.mk hp
      refine orderOf_eq_prime ?_ h2
      have h4 := br_zpow (hab x hx y hy) p
      rw [zpow_natCast, zpow_natCast, ← ho y hy hy1, pow_orderOf_eq_one] at h4
      rw [← ho y hy hy1, ← h4]
      exact (K x).one_mem
    rw [← h3, orderOf_dvd_iff_zpow_eq_one, zpow_sub_one, h1, mul_inv_cancel]
  have hcu : Nat.card (zpowers u) = p := by rw [Nat.card_zpowers, ho u hu hu1]
  obtain ⟨v, hv, huv⟩ := exists_not_mem hp hN (i := 1) (by norm_num) (by rw [hcu, pow_one])
  have hv1 : v ≠ 1 := by rintro rfl; exact huv (one_mem _)
  obtain ⟨U, hUN, hU, huU, hvU⟩ := exists_plane hp hab ho hu hu1 hv huv
  obtain ⟨w, hw, hwU⟩ := exists_not_mem hp hN (i := 2) (by norm_num) hU
  have hw1 : w ≠ 1 := by rintro rfl; exact hwU (one_mem _)
  obtain ⟨a, ha⟩ := hline u hu hu1
  obtain ⟨b, hb⟩ := hline v hv hv1
  obtain ⟨c, hc⟩ := hline w hw hw1
  obtain ⟨k1, h1⟩ := hpair u hu v hv hu1 huv a b ha hb
  obtain ⟨k2, h2⟩ := hpair v hv w hw hv1 (fun h => hwU ((zpowers_le.2 hvU) h)) b c hb hc
  obtain ⟨k3, h3⟩ := hpair u hu w hw hu1 (fun h => hwU ((zpowers_le.2 huU) h)) a c ha hc
  have h4 : (p : ℤ) ∣ a * a - 1 := ⟨-(a * a) * k2 + a * c * k1 + k3, by
    linear_combination (-(a * a)) * h2 + a * c * h1 + h3⟩
  rw [← ha, ← conj_zpow, ← ha, ← zpow_mul]
  exact zpow_eq_self (ho u hu hu1) h4

end Abelian

end CdRatio
