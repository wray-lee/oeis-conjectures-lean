import Proofs.TrPIR
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Exact Independence and Clique Cover Numbers for `Tr(ZMod n)`

Computes `Nat.card (ProjLine (ZMod n)) = dedekindPsi n` for all `n >= 1`, resolves the
open question of Cheraghpour et al. (arXiv:2402.12619v1) by proving
`(commGraph (Tri2 (ZMod n))).indepNum = cliqueCoverNum (commGraph (Tri2 (ZMod n))) = dedekindPsi n`
for all `n >= 2`, and refutes both their conjecture and Corollary 2.9.
-/

namespace TriCommGraph

/-- The Dedekind psi function `psi(n) = prod_{p | n} p^(v_p(n) - 1) * (p + 1)`. -/
def dedekindPsi (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1)

theorem dedekindPsi_one : dedekindPsi 1 = 1 := by
  simp [dedekindPsi]

theorem dedekindPsi_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    dedekindPsi (p ^ k) = p ^ (k - 1) * (p + 1) := by
  unfold dedekindPsi
  rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton,
    Nat.factorization_pow_self hp]

theorem dedekindPsi_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    dedekindPsi (a * b) = dedekindPsi a * dedekindPsi b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa using hab
    subst hb; simp [dedekindPsi]
  by_cases hb : b = 0
  · subst hb
    have ha1 : a = 1 := by simpa using hab
    subst ha1; simp [dedekindPsi]
  unfold dedekindPsi
  rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hnot : ¬ p ∣ b := by
      intro hpb
      have h1 : p ∣ a.gcd b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpb
      rw [hab.gcd_eq_one] at h1
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1
    rw [Nat.factorization_mul_apply_of_coprime hab,
      Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have hnot : ¬ p ∣ a := by
      intro hpa
      have h1 : p ∣ a.gcd b := Nat.dvd_gcd hpa (Nat.dvd_of_mem_primeFactors hp)
      rw [hab.gcd_eq_one] at h1
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1
    rw [Nat.factorization_mul_apply_of_coprime hab,
      Nat.factorization_eq_zero_of_not_dvd hnot, zero_add]

/-- Natural-number Euler product `psi(n) * prod_{p | n} p = n * prod_{p | n} (p + 1)`. -/
theorem dedekindPsi_mul_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    dedekindPsi n * ∏ p ∈ n.primeFactors, p = n * ∏ p ∈ n.primeFactors, (p + 1) := by
  have h1 : dedekindPsi n * ∏ p ∈ n.primeFactors, p =
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p * (p + 1)) := by
    unfold dedekindPsi
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpos : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hpow : p ^ (n.factorization p - 1) * p = p ^ n.factorization p := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    calc p ^ (n.factorization p - 1) * (p + 1) * p
        = (p ^ (n.factorization p - 1) * p) * (p + 1) := by ring
      _ = p ^ n.factorization p * (p + 1) := by rw [hpow]
  rw [h1, Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]

/-- Rational product formula `psi(n) = n * prod_{p | n} (1 + 1 / p)`. -/
theorem dedekindPsi_rat_eq {n : ℕ} (hn : n ≠ 0) :
    (dedekindPsi n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / p) := by
  have hprod_ne : (∏ p ∈ n.primeFactors, (p : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
  apply mul_right_cancel₀ hprod_ne
  have hnat : ((dedekindPsi n * ∏ p ∈ n.primeFactors, p : ℕ) : ℚ) =
      ((n * ∏ p ∈ n.primeFactors, (p + 1) : ℕ) : ℚ) :=
    congrArg Nat.cast (dedekindPsi_mul_prod_primeFactors hn)
  push_cast at hnat
  rw [hnat, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
  rw [add_mul, one_mul, div_mul_cancel₀ _ hp0]

/-- For all `n >= 2`, `psi(n) * phi(n) < n^2`. -/
theorem dedekindPsi_mul_totient_lt_sq {n : ℕ} (hn : 2 ≤ n) :
    dedekindPsi n * n.totient < n * n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p k hp hk =>
    rw [dedekindPsi_prime_pow hp hk, Nat.totient_prime_pow hp hk]
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : (p + 1) * (p - 1) < p * p := by
      zify [Nat.one_le_of_lt hp.one_lt]
      nlinarith
    have hpos : 0 < p ^ (k - 1) * p ^ (k - 1) := by positivity
    have hpow : p ^ (k - 1) * p = p ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    calc p ^ (k - 1) * (p + 1) * (p ^ (k - 1) * (p - 1))
        = (p ^ (k - 1) * p ^ (k - 1)) * ((p + 1) * (p - 1)) := by ring
      _ < (p ^ (k - 1) * p ^ (k - 1)) * (p * p) := Nat.mul_lt_mul_of_pos_left h1 hpos
      _ = (p ^ (k - 1) * p) * (p ^ (k - 1) * p) := by ring
      _ = p ^ k * p ^ k := by rw [hpow]
  | coprime a b ha hb hab iha ihb =>
    rw [dedekindPsi_mul_of_coprime hab, Nat.totient_mul hab]
    have hia := iha (by omega)
    have hib := ihb (by omega)
    calc dedekindPsi a * dedekindPsi b * (a.totient * b.totient)
        = (dedekindPsi a * a.totient) * (dedekindPsi b * b.totient) := by ring
      _ < (a * a) * (b * b) := Nat.mul_lt_mul_of_lt_of_lt hia hib
      _ = a * b * (a * b) := by ring

/-- Functoriality of `ProjLine` under ring isomorphisms. -/
def projLineEquivOfRingEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    ProjLine R ≃ ProjLine S where
  toFun := Quotient.lift
    (fun p => Quotient.mk (projSetoid S) ⟨(e p.1.1, e p.1.2), by
      have h1 : (1 : R) ∈ Ideal.span ({p.1.1, p.1.2} : Set R) := by
        rw [p.2]; exact Submodule.mem_top
      rw [Ideal.mem_span_pair] at h1
      obtain ⟨a, b, hab⟩ := h1
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
      refine ⟨e a, e b, ?_⟩
      rw [← map_mul, ← map_mul, ← map_add, hab, map_one]⟩)
    (by
      rintro p q ⟨u, hux, huy⟩
      apply Quotient.sound
      refine ⟨Units.map e.toMonoidHom u, ?_, ?_⟩
      · change e q.1.1 = e u * e p.1.1; rw [hux, map_mul]
      · change e q.1.2 = e u * e p.1.2; rw [huy, map_mul])
  invFun := Quotient.lift
    (fun p => Quotient.mk (projSetoid R) ⟨(e.symm p.1.1, e.symm p.1.2), by
      have h1 : (1 : S) ∈ Ideal.span ({p.1.1, p.1.2} : Set S) := by
        rw [p.2]; exact Submodule.mem_top
      rw [Ideal.mem_span_pair] at h1
      obtain ⟨a, b, hab⟩ := h1
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
      refine ⟨e.symm a, e.symm b, ?_⟩
      rw [← map_mul, ← map_mul, ← map_add, hab, map_one]⟩)
    (by
      rintro p q ⟨u, hux, huy⟩
      apply Quotient.sound
      refine ⟨Units.map e.symm.toMonoidHom u, ?_, ?_⟩
      · change e.symm q.1.1 = e.symm u * e.symm p.1.1; rw [hux, map_mul]
      · change e.symm q.1.2 = e.symm u * e.symm p.1.2; rw [huy, map_mul])
  left_inv := fun q => Quotient.inductionOn q fun p => by
    apply Quotient.sound
    exact ⟨1, by simp, by simp⟩
  right_inv := fun q => Quotient.inductionOn q fun p => by
    apply Quotient.sound
    exact ⟨1, by simp, by simp⟩

/-- Product decomposition `ProjLine (R × S) ≃ ProjLine R × ProjLine S`. -/
def projLineProdEquiv (R S : Type*) [CommRing R] [CommRing S] :
    ProjLine (R × S) ≃ ProjLine R × ProjLine S where
  toFun := Quotient.lift
    (fun p =>
      (Quotient.mk (projSetoid R) ⟨(p.1.1.1, p.1.2.1), by
        have h1 : (1 : R × S) ∈ Ideal.span ({p.1.1, p.1.2} : Set (R × S)) := by
          rw [p.2]; exact Submodule.mem_top
        rw [Ideal.mem_span_pair] at h1
        obtain ⟨a, b, hab⟩ := h1
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
        exact ⟨a.1, b.1, congrArg Prod.fst hab⟩⟩,
       Quotient.mk (projSetoid S) ⟨(p.1.1.2, p.1.2.2), by
        have h1 : (1 : R × S) ∈ Ideal.span ({p.1.1, p.1.2} : Set (R × S)) := by
          rw [p.2]; exact Submodule.mem_top
        rw [Ideal.mem_span_pair] at h1
        obtain ⟨a, b, hab⟩ := h1
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
        exact ⟨a.2, b.2, congrArg Prod.snd hab⟩⟩))
    (by
      rintro p q ⟨u, hux, huy⟩
      refine Prod.ext (Quotient.sound ?_) (Quotient.sound ?_)
      · refine ⟨Units.map (MonoidHom.fst R S) u, ?_, ?_⟩
        · exact congrArg Prod.fst hux
        · exact congrArg Prod.fst huy
      · refine ⟨Units.map (MonoidHom.snd R S) u, ?_, ?_⟩
        · exact congrArg Prod.snd hux
        · exact congrArg Prod.snd huy)
  invFun := fun pq => Quotient.liftOn₂ pq.1 pq.2
    (fun p q => Quotient.mk (projSetoid (R × S)) ⟨((p.1.1, q.1.1), (p.1.2, q.1.2)), by
      have hp1 : (1 : R) ∈ Ideal.span ({p.1.1, p.1.2} : Set R) := by
        rw [p.2]; exact Submodule.mem_top
      have hq1 : (1 : S) ∈ Ideal.span ({q.1.1, q.1.2} : Set S) := by
        rw [q.2]; exact Submodule.mem_top
      rw [Ideal.mem_span_pair] at hp1 hq1
      obtain ⟨a₁, b₁, h₁⟩ := hp1
      obtain ⟨a₂, b₂, h₂⟩ := hq1
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
      exact ⟨(a₁, a₂), (b₁, b₂), Prod.ext h₁ h₂⟩⟩)
    (by
      rintro p₁ q₁ p₂ q₂ ⟨u, hux, huy⟩ ⟨v, hvx, hvy⟩
      apply Quotient.sound
      refine ⟨MulEquiv.prodUnits.symm (u, v), ?_, ?_⟩
      · exact Prod.ext hux hvx
      · exact Prod.ext huy hvy)
  left_inv := fun q => Quotient.inductionOn q fun p => by
    apply Quotient.sound
    exact ⟨1, by simp, by simp⟩
  right_inv := fun ⟨q₁, q₂⟩ => Quotient.inductionOn₂ q₁ q₂ fun p₁ p₂ => by
    refine Prod.ext (Quotient.sound ⟨1, by simp, by simp⟩)
      (Quotient.sound ⟨1, by simp, by simp⟩)

/-- In `ZMod (p^k)` (`p` prime, `k > 0`), a pair is unimodular iff one entry is a unit. -/
theorem unimodular_zmod_prime_pow_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (x y : ZMod (p ^ k)) :
    Ideal.span ({x, y} : Set (ZMod (p ^ k))) = ⊤ ↔ IsUnit x ∨ IsUnit y := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨hnx, hny⟩ := hnot
    have hpx : p ∣ x.val := by
      rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime,
        Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd] at hnx
      exact not_not.mp hnx
    have hpy : p ∣ y.val := by
      rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime,
        Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd] at hny
      exact not_not.mp hny
    let f : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
    have hfx : f x = 0 := by
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hpx
    have hfy : f y = 0 := by
      rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hpy
    have h1 : (1 : ZMod (p ^ k)) ∈ Ideal.span ({x, y} : Set (ZMod (p ^ k))) := by
      rw [h]; exact Submodule.mem_top
    rw [Ideal.mem_span_pair] at h1
    obtain ⟨a, b, hab⟩ := h1
    have h01 : (0 : ZMod p) = 1 := by
      calc (0 : ZMod p) = f a * f x + f b * f y := by simp [hfx, hfy]
        _ = f (a * x + b * y) := by rw [map_add, map_mul, map_mul]
        _ = f 1 := by rw [hab]
        _ = 1 := map_one f
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
    exact zero_ne_one h01
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
      exact ⟨u⁻¹, 0, by simp⟩
    · rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
      exact ⟨0, u⁻¹, by simp⟩

/-- Cardinality of `ProjLine (ZMod (p^k))` equals `p^(k-1) * (p + 1)`. -/
theorem card_projLine_zmod_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Nat.card (ProjLine (ZMod (p ^ k))) = p ^ (k - 1) * (p + 1) := by
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let R := ZMod (p ^ k)
  let NonUnit := { z : R // ¬ IsUnit z }
  let toF : ProjLine R → R ⊕ NonUnit := Quotient.lift
    (fun q =>
      if hx : IsUnit q.1.1 then Sum.inl (↑hx.unit⁻¹ * q.1.2)
      else
        have hy : IsUnit q.1.2 :=
          ((unimodular_zmod_prime_pow_iff hp hk q.1.1 q.1.2).mp q.2).resolve_left hx
        Sum.inr ⟨↑hy.unit⁻¹ * q.1.1, fun h => hx (by
          have hmul : q.1.1 = hy.unit * (↑hy.unit⁻¹ * q.1.1) := by
            rw [← mul_assoc, Units.mul_inv, one_mul]
          rw [hmul]; exact hy.unit.isUnit.mul h)⟩)
    (by
      rintro q₁ q₂ ⟨u, hux, huy⟩
      by_cases hx₁ : IsUnit q₁.1.1
      · have hx₂ : IsUnit q₂.1.1 := by rw [hux]; exact u.isUnit.mul hx₁
        simp only [hx₁, hx₂, ↓reduceDIte, Sum.inl.injEq]
        apply hx₁.unit.isUnit.mul_left_cancel
        apply u.isUnit.mul_left_cancel
        have h1 : (u : R) * (hx₁.unit : R) = hx₂.unit := by
          rw [IsUnit.unit_spec, IsUnit.unit_spec, hux]
        calc (u : R) * ((hx₁.unit : R) * (↑hx₁.unit⁻¹ * q₁.1.2))
            = (u : R) * (((hx₁.unit : R) * ↑hx₁.unit⁻¹) * q₁.1.2) := by ring
          _ = (u : R) * q₁.1.2 := by rw [Units.mul_inv, one_mul]
          _ = q₂.1.2 := huy.symm
          _ = (hx₂.unit : R) * (↑hx₂.unit⁻¹ * q₂.1.2) := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
          _ = (u : R) * ((hx₁.unit : R) * (↑hx₂.unit⁻¹ * q₂.1.2)) := by
              rw [← h1, mul_assoc]
      · have hx₂ : ¬ IsUnit q₂.1.1 := by
          intro h; apply hx₁
          have : q₁.1.1 = ↑u⁻¹ * q₂.1.1 := by rw [hux, ← mul_assoc, Units.inv_mul, one_mul]
          rw [this]; exact u⁻¹.isUnit.mul h
        simp only [hx₁, hx₂, ↓reduceDIte, Sum.inr.injEq]
        apply Subtype.ext
        have hy₁ : IsUnit q₁.1.2 :=
          ((unimodular_zmod_prime_pow_iff hp hk _ _).mp q₁.2).resolve_left hx₁
        have hy₂ : IsUnit q₂.1.2 :=
          ((unimodular_zmod_prime_pow_iff hp hk _ _).mp q₂.2).resolve_left hx₂
        apply hy₁.unit.isUnit.mul_left_cancel
        apply u.isUnit.mul_left_cancel
        have h1 : (u : R) * (hy₁.unit : R) = hy₂.unit := by
          rw [IsUnit.unit_spec, IsUnit.unit_spec, huy]
        calc (u : R) * ((hy₁.unit : R) * (↑hy₁.unit⁻¹ * q₁.1.1))
            = (u : R) * (((hy₁.unit : R) * ↑hy₁.unit⁻¹) * q₁.1.1) := by ring
          _ = (u : R) * q₁.1.1 := by rw [Units.mul_inv, one_mul]
          _ = q₂.1.1 := hux.symm
          _ = (hy₂.unit : R) * (↑hy₂.unit⁻¹ * q₂.1.1) := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
          _ = (u : R) * ((hy₁.unit : R) * (↑hy₂.unit⁻¹ * q₂.1.1)) := by
              rw [← h1, mul_assoc])
  let invF : R ⊕ NonUnit → ProjLine R := Sum.elim
    (fun t => Quotient.mk (projSetoid R) ⟨(1, t),
      (unimodular_zmod_prime_pow_iff hp hk 1 t).mpr (Or.inl isUnit_one)⟩)
    (fun s => Quotient.mk (projSetoid R) ⟨(s.1, 1),
      (unimodular_zmod_prime_pow_iff hp hk s.1 1).mpr (Or.inr isUnit_one)⟩)
  let e1 : ProjLine R ≃ R ⊕ NonUnit := {
    toFun := toF
    invFun := invF
    left_inv := fun q => Quotient.inductionOn q fun q => by
      by_cases hx : IsUnit q.1.1
      · have hto : toF (Quotient.mk (projSetoid R) q) = Sum.inl (↑hx.unit⁻¹ * q.1.2) := by
          simp only [toF, Quotient.lift_mk, hx, ↓reduceDIte]
        rw [hto]
        apply Quotient.sound
        refine ⟨hx.unit, ?_, ?_⟩
        · change q.1.1 = ↑hx.unit * 1; simp
        · change q.1.2 = ↑hx.unit * (↑hx.unit⁻¹ * q.1.2)
          rw [← mul_assoc, Units.mul_inv, one_mul]
      · have hy : IsUnit q.1.2 :=
          ((unimodular_zmod_prime_pow_iff hp hk _ _).mp q.2).resolve_left hx
        have hto : toF (Quotient.mk (projSetoid R) q) = Sum.inr ⟨↑hy.unit⁻¹ * q.1.1, by
            intro h; apply hx
            have hmul : q.1.1 = hy.unit * (↑hy.unit⁻¹ * q.1.1) := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
            rw [hmul]; exact hy.unit.isUnit.mul h⟩ := by
          simp only [toF, Quotient.lift_mk, hx, ↓reduceDIte]
        rw [hto]
        apply Quotient.sound
        refine ⟨hy.unit, ?_, ?_⟩
        · change q.1.1 = ↑hy.unit * (↑hy.unit⁻¹ * q.1.1)
          rw [← mul_assoc, Units.mul_inv, one_mul]
        · change q.1.2 = ↑hy.unit * 1; simp
    right_inv := fun x => by
      rcases x with t | ⟨s, hs⟩
      · simp [toF, invF, isUnit_one]
      · simp [toF, invF, hs]
  }
  have hpow : p * p ^ (k - 1) = p ^ k := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  let e2 : NonUnit ≃ Fin (p ^ (k - 1)) := {
    toFun := fun s => ⟨s.1.val / p, by
      have hlt : s.1.val < p * p ^ (k - 1) := by rw [hpow]; exact ZMod.val_lt s.1
      exact Nat.div_lt_of_lt_mul hlt⟩
    invFun := fun i => ⟨((p * i.1 : ℕ) : R), by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk, Nat.coprime_comm,
        hp.coprime_iff_not_dvd, not_not]
      exact dvd_mul_right p i.1⟩
    left_inv := fun s => by
      apply Subtype.ext
      have hdvd : p ∣ s.1.val := by
        have hs := s.2
        rw [← ZMod.natCast_zmod_val s.1, ZMod.isUnit_iff_coprime,
          Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd] at hs
        exact not_not.mp hs
      change ((p * (s.1.val / p) : ℕ) : R) = s.1
      rw [Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
    right_inv := fun i => by
      apply Fin.ext
      change ((p * i.1 : ℕ) : R).val / p = i.1
      have hlt : p * i.1 < p ^ k := by
        rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left i.2 hp.pos
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ hp.pos]
  }
  have hcard : Nat.card (ProjLine R) = Nat.card R + Nat.card (Fin (p ^ (k - 1))) := by
    rw [Nat.card_congr e1, Nat.card_sum, Nat.card_congr e2]
  rw [hcard, Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  calc p ^ k + p ^ (k - 1) = p ^ (k - 1) * p + p ^ (k - 1) * 1 := by rw [← hpow]; ring
    _ = p ^ (k - 1) * (p + 1) := by ring

/-- For all `n >= 1`, `Nat.card (ProjLine (ZMod n)) = dedekindPsi n`. -/
theorem card_projLine_zmod {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (ProjLine (ZMod n)) = dedekindPsi n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    rw [dedekindPsi_one]
    have : Unique (ProjLine (ZMod 1)) := {
      default := Quotient.mk (projSetoid (ZMod 1)) ⟨(0, 0), Subsingleton.elim _ _⟩
      uniq := fun q => Quotient.inductionOn q fun p => by
        apply Quotient.sound
        exact ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    }
    exact Nat.card_unique
  | prime_pow p k hp hk =>
    rw [dedekindPsi_prime_pow hp hk]
    exact card_projLine_zmod_prime_pow hp hk
  | coprime a b ha hb hab iha ihb =>
    rw [dedekindPsi_mul_of_coprime hab, ← iha (by omega), ← ihb (by omega)]
    let e := (projLineEquivOfRingEquiv (ZMod.chineseRemainder hab)).trans
      (projLineProdEquiv (ZMod a) (ZMod b))
    rw [Nat.card_congr e, Nat.card_prod]

/-- Every `ZMod n` is a principal ideal ring. -/
instance zmod_isPrincipalIdealRing (n : ℕ) : IsPrincipalIdealRing (ZMod n) :=
  IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective

/-- Exact independence number of `Gamma(Tr(ZMod n))` for all `n >= 2`. -/
theorem indepNum_commGraph_tri2_zmod {n : ℕ} (hn : 2 ≤ n) :
    (commGraph (Tri2 (ZMod n))).indepNum = dedekindPsi n := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have h := (isPrincipalIdealRing_tfae (ZMod n)).out 1 4
  rw [h.mp (zmod_isPrincipalIdealRing n), card_projLine_zmod (by omega)]

/-- Exact clique cover number of `Gamma(Tr(ZMod n))` for all `n >= 2`. -/
theorem cliqueCoverNum_commGraph_tri2_zmod {n : ℕ} (hn : 2 ≤ n) :
    cliqueCoverNum (commGraph (Tri2 (ZMod n))) = dedekindPsi n := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have h := (isPrincipalIdealRing_tfae (ZMod n)).out 1 3
  rw [h.mp (zmod_isPrincipalIdealRing n), card_projLine_zmod (by omega)]

/-- Refutation of Cheraghpour et al.'s guess `n * phi(n) * (2n - phi(n))` for every `n >= 2`. -/
theorem indepNum_commGraph_tri2_zmod_lt_guess {n : ℕ} (hn : 2 ≤ n) :
    (commGraph (Tri2 (ZMod n))).indepNum < n * n.totient * (2 * n - n.totient) := by
  rw [indepNum_commGraph_tri2_zmod hn]
  have hphi_pos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
  have hphi_lt : n.totient < n := Nat.totient_lt n (by omega)
  have hpsi_lt : dedekindPsi n * n.totient < n * n := dedekindPsi_mul_totient_lt_sq hn
  have h1 : dedekindPsi n ≤ dedekindPsi n * n.totient := Nat.le_mul_of_pos_right _ hphi_pos
  have h2 : n * n ≤ n * n.totient * n := by
    calc n * n = n * 1 * n := by ring
      _ ≤ n * n.totient * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left n hphi_pos)
  have h3 : n * n.totient * n < n * n.totient * (2 * n - n.totient) := by
    apply Nat.mul_lt_mul_of_pos_left (by omega)
    exact Nat.mul_pos (by omega) hphi_pos
  omega

/-- Refutation of Corollary 2.9 of Cheraghpour et al. for every prime power `p^k` (`k >= 2`). -/
theorem indepNum_commGraph_tri2_zmod_prime_pow_lt_cor29 {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    (commGraph (Tri2 (ZMod (p ^ k)))).indepNum < p ^ k * (p ^ (2 * k) - p ^ (2 * k - 2)) := by
  have hpk : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  rw [indepNum_commGraph_tri2_zmod hpk, dedekindPsi_prime_pow hp (by omega)]
  have hp2 : 2 ≤ p := hp.two_le
  have hpow1 : p ^ (k - 1) * p = p ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpow2 : p ^ (2 * k - 2) * (p * p) = p ^ (2 * k) := by
    rw [← pow_two, ← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
  have hsub : p ^ (2 * k) - p ^ (2 * k - 2) = p ^ (2 * k - 2) * (p * p - 1) := by
    rw [← hpow2, Nat.mul_sub_left_distrib, mul_one]
  rw [hsub]
  have h4 : 4 ≤ p * p := by nlinarith
  have h3 : 3 ≤ p * p - 1 := by omega
  have hle_pk : p ^ k ≤ p ^ (2 * k - 2) := Nat.pow_le_pow_right hp.pos (by omega)
  have hlhs : p ^ (k - 1) * (p + 1) < 2 * p ^ k := by
    have hlt : p + 1 < 2 * p := by omega
    calc p ^ (k - 1) * (p + 1) < p ^ (k - 1) * (2 * p) :=
          Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos _)
      _ = 2 * (p ^ (k - 1) * p) := by ring
      _ = 2 * p ^ k := by rw [hpow1]
  have hrhs : 3 * p ^ k ≤ p ^ k * (p ^ (2 * k - 2) * (p * p - 1)) := by
    calc 3 * p ^ k = p ^ k * (1 * 3) := by ring
      _ ≤ p ^ k * (p ^ (2 * k - 2) * (p * p - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_trans (by omega) hle_pk) h3)
  omega

end TriCommGraph
