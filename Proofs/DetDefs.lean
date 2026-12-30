import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Zero-Divisor Graphs, Determining Number, and Boolean Ring Automorphisms

Defines the Anderson-Livingston zero-divisor graph `zeroDivGraph R` of a commutative ring `R`,
determining sets (`IsDeterminingSet`) and the determining number (`detNum : ℕ∞`), and proves
that for every Boolean ring `R`, graph automorphisms of `zeroDivGraph R` correspond bijectively
(respecting composition) to ring automorphisms of `R`.
-/

namespace ZeroDivDet

/-- The type of nonzero zero-divisors of a commutative ring `R`. -/
abbrev ZeroDiv (R : Type*) [CommRing R] : Type _ :=
  { x : R // x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x * y = 0 }

/-- The Anderson-Livingston zero-divisor graph `Gamma(R)` on nonzero zero-divisors of `R`. -/
def zeroDivGraph (R : Type*) [CommRing R] : SimpleGraph (ZeroDiv R) where
  Adj u v := u ≠ v ∧ u.1 * v.1 = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [mul_comm, h.2]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A subset `S` of vertices of `G` is a determining set (fixing set) if every graph
automorphism fixing `S` pointwise is the identity. -/
def IsDeterminingSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ φ : G ≃g G, (∀ v ∈ S, φ v = v) → ∀ v : V, φ v = v

/-- Equivalence between the two-automorphism and stabilizer-triviality definitions of
determining sets (Boutin 2006 / Gibbons-Laison 2009). -/
theorem isDeterminingSet_iff_eq_of_eqOn {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsDeterminingSet G S ↔
      ∀ φ₁ φ₂ : G ≃g G, (∀ v ∈ S, φ₁ v = φ₂ v) → ∀ v : V, φ₁ v = φ₂ v := by
  constructor
  · intro hS φ₁ φ₂ hEq v
    have hfix : ∀ u ∈ S, (φ₁.trans φ₂.symm) u = u := by
      intro u hu
      change φ₂.symm (φ₁ u) = u
      rw [hEq u hu, φ₂.symm_apply_apply]
    have hv : (φ₁.trans φ₂.symm) v = v := hS (φ₁.trans φ₂.symm) hfix v
    exact φ₂.symm.injective (hv.trans (φ₂.symm_apply_apply v).symm)
  · intro h φ hfix v
    exact h φ SimpleGraph.Iso.refl hfix v

/-- The determining number `Det(G) ∈ ℕ∞`, the infimum of `S.encard` over determining sets `S`. -/
noncomputable def detNum {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ S : Set V, IsDeterminingSet G S ∧ S.encard = n }

theorem detNum_le_of_isDeterminingSet {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsDeterminingSet G S) : detNum G ≤ S.encard :=
  sInf_le ⟨S, hS, rfl⟩

theorem le_detNum_iff {V : Type*} {G : SimpleGraph V} {n : ℕ∞} :
    n ≤ detNum G ↔ ∀ S : Set V, IsDeterminingSet G S → n ≤ S.encard := by
  simp only [detNum, le_sInf_iff, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  constructor
  · intro h S hS; exact h S.encard S hS rfl
  · intro h m S hS hm; rw [← hm]; exact h S hS

theorem detNum_eq_zero_of_trivial_aut {V : Type*} {G : SimpleGraph V}
    (h : ∀ φ : G ≃g G, ∀ v : V, φ v = v) : detNum G = 0 := by
  apply le_antisymm _ zero_le
  have hempty : IsDeterminingSet G ∅ := fun φ _ v => h φ v
  simpa using detNum_le_of_isDeterminingSet hempty

section BooleanRingAut
variable {R : Type*} [BooleanRing R]

lemma bool_mem_zeroDiv_iff (x : R) :
    (x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x * y = 0) ↔ x ≠ 0 ∧ x ≠ 1 := by
  constructor
  · rintro ⟨hx0, y, hy0, hxy⟩
    refine ⟨hx0, fun hx1 => hy0 ?_⟩
    simpa [hx1] using hxy
  · rintro ⟨hx0, hx1⟩
    refine ⟨hx0, 1 + x, ?_, BooleanRing.mul_one_add_self x⟩
    intro h1x
    apply hx1
    calc x = 0 + x := (zero_add x).symm
      _ = (1 + 1) + x := by rw [BooleanRing.add_self]
      _ = 1 + (1 + x) := by rw [add_assoc]
      _ = 1 + 0 := by rw [h1x]
      _ = 1 := add_zero 1

lemma bool_adj_iff (u v : ZeroDiv R) :
    (zeroDivGraph R).Adj u v ↔ u.1 * v.1 = 0 := by
  constructor
  · exact fun h => h.2
  · intro hmul
    refine ⟨fun heq => u.2.1 ?_, hmul⟩
    rw [← heq] at hmul
    rwa [BooleanRing.mul_self] at hmul

lemma bool_mul_eq_self_iff_adj (u v : ZeroDiv R) :
    u.1 * v.1 = u.1 ↔ ∀ w : ZeroDiv R, (zeroDivGraph R).Adj v w → (zeroDivGraph R).Adj u w := by
  simp only [bool_adj_iff]
  constructor
  · intro huv w hvw
    rw [← huv, mul_assoc, hvw, mul_zero]
  · intro h
    have hv : v.1 ≠ 0 ∧ v.1 ≠ 1 := (bool_mem_zeroDiv_iff v.1).mp v.2
    have h1v_mem : (1 + v.1) ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ (1 + v.1) * y = 0 := by
      rw [bool_mem_zeroDiv_iff]
      refine ⟨?_, ?_⟩
      · intro h1v; apply hv.2
        calc v.1 = 1 + (1 + v.1) := by rw [← add_assoc, BooleanRing.add_self, zero_add]
          _ = 1 := by rw [h1v, add_zero]
      · intro h1v; apply hv.1
        calc v.1 = 1 + (1 + v.1) := by rw [← add_assoc, BooleanRing.add_self, zero_add]
          _ = 0 := by rw [h1v, BooleanRing.add_self]
    have hu1v : u.1 * (1 + v.1) = 0 := h ⟨1 + v.1, h1v_mem⟩ (BooleanRing.mul_one_add_self v.1)
    calc u.1 * v.1 = u.1 + u.1 * (1 + v.1) := by
          rw [mul_add, mul_one, ← add_assoc, BooleanRing.add_self, zero_add]
      _ = u.1 := by rw [hu1v, add_zero]

private noncomputable def extendAut (φ : zeroDivGraph R ≃g zeroDivGraph R) (x : R) : R :=
  open Classical in
  if hx : x ≠ 0 ∧ x ≠ 1 then (φ ⟨x, (bool_mem_zeroDiv_iff x).mpr hx⟩).1 else x

private lemma extendAut_of_mem (φ : zeroDivGraph R ≃g zeroDivGraph R) {x : R}
    (hx : x ≠ 0 ∧ x ≠ 1) :
    extendAut φ x = (φ ⟨x, (bool_mem_zeroDiv_iff x).mpr hx⟩).1 := by
  classical
  unfold extendAut
  split_ifs
  rfl

private lemma extendAut_of_not_mem (φ : zeroDivGraph R ≃g zeroDivGraph R) {x : R}
    (hx : ¬ (x ≠ 0 ∧ x ≠ 1)) : extendAut φ x = x := by
  classical
  unfold extendAut
  split_ifs
  rfl

/-- Extend a graph automorphism of `zeroDivGraph R` to a ring automorphism of `R`. -/
noncomputable def ringEquivOfZeroDivAut (φ : zeroDivGraph R ≃g zeroDivGraph R) : R ≃+* R := by
  classical
  have hto_mem : ∀ x, x ≠ 0 ∧ x ≠ 1 → extendAut φ x ≠ 0 ∧ extendAut φ x ≠ 1 := fun x hx => by
    rw [extendAut_of_mem φ hx]
    exact (bool_mem_zeroDiv_iff _).mp (φ ⟨x, (bool_mem_zeroDiv_iff x).mpr hx⟩).2
  have hinv_mem : ∀ x, x ≠ 0 ∧ x ≠ 1 → extendAut φ.symm x ≠ 0 ∧ extendAut φ.symm x ≠ 1 :=
    fun x hx => by
      rw [extendAut_of_mem φ.symm hx]
      exact (bool_mem_zeroDiv_iff _).mp (φ.symm ⟨x, (bool_mem_zeroDiv_iff x).mpr hx⟩).2
  have hzero : extendAut φ 0 = 0 := extendAut_of_not_mem φ (fun h => h.1 rfl)
  have hone : extendAut φ 1 = 1 := extendAut_of_not_mem φ (fun h => h.2 rfl)
  have hleft : Function.LeftInverse (extendAut φ.symm) (extendAut φ) := by
    intro x
    by_cases hx : x ≠ 0 ∧ x ≠ 1
    · have htx := hto_mem x hx
      rw [extendAut_of_mem φ.symm htx]
      have hsub : (⟨extendAut φ x, (bool_mem_zeroDiv_iff (extendAut φ x)).mpr htx⟩ : ZeroDiv R) =
          φ ⟨x, (bool_mem_zeroDiv_iff x).mpr hx⟩ := Subtype.ext (extendAut_of_mem φ hx)
      rw [hsub, φ.symm_apply_apply]
    · rw [extendAut_of_not_mem φ hx, extendAut_of_not_mem φ.symm hx]
  have hright : Function.RightInverse (extendAut φ.symm) (extendAut φ) := by
    intro x
    by_cases hx : x ≠ 0 ∧ x ≠ 1
    · have hix := hinv_mem x hx
      rw [extendAut_of_mem φ hix]
      have hsub :
          (⟨extendAut φ.symm x, (bool_mem_zeroDiv_iff (extendAut φ.symm x)).mpr hix⟩ : ZeroDiv R) =
          φ.symm ⟨x, (bool_mem_zeroDiv_iff x).mpr hx⟩ := Subtype.ext (extendAut_of_mem φ.symm hx)
      rw [hsub, φ.apply_symm_apply]
    · rw [extendAut_of_not_mem φ.symm hx, extendAut_of_not_mem φ hx]
  have hle : ∀ x y : R, x * y = x ↔ extendAut φ x * extendAut φ y = extendAut φ x := by
    intro x y
    by_cases hx : x ≠ 0 ∧ x ≠ 1
    · by_cases hy : y ≠ 0 ∧ y ≠ 1
      · rw [extendAut_of_mem φ hx, extendAut_of_mem φ hy]
        let ux : ZeroDiv R := ⟨x, (bool_mem_zeroDiv_iff x).mpr hx⟩
        let uy : ZeroDiv R := ⟨y, (bool_mem_zeroDiv_iff y).mpr hy⟩
        change ux.1 * uy.1 = ux.1 ↔ (φ ux).1 * (φ uy).1 = (φ ux).1
        rw [bool_mul_eq_self_iff_adj ux uy, bool_mul_eq_self_iff_adj (φ ux) (φ uy)]
        constructor
        · intro h w hvw
          have h1 : (zeroDivGraph R).Adj uy (φ.symm w) := by
            rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hvw
          have h2 := h (φ.symm w) h1
          rw [← φ.map_rel_iff, φ.apply_symm_apply] at h2; exact h2
        · intro h w hvw
          exact φ.map_rel_iff.mp (h (φ w) (φ.map_rel_iff.mpr hvw))
      · have hy01 : y = 0 ∨ y = 1 := by tauto
        have htx := hto_mem x hx
        rcases hy01 with rfl | rfl
        · rw [hzero, mul_zero, mul_zero]
          exact ⟨fun h => (hx.1 h.symm).elim, fun h => (htx.1 h.symm).elim⟩
        · rw [hone, mul_one, mul_one]
          exact ⟨fun _ => rfl, fun _ => rfl⟩
    · have hx01 : x = 0 ∨ x = 1 := by tauto
      rcases hx01 with rfl | rfl
      · rw [hzero, zero_mul, zero_mul]
      · rw [hone, one_mul, one_mul]
        by_cases hy : y ≠ 0 ∧ y ≠ 1
        · have hty := hto_mem y hy
          exact ⟨fun h => (hy.2 h).elim, fun h => (hty.2 h).elim⟩
        · have hy01 : y = 0 ∨ y = 1 := by tauto
          rcases hy01 with rfl | rfl
          · rw [hzero]
          · rw [hone]
  have hmul : ∀ x y : R, extendAut φ (x * y) = extendAut φ x * extendAut φ y := by
    intro x y
    have h1 : extendAut φ (x * y) * (extendAut φ x * extendAut φ y) = extendAut φ (x * y) := by
      have ha : extendAut φ (x * y) * extendAut φ x = extendAut φ (x * y) :=
        (hle (x * y) x).mp (by rw [mul_right_comm, BooleanRing.mul_self])
      have hb : extendAut φ (x * y) * extendAut φ y = extendAut φ (x * y) :=
        (hle (x * y) y).mp (by rw [mul_assoc, BooleanRing.mul_self])
      rw [← mul_assoc, ha, hb]
    have h2 :
        (extendAut φ x * extendAut φ y) * extendAut φ (x * y) = extendAut φ x * extendAut φ y := by
      let z := extendAut φ.symm (extendAut φ x * extendAut φ y)
      have hz : extendAut φ z = extendAut φ x * extendAut φ y := hright _
      have hzx : z * x = z := (hle z x).mpr (by rw [hz, mul_right_comm, BooleanRing.mul_self])
      have hzy : z * y = z := (hle z y).mpr (by rw [hz, mul_assoc, BooleanRing.mul_self])
      have hzxy : z * (x * y) = z := by rw [← mul_assoc, hzx, hzy]
      simpa [hz] using (hle z (x * y)).mp hzxy
    rw [← h1, mul_comm, h2]
  have hcomp : ∀ x : R, extendAut φ (1 + x) = 1 + extendAut φ x := by
    intro x
    have hdisj : extendAut φ (1 + x) * extendAut φ x = 0 := by
      rw [← hmul, mul_comm, BooleanRing.mul_one_add_self, hzero]
    have hle1 : extendAut φ (1 + x) * (1 + extendAut φ x) = extendAut φ (1 + x) := by
      rw [mul_add, mul_one, hdisj, add_zero]
    have hle2 : (1 + extendAut φ x) * extendAut φ (1 + x) = 1 + extendAut φ x := by
      let z := extendAut φ.symm (1 + extendAut φ x)
      have hz : extendAut φ z = 1 + extendAut φ x := hright _
      have hzx0 : extendAut φ (z * x) = 0 := by
        rw [hmul, hz, mul_comm, BooleanRing.mul_one_add_self]
      have hzx : z * x = 0 := by
        have h1 := congrArg (extendAut φ.symm) hzx0
        rw [hleft (z * x), ← hzero, hleft 0] at h1
        exact h1
      have hz1x : z * (1 + x) = z := by rw [mul_add, mul_one, hzx, add_zero]
      simpa [hz] using (hle z (1 + x)).mp hz1x
    rw [← hle1, mul_comm, hle2]
  have hadd : ∀ x y : R, extendAut φ (x + y) = extendAut φ x + extendAut φ y := by
    intro x y
    have hsym : ∀ a b : R, 1 + (1 + a * (1 + b)) * (1 + b * (1 + a)) = a + b := by
      intro a b
      have hprod : (a * (1 + b)) * (b * (1 + a)) = 0 := by
        calc (a * (1 + b)) * (b * (1 + a)) = (a * (1 + a)) * (b * (1 + b)) := by ring
          _ = 0 := by rw [BooleanRing.mul_one_add_self, zero_mul]
      have hmid : a * (1 + b) + b * (1 + a) = a + b := by
        calc a * (1 + b) + b * (1 + a) = a + b + (a * b + a * b) := by ring
          _ = a + b := by rw [BooleanRing.add_self, add_zero]
      calc 1 + (1 + a * (1 + b)) * (1 + b * (1 + a))
          = (1 + 1) + (a * (1 + b) + b * (1 + a)) + (a * (1 + b)) * (b * (1 + a)) := by ring
        _ = a + b := by rw [BooleanRing.add_self, zero_add, hmid, hprod, add_zero]
    rw [← hsym x y, hcomp, hmul, hcomp, hcomp, hmul, hmul, hcomp, hcomp, hsym]
  exact {
    toFun := extendAut φ
    invFun := extendAut φ.symm
    left_inv := hleft
    right_inv := hright
    map_mul' := hmul
    map_add' := hadd
  }

@[simp] theorem ringEquivOfZeroDivAut_apply (φ : zeroDivGraph R ≃g zeroDivGraph R)
    (u : ZeroDiv R) : ringEquivOfZeroDivAut φ u.1 = (φ u).1 := by
  have hu := (bool_mem_zeroDiv_iff u.1).mp u.2
  exact extendAut_of_mem φ hu

/-- Restrict a ring automorphism of a Boolean ring `R` to an automorphism of `zeroDivGraph R`. -/
def zeroDivAutOfRingEquiv (e : R ≃+* R) : zeroDivGraph R ≃g zeroDivGraph R where
  toFun u := ⟨e u.1, by
    rw [bool_mem_zeroDiv_iff]
    have hu := (bool_mem_zeroDiv_iff u.1).mp u.2
    exact ⟨fun h => hu.1 (e.injective (h.trans (map_zero e).symm)),
      fun h => hu.2 (e.injective (h.trans (map_one e).symm))⟩⟩
  invFun u := ⟨e.symm u.1, by
    rw [bool_mem_zeroDiv_iff]
    have hu := (bool_mem_zeroDiv_iff u.1).mp u.2
    exact ⟨fun h => hu.1 (e.symm.injective (h.trans (map_zero e.symm).symm)),
      fun h => hu.2 (e.symm.injective (h.trans (map_one e.symm).symm))⟩⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv u := Subtype.ext (e.apply_symm_apply u.1)
  map_rel_iff' {u v} := by
    change (zeroDivGraph R).Adj ⟨e u.1, _⟩ ⟨e v.1, _⟩ ↔ (zeroDivGraph R).Adj u v
    rw [bool_adj_iff, bool_adj_iff]
    change e u.1 * e v.1 = 0 ↔ u.1 * v.1 = 0
    rw [← map_mul, map_eq_zero_iff e e.injective]

/-- Bijection between `Aut(Gamma(R))` and `Aut_Ring(R)` for every Boolean ring `R`. -/
noncomputable def zeroDivGraphAutEquivRingAut (R : Type*) [BooleanRing R] :
    (zeroDivGraph R ≃g zeroDivGraph R) ≃ (R ≃+* R) where
  toFun := ringEquivOfZeroDivAut
  invFun := zeroDivAutOfRingEquiv
  left_inv φ := by
    ext u
    exact ringEquivOfZeroDivAut_apply φ u
  right_inv e := by
    ext x
    by_cases hx : x ≠ 0 ∧ x ≠ 1
    · let u : ZeroDiv R := ⟨x, (bool_mem_zeroDiv_iff x).mpr hx⟩
      exact ringEquivOfZeroDivAut_apply (zeroDivAutOfRingEquiv e) u
    · have hx01 : x = 0 ∨ x = 1 := by tauto
      rcases hx01 with rfl | rfl
      · rw [map_zero, map_zero]
      · rw [map_one, map_one]

theorem ringEquivOfZeroDivAut_trans (φ ψ : zeroDivGraph R ≃g zeroDivGraph R) :
    ringEquivOfZeroDivAut (φ.trans ψ) =
      (ringEquivOfZeroDivAut φ).trans (ringEquivOfZeroDivAut ψ) := by
  ext x
  by_cases hx : x ≠ 0 ∧ x ≠ 1
  · let u : ZeroDiv R := ⟨x, (bool_mem_zeroDiv_iff x).mpr hx⟩
    change ringEquivOfZeroDivAut (φ.trans ψ) u.1 =
      ringEquivOfZeroDivAut ψ (ringEquivOfZeroDivAut φ u.1)
    rw [ringEquivOfZeroDivAut_apply, ringEquivOfZeroDivAut_apply, ringEquivOfZeroDivAut_apply]
    rfl
  · have hx01 : x = 0 ∨ x = 1 := by tauto
    rcases hx01 with rfl | rfl <;> simp

/-- If a Boolean ring `R` has no non-trivial ring automorphisms, then `Det(Gamma(R)) = 0`. -/
theorem detNum_eq_zero_of_rigid_booleanRing (R : Type*) [BooleanRing R]
    (hrigid : ∀ e : R ≃+* R, ∀ x : R, e x = x) :
    detNum (zeroDivGraph R) = 0 := by
  apply detNum_eq_zero_of_trivial_aut
  intro φ u
  apply Subtype.ext
  rw [← ringEquivOfZeroDivAut_apply φ u]
  exact hrigid (ringEquivOfZeroDivAut φ) u.1

end BooleanRingAut
end ZeroDivDet
