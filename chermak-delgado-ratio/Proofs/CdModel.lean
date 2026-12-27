import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The groups for the existence part

`Good p q n` collects what is needed about a finite group `H` with a central subgroup `Z` of index
`n` and an action of a group `C` of order `q`.
-/

namespace CdRatio

open Subgroup

/-- There are a finite group `H`, a central subgroup `Z` of index `n`, and an action of a group `C`
of order `q` that fixes `Z`, such that centralizers of elements outside `Z` have order at most
`p * |Z|`, and no nontrivial element of `C` fixes a nontrivial class modulo `Z` up to
conjugation. -/
def Good (p q n : ℕ) : Prop :=
  ∃ (H C : Type) (_ : Group H) (_ : Finite H) (_ : Group C) (_ : Finite C) (φ : C →* MulAut H)
    (Z : Subgroup H), Nat.card C = q ∧ Nat.card H = n * Nat.card Z ∧
      (∀ z ∈ Z, ∀ h, h * z = z * h) ∧ (∀ c, ∀ z ∈ Z, φ c z = z) ∧
      (∀ u ∉ Z, Nat.card (centralizer {u} : Subgroup H) ≤ p * Nat.card Z) ∧
      ∀ c ≠ 1, ∀ h v, h * φ c v = v * h → v ∈ Z

section Bilinear

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

/-- The central extension of `V` by `W` with a biadditive cocycle. -/
@[ext] structure Bi (β : V →+ V →+ W) where
  v : V
  w : W

namespace Bi

variable {β : V →+ V →+ W}

instance : Mul (Bi β) := ⟨fun a b => ⟨a.v + b.v, a.w + b.w + β a.v b.v⟩⟩
instance : One (Bi β) := ⟨⟨0, 0⟩⟩
instance : Inv (Bi β) := ⟨fun a => ⟨-a.v, -a.w + β a.v a.v⟩⟩

@[simp] theorem mul_v (a b : Bi β) : (a * b).v = a.v + b.v := rfl
@[simp] theorem mul_w (a b : Bi β) : (a * b).w = a.w + b.w + β a.v b.v := rfl
@[simp] theorem one_v : (1 : Bi β).v = 0 := rfl
@[simp] theorem one_w : (1 : Bi β).w = 0 := rfl
@[simp] theorem inv_v (a : Bi β) : (a⁻¹).v = -a.v := rfl
@[simp] theorem inv_w (a : Bi β) : (a⁻¹).w = -a.w + β a.v a.v := rfl

instance : Group (Bi β) :=
  Group.ofLeftAxioms
    (fun a b c => by ext <;> simp <;> abel)
    (fun a => by ext <;> simp)
    (fun a => by ext <;> simp)

/-- The underlying set. -/
def equiv : Bi β ≃ V × W where
  toFun a := (a.v, a.w)
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite V] [Finite W] : Finite (Bi β) := Finite.of_equiv _ equiv.symm

/-- The central subgroup `W`. -/
def Z (β : V →+ V →+ W) : Subgroup (Bi β) where
  carrier := {a | a.v = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.v + b.v = 0
    rw [show a.v = 0 from ha, show b.v = 0 from hb, add_zero]
  inv_mem' {a} ha := by
    change -a.v = 0
    rw [show a.v = 0 from ha, neg_zero]

theorem mem_Z {a : Bi β} : a ∈ Z β ↔ a.v = 0 := Iff.rfl

theorem card_Z : Nat.card (Z β) = Nat.card W :=
  Nat.card_congr
    { toFun := fun a => a.1.w
      invFun := fun w => ⟨⟨0, w⟩, rfl⟩
      left_inv := fun a => Subtype.ext (Bi.ext (show (0 : V) = a.1.v from a.2.symm) rfl)
      right_inv := fun _ => rfl }

end Bi

/-- The model for a biadditive cocycle that is invariant under an action of `C` on `V`. -/
theorem good_of_bilin [Finite V] [Finite W] {C : Type} [Group C] [Finite C] {p q : ℕ}
    (hC : Nat.card C = q) (β : V →+ V →+ W) (act : C → V →+ V) (a1 : ∀ v, act 1 v = v)
    (am : ∀ c d v, act (c * d) v = act c (act d v)) (aβ : ∀ c u v, β (act c u) (act c v) = β u v)
    (hp : ∀ u ≠ 0, Nat.card {v // β u v = β v u} ≤ p) (hf : ∀ c ≠ 1, ∀ v, act c v = v → v = 0) :
    Good p q (Nat.card V) := by
  let φ : C →* MulAut (Bi β) :=
    { toFun := fun c =>
        { toFun := fun a => ⟨act c a.v, a.w⟩
          invFun := fun a => ⟨act c⁻¹ a.v, a.w⟩
          left_inv := fun a => by ext <;> simp [← am, a1]
          right_inv := fun a => by ext <;> simp [← am, a1]
          map_mul' := fun a b => by ext <;> simp [aβ] }
      map_one' := by
        ext a
        · exact a1 a.v
        · rfl
      map_mul' := fun c d => by
        ext a
        · exact am c d a.v
        · rfl }
  refine ⟨Bi β, C, inferInstance, inferInstance, inferInstance, inferInstance, φ, Bi.Z β, hC,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Bi.card_Z, Nat.card_congr Bi.equiv, Nat.card_prod]
  · intro z hz h
    have hz' : z.v = 0 := hz
    ext
    · simp [hz']
    · simp [hz', add_comm]
  · intro c z hz
    have hz' : z.v = 0 := hz
    ext
    · change act c z.v = z.v
      rw [hz', map_zero]
    · rfl
  · intro u hu
    rw [Bi.card_Z]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (hp u.v hu))
    rw [← Nat.card_prod]
    have key : ∀ a : (centralizer {u} : Subgroup (Bi β)), β u.v a.1.v = β a.1.v u.v := by
      intro a
      have h1 := congrArg Bi.w (mem_centralizer_singleton_iff.1 a.2)
      simp only [Bi.mul_w] at h1
      rw [add_comm a.1.w u.w] at h1
      exact (add_left_cancel h1).symm
    refine Nat.card_le_card_of_injective
      (fun a : (centralizer {u} : Subgroup (Bi β)) => ((⟨a.1.v, key a⟩ : {v // β u.v v = β v u.v}), a.1.w)) ?_
    intro a b hab
    have h1 := congrArg (fun x => (x.1.1, x.2)) hab
    exact Subtype.ext (Bi.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1))
  · intro c hc h v hv
    have h1 := congrArg Bi.v hv
    simp only [Bi.mul_v] at h1
    rw [add_comm v.v] at h1
    exact hf c hc v.v (add_left_cancel h1)

end Bilinear

section Fields

variable {K : Type} [Field K] [Finite K] {p q : ℕ}

theorem pow_eq_one_of_mem {ζ : Kˣ} {e : ℕ} (h : ζ ^ e = 1) (c : zpowers ζ) :
    ((c : Kˣ) : K) ^ e = 1 := by
  obtain ⟨i, hi⟩ := c.2
  have h1 : (c : Kˣ) ^ e = 1 := by
    rw [← show ζ ^ i = (c : Kˣ) from hi, ← zpow_natCast, zpow_comm, zpow_natCast, h, one_zpow]
  rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]

theorem ne_one_of {ζ : Kˣ} {c : zpowers ζ} (h : c ≠ 1) : ((c : Kˣ) : K) ≠ 1 :=
  fun h1 => h (Subtype.ext (Units.ext h1))

theorem eq_zero_of {a x : K} (ha : a ≠ 1) (h : a * x = x) : x = 0 := by
  have h1 : (a - 1) * x = 0 := by linear_combination h
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 ha)

/-- `q ∣ p - 1`. -/
theorem good_split (hK : Nat.card K = p) {ζ : Kˣ} (hζ : orderOf ζ = q) :
    Good p q (p ^ 2) := by
  have h := good_of_bilin (V := K × K) (W := K) (C := zpowers ζ) (p := p) (q := q)
    (by rw [Nat.card_zpowers, hζ])
    (AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => u.1 * v.2) fun v w => by
      simp [mul_add]) fun u v => by ext w <;> simp [add_mul])
    (fun c => AddMonoidHom.mk' (fun v => (((c : Kˣ) : K) * v.1, ((c : Kˣ) : K)⁻¹ * v.2))
      fun v w => by simp [mul_add])
    (fun v => by simp) (fun c d v => Prod.ext (by simp [mul_assoc]) (by simp; ring)) (fun c u v => by
      have hc : ((c : Kˣ) : K) ≠ 0 := Units.ne_zero _
      simp only [AddMonoidHom.mk'_apply]
      field_simp) ?_ ?_
  · rwa [Nat.card_prod, hK, ← sq] at h
  · rintro ⟨a, b⟩ hu
    simp only [AddMonoidHom.mk'_apply]
    rw [← hK]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hu (by rw [ha, hb]; rfl)
      refine Nat.card_le_card_of_injective (fun v : {v : K × K // a * v.2 = v.1 * b} => v.1.2) ?_
      rintro ⟨⟨x, y⟩, h1⟩ ⟨⟨x', y'⟩, h2⟩ h3
      simp only [ha, zero_mul] at h1 h2 h3
      have e1 := (mul_eq_zero.1 h1.symm).resolve_right hb
      have e2 := (mul_eq_zero.1 h2.symm).resolve_right hb
      subst h3
      simp only [e1, e2]
    · refine Nat.card_le_card_of_injective (fun v : {v : K × K // a * v.2 = v.1 * b} => v.1.1) ?_
      rintro ⟨⟨x, y⟩, h1⟩ ⟨⟨x', y'⟩, h2⟩ h3
      simp only at h1 h2 h3
      subst h3
      have e1 : y = y' := mul_left_cancel₀ ha (h1.trans h2.symm)
      simp only [e1]
  · rintro c hc ⟨x, y⟩ h1
    simp only [AddMonoidHom.mk'_apply, Prod.mk.injEq] at h1
    have h2 := ne_one_of hc
    refine Prod.ext (eq_zero_of h2 h1.1) (eq_zero_of (a := ((c : Kˣ) : K)⁻¹) ?_ h1.2)
    rwa [Ne, inv_eq_one]

/-- `q ∣ p + 1`. -/
theorem good_nonsplit [Fact p.Prime] [CharP K p] (hK : Nat.card K = p ^ 2) {ζ : Kˣ}
    (hζ : orderOf ζ = q) (hq : q ∣ p + 1) : Good p q (p ^ 2) := by
  have hz : ζ ^ (p + 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 (hζ ▸ hq)
  have h := good_of_bilin (V := K) (W := K) (C := zpowers ζ) (p := p) (q := q)
    (by rw [Nat.card_zpowers, hζ])
    (AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => u * v ^ p) fun v w => by
      simp [add_pow_char, mul_add]) fun u v => by ext w; simp [add_mul])
    (fun c => AddMonoidHom.mulLeft ((c : Kˣ) : K))
    (fun v => by simp) (fun c d v => by simp [mul_assoc]) (fun c u v => by
      have hc := pow_eq_one_of_mem hz c
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_mulLeft]
      linear_combination (u * v ^ p) * hc) ?_ ?_
  · rwa [hK] at h
  · intro u hu
    simp only [AddMonoidHom.mk'_apply]
    have hcard : Nat.card {x : K // x ^ p = x} ≤ p := by
      classical
      have hp := (Fact.out : p.Prime).one_lt
      have h0 : (Polynomial.X ^ p - Polynomial.X : Polynomial K) ≠ 0 :=
        Polynomial.X_pow_sub_X_ne_zero hp
      have h1 : Nat.card {x : K // x ^ p = x} ≤
          (Polynomial.X ^ p - Polynomial.X : Polynomial K).roots.toFinset.card := by
        rw [← Nat.card_eq_finsetCard]
        refine Nat.card_le_card_of_injective
          (fun x : {x : K // x ^ p = x} => (⟨x.1, by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots h0]
            simp [Polynomial.IsRoot, x.2]⟩ :
              (Polynomial.X ^ p - Polynomial.X : Polynomial K).roots.toFinset)) ?_
        intro a b hab
        exact Subtype.ext (by simpa using hab)
      refine h1.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_))
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp]
    refine le_trans (Nat.card_le_card_of_injective
      (fun v : {v : K // u * v ^ p = v * u ^ p} => (⟨v.1 / u, by
        have h1 := v.2
        rw [div_pow]
        field_simp
        linear_combination h1⟩ : {x : K // x ^ p = x})) ?_) hcard
    intro a b hab
    have h1 : a.1 / u = b.1 / u := congrArg Subtype.val hab
    exact Subtype.ext ((div_left_inj₀ hu).1 h1)
  · intro c hc v h1
    exact eq_zero_of (ne_one_of hc) h1

/-- The vectors that are proportional to a given one. -/
theorem card_cross (hK : Nat.card K = p) {a b c : K} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    {S : K → K → K → Prop}
    (hS : ∀ x y z, S x y z → b * z = c * y ∧ c * x = a * z ∧ a * y = b * x) :
    Nat.card {v : K × K × K // S v.1 v.2.1 v.2.2} ≤ p := by
  rw [← hK]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := fun hc => h ⟨ha, hb, hc⟩
      refine Nat.card_le_card_of_injective
        (fun v : {v : K × K × K // S v.1 v.2.1 v.2.2} => v.1.2.2) ?_
      rintro ⟨⟨x, y, z⟩, h1⟩ ⟨⟨x', y', z'⟩, h2⟩ (h3 : z = z')
      obtain ⟨e1, e2, -⟩ := hS _ _ _ h1
      obtain ⟨f1, f2, -⟩ := hS _ _ _ h2
      simp only at e1 e2 f1 f2
      have g1 : x = x' := mul_left_cancel₀ hc (by rw [e2, f2, h3])
      have g2 : y = y' := mul_left_cancel₀ hc (by rw [← e1, ← f1, h3])
      simp only [g1, g2, h3]
    · refine Nat.card_le_card_of_injective
        (fun v : {v : K × K × K // S v.1 v.2.1 v.2.2} => v.1.2.1) ?_
      rintro ⟨⟨x, y, z⟩, h1⟩ ⟨⟨x', y', z'⟩, h2⟩ (h3 : y = y')
      obtain ⟨e1, -, e3⟩ := hS _ _ _ h1
      obtain ⟨f1, -, f3⟩ := hS _ _ _ h2
      simp only at e1 e3 f1 f3
      have g1 : x = x' := mul_left_cancel₀ hb (by rw [← e3, ← f3, h3])
      have g2 : z = z' := mul_left_cancel₀ hb (by rw [e1, f1, h3])
      simp only [g1, g2, h3]
  · refine Nat.card_le_card_of_injective
      (fun v : {v : K × K × K // S v.1 v.2.1 v.2.2} => v.1.1) ?_
    rintro ⟨⟨x, y, z⟩, h1⟩ ⟨⟨x', y', z'⟩, h2⟩ (h3 : x = x')
    obtain ⟨-, e2, e3⟩ := hS _ _ _ h1
    obtain ⟨-, f2, f3⟩ := hS _ _ _ h2
    simp only at e2 e3 f2 f3
    have g1 : y = y' := mul_left_cancel₀ ha (by rw [e3, f3, h3])
    have g2 : z = z' := mul_left_cancel₀ ha (by rw [← e2, ← f2, h3])
    simp only [g1, g2, h3]

/-- `q = 2`: the cross product. -/
theorem good_two (hK : Nat.card K = p) {ζ : Kˣ} (hζ : orderOf ζ = 2) : Good p 2 (p ^ 3) := by
  have hz : ζ ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 hζ.dvd
  have h := good_of_bilin (V := K × K × K) (W := K × K × K) (C := zpowers ζ) (p := p) (q := 2)
    (by rw [Nat.card_zpowers, hζ])
    (AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
      (fun v => (u.2.1 * v.2.2, u.2.2 * v.1, u.1 * v.2.1)) fun v w => by simp [mul_add])
      fun u v => by ext w <;> simp [add_mul])
    (fun c => AddMonoidHom.mk' (fun v => (((c : Kˣ) : K) * v.1, ((c : Kˣ) : K) * v.2.1,
      ((c : Kˣ) : K) * v.2.2)) fun v w => by simp [mul_add])
    (fun v => by simp) (fun c d v => by simp [mul_assoc]) (fun c u v => by
      have hc := pow_eq_one_of_mem hz c
      simp only [AddMonoidHom.mk'_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · linear_combination (u.2.1 * v.2.2) * hc
      · linear_combination (u.2.2 * v.1) * hc
      · linear_combination (u.1 * v.2.1) * hc) ?_ ?_
  · rwa [Nat.card_prod, Nat.card_prod, hK, show p * (p * p) = p ^ 3 by ring] at h
  · rintro ⟨a, b, c⟩ hu
    simp only [AddMonoidHom.mk'_apply]
    refine card_cross (a := a) (b := b) (c := c)
      (S := fun x y z => (b * z, c * x, a * y) = (y * c, z * a, x * b)) hK ?_ ?_
    · rintro ⟨rfl, rfl, rfl⟩
      exact hu rfl
    · intro x y z h1
      simp only [Prod.mk.injEq] at h1
      exact ⟨by rw [h1.1, mul_comm], by rw [h1.2.1, mul_comm], by rw [h1.2.2, mul_comm]⟩
  · rintro c hc ⟨x, y, z⟩ h1
    simp only [AddMonoidHom.mk'_apply, Prod.mk.injEq] at h1
    have h2 := ne_one_of hc
    exact Prod.ext (eq_zero_of h2 h1.1)
      (Prod.ext (eq_zero_of h2 h1.2.1) (eq_zero_of h2 h1.2.2))

end Fields

end CdRatio
