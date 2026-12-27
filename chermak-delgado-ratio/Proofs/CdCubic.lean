import Proofs.CdModel

/-!
# The group for `q = 3` and `p ≡ 1 mod 3`

`H` is the relatively free group of class 3 and exponent `p` with two generators, in coordinates
that come from the Baker-Campbell-Hausdorff formula.
-/

namespace CdRatio

open Subgroup

/-- The underlying set. -/
@[ext] structure H5 (K : Type) where
  x : K
  y : K
  c : K
  s : K
  t : K

namespace H5

variable {K : Type} [Field K]

instance : Mul (H5 K) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.c + b.c + (a.x * b.y - a.y * b.x),
  a.s + b.s + 3 * (a.c * b.x - b.c * a.x) + (a.x * b.y - a.y * b.x) * (b.x - a.x),
  a.t + b.t + 3 * (a.c * b.y - b.c * a.y) + (a.x * b.y - a.y * b.x) * (b.y - a.y)⟩⟩
instance : One (H5 K) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Inv (H5 K) := ⟨fun a => ⟨-a.x, -a.y, -a.c, -a.s, -a.t⟩⟩

theorem mul_def (a b : H5 K) : a * b = ⟨a.x + b.x, a.y + b.y,
  a.c + b.c + (a.x * b.y - a.y * b.x),
  a.s + b.s + 3 * (a.c * b.x - b.c * a.x) + (a.x * b.y - a.y * b.x) * (b.x - a.x),
  a.t + b.t + 3 * (a.c * b.y - b.c * a.y) + (a.x * b.y - a.y * b.x) * (b.y - a.y)⟩ := rfl
theorem one_def : (1 : H5 K) = ⟨0, 0, 0, 0, 0⟩ := rfl
theorem inv_def (a : H5 K) : a⁻¹ = ⟨-a.x, -a.y, -a.c, -a.s, -a.t⟩ := rfl

instance : Group (H5 K) :=
  Group.ofLeftAxioms
    (fun a b c => by simp only [mul_def]; ext <;> simp only <;> ring)
    (fun a => by simp only [mul_def, one_def]; ext <;> simp only <;> ring)
    (fun a => by simp only [mul_def, one_def, inv_def]; ext <;> simp only <;> ring)

/-- The underlying set. -/
def equiv : H5 K ≃ (K × K × K) × K × K where
  toFun a := ((a.x, a.y, a.c), a.s, a.t)
  invFun a := ⟨a.1.1, a.1.2.1, a.1.2.2, a.2.1, a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite K] : Finite (H5 K) := Finite.of_equiv _ equiv.symm

/-- The center. -/
def Z (K : Type) [Field K] : Subgroup (H5 K) where
  carrier := {a | a.x = 0 ∧ a.y = 0 ∧ a.c = 0}
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' {a b} := by
    rintro ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_def, h1, h2, h3, h4, h5, h6] <;> ring
  inv_mem' {a} := by
    rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [inv_def, h1, h2, h3, neg_zero]

theorem card_Z : Nat.card (Z K) = Nat.card (K × K) :=
  Nat.card_congr
    { toFun := fun a => (a.1.s, a.1.t)
      invFun := fun w => ⟨⟨0, 0, 0, w.1, w.2⟩, rfl, rfl, rfl⟩
      left_inv := fun a => Subtype.ext
        (H5.ext (show (0 : K) = a.1.x from a.2.1.symm) (show (0 : K) = a.1.y from a.2.2.1.symm)
          (show (0 : K) = a.1.c from a.2.2.2.symm) rfl rfl)
      right_inv := fun _ => rfl }

/-- The action of a cube root of unity. -/
def act (c d : K) (h : c * d = 1) (h3 : c ^ 3 = 1) : MulAut (H5 K) where
  toFun a := ⟨c * a.x, c * a.y, c ^ 2 * a.c, a.s, a.t⟩
  invFun a := ⟨d * a.x, d * a.y, d ^ 2 * a.c, a.s, a.t⟩
  left_inv a := by
    ext <;> simp only
    · linear_combination a.x * h
    · linear_combination a.y * h
    · linear_combination a.c * (c * d + 1) * h
  right_inv a := by
    ext <;> simp only
    · linear_combination a.x * h
    · linear_combination a.y * h
    · linear_combination a.c * (c * d + 1) * h
  map_mul' a b := by
    simp only [mul_def]
    ext <;> simp only
    · ring
    · ring
    · ring
    · linear_combination (-(3 * (a.c * b.x - b.c * a.x) +
        (a.x * b.y - a.y * b.x) * (b.x - a.x))) * h3
    · linear_combination (-(3 * (a.c * b.y - b.c * a.y) +
        (a.x * b.y - a.y * b.x) * (b.y - a.y))) * h3

end H5

theorem good_three {K : Type} [Field K] [Finite K] {p : ℕ} (hK : Nat.card K = p)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {ζ : Kˣ} (hζ : orderOf ζ = 3) : Good p 3 (p ^ 3) := by
  have hz : ζ ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.1 hζ.dvd
  let φ : zpowers ζ →* MulAut (H5 K) :=
    { toFun := fun c => H5.act ((c : Kˣ) : K) (((c : Kˣ)⁻¹ : Kˣ) : K) (Units.mul_inv _)
        (pow_eq_one_of_mem hz c)
      map_one' := by
        ext a <;> simp [H5.act]
      map_mul' := fun c d => by
        ext a <;> simp [H5.act] <;> ring }
  have hφ : ∀ (c : zpowers ζ) (a : H5 K), φ c a =
      ⟨((c : Kˣ) : K) * a.x, ((c : Kˣ) : K) * a.y, ((c : Kˣ) : K) ^ 2 * a.c, a.s, a.t⟩ :=
    fun _ _ => rfl
  refine ⟨H5 K, zpowers ζ, inferInstance, inferInstance, inferInstance, inferInstance, φ, H5.Z K,
    by rw [Nat.card_zpowers, hζ], ?_, ?_, ?_, ?_, ?_⟩
  · rw [H5.card_Z, Nat.card_congr H5.equiv, Nat.card_prod, Nat.card_prod K, Nat.card_prod K K, hK]
    ring
  · rintro z ⟨h4, h5, h6⟩ h
    simp only [H5.mul_def]
    ext <;> simp only [h4, h5, h6] <;> ring
  · rintro c z ⟨h4, h5, h6⟩
    rw [hφ]
    ext <;> simp only [h4, h5, h6, mul_zero]
  · intro u hu
    have h4 := card_cross (p := p) (a := u.x) (b := u.y) (c := u.c)
      (S := fun x y z => u.y * z = u.c * y ∧ u.c * x = u.x * z ∧ u.x * y = u.y * x) hK hu
      fun x y z h => h
    rw [H5.card_Z]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h4)
    rw [← Nat.card_prod]
    have key : ∀ a : (centralizer {u} : Subgroup (H5 K)),
        u.y * a.1.c = u.c * a.1.y ∧ u.c * a.1.x = u.x * a.1.c ∧ u.x * a.1.y = u.y * a.1.x := by
      intro a
      have h5 : a.1 * u = u * a.1 := mem_centralizer_singleton_iff.1 a.2
      simp only [H5.mul_def, H5.mk.injEq] at h5
      obtain ⟨-, -, e1, e2, e3⟩ := h5
      have e4 : u.x * a.1.y - u.y * a.1.x = 0 := by
        have : (2 : K) * (u.x * a.1.y - u.y * a.1.x) = 0 := by linear_combination -e1
        exact (mul_eq_zero.1 this).resolve_left h2
      have h6 : (2 : K) * 3 ≠ 0 := mul_ne_zero h2 h3
      refine ⟨?_, ?_, sub_eq_zero.1 e4⟩
      · have : (2 : K) * 3 * (u.y * a.1.c - u.c * a.1.y) = 0 := by
          linear_combination e3
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h6)
      · have : (2 : K) * 3 * (u.c * a.1.x - u.x * a.1.c) = 0 := by
          linear_combination -e2
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h6)
    refine Nat.card_le_card_of_injective
      (fun a : (centralizer {u} : Subgroup (H5 K)) =>
        ((⟨(a.1.x, a.1.y, a.1.c), key a⟩ : {v : K × K × K //
          u.y * v.2.2 = u.c * v.2.1 ∧ u.c * v.1 = u.x * v.2.2 ∧ u.x * v.2.1 = u.y * v.1}),
          a.1.s, a.1.t)) ?_
    intro a b hab
    have h1 := congrArg (fun x => (x.1.1, x.2)) hab
    simp only [Prod.mk.injEq] at h1
    exact Subtype.ext (H5.ext h1.1.1 h1.1.2.1 h1.1.2.2 h1.2.1 h1.2.2)
  · intro c hc h v hv
    have hv' : h * φ c v = v * h := hv
    rw [hφ] at hv'
    simp only [H5.mul_def, H5.mk.injEq] at hv'
    obtain ⟨e1, e2, e3, -, -⟩ := hv'
    have h1 := ne_one_of hc
    have f1 : v.x = 0 := eq_zero_of h1 (by linear_combination e1)
    have f2 : v.y = 0 := eq_zero_of h1 (by linear_combination e2)
    refine ⟨f1, f2, eq_zero_of (a := ((c : Kˣ) : K) ^ 2) (fun h4 => h1 ?_) ?_⟩
    · have h5 := pow_eq_one_of_mem hz c
      linear_combination h5 - ((c : Kˣ) : K) * h4
    · rw [f1, f2] at e3
      linear_combination e3

end CdRatio
