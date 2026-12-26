import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Affine orbits of supports of quadratic functions in characteristic two

For a finite field F of characteristic two and a quadratic function f : F → 𝔽₂ with f 0 = 0, we
decide when the orbit of {x | f x = 1} under the maps x ↦ a x + b (a ≠ 0) is a 3-design.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace LiuDing

open Finset

/-! ### Definitions -/

section Defs

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The image of B under the affine map x ↦ a x + b, where g = (a, b). -/
def affImage (B : Finset F) (g : Fˣ × F) : Finset F := B.image fun x => (g.1 : F) * x + g.2

/-- The orbit of B under the affine group: the set of all blocks a B + b with a ≠ 0. -/
def affineOrbit (B : Finset F) : Finset (Finset F) := univ.image (affImage B)

/-- All blocks have size k and every t-subset of F lies in exactly l blocks. -/
def IsDesign (t k l : ℕ) (𝓑 : Finset (Finset F)) : Prop :=
  (∀ B ∈ 𝓑, #B = k) ∧ ∀ T : Finset F, #T = t → #{B ∈ 𝓑 | T ⊆ B} = l

/-- A 3-(|F|, k, l) design for some k ≥ 3 and l > 0. -/
def IsThreeDesign (𝓑 : Finset (Finset F)) : Prop :=
  ∃ k l, 3 ≤ k ∧ 0 < l ∧ IsDesign 3 k l 𝓑

/-- The support of f. -/
def supp (f : F → ZMod 2) : Finset F := {x | f x = 1}

/-- The polar form of f. -/
def pol (f : F → ZMod 2) (x y : F) : ZMod 2 := f (x + y) + f x + f y

/-- f is a quadratic function: f 0 = 0 and its polar form is biadditive. -/
structure IsQuad (f : F → ZMod 2) : Prop where
  zero : f 0 = 0
  add_left : ∀ x x' y, pol f (x + x') y = pol f x y + pol f x' y

/-- The radical of the polar form. -/
def radical (f : F → ZMod 2) : Finset F := {r | ∀ y, pol f r y = 0}

/-- The sign (-1)^z. -/
def chi (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

/-- The sum of (-1)^(β(a, l a)) over a ≠ 0, where β is the polar form of f. -/
def twist (f : F → ZMod 2) (l : F) : ℤ := ∑ a : Fˣ, chi (pol f a (l * a))

/-- The sum of (-1)^(f x). -/
def tau (f : F → ZMod 2) : ℤ := ∑ x, chi (f x)

/-- Autocorrelation of (-1)^f. -/
def corr (f : F → ZMod 2) (d : F) : ℤ := ∑ y, chi (f y) * chi (f (y + d))

/-- The number of affine maps g with T ⊆ g B. -/
def inc (B T : Finset F) : ℕ := #{g : Fˣ × F | T ⊆ affImage B g}

/-- The order of the stabiliser of B. -/
def stab (B : Finset F) : ℕ := #{g : Fˣ × F | affImage B g = B}

end Defs

/-! ### Signs -/

lemma chi_add : ∀ a b, chi (a + b) = chi a * chi b := by decide
lemma chi_zero : chi 0 = 1 := by decide
lemma chi_one : chi 1 = -1 := by decide
lemma chi_mul_self : ∀ a, chi a * chi a = 1 := by decide
lemma ne_one_eq_zero : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
lemma ne_zero_eq_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

lemma eight_ind : ∀ u v w : ZMod 2,
    (if u = 1 ∧ v = 1 ∧ w = 1 then (1 : ℤ) else 0) * 8
      = (1 - chi u) * (1 - chi v) * (1 - chi w) := by decide

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Blocks and stabiliser -/

lemma affImage_injective (g : Fˣ × F) : Function.Injective fun x : F => (g.1 : F) * x + g.2 := by
  intro x y h
  have h' : (g.1 : F) * x = g.1 * y := add_right_cancel h
  exact mul_left_cancel₀ g.1.ne_zero h'

lemma card_affImage (B : Finset F) (g : Fˣ × F) : #(affImage B g) = #B :=
  card_image_of_injective _ (affImage_injective g)

lemma affImage_comp (B : Finset F) (g₀ g : Fˣ × F) :
    affImage B (g₀.1 * g.1, g₀.1 * g.2 + g₀.2) = affImage (affImage B g) g₀ := by
  unfold affImage
  rw [image_image]
  congr 1
  funext x
  simp only [Function.comp, Units.val_mul]
  ring

lemma affImage_one (B : Finset F) : affImage B (1, 0) = B := by
  unfold affImage
  simp

lemma self_mem_orbit (B : Finset F) : B ∈ affineOrbit B :=
  mem_image.2 ⟨(1, 0), mem_univ _, affImage_one B⟩

lemma stab_pos (B : Finset F) : 0 < stab B :=
  card_pos.2 ⟨(1, 0), by simp [affImage_one]⟩

lemma fibre_card (B : Finset F) (g₀ : Fˣ × F) :
    #{g : Fˣ × F | affImage B g = affImage B g₀} = stab B := by
  unfold stab
  symm
  refine card_nbij' (fun g => (g₀.1 * g.1, g₀.1 * g.2 + g₀.2))
    (fun g => (g₀.1⁻¹ * g.1, (g₀.1⁻¹ : Fˣ) * (g.2 - g₀.2))) ?_ ?_ ?_ ?_
  · intro g hg
    have hg' : affImage B g = B := by simpa using hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [affImage_comp, hg']
  · intro g hg
    have hg' : affImage B g = affImage B g₀ := by simpa using hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    apply image_injective (affImage_injective g₀)
    change affImage (affImage B _) g₀ = affImage B g₀
    rw [← affImage_comp, ← hg']
    congr 1
    ext
    · simp
    · simp
  · intro g _
    ext
    · simp
    · simp
  · intro g _
    ext
    · simp
    · simp

/-- Double counting: affine maps versus blocks. -/
lemma inc_eq (B T : Finset F) : inc B T = #{C ∈ affineOrbit B | T ⊆ C} * stab B := by
  unfold inc
  rw [card_eq_sum_card_fiberwise (f := affImage B) (t := {C ∈ affineOrbit B | T ⊆ C})]
  · rw [sum_const_nat]
    intro C hC
    obtain ⟨hC, hT⟩ := mem_filter.1 hC
    obtain ⟨g₀, -, rfl⟩ := mem_image.1 hC
    rw [← fibre_card B g₀, filter_filter]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hT, h⟩⟩
  · intro g hg
    have hg' : T ⊆ affImage B g := by simpa using hg
    exact mem_coe.2 (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), hg'⟩)

/-! ### Sums over the field and its units -/

lemma sum_units (g : F → ℤ) : ∑ x, g x = g 0 + ∑ u : Fˣ, g u := by
  rw [← add_sum_erase univ g (mem_univ 0)]
  congr 1
  symm
  refine sum_bij (fun u _ => (u : F)) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_erase.2 ⟨u.ne_zero, mem_univ _⟩
  · intro u _ v _ h
    exact Units.ext h
  · intro x hx
    exact ⟨Units.mk0 x (ne_of_mem_erase hx), mem_univ _, rfl⟩
  · intro u _
    rfl

lemma sum_shift (g : F → ℤ) (d : F) : ∑ y, g (y + d) = ∑ y, g y :=
  Equiv.sum_comp (Equiv.addRight d) g

lemma sum_chi_eq_zero (g : F → ZMod 2) (d : F) (h : ∀ x, g (x + d) = g x + 1) :
    ∑ x, chi (g x) = 0 := by
  have h1 := sum_shift (fun x => chi (g x)) d
  simp only [h, chi_add, chi_one, mul_neg, mul_one, sum_neg_distrib] at h1
  linarith

/-! ### Quadratic functions -/

lemma pol_comm (f : F → ZMod 2) (x y : F) : pol f x y = pol f y x := by
  unfold pol
  rw [add_comm x y]
  ring

lemma add_eq (f : F → ZMod 2) (x y : F) : f (x + y) = f x + f y + pol f x y := by
  unfold pol
  generalize f (x + y) = a
  generalize f x = b
  generalize f y = c
  revert a b c
  decide

variable {f : F → ZMod 2}

lemma IsQuad.add_right (hf : IsQuad f) (x y y' : F) :
    pol f x (y + y') = pol f x y + pol f x y' := by
  rw [pol_comm, hf.add_left, pol_comm f y, pol_comm f y']

lemma mem_radical {r : F} : r ∈ radical f ↔ ∀ y, pol f r y = 0 := by
  simp [radical]

lemma IsQuad.zero_mem (hf : IsQuad f) : (0 : F) ∈ radical f :=
  mem_radical.2 fun y => by
    have := hf.add_left 0 0 y
    rw [add_zero] at this
    revert this
    generalize pol f 0 y = a
    revert a
    decide

lemma sum_chi_pol (hf : IsQuad f) (r : F) :
    ∑ y, chi (pol f r y) = if r ∈ radical f then (Fintype.card F : ℤ) else 0 := by
  split_ifs with hr
  · simp [mem_radical.1 hr, chi_zero]
  · rw [mem_radical] at hr
    push Not at hr
    obtain ⟨d, hd⟩ := hr
    refine sum_chi_eq_zero (fun y => pol f r y) d fun x => ?_
    rw [hf.add_right, ne_zero_eq_one _ hd]

lemma corr_eq (d : F) : corr f d = chi (f d) * ∑ y, chi (pol f d y) := by
  unfold corr
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [add_eq f y d, chi_add, chi_add, pol_comm f d y]
  linear_combination (chi (f d) * chi (pol f y d)) * chi_mul_self (f y)

/-- The square of the sum of signs. -/
lemma tau_sq (hf : IsQuad f) :
    tau f * tau f = Fintype.card F * ∑ r ∈ radical f, chi (f r) := by
  have h1 : tau f * tau f = ∑ d, corr f d := by
    unfold corr tau
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    congr 1
    rw [← sum_shift (fun x => chi (f x)) y]
    exact sum_congr rfl fun x _ => by rw [add_comm]
  rw [h1, mul_sum, radical, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [corr_eq, sum_chi_pol hf]
  by_cases h : d ∈ radical f
  · have h' := mem_radical.1 h
    simp only [h, h', ite_true, implies_true]
    ring
  · have h' : ¬ ∀ y, pol f d y = 0 := fun h' => h (mem_radical.2 h')
    simp only [h, h', ite_false, mul_zero]

lemma tau_eq_zero {r : F} (hr : r ∈ radical f) (h : f r = 1) : tau f = 0 :=
  sum_chi_eq_zero f r fun x => by
    rw [add_eq f x r, h, pol_comm, mem_radical.1 hr, add_zero]

lemma tau_sq_of_vanish (hf : IsQuad f) (h : ∀ r ∈ radical f, f r = 0) :
    tau f * tau f = Fintype.card F * #(radical f) := by
  rw [tau_sq hf, sum_congr rfl fun r hr => by rw [h r hr, chi_zero]]
  simp

lemma sum_triple (hf : IsQuad f) (a b : F) :
    ∑ y, chi (f y) * chi (f (y + a)) * chi (f (y + b)) = tau f * chi (pol f a b) := by
  unfold tau
  rw [← sum_shift (fun x => chi (f x)) (a + b), sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [← chi_add, ← chi_add, ← chi_add]
  congr 1
  have h := hf.add_right y a b
  unfold pol at h ⊢
  revert h
  generalize f (y + (a + b)) = x1
  generalize f y = x2
  generalize f (a + b) = x3
  generalize f (y + a) = x4
  generalize f a = x5
  generalize f (y + b) = x6
  generalize f b = x7
  revert x1 x2 x3 x4 x5 x6 x7
  decide

/-- Twice the size of the support. -/
lemma two_card_supp (f : F → ZMod 2) : 2 * (#(supp f) : ℤ) = Fintype.card F - tau f := by
  have h : ∀ z : ZMod 2, 2 * (if z = 1 then (1 : ℤ) else 0) = 1 - chi z := by decide
  unfold supp tau
  rw [card_filter]
  push_cast
  rw [mul_sum, sum_congr rfl fun x _ => h (f x), sum_sub_distrib]
  simp

lemma card_units_int : (Fintype.card Fˣ : ℤ) = Fintype.card F - 1 := by
  have := Fintype.card_eq_card_units_add_one (α := F)
  omega

/-! ### The number of affine maps covering a triple -/

/-- The value of eight times the number of affine maps covering a triple of ratio l. -/
def cover (f : F → ZMod 2) (l : F) : ℤ :=
  ∑ a : Fˣ, ∑ y, (1 - chi (f y)) * (1 - chi (f (y + a))) * (1 - chi (f (y + l * a)))

lemma mem_affImage_supp (t : F) (g : Fˣ × F) :
    t ∈ affImage (supp f) g ↔ f ((t - g.2) * ((g.1⁻¹ : Fˣ) : F)) = 1 := by
  unfold affImage supp
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [add_sub_cancel_right, mul_comm (g.1 : F) x, Units.mul_inv_cancel_right]
    exact hx
  · intro h
    refine ⟨_, h, ?_⟩
    rw [mul_comm (t - g.2), Units.mul_inv_cancel_left]
    ring

lemma eight_inc {t₁ t₂ t₃ : F} (h12 : t₁ ≠ t₂) :
    (inc (supp f) {t₁, t₂, t₃} : ℤ) * 8 = cover f ((t₃ - t₁) / (t₂ - t₁)) := by
  have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  unfold inc cover
  rw [card_filter]
  push_cast
  rw [sum_mul, Fintype.sum_prod_type]
  refine Fintype.sum_equiv ((Equiv.inv Fˣ).trans (Equiv.mulLeft (Units.mk0 _ hd))) _ _ fun a => ?_
  refine Fintype.sum_equiv ((Equiv.subLeft t₁).trans (Units.mulRight a⁻¹)) _ _ fun b => ?_
  simp only [insert_subset_iff, singleton_subset_iff, mem_affImage_supp]
  rw [eight_ind]
  simp only [Equiv.trans_apply, Equiv.subLeft_apply, Units.mulRight_apply, Equiv.inv_apply,
    Equiv.coe_mulLeft, Units.val_mul, Units.val_mk0]
  have e2 : (t₁ - b) * ((a⁻¹ : Fˣ) : F) + (t₂ - t₁) * ((a⁻¹ : Fˣ) : F)
      = (t₂ - b) * ((a⁻¹ : Fˣ) : F) := by ring
  have e3 : (t₁ - b) * ((a⁻¹ : Fˣ) : F)
      + (t₃ - t₁) / (t₂ - t₁) * ((t₂ - t₁) * ((a⁻¹ : Fˣ) : F))
      = (t₃ - b) * ((a⁻¹ : Fˣ) : F) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hd]
    ring
  rw [e2, e3]

/-- The sum of the autocorrelations at nonzero shifts. -/
def corrSum (f : F → ZMod 2) : ℤ := ∑ a : Fˣ, corr f a

lemma corrSum_mul {l : F} (hl : l ≠ 0) : ∑ a : Fˣ, corr f (l * a) = corrSum f :=
  Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 l hl)) _ _ fun a => by simp

lemma cover_eq [CharP F 2] (hf : IsQuad f) {l : F} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    cover f l = (Fintype.card F - 1) * (Fintype.card F - 3 * tau f) + 3 * corrSum f
      - tau f * twist f l := by
  have h1' : l + 1 ≠ 0 := fun h => h1 (CharTwo.add_eq_zero.1 h)
  have inner : ∀ a : Fˣ,
      ∑ y, (1 - chi (f y)) * (1 - chi (f (y + a))) * (1 - chi (f (y + l * a)))
        = (Fintype.card F - 3 * tau f) + corr f a + corr f (l * a) + corr f ((l + 1) * a)
          - tau f * chi (pol f a (l * a)) := by
    intro a
    have s1 := sum_shift (fun x => chi (f x)) (a : F)
    have s2 := sum_shift (fun x => chi (f x)) (l * a)
    have s3 := sum_shift (fun x => chi (f x) * chi (f (x + (l + 1) * a))) (a : F)
    have e : ∀ y : F, y + a + (l + 1) * a = y + l * a := fun y => by
      linear_combination (CharTwo.two_eq_zero : (2 : F) = 0) * (a : F)
    simp only [e] at s3
    have s4 := sum_triple hf (a : F) (l * a)
    have s0 : ∑ _y : F, (1 : ℤ) = Fintype.card F := by simp
    have expand : ∀ y : F,
        (1 - chi (f y)) * (1 - chi (f (y + a))) * (1 - chi (f (y + l * a)))
          = 1 - chi (f y) - chi (f (y + a)) - chi (f (y + l * a))
            + chi (f y) * chi (f (y + a)) + chi (f y) * chi (f (y + l * a))
            + chi (f (y + a)) * chi (f (y + l * a))
            - chi (f y) * chi (f (y + a)) * chi (f (y + l * a)) := fun y => by ring
    rw [sum_congr rfl fun y _ => expand y]
    simp only [sum_sub_distrib, sum_add_distrib]
    unfold corr tau at *
    linarith
  unfold cover
  rw [sum_congr rfl fun a _ => inner a]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [corrSum_mul h0, corrSum_mul h1']
  simp only [sum_const, card_univ, nsmul_eq_mul, card_units_int]
  unfold corrSum twist
  ring

/-! ### The sum of all twists -/

lemma twist_zero (hf : IsQuad f) : twist f 0 = Fintype.card F - 1 := by
  unfold twist
  have : ∀ a : Fˣ, chi (pol f a (0 * a)) = 1 := fun a => by
    rw [zero_mul, pol_comm, mem_radical.1 hf.zero_mem, chi_zero]
  simp only [this, sum_const, card_univ, nsmul_eq_mul, mul_one, card_units_int]

lemma twist_one [CharP F 2] (hf : IsQuad f) : twist f 1 = Fintype.card F - 1 := by
  unfold twist
  have : ∀ a : Fˣ, chi (pol f a (1 * a)) = 1 := fun a => by
    rw [one_mul, pol, CharTwo.add_self_eq_zero, hf.zero, zero_add, CharTwo.add_self_eq_zero,
      chi_zero]
  simp only [this, sum_const, card_univ, nsmul_eq_mul, mul_one, card_units_int]

lemma sum_twist (hf : IsQuad f) :
    ∑ l, twist f l = Fintype.card F * (#(radical f) - 1) := by
  unfold twist
  rw [sum_comm]
  have h : ∀ a : Fˣ, ∑ l, chi (pol f a (l * a))
      = if (a : F) ∈ radical f then (Fintype.card F : ℤ) else 0 := fun a => by
    rw [← sum_chi_pol hf]
    exact Equiv.sum_comp (Units.mulRight a) fun y => chi (pol f a y)
  rw [sum_congr rfl fun a _ => h a]
  have h2 := sum_units fun x : F => if x ∈ radical f then (Fintype.card F : ℤ) else 0
  simp only [hf.zero_mem, ite_true] at h2
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at h2
  linarith

lemma twist_const [CharP F 2] (hf : IsQuad f) {K : ℤ}
    (hK : ∀ l, l ≠ 0 → l ≠ 1 → twist f l = K) :
    2 * ((Fintype.card F : ℤ) - 1) + (Fintype.card F - 2) * K
      = Fintype.card F * (#(radical f) - 1) := by
  rw [← sum_twist hf, ← add_sum_erase univ _ (mem_univ (0 : F)),
    ← add_sum_erase (univ.erase (0 : F)) _ (mem_erase.2 ⟨one_ne_zero, mem_univ _⟩),
    twist_zero hf, twist_one hf]
  have h : ∀ l ∈ (univ.erase (0 : F)).erase 1, twist f l = K := fun l hl =>
    hK l (ne_of_mem_erase (mem_of_mem_erase hl)) (ne_of_mem_erase hl)
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul,
    card_erase_of_mem (mem_erase.2 ⟨one_ne_zero, mem_univ _⟩), card_erase_of_mem (mem_univ _),
    card_univ]
  have : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have e : ((Fintype.card F - 1 - 1 : ℕ) : ℤ) = Fintype.card F - 2 := by omega
  rw [e]
  ring

/-! ### The criterion -/

/-- If tau vanishes or all twists agree, and the support has at least three points, then the orbit
is a 3-design. -/
theorem isThreeDesign_of [CharP F 2] (hf : IsQuad f) (hk : 3 ≤ #(supp f)) {K : ℤ}
    (hK : ∀ l, l ≠ 0 → l ≠ 1 → tau f * twist f l = K) :
    IsThreeDesign (affineOrbit (supp f)) := by
  obtain ⟨T₀, hT₀, hT₀c⟩ := exists_subset_card_eq hk
  have key : ∀ T : Finset F, #T = 3 →
      (inc (supp f) T : ℤ) * 8 = (Fintype.card F - 1) * (Fintype.card F - 3 * tau f)
        + 3 * corrSum f - K := by
    intro T hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hT
    have hd : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    have h0 : (z - x) / (y - x) ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm hxz)) hd
    have h1 : (z - x) / (y - x) ≠ 1 := fun h =>
      hyz (sub_left_injective ((div_eq_one_iff_eq hd).1 h)).symm
    rw [eight_inc hxy, cover_eq hf h0 h1, hK _ h0 h1]
  have cnt : ∀ T : Finset F, #T = 3 →
      #{C ∈ affineOrbit (supp f) | T ⊆ C} = #{C ∈ affineOrbit (supp f) | T₀ ⊆ C} := by
    intro T hT
    have h1 : inc (supp f) T = inc (supp f) T₀ := by
      have a := key T hT
      have b := key T₀ hT₀c
      omega
    rw [inc_eq, inc_eq] at h1
    exact Nat.eq_of_mul_eq_mul_right (stab_pos _) h1
  refine ⟨#(supp f), #{C ∈ affineOrbit (supp f) | T₀ ⊆ C}, hk, ?_, ?_, cnt⟩
  · exact card_pos.2 ⟨supp f, mem_filter.2 ⟨self_mem_orbit _, hT₀⟩⟩
  · intro B hB
    obtain ⟨g, -, rfl⟩ := mem_image.1 hB
    exact card_affImage _ _

/-- In a 3-design all products tau * twist agree. -/
theorem twist_eq_of_isThreeDesign [CharP F 2] (hf : IsQuad f)
    (h : IsThreeDesign (affineOrbit (supp f))) :
    ∃ K, ∀ l, l ≠ 0 → l ≠ 1 → tau f * twist f l = K := by
  obtain ⟨k, m, -, -, -, hm⟩ := h
  refine ⟨(Fintype.card F - 1) * (Fintype.card F - 3 * tau f) + 3 * corrSum f
    - ((m * stab (supp f) : ℕ) : ℤ) * 8, fun l h0 h1 => ?_⟩
  have hT : #({0, 1, l} : Finset F) = 3 :=
    card_eq_three.2 ⟨0, 1, l, zero_ne_one, Ne.symm h0, Ne.symm h1, rfl⟩
  have h2 := eight_inc (f := f) (t₃ := l) (zero_ne_one : (0 : F) ≠ 1)
  rw [inc_eq, hm _ hT, sub_zero, sub_zero, div_one, cover_eq hf h0 h1] at h2
  linarith

lemma card_radical_dvd (hf : IsQuad f) : #(radical f) ∣ Fintype.card F := by
  let R : AddSubgroup F :=
    { carrier := {r | ∀ y, pol f r y = 0}
      add_mem' := fun {a b} ha hb y => by rw [hf.add_left, ha y, hb y, add_zero]
      zero_mem' := mem_radical.1 hf.zero_mem
      neg_mem' := fun {a} ha y => by
        have h := hf.add_left a (-a) y
        rw [add_neg_cancel, mem_radical.1 hf.zero_mem, ha y, zero_add] at h
        exact h.symm }
  have h := AddSubgroup.card_addSubgroup_dvd_card R
  have e : Nat.card R = #(radical f) := Nat.subtype_card (radical f) fun x => mem_radical
  rwa [e, Nat.card_eq_fintype_card] at h

/-- **Criterion.** Let F be a finite field of characteristic two with at least 16 elements and let
f be a quadratic function on F. The affine orbit of the support of f is a 3-design if and only if f
does not vanish on the radical of its polar form, or the radical has exactly two elements and
all twists are equal to -1. -/
theorem isThreeDesign_iff [CharP F 2] (hq : 16 ≤ Fintype.card F) (hf : IsQuad f) :
    IsThreeDesign (affineOrbit (supp f)) ↔
      (∃ r ∈ radical f, f r = 1) ∨
        (#(radical f) = 2 ∧ ∀ l, l ≠ 0 → l ≠ 1 → twist f l = -1) := by
  have hk := two_card_supp f
  have hq' : (16 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨hR, hcon⟩ := hcon
    have hR0 : ∀ r ∈ radical f, f r = 0 := fun r hr => ne_one_eq_zero _ (hR r hr)
    have hsq := tau_sq_of_vanish hf hR0
    have hpos : 0 < #(radical f) := card_pos.2 ⟨0, hf.zero_mem⟩
    have hpos' : (0 : ℤ) < #(radical f) := by exact_mod_cast hpos
    have ht : tau f ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hsq
      have : (0 : ℤ) < Fintype.card F * #(radical f) := mul_pos (by linarith) hpos'
      linarith
    obtain ⟨K, hK⟩ := twist_eq_of_isThreeDesign hf h
    obtain ⟨l₀, h0, h1⟩ : ∃ l₀ : F, l₀ ≠ 0 ∧ l₀ ≠ 1 := by
      by_contra hno
      push Not at hno
      have : (univ : Finset F) ⊆ {0, 1} := fun x _ => by
        by_cases hx : x = 0
        · simp [hx]
        · simp [hno x hx]
      have := (card_le_card this).trans card_le_two
      rw [card_univ] at this
      omega
    have hK' : ∀ l, l ≠ 0 → l ≠ 1 → twist f l = twist f l₀ := fun l a b =>
      mul_left_cancel₀ ht ((hK l a b).trans (hK l₀ h0 h1).symm)
    have hc := twist_const hf hK'
    -- the radical is not the whole field
    have hlt : 2 * #(radical f) ≤ Fintype.card F := by
      obtain ⟨c, hc⟩ := card_radical_dvd hf
      have hc0 : c ≠ 0 := fun hc0 => by simp [hc0] at hc
      have hc1 : c ≠ 1 := fun hc1 => by
        rw [hc1, mul_one] at hc
        have hu : radical f = univ := eq_univ_of_card _ hc.symm
        obtain ⟨k, m, hk3, -, hB, -⟩ := h
        have := hB _ (self_mem_orbit _)
        have he : supp f = ∅ := by
          refine filter_eq_empty_iff.2 fun x _ => ?_
          rw [hR0 x (hu ▸ mem_univ x)]
          decide
        rw [he, card_empty] at this
        omega
      have : 2 ≤ c := by omega
      calc 2 * #(radical f) ≤ c * #(radical f) := Nat.mul_le_mul_right _ this
        _ = Fintype.card F := by rw [hc, mul_comm]
    have hlt' : 2 * (#(radical f) : ℤ) ≤ Fintype.card F := by exact_mod_cast hlt
    have hfac : ((Fintype.card F : ℤ) - 2) * (twist f l₀ - #(radical f) + 3)
        = 2 * #(radical f) - 4 := by linear_combination hc
    have hz : twist f l₀ - #(radical f) + 3 = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos2
      · have : twist f l₀ - #(radical f) + 3 ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ twist f l₀ - #(radical f) + 3 := by omega
        nlinarith
    rw [hz, mul_zero] at hfac
    have h2 : #(radical f) = 2 := by omega
    obtain ⟨l, a, b, c⟩ := hcon h2
    apply c
    rw [hK' l a b]
    omega
  · rintro (⟨r, hr, h1⟩ | ⟨h2, htw⟩)
    · have h0 := tau_eq_zero hr h1
      refine isThreeDesign_of hf ?_ (K := 0) fun l _ _ => by rw [h0, zero_mul]
      rw [h0] at hk
      omega
    · refine isThreeDesign_of hf ?_ (K := -tau f) fun l a b => by rw [htw l a b]; ring
      by_cases hR : ∀ r ∈ radical f, f r = 0
      · have hsq := tau_sq_of_vanish hf hR
        rw [h2] at hsq
        push_cast at hsq
        by_contra hlt
        have h3 : (Fintype.card F : ℤ) - 5 ≤ tau f + 1 := by omega
        nlinarith
      · push Not at hR
        obtain ⟨r, hr, hne⟩ := hR
        rw [tau_eq_zero hr (ne_zero_eq_one _ hne)] at hk
        omega

end LiuDing
