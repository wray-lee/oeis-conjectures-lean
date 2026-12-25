import Proofs.BetaTree
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Conjecture 17 of Claesson, Kitaev and de Mier

`(root, rzero)` and `(rmod, sub)` are jointly equidistributed on β(0,1)-trees with `n` nodes.
Moreover the joint distribution of `(rzero, sub)` is symmetric.
-/

namespace BetaTree

open Finset PowerSeries Tree

/-- `sub` and `rzero`. -/
noncomputable def K {R : Type*} [CommRing R] (x y : R) : PowerSeries R :=
  gf fun T => x ^ T.sub * y ^ T.rzero

lemma K_eq {R : Type*} [CommRing R] (x y : R) :
    K (1 : R) 1 * (K x y - 1) = C x * K x 1 * (K 1 y - 1) := by
  have h : ∀ x : R, K x y = 1 + X * (C x * K x 1 *
      gf fun S => ∑ i ∈ range (S.root + 1), y ^ ((if i = 0 then 1 else 0) + S.rzero)) := by
    intro x
    rw [K, K, ← gf_mul_left, gf_node (u := fun T => x * (x ^ T.sub * 1 ^ T.rzero))
      (v := fun i S => y ^ ((if i = 0 then 1 else 0) + S.rzero))]
    · simp [rzero, sub]
    · intro U i S; simp only [rzero, sub, one_pow]; ring
  rw [h x, h 1]
  simp only [map_one]; ring

lemma H_ne : H (1 : P) 1 ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp [H, constantCoeff_gf, rmod, root] at this

lemma map_G : PowerSeries.map e (G o c) = G 1 c := by simp [G, map_gf]
lemma map_F : PowerSeries.map e (F o c) = F 1 c := by simp [F, map_gf]

/-- `root` and `rmod` are equidistributed, in the outer variable. -/
lemma root_rmod' : H (1 : P) o = H o 1 := by
  let s : P →+* P := Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.C)) o |>.comp
    (Polynomial.evalRingHom 1)
  have h := congrArg (PowerSeries.map s) root_rmod
  have hs : s c = o := by simp [s]
  simpa [H, map_gf, hs] using h

/-- The generating function of `(rmod, sub)` satisfies the equation of `(root, rzero)`. -/
lemma G_eq' : C (o - 1) * (G o c - 1) = X * (H 1 o + C o - 1) *
      (C ((o - 1) * c) * G 1 c + C o * (G o c - G 1 c)) := by
  have g1 := G_eq o c
  have g2 := G_eq (1 : P) c
  have q := H_eq (1 : P) o
  rw [← root_rmod'] at g1
  simp only [sub_self, map_zero, add_zero, map_one, one_mul, map_sub, map_mul] at q ⊢
  refine mul_left_cancel₀ H_ne ?_
  linear_combination (C o - 1 - X * (H (1 : P) o + C o - 1) * C o) * g1
    + X * (H (1 : P) o + C o - 1) * C o * g2 + C c * G 1 c * q

/-- Conjecture 17 for generating functions. -/
theorem F_eq_G : F o c = G o c := by
  by_contra hne
  have hδ : F o c - G o c ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨k, g, hg, -, h0⟩ := exists_order hδ
  have h1 : F 1 c - G 1 c = X ^ k * PowerSeries.map e g := by
    rw [← map_F, ← map_G, ← map_sub, hg]; simp
  have f1 := F_eq o c
  have f2 := G_eq'
  have h2 : C (o - 1) * g = X * ((H 1 o + C o - 1) *
      (C ((o - 1) * c) * PowerSeries.map e g + C o * (g - PowerSeries.map e g))) := by
    refine mul_left_cancel₀ (pow_ne_zero k (X_ne_zero (R := P))) ?_
    linear_combination f1 - f2 - C (o - 1) * hg + X * (H 1 o + C o - 1) * C o * hg
      + X * (H 1 o + C o - 1) * (C ((o - 1) * c) - C o) * h1
  have h3 := congrArg constantCoeff h2
  simp only [map_mul, constantCoeff_C, constantCoeff_X, zero_mul] at h3
  exact (mul_ne_zero o_ne h0) h3

/-- The symmetry of `(rzero, sub)` for generating functions. -/
theorem K_symm : K o c = K c o := by
  have k1 := K_eq o c
  have k2 := K_eq c o
  have k3 := K_eq o 1
  have k4 := K_eq c 1
  have hKG : ∀ x : P, K x 1 = G 1 x := fun x => by simp [K, G]
  have hKF : ∀ x : P, K 1 x = F 1 x := fun x => by simp [K, F]
  have hc : F 1 c = G 1 c := by rw [← map_F, ← map_G, F_eq_G]
  have ho : F 1 o = G 1 o := by
    let s : P →+* P := Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.C)) o |>.comp
      (Polynomial.evalRingHom 1)
    have hs : s c = o := by simp [s]
    have h := congrArg (PowerSeries.map s) hc
    simpa [F, G, map_gf, hs] using h
  rw [hKF c, hc, ← hKG c] at k1
  rw [hKF o, ho, ← hKG o] at k2
  have hM : K (1 : P) 1 ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [K, constantCoeff_gf, sub, rzero] at this
  refine mul_left_cancel₀ (mul_ne_zero hM hM) ?_
  linear_combination K (1 : P) 1 * k1 - K (1 : P) 1 * k2 + C o * K o 1 * k4 - C c * K c 1 * k3

/-! ### Extraction of coefficients -/

lemma coeff_sum (s : Finset Tree) (f g : Tree → ℕ) (a b : ℕ) :
    ((∑ T ∈ s, o ^ f T * c ^ g T : P).coeff a).coeff b =
      (#{T ∈ s | f T = a ∧ g T = b} : ℤ) := by
  have h : ∀ T, ((o ^ f T * c ^ g T : P).coeff a).coeff b =
      if f T = a ∧ g T = b then (1 : ℤ) else 0 := by
    intro T
    rw [mul_comm, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h1 : a = f T
    · by_cases h2 : b = g T <;> simp [h1, h2, Polynomial.coeff_X_pow, eq_comm]
    · simp [h1, Ne.symm h1]
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, sum_congr rfl fun T _ => h T,
    sum_boole]

lemma card_of_gf {f g f' g' : Tree → ℕ}
    (h : gf (fun T => o ^ f T * c ^ g T) = gf fun T => o ^ f' T * c ^ g' T) (n a b : ℕ) :
    Nat.card {T : Tree // T.IsBeta ∧ T.nodes = n ∧ f T = a ∧ g T = b} =
      Nat.card {T : Tree // T.IsBeta ∧ T.nodes = n ∧ f' T = a ∧ g' T = b} := by
  cases n with
  | zero =>
    have h1 : ∀ T : Tree, T.nodes ≠ 0 := fun T => Nat.succ_ne_zero _
    simp [h1]
  | succ n =>
    have key : ∀ f g : Tree → ℕ,
        Nat.card {T : Tree // T.IsBeta ∧ T.nodes = n + 1 ∧ f T = a ∧ g T = b} =
          #{T ∈ B n | f T = a ∧ g T = b} := by
      intro f g
      refine Nat.subtype_card _ fun T => ?_
      simp only [mem_filter, mem_B, nodes, Nat.add_right_cancel_iff, and_assoc]
    rw [key, key]
    have h1 := congrArg (fun p => ((coeff n p).coeff a).coeff b) h
    simp only [gf, coeff_mk, coeff_sum] at h1
    exact_mod_cast h1

/-- **Conjecture 17** of Claesson, Kitaev and de Mier. -/
theorem conjecture17 (n a b : ℕ) :
    Nat.card {T : Tree // T.IsBeta ∧ T.nodes = n ∧ T.root = a ∧ T.rzero = b} =
      Nat.card {T : Tree // T.IsBeta ∧ T.nodes = n ∧ T.rmod = a ∧ T.sub = b} :=
  card_of_gf F_eq_G n a b

/-- The joint distribution of `rzero` and `sub` is symmetric. -/
theorem rzero_sub_symm (n a b : ℕ) :
    Nat.card {T : Tree // T.IsBeta ∧ T.nodes = n ∧ T.sub = a ∧ T.rzero = b} =
      Nat.card {T : Tree // T.IsBeta ∧ T.nodes = n ∧ T.rzero = a ∧ T.sub = b} := by
  refine card_of_gf (f := Tree.sub) (g := Tree.rzero) (f' := Tree.rzero) (g' := Tree.sub) ?_ n a b
  exact K_symm.trans (congrArg gf (funext fun T => mul_comm (c ^ T.sub) (o ^ T.rzero)))

end BetaTree
