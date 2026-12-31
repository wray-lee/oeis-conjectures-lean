import Proofs.ZdgInc
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clique numbers of zero-divisor graphs of `3 × 3` matrices over a finite field

For the field with `q` elements:

* the zero-divisor graph of `M₃(F)` (nonzero zero-divisors, adjacent when one of the two products
  vanishes) has clique number `2 q ^ 2 - q + 2`;
* the compressed zero-divisor graph of Đurić, Jevđenić and Stopar (associatedness classes of all
  matrices) has clique number `2 q + 5`.  This answers the case `n = 3` of Question 3.8 of
  arXiv:1810.02776.  Under the stricter reading in which each vertex of a clique must carry a loop,
  the maximum is `2 q + 2`.
-/

namespace ZdgMat3

open Matrix Finset ZdgInc Projectivization
open scoped Classical

variable {F : Type*} [Field F]

/-- The cross product. -/
def cr (a b : Fin 3 → F) : Fin 3 → F :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem par {a b : Fin 3 → F} (ha : a ≠ 0) (h : cr a b = 0) : ∃ c : F, b = c • a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have h0 : a 1 * b 2 - a 2 * b 1 = 0 := congrFun h 0
  have h1 : a 2 * b 0 - a 0 * b 2 = 0 := congrFun h 1
  have h2 : a 0 * b 1 - a 1 * b 0 = 0 := congrFun h 2
  have key : ∀ j, b j * a i = b i * a j := by
    intro j
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.reduceFinMk] <;>
      first
        | rfl
        | linear_combination h0
        | linear_combination -h0
        | linear_combination h1
        | linear_combination -h1
        | linear_combination h2
        | linear_combination -h2
  refine ⟨b i / a i, funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  exact key j

theorem cr_smul_smul (v : Fin 3 → F) (c d : F) : cr (c • v) (d • v) = 0 := by
  funext j
  fin_cases j <;> simp [cr] <;> ring

theorem cr_orth {a b h : Fin 3 → F} (ha : a ⬝ᵥ h = 0) (hb : b ⬝ᵥ h = 0) : cr (cr a b) h = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at ha hb
  funext j
  fin_cases j <;> simp [cr] <;>
    first
      | linear_combination b 0 * ha - a 0 * hb
      | linear_combination b 1 * ha - a 1 * hb
      | linear_combination b 2 * ha - a 2 * hb

/-- Rank one. -/
def R1 (x : Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∃ u h : Fin 3 → F, u ≠ 0 ∧ h ≠ 0 ∧ x = vecMulVec u h

theorem vmv_ne {u h : Fin 3 → F} (hu : u ≠ 0) (hh : h ≠ 0) : vecMulVec u h ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hh
  intro e
  exact mul_ne_zero hi hj (congrFun (congrFun e i) j)

theorem vmv_mul (u h u' h' : Fin 3 → F) :
    vecMulVec u h * vecMulVec u' h' = (h ⬝ᵥ u') • vecMulVec u h' := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, dotProduct, Fin.sum_univ_three, Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem vmv_mul_eq_zero {u h u' h' : Fin 3 → F} (hu : u ≠ 0) (hh' : h' ≠ 0) :
    vecMulVec u h * vecMulVec u' h' = 0 ↔ h ⬝ᵥ u' = 0 := by
  rw [vmv_mul, smul_eq_zero, or_iff_left (vmv_ne hu hh')]

theorem vmv_left (u h : Fin 3 → F) (z : Matrix (Fin 3) (Fin 3) F) :
    vecMulVec u h * z = vecMulVec u (h ᵥ* z) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Fin.sum_univ_three]
  ring

theorem vmv_right (u h : Fin 3 → F) (z : Matrix (Fin 3) (Fin 3) F) :
    z * vecMulVec u h = vecMulVec (z *ᵥ u) h := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem vmv_eq_zero_right {u h : Fin 3 → F} (hu : u ≠ 0) (e : vecMulVec u h = 0) : h = 0 := by
  by_contra hh
  exact vmv_ne hu hh e

theorem vmv_eq_zero_left {u h : Fin 3 → F} (hh : h ≠ 0) (e : vecMulVec u h = 0) : u = 0 := by
  by_contra hu
  exact vmv_ne hu hh e

theorem r1_of_ker {x : Matrix (Fin 3) (Fin 3) F} (hx : x ≠ 0) {a b : Fin 3 → F}
    (hab : cr a b ≠ 0) (ha : x *ᵥ a = 0) (hb : x *ᵥ b = 0) : R1 x := by
  have : ∀ i, ∃ c : F, x i = c • cr a b := fun i => by
    refine par hab (cr_orth ?_ ?_)
    · rw [dotProduct_comm]; exact congrFun ha i
    · rw [dotProduct_comm]; exact congrFun hb i
  choose c hc using this
  have e : x = vecMulVec c (cr a b) := by
    ext i j
    rw [hc i]
    rfl
  refine ⟨c, cr a b, fun h => hx ?_, hab, e⟩
  rw [e, h]
  ext i j
  simp [vecMulVec_apply]

theorem r1_of_coker {x : Matrix (Fin 3) (Fin 3) F} (hx : x ≠ 0) {a b : Fin 3 → F}
    (hab : cr a b ≠ 0) (ha : a ᵥ* x = 0) (hb : b ᵥ* x = 0) : R1 x := by
  have hx' : xᵀ ≠ 0 := fun h => hx (by simpa using congrArg transpose h)
  obtain ⟨u, h, hu, hh, e⟩ := r1_of_ker hx' hab (by rw [mulVec_transpose]; exact ha)
    (by rw [mulVec_transpose]; exact hb)
  refine ⟨h, u, hh, hu, ?_⟩
  have := congrArg transpose e
  rw [transpose_transpose] at this
  rw [this]
  ext i j
  simp [vecMulVec_apply, mul_comm]

theorem two_cols {y : Matrix (Fin 3) (Fin 3) F} (hy : y ≠ 0) (h1 : ¬R1 y) :
    ∃ a b : Fin 3 → F, cr (y *ᵥ a) (y *ᵥ b) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ : ∃ a, y *ᵥ a ≠ 0 := by
    by_contra h'
    push Not at h'
    refine hy (Matrix.ext fun i j => ?_)
    simpa using congrFun (h' (Pi.single j 1)) i
  have : ∀ j : Fin 3, ∃ c : F, y *ᵥ Pi.single j 1 = c • (y *ᵥ a) := fun j =>
    par ha (h a (Pi.single j 1))
  choose c hc using this
  have e : y = vecMulVec (y *ᵥ a) c := by
    ext i j
    have := congrFun (hc j) i
    simp only [mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, vecMulVec_apply, mul_comm]
  refine h1 ⟨_, c, ha, fun h0 => hy ?_, e⟩
  rw [e, h0]
  ext i j
  simp [vecMulVec_apply]

theorem no22 {x y : Matrix (Fin 3) (Fin 3) F} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : ¬R1 x)
    (h2 : ¬R1 y) : x * y ≠ 0 := by
  intro h
  obtain ⟨a, b, hab⟩ := two_cols hy h2
  exact h1 (r1_of_ker hx hab (by rw [mulVec_mulVec, h, zero_mulVec])
    (by rw [mulVec_mulVec, h, zero_mulVec]))

/-! ### The projective plane -/

abbrev Pt (F : Type*) [Field F] := Projectivization F (Fin 3 → F)

/-- A point lies on a line (both given by homogeneous coordinates). -/
def Inc (p l : Pt F) : Prop := p.rep ⬝ᵥ l.rep = 0

noncomputable def pt (v : Fin 3 → F) : Pt F :=
  if h : v ≠ 0 then mk F v h else mk F (Pi.single 0 1) (by simp)

theorem pt_of {v : Fin 3 → F} (h : v ≠ 0) : pt v = mk F v h := dif_pos h

theorem inc_pt {u h : Fin 3 → F} (hu : u ≠ 0) (hh : h ≠ 0) :
    Inc (pt u) (pt h) ↔ u ⬝ᵥ h = 0 := by
  obtain ⟨a, ea⟩ := exists_smul_eq_mk_rep F u hu
  obtain ⟨b, eb⟩ := exists_smul_eq_mk_rep F h hh
  rw [pt_of hu, pt_of hh, Inc, ← ea, ← eb, Units.smul_def, Units.smul_def, smul_dotProduct,
    dotProduct_smul]
  simp

theorem pt_eq_of_cr {u v : Fin 3 → F} (hu : u ≠ 0) (hv : v ≠ 0) (h : cr u v = 0) :
    pt u = pt v := by
  obtain ⟨c, hc⟩ := par hu h
  rw [pt_of hu, pt_of hv]
  exact ((mk_eq_mk_iff' F _ _ hv hu).2 ⟨c, hc.symm⟩).symm

theorem pt_eq {u v : Fin 3 → F} (hu : u ≠ 0) (hv : v ≠ 0) (h : pt u = pt v) :
    ∃ c : F, c • v = u := by
  rw [pt_of hu, pt_of hv] at h
  exact (mk_eq_mk_iff' F _ _ hu hv).1 h

theorem eq_of_cr_rep {p p' : Pt F} (h : cr p.rep p'.rep = 0) : p = p' := by
  have := pt_eq_of_cr p.rep_nonzero p'.rep_nonzero h
  rwa [pt_of p.rep_nonzero, pt_of p'.rep_nonzero, mk_rep, mk_rep] at this

theorem line_card [Fintype F] (h : Fin 3 → F) (hh : h ≠ 0) (s : Finset (Pt F))
    (hs : ∀ p ∈ s, p.rep ⬝ᵥ h = 0) : s.card ≤ Fintype.card F + 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hh
  set K : Finset (Fin 3 → F) := univ.filter fun v => v ⬝ᵥ h = 0 with hK
  have hKc : K.card ≤ Fintype.card F ^ 2 := by
    have : K.card ≤ (univ : Finset (Fin 2 → F)).card := by
      refine card_le_card_of_injOn (fun v => v ∘ i.succAbove) (fun _ _ => mem_univ _) ?_
      intro v hv w hw e
      rw [hK, mem_coe, mem_filter] at hv hw
      have off : ∀ j, j ≠ i → (v - w) j = 0 := by
        intro j hj
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        exact sub_eq_zero.2 (congrFun e k)
      have d : (v - w) ⬝ᵥ h = 0 := by rw [sub_dotProduct, hv.2, hw.2, sub_zero]
      rw [dotProduct, sum_eq_single i (fun j _ hj => by rw [off j hj, zero_mul])
        (fun h => absurd (mem_univ _) h)] at d
      have di := (mul_eq_zero.1 d).resolve_right hi
      funext j
      by_cases hj : j = i
      · rw [hj]; exact sub_eq_zero.1 di
      · exact sub_eq_zero.1 (off j hj)
    simpa using this
  have h0 : (0 : Fin 3 → F) ∈ K := by simp [hK]
  have hmul : (s ×ˢ (univ : Finset Fˣ)).card ≤ (K.erase 0).card := by
    refine card_le_card_of_injOn (fun x => (x.2 : F) • x.1.rep) ?_ ?_
    · intro x hx
      rw [mem_coe, mem_product] at hx
      rw [mem_coe, mem_erase, hK, mem_filter]
      refine ⟨smul_ne_zero x.2.ne_zero x.1.rep_nonzero, mem_univ _, ?_⟩
      rw [smul_dotProduct, hs _ hx.1, smul_zero]
    · rintro ⟨p, c⟩ _ ⟨p', d⟩ _ e
      dsimp only at e
      have hp : p = p' := by
        have h1 : p.rep = ((c : F)⁻¹ * d) • p'.rep := by
          rw [mul_smul, ← e, inv_smul_smul₀ c.ne_zero]
        have := (mk_eq_mk_iff' F _ _ p.rep_nonzero p'.rep_nonzero).2 ⟨_, h1.symm⟩
        rwa [mk_rep, mk_rep] at this
      subst hp
      have := smul_left_injective F p.rep_nonzero e
      rw [Units.ext this]
  rw [card_product, card_univ, Fintype.card_units, card_erase_of_mem h0] at hmul
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card F = r + 2 := ⟨Fintype.card F - 2, by omega⟩
  rw [hr] at hmul hKc ⊢
  have e1 : r + 2 - 1 = r + 1 := by omega
  rw [e1] at hmul
  have e2 : (r + 2) ^ 2 = (r + 3) * (r + 1) + 1 := by ring
  have : s.card * (r + 1) ≤ (r + 3) * (r + 1) := by omega
  exact Nat.le_of_mul_le_mul_right this (by omega)

theorem plane [Fintype F] : Plane (Inc (F := F)) (Fintype.card F) where
  uniq p p' l l' h1 h2 h3 h4 := by
    by_cases hpp : cr p.rep p'.rep = 0
    · exact .inl (eq_of_cr_rep hpp)
    obtain ⟨c, hc⟩ := par hpp (cr_orth h1 h2)
    obtain ⟨d, hd⟩ := par hpp (cr_orth h3 h4)
    refine .inr (eq_of_cr_rep ?_)
    rw [hc, hd]
    exact cr_smul_smul _ _ _
  line l s hs := line_card l.rep l.rep_nonzero s hs
  point p s hs := line_card p.rep p.rep_nonzero s fun l hl => by
    rw [dotProduct_comm]
    exact hs l hl

/-! ### The configuration of a clique -/

/-- Image point and kernel line of a rank-one matrix. -/
noncomputable def cls (x : Matrix (Fin 3) (Fin 3) F) : Pt F × Pt F :=
  if h : R1 x then (pt h.choose, pt h.choose_spec.choose) else (pt 0, pt 0)

theorem cls_spec {x : Matrix (Fin 3) (Fin 3) F} (h : R1 x) : ∃ u v : Fin 3 → F,
    u ≠ 0 ∧ v ≠ 0 ∧ x = vecMulVec u v ∧ cls x = (pt u, pt v) :=
  ⟨_, _, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.2.2, dif_pos h⟩

theorem mul_iff {x y : Matrix (Fin 3) (Fin 3) F} (hx : R1 x) (hy : R1 y) :
    x * y = 0 ↔ Inc (cls y).1 (cls x).2 := by
  obtain ⟨u, v, hu, hv, e, c⟩ := cls_spec hx
  obtain ⟨u', v', hu', hv', e', c'⟩ := cls_spec hy
  rw [c, c', inc_pt hu' hv, dotProduct_comm]
  conv_lhs => rw [e, e']
  exact vmv_mul_eq_zero hu hv'

theorem cls_eq {x y : Matrix (Fin 3) (Fin 3) F} (hx : R1 x) (hy : R1 y) (h : cls x = cls y) :
    ∃ c : F, c ≠ 0 ∧ x = c • y := by
  obtain ⟨u, v, hu, hv, e, c⟩ := cls_spec hx
  obtain ⟨u', v', hu', hv', e', c'⟩ := cls_spec hy
  rw [c, c', Prod.mk.injEq] at h
  obtain ⟨a, ha⟩ := pt_eq hu hu' h.1
  obtain ⟨b, hb⟩ := pt_eq hv hv' h.2
  have hxy : x = (a * b) • y := by
    conv_lhs => rw [e, ← ha, ← hb]
    conv_rhs => rw [e']
    ext i j
    simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨a * b, fun h0 => ?_, hxy⟩
  rw [h0, zero_smul, e] at hxy
  exact vmv_ne hu hv hxy

/-- A normal of the image and a kernel vector of a singular matrix. -/
noncomputable def zc (z : Matrix (Fin 3) (Fin 3) F) : Pt F × Pt F :=
  (pt (if h : ∃ v ≠ 0, v ᵥ* z = 0 then h.choose else 0),
    pt (if h : ∃ v ≠ 0, z *ᵥ v = 0 then h.choose else 0))

theorem config (S : Finset (Matrix (Fin 3) (Fin 3) F)) (h0 : ∀ x ∈ S, x ≠ 0)
    (hs : ∀ x ∈ S, x.det = 0) (hadj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x * y = 0 ∨ y * x = 0) :
    ∃ (A B : Finset (Pt F × Pt F)) (Z : Finset (Pt F × Pt F)), Cfg Inc A B Z ∧
      (∀ x ∈ S.filter R1, cls x ∈ A ∪ B) ∧ Disjoint A B ∧ (S.filter fun x => ¬R1 x).card = Z.card := by
  set C := (S.filter R1).image cls with hC
  have hU : (C.filter fun p => Inc p.1 p.2) ∪ (C.filter fun p => ¬Inc p.1 p.2) = C :=
    filter_union_filter_not_eq _ _
  have pre : ∀ a ∈ C, ∃ x ∈ S, R1 x ∧ cls x = a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    rw [mem_filter] at hx
    exact ⟨x, hx.1, hx.2, rfl⟩
  have two : (S.filter fun x => ¬R1 x).card ≤ 1 := by
    refine card_le_one.2 fun x hx y hy => ?_
    rw [mem_filter] at hx hy
    by_contra hne
    rcases hadj x hx.1 y hy.1 hne with h | h
    · exact no22 (h0 x hx.1) (h0 y hy.1) hx.2 hy.2 h
    · exact no22 (h0 y hy.1) (h0 x hx.1) hy.2 hx.2 h
  refine ⟨C.filter fun p => Inc p.1 p.2, C.filter fun p => ¬Inc p.1 p.2,
    (S.filter fun x => ¬R1 x).image zc, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun x hx => (mem_filter.1 hx).2
  · exact fun x hx => (mem_filter.1 hx).2
  · intro a ha b hb hab
    rw [hU] at ha hb
    obtain ⟨x, hx, rx, rfl⟩ := pre a ha
    obtain ⟨y, hy, ry, rfl⟩ := pre b hb
    rcases hadj x hx y hy (fun h => hab (h ▸ rfl)) with h | h
    · exact .inr ((mul_iff rx ry).1 h)
    · exact .inl ((mul_iff ry rx).1 h)
  · exact le_trans card_image_le two
  · intro w hw a ha
    rw [hU] at ha
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
    rw [mem_filter] at hz
    obtain ⟨x, hx, rx, rfl⟩ := pre a ha
    obtain ⟨u, v, hu, hv, e, c⟩ := cls_spec rx
    have hL : ∃ n ≠ 0, n ᵥ* z = 0 := exists_vecMul_eq_zero_iff.2 (hs z hz.1)
    have hR : ∃ k ≠ 0, z *ᵥ k = 0 := exists_mulVec_eq_zero_iff.2 (hs z hz.1)
    have z1 : (zc z).1 = pt hL.choose := by rw [zc, dif_pos hL]
    have z2 : (zc z).2 = pt hR.choose := by rw [zc, dif_pos hR]
    have hne : x ≠ z := fun h => hz.2 (h ▸ rx)
    rw [c, z1, z2]
    rcases hadj x hx z hz.1 hne with h | h
    · left
      rw [e, vmv_left] at h
      have hvz := vmv_eq_zero_right hu h
      refine pt_eq_of_cr hv hL.choose_spec.1 ?_
      by_contra hc
      exact hz.2 (r1_of_coker (h0 z hz.1) hc hvz hL.choose_spec.2)
    · right
      rw [e, vmv_right] at h
      have hzu := vmv_eq_zero_left hv h
      refine pt_eq_of_cr hu hR.choose_spec.1 ?_
      by_contra hc
      exact hz.2 (r1_of_ker (h0 z hz.1) hc hzu hR.choose_spec.2)
  · intro x hx
    rw [hU]
    exact mem_image_of_mem _ hx
  · exact disjoint_filter_filter_not _ _ _
  · exact (card_image_of_injOn fun x hx y hy _ => card_le_one.1 two x hx y hy).symm

theorem eq_zero_of_det {x y : Matrix (Fin 3) (Fin 3) F} (hx : x.det ≠ 0)
    (h : x * y = 0 ∨ y * x = 0) : y = 0 := by
  have u : IsUnit x := (isUnit_iff_isUnit_det x).2 (isUnit_iff_ne_zero.2 hx)
  rcases h with h | h
  · exact u.mul_left_cancel (h.trans (mul_zero x).symm)
  · exact u.mul_right_cancel (h.trans (zero_mul x).symm)

/-! ### The two graphs -/

/-- Nonzero zero-divisors. -/
def IsVertex (x : Matrix (Fin 3) (Fin 3) F) : Prop := x ≠ 0 ∧ ∃ y ≠ 0, x * y = 0 ∨ y * x = 0

/-- The zero-divisor graph of `M₃(F)`. -/
def mzdg (F : Type*) [Field F] : SimpleGraph {x : Matrix (Fin 3) (Fin 3) F // IsVertex x} :=
  SimpleGraph.fromRel fun x y => x.1 * y.1 = 0

/-- Associatedness: `x = y u = v y` with units `u`, `v`. -/
def Assoc (x y : Matrix (Fin 3) (Fin 3) F) : Prop :=
  (∃ u : (Matrix (Fin 3) (Fin 3) F)ˣ, x = y * u) ∧ ∃ v : (Matrix (Fin 3) (Fin 3) F)ˣ, x = v * y

instance assocSetoid (F : Type*) [Field F] : Setoid (Matrix (Fin 3) (Fin 3) F) where
  r := Assoc
  iseqv := by
    refine ⟨fun x => ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩, ?_, ?_⟩
    · rintro x y ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      exact ⟨⟨u⁻¹, by rw [hu, Units.mul_inv_cancel_right]⟩,
        ⟨v⁻¹, by rw [hv, Units.inv_mul_cancel_left]⟩⟩
    · rintro x y z ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩
      exact ⟨⟨u' * u, by rw [hu, hu', Units.val_mul, mul_assoc]⟩,
        ⟨v * v', by rw [hv, hv', Units.val_mul, mul_assoc]⟩⟩

/-- The compressed zero-divisor graph `Θ̄(M₃(F))`. -/
def czdg (F : Type*) [Field F] : SimpleGraph (Quotient (assocSetoid F)) :=
  SimpleGraph.fromRel fun a b => ∃ x y, Quotient.mk _ x = a ∧ Quotient.mk _ y = b ∧ x * y = 0

theorem mul_eq_zero_of_assoc {x x' y y' : Matrix (Fin 3) (Fin 3) F} (hx : Assoc x' x)
    (hy : Assoc y' y) (h : x * y = 0) : x' * y' = 0 := by
  obtain ⟨v, hv⟩ := hx.2
  obtain ⟨u, hu⟩ := hy.1
  rw [hv, hu, mul_assoc, ← mul_assoc x, h, zero_mul, mul_zero]

theorem czdg_out {a b : Quotient (assocSetoid F)} (h : (czdg F).Adj a b) :
    a.out * b.out = 0 ∨ b.out * a.out = 0 := by
  have out : ∀ (x : Matrix (Fin 3) (Fin 3) F) (a : Quotient (assocSetoid F)),
      Quotient.mk _ x = a → Assoc a.out x := fun x a e =>
    Quotient.exact ((Quotient.out_eq a).trans e.symm)
  rcases h.2 with ⟨x, y, hx, hy, e⟩ | ⟨x, y, hx, hy, e⟩
  · exact .inl (mul_eq_zero_of_assoc (out x a hx) (out y b hy) e)
  · exact .inr (mul_eq_zero_of_assoc (out x b hx) (out y a hy) e)

theorem assoc_smul {x y : Matrix (Fin 3) (Fin 3) F} {c : F} (hc : c ≠ 0) (h : x = c • y) :
    Assoc x y := by
  let u : (Matrix (Fin 3) (Fin 3) F)ˣ :=
    ⟨c • 1, c⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, mul_one],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, mul_one]⟩
  exact ⟨⟨u, by simp [u, h]⟩, ⟨u, by simp [u, h]⟩⟩

theorem assoc_r1 {a b c d : Fin 3 → F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Assoc (vecMulVec a b) (vecMulVec c d)) :
    ∃ l : F, l ≠ 0 ∧ vecMulVec a b = l • vecMulVec c d := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  rw [vmv_left] at hu
  rw [vmv_right] at hv
  have ea : a = ((d ᵥ* (u : Matrix (Fin 3) (Fin 3) F)) j / b j) • c := by
    funext k
    have := congrFun (congrFun hu k) j
    rw [vecMulVec_apply, vecMulVec_apply] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, this, mul_comm]
  have eb : b = (((v : Matrix (Fin 3) (Fin 3) F) *ᵥ c) i / a i) • d := by
    funext k
    have := congrFun (congrFun hv i) k
    rw [vecMulVec_apply, vecMulVec_apply] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, ← this, mul_comm]
  have e : vecMulVec a b = (((d ᵥ* (u : Matrix (Fin 3) (Fin 3) F)) j / b j) *
      (((v : Matrix (Fin 3) (Fin 3) F) *ᵥ c) i / a i)) • vecMulVec c d := by
    generalize (d ᵥ* (u : Matrix (Fin 3) (Fin 3) F)) j / b j = s at ea ⊢
    generalize ((v : Matrix (Fin 3) (Fin 3) F) *ᵥ c) i / a i = t at eb ⊢
    ext k m
    rw [vecMulVec_apply, ea, eb]
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨_, fun h0 => ?_, e⟩
  rw [h0, zero_smul] at e
  exact vmv_ne ha hb e

/-! ### The extremal family -/

def e (i : Fin 3) : Fin 3 → F := Pi.single i 1

theorem e_ne (i : Fin 3) : (e i : Fin 3 → F) ≠ 0 := by simp [e]

noncomputable def T1 [Fintype F] : Finset (Matrix (Fin 3) (Fin 3) F) :=
  (univ.filter fun h : Fin 3 → F => h 0 = 0 ∧ h ≠ 0).image fun h => vecMulVec (e 0) h

noncomputable def T2 [Fintype F] : Finset (Matrix (Fin 3) (Fin 3) F) :=
  (univ.filter fun u : Fin 3 → F => u 2 = 0 ∧ u 1 ≠ 0).image fun u => vecMulVec u (e 2)

noncomputable def T3 : Finset (Matrix (Fin 3) (Fin 3) F) :=
  univ.image fun i : Fin 3 => vecMulVec (e i) (e i)

theorem mem_T1 [Fintype F] {x : Matrix (Fin 3) (Fin 3) F} (hx : x ∈ (T1 : Finset _)) :
    ∃ h : Fin 3 → F, h 0 = 0 ∧ h ≠ 0 ∧ x = vecMulVec (e 0) h := by
  obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
  rw [mem_filter] at hh
  exact ⟨h, hh.2.1, hh.2.2, rfl⟩

theorem mem_T2 [Fintype F] {x : Matrix (Fin 3) (Fin 3) F} (hx : x ∈ (T2 : Finset _)) :
    ∃ u : Fin 3 → F, u 2 = 0 ∧ u 1 ≠ 0 ∧ u ≠ 0 ∧ x = vecMulVec u (e 2) := by
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
  rw [mem_filter] at hu
  exact ⟨u, hu.2.1, hu.2.2, fun h => hu.2.2 (by rw [h]; rfl), rfl⟩

theorem mem_T3 {x : Matrix (Fin 3) (Fin 3) F} (hx : x ∈ (T3 : Finset _)) :
    ∃ i : Fin 3, x = vecMulVec (e i) (e i) := by
  obtain ⟨i, _, rfl⟩ := mem_image.1 hx
  exact ⟨i, rfl⟩

theorem L_adj [Fintype F] : ∀ x ∈ (T1 ∪ T2 ∪ T3 : Finset (Matrix (Fin 3) (Fin 3) F)),
    ∀ y ∈ (T1 ∪ T2 ∪ T3 : Finset (Matrix (Fin 3) (Fin 3) F)), x ≠ y → x * y = 0 ∨ y * x = 0 := by
  intro x hx y hy hxy
  have mk' : ∀ a b c d : Fin 3 → F, x = vecMulVec a b → y = vecMulVec c d →
      b ⬝ᵥ c = 0 ∨ d ⬝ᵥ a = 0 → x * y = 0 ∨ y * x = 0 := by
    rintro a b c d rfl rfl (h | h)
    · left; rw [vmv_mul, h, zero_smul]
    · right; rw [vmv_mul, h, zero_smul]
  simp only [mem_union] at hx hy
  rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
  · obtain ⟨h, h0, _, ex⟩ := mem_T1 hx
    obtain ⟨h', h0', _, ey⟩ := mem_T1 hy
    exact mk' _ _ _ _ ex ey (.inl (by simp [e, h0]))
  · obtain ⟨h, h0, _, ex⟩ := mem_T1 hx
    obtain ⟨u, u2, _, _, ey⟩ := mem_T2 hy
    exact mk' _ _ _ _ ex ey (.inr (by simp [e]))
  · obtain ⟨h, h0, _, ex⟩ := mem_T1 hx
    obtain ⟨i, ey⟩ := mem_T3 hy
    refine mk' _ _ _ _ ex ey ?_
    by_cases hi : i = 0
    · exact .inl (by simp [e, hi, h0])
    · exact .inr (by simp [e, hi, Ne.symm hi])
  · obtain ⟨u, u2, _, _, ex⟩ := mem_T2 hx
    obtain ⟨h, h0, _, ey⟩ := mem_T1 hy
    exact mk' _ _ _ _ ex ey (.inl (by simp [e]))
  · obtain ⟨u, u2, _, _, ex⟩ := mem_T2 hx
    obtain ⟨u', u2', _, _, ey⟩ := mem_T2 hy
    exact mk' _ _ _ _ ex ey (.inl (by simp [e, u2']))
  · obtain ⟨u, u2, _, _, ex⟩ := mem_T2 hx
    obtain ⟨i, ey⟩ := mem_T3 hy
    refine mk' _ _ _ _ ex ey ?_
    by_cases hi : i = 2
    · exact .inr (by simp [e, hi, u2])
    · exact .inl (by simp [e, hi, Ne.symm hi])
  · obtain ⟨i, ex⟩ := mem_T3 hx
    obtain ⟨h, h0, _, ey⟩ := mem_T1 hy
    refine mk' _ _ _ _ ex ey ?_
    by_cases hi : i = 0
    · exact .inr (by simp [e, hi, h0])
    · exact .inl (by simp [e, hi, Ne.symm hi])
  · obtain ⟨i, ex⟩ := mem_T3 hx
    obtain ⟨u, u2, _, _, ey⟩ := mem_T2 hy
    refine mk' _ _ _ _ ex ey ?_
    by_cases hi : i = 2
    · exact .inl (by simp [e, hi, u2])
    · exact .inr (by simp [e, hi, Ne.symm hi])
  · obtain ⟨i, ex⟩ := mem_T3 hx
    obtain ⟨j, ey⟩ := mem_T3 hy
    have hij : i ≠ j := fun h => hxy (by rw [ex, ey, h])
    exact mk' _ _ _ _ ex ey (.inl (by simp [e, hij, Ne.symm hij]))

theorem T3_entry {i j : Fin 3} {c : F}
    (h : vecMulVec (e i) (e i) = c • (vecMulVec (e j) (e j) : Matrix (Fin 3) (Fin 3) F)) :
    i = j := by
  by_contra hij
  have := congrFun (congrFun h i) i
  simp [e, vecMulVec_apply, hij] at this

theorem T3_sq (i : Fin 3) :
    (vecMulVec (e i) (e i) * vecMulVec (e i) (e i) : Matrix (Fin 3) (Fin 3) F) ≠ 0 := by
  rw [Ne, vmv_mul_eq_zero (e_ne i) (e_ne i)]
  simp [e]

theorem flag_sq [Fintype F] {x : Matrix (Fin 3) (Fin 3) F}
    (hx : x ∈ (T1 ∪ T2 : Finset (Matrix (Fin 3) (Fin 3) F))) :
    ∃ a b : Fin 3 → F, a ≠ 0 ∧ b ≠ 0 ∧ b ⬝ᵥ a = 0 ∧ x = vecMulVec a b := by
  rcases mem_union.1 hx with hx | hx
  · obtain ⟨h, h0, hh, rfl⟩ := mem_T1 hx
    exact ⟨e 0, h, e_ne 0, hh, by simp [e, h0], rfl⟩
  · obtain ⟨u, u2, _, hu, rfl⟩ := mem_T2 hx
    exact ⟨u, e 2, hu, e_ne 2, by simp [e, u2], rfl⟩

section Card

variable [Fintype F]

theorem T1_card : (T1 : Finset (Matrix (Fin 3) (Fin 3) F)).card + 1 = Fintype.card F ^ 2 := by
  have inj : Function.Injective fun h : Fin 3 → F => vecMulVec (e 0 : Fin 3 → F) h := by
    intro a b h
    funext j
    simpa [e, vecMulVec_apply] using congrFun (congrFun h 0) j
  have h1 : (univ.filter fun h : Fin 3 → F => h 0 = 0).card = Fintype.card F ^ 2 := by
    have : (univ.filter fun h : Fin 3 → F => h 0 = 0)
        = (univ : Finset (Fin 2 → F)).image fun v => Fin.cons 0 v := by
      ext h
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h0
        exact ⟨Fin.tail h, by rw [← h0, Fin.cons_self_tail]⟩
      · rintro ⟨v, rfl⟩
        rfl
    rw [this, card_image_of_injective _ (Fin.cons_right_injective (α := fun _ => F) 0)]
    simp
  have h2 : (univ.filter fun h : Fin 3 → F => h 0 = 0 ∧ h ≠ 0)
      = (univ.filter fun h : Fin 3 → F => h 0 = 0).erase 0 := by
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    exact and_comm
  rw [T1, card_image_of_injective _ inj, h2, card_erase_add_one (by simp), h1]

theorem T2_card : (T2 : Finset (Matrix (Fin 3) (Fin 3) F)).card
    = Fintype.card F * (Fintype.card F - 1) := by
  have inj : Function.Injective fun u : Fin 3 → F => vecMulVec u (e 2 : Fin 3 → F) := by
    intro a b h
    funext j
    simpa [e, vecMulVec_apply] using congrFun (congrFun h j) 2
  have : (univ.filter fun u : Fin 3 → F => u 2 = 0 ∧ u 1 ≠ 0)
      = (univ : Finset (F × Fˣ)).image fun p => ![p.1, (p.2 : F), 0] := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨u2, u1⟩
      refine ⟨(u 0, Units.mk0 (u 1) u1), ?_⟩
      funext j
      fin_cases j <;> simp [u2]
    · rintro ⟨p, rfl⟩
      exact ⟨rfl, p.2.ne_zero⟩
  have inj2 : Function.Injective fun p : F × Fˣ => ![p.1, (p.2 : F), 0] := by
    intro a b h
    refine Prod.ext ?_ (Units.ext ?_)
    · exact congrFun h 0
    · exact congrFun h 1
  rw [T2, card_image_of_injective _ inj, this, card_image_of_injective _ inj2, card_univ,
    Fintype.card_prod, Fintype.card_units]

theorem T3_card : (T3 : Finset (Matrix (Fin 3) (Fin 3) F)).card = 3 := by
  rw [T3, card_image_of_injective]
  · simp
  intro i j h
  exact T3_entry (c := (1 : F)) (by rw [one_smul]; exact h)

theorem d12 : Disjoint (T1 : Finset (Matrix (Fin 3) (Fin 3) F)) T2 := by
  refine disjoint_left.2 fun x h1 h2 => ?_
  obtain ⟨h, _, _, ex⟩ := mem_T1 h1
  obtain ⟨u, _, u1, _, ey⟩ := mem_T2 h2
  have := congrFun (congrFun (ex.symm.trans ey) 1) 2
  simp [e, vecMulVec_apply] at this
  exact u1 this.symm

theorem d123 : Disjoint (T1 ∪ T2 : Finset (Matrix (Fin 3) (Fin 3) F)) T3 := by
  refine disjoint_left.2 fun x h1 h2 => ?_
  obtain ⟨a, b, ha, hb, hab, ex⟩ := flag_sq h1
  obtain ⟨i, ey⟩ := mem_T3 h2
  refine T3_sq (F := F) i ?_
  rw [← ey, ex, vmv_mul, hab, zero_smul]

theorem T12_card : (T1 ∪ T2 : Finset (Matrix (Fin 3) (Fin 3) F)).card
    = (2 * Fintype.card F + 1) * (Fintype.card F - 1) := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h1 := T1_card (F := F)
  rw [card_union_of_disjoint d12, T2_card]
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card F = r + 2 := ⟨Fintype.card F - 2, by omega⟩
  rw [hr] at h1 ⊢
  have e1 : r + 2 - 1 = r + 1 := by omega
  rw [e1]
  have e2 : (2 * (r + 2) + 1) * (r + 1) + 1 = (r + 2) ^ 2 + (r + 2) * (r + 1) := by ring
  omega

end Card

theorem card_I12 [Fintype F] : 2 * Fintype.card F + 1 ≤
    ((T1 ∪ T2 : Finset (Matrix (Fin 3) (Fin 3) F)).image (Quotient.mk (assocSetoid F))).card := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set f : Matrix (Fin 3) (Fin 3) F → Quotient (assocSetoid F) := Quotient.mk _ with hf
  have exact' : ∀ x y, f x = f y → Assoc x y := fun x y h => Quotient.exact h
  have h := card_le_mul_card_image (f := f) (T1 ∪ T2 : Finset (Matrix (Fin 3) (Fin 3) F))
    (Fintype.card F - 1) (fun a _ => by
      rcases ((T1 ∪ T2 : Finset (Matrix (Fin 3) (Fin 3) F)).filter fun x => f x = a)
        |>.eq_empty_or_nonempty with he | ⟨x0, hx0⟩
      · rw [he]; simp
      have sub : ((T1 ∪ T2 : Finset (Matrix (Fin 3) (Fin 3) F)).filter fun x => f x = a)
          ⊆ (univ : Finset Fˣ).image fun c : Fˣ => (c : F) • x0 := by
        intro x hx
        rw [mem_filter] at hx hx0
        have as := exact' x x0 (hx.2.trans hx0.2.symm)
        obtain ⟨a1, b1, ha1, hb1, _, e1⟩ := flag_sq hx.1
        obtain ⟨a2, b2, _, _, _, e2⟩ := flag_sq hx0.1
        rw [e1, e2] at as
        obtain ⟨l, hl, el⟩ := assoc_r1 ha1 hb1 as
        exact mem_image.2 ⟨Units.mk0 l hl, mem_univ _, by rw [e1, e2, el]; rfl⟩
      refine le_trans (card_le_card sub) (le_trans card_image_le ?_)
      rw [card_univ, Fintype.card_units])
  rw [T12_card, mul_comm] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

/-! ### The theorems -/

/-- The clique number of the zero-divisor graph of `M₃(F_q)`. -/
theorem cliqueNum_mzdg [Fintype F] :
    (mzdg F).cliqueNum = 2 * Fintype.card F ^ 2 - Fintype.card F + 2 := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card F = r + 2 := ⟨Fintype.card F - 2, by omega⟩
  have target : 2 * Fintype.card F ^ 2 - Fintype.card F + 2
      = (2 * Fintype.card F + 1) * (Fintype.card F - 1) + 3 := by
    rw [hr]
    have e1 : r + 2 - 1 = r + 1 := by omega
    have e2 : 2 * (r + 2) ^ 2 = (2 * (r + 2) + 1) * (r + 1) + 1 + (r + 2) := by ring
    rw [e1]
    omega
  rw [target]
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (mzdg F).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    set S := s.image Subtype.val with hS
    have hcard : S.card = s.card := card_image_of_injective _ Subtype.val_injective
    rw [← hcard]
    have mem : ∀ x ∈ S, ∃ v ∈ s, v.1 = x := fun x hx => mem_image.1 hx
    have h0 : ∀ x ∈ S, x ≠ 0 := fun x hx => by
      obtain ⟨v, _, rfl⟩ := mem x hx
      exact v.2.1
    have hdet : ∀ x ∈ S, x.det = 0 := fun x hx => by
      obtain ⟨v, _, rfl⟩ := mem x hx
      obtain ⟨y, hy, h⟩ := v.2.2
      by_contra hd
      exact hy (eq_zero_of_det hd h)
    have hadj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x * y = 0 ∨ y * x = 0 := by
      intro x hx y hy hxy
      obtain ⟨v, hv, rfl⟩ := mem x hx
      obtain ⟨w, hw, rfl⟩ := mem y hy
      exact (hs.isClique hv hw fun h => hxy (h ▸ rfl)).2
    obtain ⟨A, B, Z, c, hm, hdis, hZ⟩ := config S h0 hdet hadj
    have hsplit := card_filter_add_card_filter_not (s := S) R1
    have h1 : (S.filter R1).card ≤ (Fintype.card F - 1) * A.card + B.card := by
      rw [card_eq_sum_card_fiberwise (f := cls) (t := A ∪ B) hm, sum_union hdis]
      refine Nat.add_le_add ?_ ?_
      · rw [mul_comm]
        refine sum_le_card_nsmul _ _ _ fun a _ => ?_
        rcases ((S.filter R1).filter fun x => cls x = a).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
        · rw [he]; simp
        have sub : ((S.filter R1).filter fun x => cls x = a)
            ⊆ (univ : Finset Fˣ).image fun c : Fˣ => (c : F) • x0 := by
          intro x hx
          rw [mem_filter] at hx hx0
          obtain ⟨c, hc, e⟩ := cls_eq (mem_filter.1 hx.1).2 (mem_filter.1 hx0.1).2
            (hx.2.trans hx0.2.symm)
          exact mem_image.2 ⟨Units.mk0 c hc, mem_univ _, e.symm⟩
        refine le_trans (card_le_card sub) (le_trans card_image_le ?_)
        rw [card_univ, Fintype.card_units]
      · rw [card_eq_sum_ones]
        refine sum_le_sum fun a ha => card_le_one.2 fun x hx y hy => ?_
        rw [mem_filter] at hx hy
        have rx := (mem_filter.1 hx.1).2
        have ry := (mem_filter.1 hy.1).2
        by_contra hne
        have na := c.anti a ha
        rcases hadj x (mem_filter.1 hx.1).1 y (mem_filter.1 hy.1).1 hne with h | h
        · rw [mul_iff rx ry, hx.2, hy.2] at h
          exact na h
        · rw [mul_iff ry rx, hx.2, hy.2] at h
          exact na h
    have hb := (bound plane c h2 (Fintype.card F - 1) (by omega)).2
    omega
  · set L : Finset (Matrix (Fin 3) (Fin 3) F) := T1 ∪ T2 ∪ T3 with hL
    have hcard : L.card = (2 * Fintype.card F + 1) * (Fintype.card F - 1) + 3 := by
      rw [hL, card_union_of_disjoint d123, T12_card, T3_card]
    have nz : ∀ x ∈ L, x ≠ 0 := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨a, b, ha, hb, _, rfl⟩ := flag_sq hx
        exact vmv_ne ha hb
      · obtain ⟨i, rfl⟩ := mem_T3 hx
        exact vmv_ne (e_ne i) (e_ne i)
    have vert : ∀ x ∈ L, IsVertex x := by
      intro x hx
      obtain ⟨y, hy, hne⟩ := exists_mem_ne (show 1 < L.card by omega) x
      exact ⟨nz x hx, y, nz y hy, L_adj x hx y hy hne.symm⟩
    have hsub : (L.subtype IsVertex).card = L.card := by
      rw [card_subtype, filter_true_of_mem vert]
    rw [← hcard, ← hsub]
    refine SimpleGraph.IsClique.card_le_cliqueNum (t := L.subtype IsVertex) ?_
    intro v hv w hw hvw
    rw [mem_coe, mem_subtype] at hv hw
    exact ⟨hvw, L_adj _ hv _ hw fun h => hvw (Subtype.ext h)⟩

/-- The clique number of the compressed zero-divisor graph of `M₃(F_q)`. -/
theorem cliqueNum_czdg [Fintype F] : (czdg F).cliqueNum = 2 * Fintype.card F + 5 := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (czdg F).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    set R := s.image Quotient.out with hR
    have hcard : R.card = s.card := card_image_of_injective _ Quotient.out_injective
    rw [← hcard]
    have hadj : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → x * y = 0 ∨ y * x = 0 := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
      exact czdg_out (hs.isClique ha hb fun h => hxy (h ▸ rfl))
    have inj : ∀ x ∈ R, ∀ y ∈ R, Assoc x y → x = y := by
      intro x hx y hy h
      obtain ⟨a, _, rfl⟩ := mem_image.1 hx
      obtain ⟨b, _, rfl⟩ := mem_image.1 hy
      have : a = b := by
        rw [← Quotient.out_eq a, ← Quotient.out_eq b]
        exact Quotient.sound h
      rw [this]
    by_cases hu : ∃ x ∈ R, x.det ≠ 0
    · obtain ⟨x, hx, hd⟩ := hu
      have sub : R ⊆ {x, 0} := by
        intro y hy
        rw [mem_insert, mem_singleton]
        by_cases h : y = x
        · exact .inl h
        exact .inr (eq_zero_of_det hd (hadj x hx y hy (Ne.symm h)))
      have := le_trans (card_le_card sub) card_le_two
      omega
    push Not at hu
    set S := R.erase 0 with hS
    have hRS : R.card ≤ S.card + 1 := by
      rw [hS]
      have := pred_card_le_card_erase (s := R) (a := 0)
      omega
    have h0 : ∀ x ∈ S, x ≠ 0 := fun x hx => (mem_erase.1 hx).1
    have hSR : ∀ x ∈ S, x ∈ R := fun x hx => (mem_erase.1 hx).2
    obtain ⟨A, B, Z, c, hm, hdis, hZ⟩ := config S h0 (fun x hx => hu x (hSR x hx))
      (fun x hx y hy => hadj x (hSR x hx) y (hSR y hy))
    have hsplit := card_filter_add_card_filter_not (s := S) R1
    have h1 : (S.filter R1).card ≤ A.card + B.card := by
      rw [← card_union_of_disjoint hdis]
      refine card_le_card_of_injOn cls (fun x hx => hm x hx) ?_
      intro x hx y hy h
      rw [mem_coe, mem_filter] at hx hy
      obtain ⟨l, hl, e⟩ := cls_eq hx.2 hy.2 h
      exact inj x (hSR x hx.1) y (hSR y hy.1) (assoc_smul hl e)
    have hb := (bound plane c h2 1 le_rfl).2
    omega
  · set f : Matrix (Fin 3) (Fin 3) F → Quotient (assocSetoid F) := Quotient.mk _ with hf
    set L : Finset (Matrix (Fin 3) (Fin 3) F) := T1 ∪ T2 ∪ T3 with hL
    set I12 := (T1 ∪ T2 : Finset (Matrix (Fin 3) (Fin 3) F)).image f with h12
    set I3 := (T3 : Finset (Matrix (Fin 3) (Fin 3) F)).image f with h3
    have exact' : ∀ x y, f x = f y → Assoc x y := fun x y h => Quotient.exact h
    have nz : ∀ x ∈ L, f x ≠ f 0 := by
      intro x hx h
      obtain ⟨u, hu⟩ := (exact' _ _ h).1
      rw [zero_mul] at hu
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨a, b, ha, hb, _, rfl⟩ := flag_sq hx
        exact vmv_ne ha hb hu
      · obtain ⟨i, rfl⟩ := mem_T3 hx
        exact vmv_ne (e_ne i) (e_ne i) hu
    have c12 : 2 * Fintype.card F + 1 ≤ I12.card := card_I12
    have c3 : I3.card = 3 := by
      rw [h3, card_image_of_injOn, T3_card]
      intro x hx y hy h
      obtain ⟨i, rfl⟩ := mem_T3 hx
      obtain ⟨j, rfl⟩ := mem_T3 hy
      obtain ⟨l, _, el⟩ := assoc_r1 (e_ne i) (e_ne i) (exact' _ _ h)
      rw [T3_entry el]
    have dis : Disjoint I12 I3 := by
      refine disjoint_left.2 fun a ha ha' => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, h⟩ := mem_image.1 ha'
      obtain ⟨i, rfl⟩ := mem_T3 hy
      obtain ⟨a1, b1, _, _, hab, e1⟩ := flag_sq hx
      have as := exact' _ _ h
      rw [e1] at as
      obtain ⟨l, hl, el⟩ := assoc_r1 (e_ne i) (e_ne i) as
      refine T3_sq (F := F) i ?_
      rw [el, smul_mul_smul_comm, vmv_mul, hab, zero_smul, smul_zero]
    have h0n : f 0 ∉ I12 ∪ I3 := by
      intro h
      rcases mem_union.1 h with h | h
      · obtain ⟨x, hx, e⟩ := mem_image.1 h
        exact nz x (mem_union_left _ hx) e
      · obtain ⟨x, hx, e⟩ := mem_image.1 h
        exact nz x (mem_union_right _ hx) e
    have rep : ∀ a ∈ insert (f 0) (I12 ∪ I3), ∃ x, f x = a ∧ (x = 0 ∨ x ∈ L) := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact ⟨0, rfl, .inl rfl⟩
      rcases mem_union.1 ha with ha | ha
      · obtain ⟨x, hx, e⟩ := mem_image.1 ha
        exact ⟨x, e, .inr (mem_union_left _ hx)⟩
      · obtain ⟨x, hx, e⟩ := mem_image.1 ha
        exact ⟨x, e, .inr (mem_union_right _ hx)⟩
    have hcl : (czdg F).IsClique (insert (f 0) (I12 ∪ I3) : Finset _) := by
      intro a ha b hb hab
      obtain ⟨x, ex, hx⟩ := rep a ha
      obtain ⟨y, ey, hy⟩ := rep b hb
      have h : x * y = 0 ∨ y * x = 0 := by
        rcases hx with rfl | hx
        · exact .inl (zero_mul _)
        rcases hy with rfl | hy
        · exact .inl (mul_zero _)
        exact L_adj x hx y hy fun h => hab (ex ▸ ey ▸ h ▸ rfl)
      refine ⟨hab, ?_⟩
      rcases h with h | h
      · exact .inl ⟨x, y, ex, ey, h⟩
      · exact .inr ⟨y, x, ey, ex, h⟩
    have := hcl.card_le_cliqueNum
    rw [card_insert_of_notMem h0n, card_union_of_disjoint dis, c3] at this
    omega

/-- If every vertex of the clique must also carry a loop (the convention the source uses for
directed cliques), the maximum is `2 q + 2`. -/
theorem loopClique_czdg [Fintype F] : IsGreatest
    {n | ∃ s : Finset (Quotient (assocSetoid F)), s.card = n ∧ ∀ a ∈ s, ∀ b ∈ s,
      ∃ x y, Quotient.mk _ x = a ∧ Quotient.mk _ y = b ∧ (x * y = 0 ∨ y * x = 0)}
    (2 * Fintype.card F + 2) := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have up : ∀ s : Finset (Quotient (assocSetoid F)), (∀ a ∈ s, ∀ b ∈ s,
      ∃ x y, Quotient.mk _ x = a ∧ Quotient.mk _ y = b ∧ (x * y = 0 ∨ y * x = 0)) →
      s.card ≤ 2 * Fintype.card F + 2 := by
    intro s hs
    set R := s.image Quotient.out with hR
    have hcard : R.card = s.card := card_image_of_injective _ Quotient.out_injective
    rw [← hcard]
    have out : ∀ (x : Matrix (Fin 3) (Fin 3) F) (a : Quotient (assocSetoid F)),
        Quotient.mk _ x = a → Assoc a.out x := fun x a e =>
      Quotient.exact ((Quotient.out_eq a).trans e.symm)
    have zero : ∀ x ∈ R, ∀ y ∈ R, x * y = 0 ∨ y * x = 0 := by
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
      obtain ⟨x, y, ex, ey, h | h⟩ := hs a ha b hb
      · exact .inl (mul_eq_zero_of_assoc (out x a ex) (out y b ey) h)
      · exact .inr (mul_eq_zero_of_assoc (out y b ey) (out x a ex) h)
    have sq : ∀ x ∈ R, x * x = 0 := fun x hx => (zero x hx x hx).elim id id
    have inj : ∀ x ∈ R, ∀ y ∈ R, Assoc x y → x = y := by
      intro x hx y hy h
      obtain ⟨a, _, rfl⟩ := mem_image.1 hx
      obtain ⟨b, _, rfl⟩ := mem_image.1 hy
      have : a = b := by
        rw [← Quotient.out_eq a, ← Quotient.out_eq b]
        exact Quotient.sound h
      rw [this]
    set S := R.erase 0 with hS
    have hRS : R.card ≤ S.card + 1 := by
      rw [hS]
      have := pred_card_le_card_erase (s := R) (a := 0)
      omega
    have h0 : ∀ x ∈ S, x ≠ 0 := fun x hx => (mem_erase.1 hx).1
    have hSR : ∀ x ∈ S, x ∈ R := fun x hx => (mem_erase.1 hx).2
    have r1 : ∀ x ∈ S, R1 x := fun x hx => by
      by_contra h
      exact no22 (h0 x hx) (h0 x hx) h h (sq x (hSR x hx))
    have hdet : ∀ x ∈ S, x.det = 0 := fun x hx => by
      by_contra hd
      exact h0 x hx (eq_zero_of_det hd (.inl (sq x (hSR x hx))))
    obtain ⟨A, B, Z, c, hm, _, _⟩ := config S h0 hdet
      (fun x hx y hy _ => zero x (hSR x hx) y (hSR y hy))
    have h1 : S.card ≤ A.card := by
      refine card_le_card_of_injOn cls (fun x hx => ?_) ?_
      · have hf : Inc (cls x).1 (cls x).2 := (mul_iff (r1 x hx) (r1 x hx)).1 (sq x (hSR x hx))
        rcases mem_union.1 (hm x (mem_filter.2 ⟨hx, r1 x hx⟩)) with h | h
        · exact h
        · exact absurd hf (c.anti _ h)
      · intro x hx y hy h
        obtain ⟨l, hl, e⟩ := cls_eq (r1 x hx) (r1 y hy) h
        exact inj x (hSR x hx) y (hSR y hy) (assoc_smul hl e)
    have hb := (bound plane c h2 1 le_rfl).1
    omega
  refine ⟨?_, fun n ⟨s, hn, hs⟩ => hn ▸ up s hs⟩
  set f : Matrix (Fin 3) (Fin 3) F → Quotient (assocSetoid F) := Quotient.mk _ with hf
  set I12 := (T1 ∪ T2 : Finset (Matrix (Fin 3) (Fin 3) F)).image f with h12
  have h0n : f 0 ∉ I12 := by
    intro h
    obtain ⟨x, hx, e⟩ := mem_image.1 h
    obtain ⟨u, hu⟩ := (show Assoc x 0 from Quotient.exact e).1
    rw [zero_mul] at hu
    obtain ⟨a, b, ha, hb, _, rfl⟩ := flag_sq hx
    exact vmv_ne ha hb hu
  have rep : ∀ a ∈ insert (f 0) I12, ∃ x, f x = a ∧
      (x = 0 ∨ x ∈ (T1 ∪ T2 : Finset (Matrix (Fin 3) (Fin 3) F))) := by
    intro a ha
    rcases mem_insert.1 ha with rfl | ha
    · exact ⟨0, rfl, .inl rfl⟩
    obtain ⟨x, hx, e⟩ := mem_image.1 ha
    exact ⟨x, e, .inr hx⟩
  have cl : ∀ a ∈ insert (f 0) I12, ∀ b ∈ insert (f 0) I12,
      ∃ x y, f x = a ∧ f y = b ∧ (x * y = 0 ∨ y * x = 0) := by
    intro a ha b hb
    obtain ⟨x, ex, hx⟩ := rep a ha
    obtain ⟨y, ey, hy⟩ := rep b hb
    refine ⟨x, y, ex, ey, ?_⟩
    rcases hx with rfl | hx
    · exact .inl (zero_mul _)
    rcases hy with rfl | hy
    · exact .inl (mul_zero _)
    by_cases h : x = y
    · obtain ⟨a1, b1, _, _, hab, e1⟩ := flag_sq hx
      refine .inl ?_
      rw [← h, e1, vmv_mul, hab, zero_smul]
    · exact L_adj x (mem_union_left _ hx) y (mem_union_left _ hy) h
  refine ⟨insert (f 0) I12, le_antisymm (up _ cl) ?_, cl⟩
  rw [card_insert_of_notMem h0n]
  exact Nat.succ_le_succ card_I12

end ZdgMat3
