import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Commuting Graph of 2x2 Upper Triangular Matrices

Core definitions and universal projective-line lower bound for the commuting graph
of 2x2 upper triangular matrices over a commutative ring R.
-/

namespace TriCommGraph

/-- The ring of 2x2 upper triangular matrices over a ring R, representing [[a, b], [0, c]]. -/
@[ext]
structure Tri2 (R : Type*) where
  a : R
  b : R
  c : R
  deriving DecidableEq

namespace Tri2

variable {R : Type*}

instance [Finite R] : Finite (Tri2 R) :=
  Finite.of_equiv (R × R × R)
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun m => (m.a, m.b, m.c)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

section RingInst
variable [CommRing R]

instance : Zero (Tri2 R) := ⟨⟨0, 0, 0⟩⟩
instance : One (Tri2 R) := ⟨⟨1, 0, 1⟩⟩
instance : Add (Tri2 R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg (Tri2 R) := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Sub (Tri2 R) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
instance : Mul (Tri2 R) := ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.c, x.c * y.c⟩⟩

@[simp] lemma zero_a : (0 : Tri2 R).a = 0 := rfl
@[simp] lemma zero_b : (0 : Tri2 R).b = 0 := rfl
@[simp] lemma zero_c : (0 : Tri2 R).c = 0 := rfl
@[simp] lemma one_a : (1 : Tri2 R).a = 1 := rfl
@[simp] lemma one_b : (1 : Tri2 R).b = 0 := rfl
@[simp] lemma one_c : (1 : Tri2 R).c = 1 := rfl
@[simp] lemma add_a (x y : Tri2 R) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : Tri2 R) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : Tri2 R) : (x + y).c = x.c + y.c := rfl
@[simp] lemma neg_a (x : Tri2 R) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : Tri2 R) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : Tri2 R) : (-x).c = -x.c := rfl
@[simp] lemma sub_a (x y : Tri2 R) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : Tri2 R) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_c (x y : Tri2 R) : (x - y).c = x.c - y.c := rfl
@[simp] lemma mul_a (x y : Tri2 R) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_b (x y : Tri2 R) : (x * y).b = x.a * y.b + x.b * y.c := rfl
@[simp] lemma mul_c (x y : Tri2 R) : (x * y).c = x.c * y.c := rfl

instance : Ring (Tri2 R) where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp

/-- Two matrices in `Tri2 R` commute iff `(x.a - x.c) * y.b = (y.a - y.c) * x.b`. -/
theorem comm_iff (x y : Tri2 R) :
    x * y = y * x ↔ (x.a - x.c) * y.b = (y.a - y.c) * x.b := by
  constructor
  · intro h
    have hb := congrArg Tri2.b h
    simp only [mul_b] at hb
    linear_combination hb
  · intro h
    ext
    · simp [mul_comm]
    · simp only [mul_b]; linear_combination h
    · simp [mul_comm]

/-- The center of `Tri2 R` consists precisely of scalar matrices. -/
theorem mem_center_iff (x : Tri2 R) :
    x ∈ Subring.center (Tri2 R) ↔ x.a = x.c ∧ x.b = 0 := by
  rw [Subring.mem_center_iff]
  constructor
  · intro hx
    have h1 := (comm_iff ⟨0, 1, 0⟩ x).mp (hx ⟨0, 1, 0⟩)
    have h2 := (comm_iff ⟨1, 0, 0⟩ x).mp (hx ⟨1, 0, 0⟩)
    have h1' : x.a - x.c = 0 := by simpa using h1.symm
    have h2' : x.b = 0 := by simpa using h2
    exact ⟨sub_eq_zero.mp h1', h2'⟩
  · rintro ⟨hac, hb⟩ y
    rw [comm_iff]
    simp [hac, hb]

end RingInst

/-- The subring of 2x2 upper triangular matrices inside `Matrix (Fin 2) (Fin 2) R`. -/
def upperTriSubring (R : Type*) [CommRing R] : Subring (Matrix (Fin 2) (Fin 2) R) where
  carrier := { M | M 1 0 = 0 }
  mul_mem' {A B} hA hB := by
    have hA' : A 1 0 = 0 := hA
    have hB' : B 1 0 = 0 := hB
    change (A * B) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hA', hB']
    simp
  one_mem' := by simp
  add_mem' {A B} hA hB := by
    have hA' : A 1 0 = 0 := hA
    have hB' : B 1 0 = 0 := hB
    change (A + B) 1 0 = 0
    rw [Matrix.add_apply, hA', hB', add_zero]
  zero_mem' := by simp
  neg_mem' {A} hA := by
    have hA' : A 1 0 = 0 := hA
    change (-A) 1 0 = 0
    rw [Matrix.neg_apply, hA', neg_zero]

/-- Ring isomorphism between `Tri2 R` and the upper triangular subring of 2x2 matrices. -/
def ringEquivUpperTri (R : Type*) [CommRing R] : Tri2 R ≃+* upperTriSubring R where
  toFun m := ⟨Matrix.of ![![m.a, m.b], ![0, m.c]], rfl⟩
  invFun M := ⟨M.1 0 0, M.1 0 1, M.1 1 1⟩
  left_inv m := by ext <;> rfl
  right_inv M := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact M.2.symm
    · rfl
  map_mul' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_add' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end Tri2

/-- The commuting graph on the non-central elements of a ring A. -/
def commGraph (A : Type*) [Ring A] : SimpleGraph { x : A // x ∉ Subring.center A } where
  Adj u v := u ≠ v ∧ u.1 * v.1 = v.1 * u.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Existence of a partition of vertices of `G` into `k` cliques. -/
def HasCliqueCover {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → Fin k, ∀ i : Fin k, G.IsClique { v | f v = i }

/-- The clique cover number of a simple graph `G`. -/
noncomputable def cliqueCoverNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf { k | HasCliqueCover G k }

theorem hasCliqueCover_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasCliqueCover G (Nat.card V) := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  refine ⟨Fintype.equivFin V, fun i v hv w hw hvw => ?_⟩
  exact (hvw ((Fintype.equivFin V).injective (hv.trans hw.symm))).elim

theorem hasCliqueCover_cliqueCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasCliqueCover G (cliqueCoverNum G) := by
  change cliqueCoverNum G ∈ { k | HasCliqueCover G k }
  exact Nat.sInf_mem ⟨Nat.card V, hasCliqueCover_natCard G⟩

theorem cliqueCoverNum_le {V : Type*} {G : SimpleGraph V} {k : ℕ} (h : HasCliqueCover G k) :
    cliqueCoverNum G ≤ k :=
  Nat.sInf_le h

/-- Weak duality: the independence number is at most the clique cover number. -/
theorem indepNum_le_cliqueCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.indepNum ≤ cliqueCoverNum G := by
  have := Fintype.ofFinite V
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨f, hf⟩ := hasCliqueCover_cliqueCoverNum G
  have hinj : Set.InjOn f (s : Set V) := by
    intro u hu v hv hfv
    by_contra huv
    have hadj : G.Adj u v := hf (f u) rfl hfv.symm huv
    exact hs.1 hu hv huv hadj
  calc G.indepNum = s.card := hs.2.symm
    _ ≤ Fintype.card (Fin (cliqueCoverNum G)) := by
        simpa using Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = cliqueCoverNum G := Fintype.card_fin _

/-- Unimodular pairs `(x, y)` in `R × R`, i.e., pairs generating the unit ideal. -/
abbrev Unimodular (R : Type*) [CommRing R] : Type _ :=
  { p : R × R // Ideal.span ({p.1, p.2} : Set R) = ⊤ }

/-- Key two-line algebraic identity: if `R*x1 + R*y1 = R` and `x1*y2 = x2*y1`,
then `(x2, y2) = d*(x1, y1)` for `d = r*x2 + s*y2`. -/
theorem unimodular_det_zero_eq_smul {R : Type*} [CommRing R]
    {x₁ y₁ x₂ y₂ : R}
    (hu : Ideal.span ({x₁, y₁} : Set R) = ⊤)
    (hdet : x₁ * y₂ = x₂ * y₁) :
    ∃ d : R, x₂ = d * x₁ ∧ y₂ = d * y₁ := by
  have h1 : (1 : R) ∈ Ideal.span ({x₁, y₁} : Set R) := by rw [hu]; exact Submodule.mem_top
  rw [Ideal.mem_span_pair] at h1
  obtain ⟨r, s, hrs⟩ := h1
  refine ⟨r * x₂ + s * y₂, ?_, ?_⟩
  · calc x₂ = (r * x₁ + s * y₁) * x₂ := by rw [hrs, one_mul]
      _ = r * x₂ * x₁ + s * (x₂ * y₁) := by ring
      _ = r * x₂ * x₁ + s * (x₁ * y₂) := by rw [← hdet]
      _ = (r * x₂ + s * y₂) * x₁ := by ring
  · calc y₂ = (r * x₁ + s * y₁) * y₂ := by rw [hrs, one_mul]
      _ = r * (x₁ * y₂) + s * y₂ * y₁ := by ring
      _ = r * (x₂ * y₁) + s * y₂ * y₁ := by rw [hdet]
      _ = (r * x₂ + s * y₂) * y₁ := by ring

/-- If `(x1, y1)` is unimodular and `x1*y2 = x2*y1`, then `Ideal.span {x2, y2}` is principal. -/
theorem unimodular_det_zero_principal {R : Type*} [CommRing R]
    {x₁ y₁ x₂ y₂ : R}
    (hu : Ideal.span ({x₁, y₁} : Set R) = ⊤)
    (hdet : x₁ * y₂ = x₂ * y₁) :
    (Ideal.span ({x₂, y₂} : Set R)).IsPrincipal := by
  obtain ⟨d, hx, hy⟩ := unimodular_det_zero_eq_smul hu hdet
  refine ⟨⟨d, ?_⟩⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · rw [hx, SetLike.mem_coe, Ideal.mem_span_singleton]; exact ⟨x₁, rfl⟩
    · rw [hy, SetLike.mem_coe, Ideal.mem_span_singleton]; exact ⟨y₁, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (1 : R) ∈ Ideal.span ({x₁, y₁} : Set R) := by rw [hu]; exact Submodule.mem_top
    rw [Ideal.mem_span_pair] at h1
    obtain ⟨r, s, hrs⟩ := h1
    rw [Ideal.mem_span_pair]
    refine ⟨r, s, ?_⟩
    calc r * x₂ + s * y₂ = r * (d * x₁) + s * (d * y₁) := by rw [hx, hy]
      _ = d * (r * x₁ + s * y₁) := by ring
      _ = d := by rw [hrs, mul_one]

/-- Two unimodular pairs satisfy `x1*y2 = x2*y1` iff they differ by a unit of `R`. -/
theorem unimodular_det_zero_iff_unit {R : Type*} [CommRing R]
    (p q : Unimodular R) :
    p.1.1 * q.1.2 = q.1.1 * p.1.2 ↔ ∃ u : Rˣ, q.1.1 = u * p.1.1 ∧ q.1.2 = u * p.1.2 := by
  constructor
  · intro hdet
    obtain ⟨d, hqx, hqy⟩ := unimodular_det_zero_eq_smul p.2 hdet
    obtain ⟨e, hpx, hpy⟩ := unimodular_det_zero_eq_smul q.2 hdet.symm
    have h1q : (1 : R) ∈ Ideal.span ({q.1.1, q.1.2} : Set R) := by rw [q.2]; exact Submodule.mem_top
    rw [Ideal.mem_span_pair] at h1q
    obtain ⟨a, b, hab⟩ := h1q
    have hde : d * e = 1 := by
      calc d * e = d * e * (a * q.1.1 + b * q.1.2) := by rw [hab, mul_one]
        _ = a * (d * (e * q.1.1)) + b * (d * (e * q.1.2)) := by ring
        _ = a * (d * p.1.1) + b * (d * p.1.2) := by rw [← hpx, ← hpy]
        _ = a * q.1.1 + b * q.1.2 := by rw [← hqx, ← hqy]
        _ = 1 := hab
    exact ⟨⟨d, e, hde, mul_comm d e ▸ hde⟩, hqx, hqy⟩
  · rintro ⟨u, hqx, hqy⟩
    rw [hqx, hqy]
    ring

/-- Equivalence relation on unimodular pairs defining the projective line `ProjLine R`. -/
def projSetoid (R : Type*) [CommRing R] : Setoid (Unimodular R) where
  r p q := ∃ u : Rˣ, q.1.1 = u * p.1.1 ∧ q.1.2 = u * p.1.2
  iseqv := {
    refl := fun p => ⟨1, by simp, by simp⟩
    symm := fun ⟨u, hx, hy⟩ => ⟨u⁻¹, by rw [hx, ← mul_assoc, Units.inv_mul, one_mul],
      by rw [hy, ← mul_assoc, Units.inv_mul, one_mul]⟩
    trans := fun ⟨u, hux, huy⟩ ⟨v, hvx, hvy⟩ =>
      ⟨v * u, by rw [hvx, hux, Units.val_mul, mul_assoc],
        by rw [hvy, huy, Units.val_mul, mul_assoc]⟩
  }

/-- The projective line over a commutative ring `R`. -/
abbrev ProjLine (R : Type*) [CommRing R] : Type _ :=
  Quotient (projSetoid R)

/-- Every unimodular pair gives a non-central upper triangular matrix when `R` is nontrivial. -/
theorem unimodular_not_mem_center {R : Type*} [CommRing R] [Nontrivial R] (p : Unimodular R) :
    (Tri2.mk p.1.1 p.1.2 0) ∉ Subring.center (Tri2 R) := by
  rw [Tri2.mem_center_iff]
  rintro ⟨hx, hy⟩
  have h1 : (1 : R) ∈ Ideal.span ({p.1.1, p.1.2} : Set R) := by rw [p.2]; exact Submodule.mem_top
  rw [Ideal.mem_span_pair] at h1
  obtain ⟨a, b, hab⟩ := h1
  change p.1.1 = 0 at hx
  change p.1.2 = 0 at hy
  rw [hx, hy, mul_zero, mul_zero, add_zero] at hab
  exact zero_ne_one hab

/-- Canonical injection from `ProjLine R` into vertices of `commGraph (Tri2 R)`. -/
noncomputable def projLineEmb (R : Type*) [CommRing R] [Nontrivial R] :
    ProjLine R → { x : Tri2 R // x ∉ Subring.center (Tri2 R) } :=
  fun q => ⟨Tri2.mk (Quotient.out q).1.1 (Quotient.out q).1.2 0,
    unimodular_not_mem_center (Quotient.out q)⟩

theorem projLineEmb_injective (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Injective (projLineEmb R) := by
  intro q₁ q₂ h
  have hval : (Quotient.out q₁).1 = (Quotient.out q₂).1 := by
    have h1 := congrArg (fun v => v.1.a) h
    have h2 := congrArg (fun v => v.1.b) h
    exact Prod.ext h1 h2
  have hrep : Quotient.out q₁ = Quotient.out q₂ := Subtype.ext hval
  have hq : Quotient.mk (projSetoid R) (Quotient.out q₁) =
      Quotient.mk (projSetoid R) (Quotient.out q₂) :=
    congrArg (Quotient.mk (projSetoid R)) hrep
  simpa [Quotient.out_eq] using hq

theorem isIndepSet_range_projLineEmb (R : Type*) [CommRing R] [Nontrivial R] :
    (commGraph (Tri2 R)).IsIndepSet (Set.range (projLineEmb R)) := by
  rintro u ⟨q₁, rfl⟩ v ⟨q₂, rfl⟩ huv hadj
  have hcomm : (Quotient.out q₁).1.1 * (Quotient.out q₂).1.2 =
      (Quotient.out q₂).1.1 * (Quotient.out q₁).1.2 := by
    have := (Tri2.comm_iff _ _).mp hadj.2
    simpa [projLineEmb] using this
  have hrel : (projSetoid R).r (Quotient.out q₁) (Quotient.out q₂) :=
    (unimodular_det_zero_iff_unit (Quotient.out q₁) (Quotient.out q₂)).mp hcomm
  have hqeq : q₁ = q₂ := by
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound hrel
  exact huv (congrArg (projLineEmb R) hqeq)

/-- Universal lower bound: for any finite nontrivial commutative ring `R`,
`Nat.card (ProjLine R) ≤ (commGraph (Tri2 R)).indepNum`. -/
theorem card_projLine_le_indepNum (R : Type*) [CommRing R] [Finite R] [Nontrivial R] :
    Nat.card (ProjLine R) ≤ (commGraph (Tri2 R)).indepNum := by
  classical
  have : Fintype (ProjLine R) := Fintype.ofFinite (ProjLine R)
  let S : Finset { x : Tri2 R // x ∉ Subring.center (Tri2 R) } :=
    Finset.univ.image (projLineEmb R)
  have hS : (S : Set _) = Set.range (projLineEmb R) := by
    ext x; simp [S]
  have hind : (commGraph (Tri2 R)).IsIndepSet (S : Set _) := by
    rw [hS]; exact isIndepSet_range_projLineEmb R
  have hcard : S.card = Nat.card (ProjLine R) := by
    rw [Nat.card_eq_fintype_card, Finset.card_image_of_injective _ (projLineEmb_injective R),
      Finset.card_univ]
  rw [← hcard]
  exact hind.card_le_indepNum

end TriCommGraph
