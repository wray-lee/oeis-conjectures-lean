module

public import Proofs.CLoop58CriterionCore
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Linear: two independent linear-algebra constructions, allowing infinite dimension.

Swap involution: for any AddCommGroup K with a+a=0, distinct nonzero A, B admit an
additive automorphism P swapping A and B with P^2 = id. On the F2 vector space, extend
the pair via `linearIndepOn_id_pair`; swapping the two basis indices through
`Basis.equiv` gives the linear equivalence.
Character from a nontrivial action: a nontrivial action image (satisfying the four
`image_laws` conclusions and a nontrivial point) yields `HasCharacter`. The image set is
already a subgroup; its additive form is an elementary abelian 2-group, a basis-extension
coordinate functional separates a nonidentity element, and `zmod2ToBool` then encodes
the result in Bool.
This file does not define the full criterion and does not treat the order-32 example as a criterion. -/

@[expose] public section

namespace CLoop58.Criterion.Linear

open CLoop58.Criterion

universe u v w

variable {K : Type u} [AddCommGroup K] {Q : Type v}

/-- The only nonzero element of ZMod 2 is 1 (via injectivity of `val` and `val < 2`). -/
theorem zmod2_ne_zero_of_ne {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have hne : x.val ≠ 0 := by
    intro hv
    apply hx
    apply ZMod.val_injective 2
    simp [ZMod.val_zero, hv]
  have hval : x.val = 1 := by omega
  have hcast : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
  rw [hval] at hcast
  exact hcast.symm

/-- Vector-space version of the swap involution: if V is a ZMod 2 module and A, B are
distinct nonzero elements, there is a linear automorphism swapping A and B whose square
is the identity. Basis extension uses Module.Basis.extend. -/
theorem exists_swap_invol_vec {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    {A B : V} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B) :
    ∃ P : V ≃ₗ[ZMod 2] V, P A = B ∧ P B = A ∧ ∀ x, P (P x) = x := by
  classical
  have hpair : LinearIndepOn (ZMod 2) id {A, B} := by
    refine linearIndepOn_id_pair hA (fun c hc => ?_)
    rcases eq_or_ne c 0 with rfl | hc0
    · simp only [zero_smul] at hc
      exact hB hc.symm
    · rw [zmod2_ne_zero_of_ne hc0, one_smul] at hc
      exact hAB hc
  set b := Module.Basis.extend hpair with hb
  have hmemA : A ∈ hpair.extend (Set.subset_univ _) :=
    hpair.subset_extend (Set.subset_univ _) (by simp)
  have hmemB : B ∈ hpair.extend (Set.subset_univ _) :=
    hpair.subset_extend (Set.subset_univ _) (by simp)
  let iA : hpair.extend (Set.subset_univ _) := ⟨A, hmemA⟩
  let iB : hpair.extend (Set.subset_univ _) := ⟨B, hmemB⟩
  have hbA : b iA = A := Module.Basis.extend_apply_self hpair iA
  have hbB : b iB = B := Module.Basis.extend_apply_self hpair iB
  have hne : iA ≠ iB := by
    intro h
    have h2 : A = B := congrArg Subtype.val h
    exact hAB h2
  refine ⟨b.equiv b (Equiv.swap iA iB), ?_, ?_, ?_⟩
  · have h1 : b.equiv b (Equiv.swap iA iB) A = B := by
      have e1 : b.equiv b (Equiv.swap iA iB) (b iA) = b (Equiv.swap iA iB iA) :=
        Module.Basis.equiv_apply (b := b) (b' := b) (e := Equiv.swap iA iB) (i := iA)
      rw [Equiv.swap_apply_left] at e1
      rw [hbB] at e1
      rw [hbA] at e1
      exact e1
    exact h1
  · have h2 : b.equiv b (Equiv.swap iA iB) B = A := by
      have e2 : b.equiv b (Equiv.swap iA iB) (b iB) = b (Equiv.swap iA iB iB) :=
        Module.Basis.equiv_apply (b := b) (b' := b) (e := Equiv.swap iA iB) (i := iB)
      rw [Equiv.swap_apply_right] at e2
      rw [hbA] at e2
      rw [hbB] at e2
      exact e2
    exact h2
  · intro x
    have hbasis : ∀ j, (b.equiv b (Equiv.swap iA iB)) ((b.equiv b (Equiv.swap iA iB)) (b j)) = b j := by
      intro j
      rw [Module.Basis.equiv_apply, Module.Basis.equiv_apply, Equiv.swap_apply_self]
    have hcompEq : (b.equiv b (Equiv.swap iA iB)).trans (b.equiv b (Equiv.swap iA iB)) =
        LinearEquiv.refl (ZMod 2) V := by
      apply b.ext'
      intro j
      show ((b.equiv b (Equiv.swap iA iB)).trans (b.equiv b (Equiv.swap iA iB))) (b j) =
        LinearEquiv.refl (ZMod 2) V (b j)
      have htrans : ((b.equiv b (Equiv.swap iA iB)).trans (b.equiv b (Equiv.swap iA iB))) (b j) =
          (b.equiv b (Equiv.swap iA iB)) ((b.equiv b (Equiv.swap iA iB)) (b j)) := rfl
      rw [htrans, hbasis j]
      rfl
    have hx : ((b.equiv b (Equiv.swap iA iB)).trans (b.equiv b (Equiv.swap iA iB))) x = x := by
      rw [hcompEq]
      rfl
    exact hx

/-- Group version of the swap involution: K carries only AddCommGroup and a+a=0;
construct the F2 module instance locally in the proof, then convert back to an additive
automorphism. -/
theorem exists_swap_invol (hK : ∀ a : K, a + a = 0)
    {A B : K} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B) :
    ∃ P : K ≃+ K, P A = B ∧ P B = A ∧ ∀ x, P (P x) = x := by
  haveI : Module (ZMod 2) K := AddCommGroup.zmodModule (n := 2) (fun x => by
    have h2 : (2 : ℕ) • x = x + x := two_nsmul x
    rw [h2]
    exact hK x)
  obtain ⟨P, hPA, hPB, hPP⟩ := exists_swap_invol_vec (V := K) hA hB hAB
  exact ⟨P.toAddEquiv, hPA, hPB, hPP⟩

/-- Encode a ZMod 2 scalar in Bool: 0 maps to false, 1 maps to true. -/
def zmod2ToBool (x : ZMod 2) : Bool := decide (x ≠ 0)

theorem zmod2ToBool_zero : zmod2ToBool 0 = false := rfl

theorem zmod2ToBool_one : zmod2ToBool 1 = true := by
  simp [zmod2ToBool]

theorem zmod2ToBool_add (x y : ZMod 2) :
    zmod2ToBool (x + y) = (if zmod2ToBool x then !(zmod2ToBool y) else zmod2ToBool y) := by
  have hx : x = 0 ∨ x = 1 := by
    by_cases h : x = 0
    · exact Or.inl h
    · exact Or.inr (zmod2_ne_zero_of_ne h)
  have hy : y = 0 ∨ y = 1 := by
    by_cases h : y = 0
    · exact Or.inl h
    · exact Or.inr (zmod2_ne_zero_of_ne h)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [zmod2ToBool_zero, zmod2ToBool_one, zmod2ToBool, show (1 : ZMod 2) + 1 = 0 from by decide]

/-- Core separation for the character: on an elementary abelian 2-group W, every nonzero
element is separated (with nonzero value) by some additive homomorphism to ZMod 2.
Basis extension is done here, so infinite dimension is allowed. -/
theorem exists_character_of_nontrivial {W : Type u} [AddCommGroup W]
    (hW : ∀ a : W, a + a = 0) {w0 : W} (hw0 : w0 ≠ 0) :
    ∃ lam : W →+ ZMod 2, lam w0 ≠ 0 := by
  have hmod : ∀ x : W, (2 : ℕ) • x = x + x := fun x => two_nsmul x
  haveI : Module (ZMod 2) W := AddCommGroup.zmodModule (n := 2) (fun x => by
    rw [hmod x]
    exact hW x)
  have hsing : LinearIndepOn (ZMod 2) id ({w0} : Set W) :=
    LinearIndepOn.singleton hw0
  set b := Module.Basis.extend hsing with hb
  have hmem : w0 ∈ hsing.extend (Set.subset_univ _) :=
    hsing.subset_extend (Set.subset_univ _) (by simp)
  let i0 : hsing.extend (Set.subset_univ _) := ⟨w0, hmem⟩
  have hb0 : b i0 = w0 := Module.Basis.extend_apply_self hsing i0
  refine ⟨(b.coord i0).toAddMonoidHom, ?_⟩
  have hcoord : b.coord i0 w0 = 1 := by
    have e0 : b.coord i0 w0 = b.coord i0 (b i0) := by
      rw [hb0]
    rw [e0]
    simp [Module.Basis.coord]
  have happ : (b.coord i0).toAddMonoidHom w0 = b.coord i0 w0 := rfl
  rw [happ, hcoord]
  exact one_ne_zero

/-- The image set is already shown to be a subgroup by `image_laws`: the witness below
turns a member of the image closure into an image element. The induction uses only the
squaring and commutativity laws, no further information about preimages. -/
theorem mem_imageSubgroup {G : Type w} [Group G] {e : Q} {q : Q → Q → Q}
    (s : Steiner e q) (φ : Q → G) (hom : ∀ x y, φ (q x y) = φ x * φ y)
    {g : G} (hg : g ∈ Subgroup.closure (Set.range φ)) : ∃ z, φ z = g := by
  obtain ⟨one, _closed, sq, comm⟩ := image_laws s φ hom
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, hz⟩
  | one => exact ⟨e, one⟩
  | mul y z _ _ ihy ihz =>
    obtain ⟨a, ha⟩ := ihy
    obtain ⟨b, hb⟩ := ihz
    exact ⟨q a b, by rw [hom, ha, hb]⟩
  | inv y _ ihy =>
    obtain ⟨a, ha⟩ := ihy
    refine ⟨a, ?_⟩
    have hsq : φ a * φ a = 1 := sq a
    have hinv : φ a = (φ a)⁻¹ := eq_inv_of_mul_eq_one_left hsq
    calc φ a = (φ a)⁻¹ := hinv
      _ = y⁻¹ := by rw [ha]

/-- Wired form for the character: the four image-group laws (from Core `image_laws`) plus
a nontrivial point imply `HasCharacter`. Via `Additive` the image subgroup H is an
elementary abelian 2-group; separating a nonidentity image element in H, restricting
back to Q, and encoding in Bool gives the witness. -/
theorem hasCharacter_of_exists_nontrivial {G : Type w} [CommGroup G] {e : Q} {q : Q → Q → Q}
    (s : Steiner e q) (φ : Q → G) (hom : ∀ x y, φ (q x y) = φ x * φ y)
    (hne : ∃ x, φ x ≠ 1) : HasCharacter e q := by
  obtain ⟨one, _closed, sq, comm⟩ := image_laws s φ hom
  obtain ⟨x0, hx0⟩ := hne
  set HA : AddSubgroup (Additive G) :=
    Subgroup.toAddSubgroup (Subgroup.closure (Set.range φ)) with hHA
  have hW : ∀ a : HA, a + a = 0 := by
    intro a
    obtain ⟨z, hz⟩ := mem_imageSubgroup s φ hom a.2
    have h1 : (a : Additive G) = Additive.ofMul (φ z) := by
      apply Additive.toMul.injective
      change (a : Additive G).toMul = φ z
      exact hz.symm
    apply Subtype.ext
    show ((a + a : HA) : Additive G) = ((0 : HA) : Additive G)
    rw [show ((a + a : HA) : Additive G) = (a : Additive G) + (a : Additive G) from rfl, h1]
    have h2 : Additive.ofMul (φ z) + Additive.ofMul (φ z) = Additive.ofMul (φ z * φ z) := by
      apply Additive.toMul.injective
      show (φ z * φ z : G) = φ z * φ z
      rfl
    rw [h2, sq z]
    rfl
  have hcomm : ∀ a b : HA, a + b = b + a := by
    intro a b
    apply Subtype.ext
    show ((a + b : HA) : Additive G) = ((b + a : HA) : Additive G)
    apply Additive.toMul.injective
    show ((a : Additive G).toMul * (b : Additive G).toMul : G) =
      ((b : Additive G).toMul * (a : Additive G).toMul : G)
    exact mul_comm _ _
  haveI : AddCommGroup HA := AddSubgroup.toAddCommGroup HA
  have hw0 : (⟨Additive.ofMul (φ x0), by
      have hmem : φ x0 ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨x0, rfl⟩
      exact hmem⟩ : HA) ≠ 0 := by
    intro h
    apply hx0
    have h2 : Additive.ofMul (φ x0) = (0 : Additive G) := congrArg Subtype.val h
    have h3 : (φ x0 : G) = 1 := congrArg Additive.toMul h2
    exact h3
  obtain ⟨lam, hlam⟩ := @exists_character_of_nontrivial HA (AddSubgroup.toAddCommGroup HA) hW _ hw0
  refine ⟨fun x => zmod2ToBool (lam ⟨Additive.ofMul (φ x), by
      have hmem : φ x ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨x, rfl⟩
      exact hmem⟩), ?_, ?_, ?_⟩
  · show zmod2ToBool (lam ⟨Additive.ofMul (φ e), by
        have hmem : φ e ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨e, rfl⟩
        exact hmem⟩) = false
    have hz : (⟨Additive.ofMul (φ e), by
        have hmem : φ e ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨e, rfl⟩
        exact hmem⟩ : HA) = 0 := by
      apply Subtype.ext
      show Additive.ofMul (φ e) = (0 : Additive G)
      rw [one]
      rfl
    rw [hz, map_zero, zmod2ToBool_zero]
  · refine ⟨x0, ?_⟩
    show zmod2ToBool (lam ⟨Additive.ofMul (φ x0), by
        have hmem : φ x0 ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨x0, rfl⟩
        exact hmem⟩) = true
    have hne0 : lam ⟨Additive.ofMul (φ x0), by
        have hmem : φ x0 ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨x0, rfl⟩
        exact hmem⟩ ≠ 0 := hlam
    simp [zmod2ToBool, hne0]
  · intro x y
    show zmod2ToBool (lam ⟨Additive.ofMul (φ (q x y)), by
        have hmem : φ (q x y) ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨q x y, rfl⟩
        exact hmem⟩) =
      (if zmod2ToBool (lam ⟨Additive.ofMul (φ x), by
          have hmem : φ x ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨x, rfl⟩
          exact hmem⟩) then
        !(zmod2ToBool (lam ⟨Additive.ofMul (φ y), by
          have hmem : φ y ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨y, rfl⟩
          exact hmem⟩))
       else zmod2ToBool (lam ⟨Additive.ofMul (φ y), by
          have hmem : φ y ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨y, rfl⟩
          exact hmem⟩))
    have hxy : (⟨Additive.ofMul (φ (q x y)), by
        have hmem : φ (q x y) ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨q x y, rfl⟩
        exact hmem⟩ : HA) =
        (⟨Additive.ofMul (φ x), by
          have hmem : φ x ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨x, rfl⟩
          exact hmem⟩ : HA) + ⟨Additive.ofMul (φ y), by
          have hmem : φ y ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨y, rfl⟩
          exact hmem⟩ := by
      apply Subtype.ext
      show Additive.ofMul (φ (q x y)) = Additive.ofMul (φ x) + Additive.ofMul (φ y)
      rw [hom x y]
      rfl
    rw [hxy, map_add]
    exact zmod2ToBool_add _ _

end CLoop58.Criterion.Linear
