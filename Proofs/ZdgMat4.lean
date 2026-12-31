import Proofs.ZdgInc
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The clique number of the compressed zero-divisor graph of `4 × 4` matrices over a finite field

For the field with `q` elements the clique number is `3 q ^ 2 + 2 q + 7`.  This answers the case
`n = 4` of Question 3.8 of arXiv:1810.02776.  A nonzero singular matrix is recorded by its image and
kernel, so that the problem becomes one about pairs of subspaces of `F⁴` of complementary dimension.
-/

namespace ZdgMat4

open Matrix Finset Module Submodule ZdgInc
open scoped Classical

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F]

local notation "V" => (Fin 4 → F)
local notation "W" => Submodule F (Fin 4 → F)
local notation "d" => Module.finrank F
local notation "q" => Fintype.card F

instance : Finite (Submodule F (Fin 4 → F)) :=
  Finite.of_injective (fun s => (s : Set (Fin 4 → F))) SetLike.coe_injective

noncomputable instance : Fintype (Submodule F (Fin 4 → F)) := Fintype.ofFinite _

/-! ### Counting subspaces -/

section Count

variable {M : Type*} [AddCommGroup M] [Module F M] [Fintype M]

theorem card_mem (C : Submodule F M) :
    (univ.filter fun v : M => v ∈ C).card = q ^ finrank F C := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := F)]
  exact Module.natCard_eq_pow_finrank

theorem sup_span_eq {A C : Submodule F M} (h : A ≤ C) (hd : finrank F C = finrank F A + 1)
    {v : M} (hv : v ∈ C) (hv' : v ∉ A) : A ⊔ span F {v} = C := by
  have h1 : A ⊔ span F {v} ≤ C := sup_le h (by rwa [span_singleton_le_iff_mem])
  have h2 : A < A ⊔ span F {v} := lt_of_le_not_ge le_sup_left fun h =>
    hv' (h (mem_sup_right (mem_span_singleton_self v)))
  have h3 := finrank_lt_finrank_of_lt h2
  exact eq_of_le_of_finrank_le h1 (by omega)

theorem count (A U B : Submodule F M) (hAU : A ≤ U) (hUB : U ≤ B) (s : Finset (Submodule F M))
    (hs : ∀ C ∈ s, A ≤ C ∧ C ≤ B ∧ finrank F C = finrank F A + 1 ∧ ¬C ≤ U) :
    s.card * (q ^ finrank F A * (q - 1)) + q ^ finrank F U ≤ q ^ finrank F B := by
  set S : Submodule F M → Finset M := fun C => univ.filter fun v => v ∈ C with hS
  have mS : ∀ (C : Submodule F M) v, v ∈ S C ↔ v ∈ C := fun C v => by simp [hS]
  have cS : ∀ C, (S C).card = q ^ finrank F C := fun C => card_mem C
  have disj : (s : Set (Submodule F M)).PairwiseDisjoint fun C => S C \ S A := by
    intro C hC C' hC' hne
    refine disjoint_left.2 fun v hv hv' => hne ?_
    rw [mem_sdiff, mS, mS] at hv hv'
    have a := hs C hC
    have b := hs C' hC'
    rw [← sup_span_eq a.1 a.2.2.1 hv.1 hv.2, ← sup_span_eq b.1 b.2.2.1 hv'.1 hv.2]
  have sub : s.biUnion (fun C => S C \ S A) ⊆ S B \ S U := by
    intro v hv
    obtain ⟨C, hC, hv⟩ := mem_biUnion.1 hv
    rw [mem_sdiff, mS, mS] at hv
    have a := hs C hC
    rw [mem_sdiff, mS, mS]
    refine ⟨a.2.1 hv.1, fun h => a.2.2.2 ?_⟩
    rw [← sup_span_eq a.1 a.2.2.1 hv.1 hv.2]
    exact sup_le hAU (by rwa [span_singleton_le_iff_mem])
  have each : ∀ C ∈ s, (S C \ S A).card = q ^ finrank F A * (q - 1) := by
    intro C hC
    have a := hs C hC
    rw [card_sdiff_of_subset (fun v hv => (mS _ _).2 (a.1 ((mS _ _).1 hv))), cS, cS, a.2.2.1,
      pow_succ, Nat.mul_sub_one]
  have h1 := card_le_card sub
  rw [card_biUnion disj, sum_congr rfl each, sum_const, smul_eq_mul,
    card_sdiff_of_subset (fun v hv => (mS _ _).2 (hUB ((mS _ _).1 hv))), cS, cS] at h1
  have h2 : q ^ finrank F U ≤ q ^ finrank F B :=
    Nat.pow_le_pow_right Fintype.card_pos (finrank_mono hUB)
  omega

end Count

theorem two_le : 2 ≤ q := Fintype.one_lt_card

theorem qr : ∃ r, q = r + 2 := ⟨q - 2, by have := two_le (F := F); omega⟩

theorem dim4 (A : W) : d A ≤ 4 := by
  have := finrank_le A
  simpa using this

theorem eqf {A B : W} (h : A ≤ B) (hd : d B ≤ d A) : A = B := eq_of_le_of_finrank_le h hd

theorem dlt {A B : W} (h : A ≤ B) (hn : ¬B ≤ A) : d A < d B :=
  finrank_lt_finrank_of_lt (lt_of_le_not_ge h hn)

theorem mid {A B : W} (hAB : A ≤ B) (s : Finset W) (hs : ∀ C ∈ s, A ≤ C ∧ C ≤ B ∧ d C = d A + 1)
    (k : ℕ) (hk : d B = d A + k) : s.card * (q - 1) + 1 ≤ q ^ k := by
  have h := count A A B le_rfl hAB s fun C hC => by
    refine ⟨(hs C hC).1, (hs C hC).2.1, (hs C hC).2.2, fun h => ?_⟩
    have := finrank_mono (R := F) h
    have := (hs C hC).2.2
    omega
  rw [hk, pow_add] at h
  have e : s.card * (q ^ d A * (q - 1)) + q ^ d A = q ^ d A * (s.card * (q - 1) + 1) := by ring
  rw [e] at h
  exact Nat.le_of_mul_le_mul_left h (pow_pos Fintype.card_pos _)

theorem mid2 {A B : W} (hAB : A ≤ B) (hk : d B = d A + 2) (s : Finset W)
    (hs : ∀ C ∈ s, A ≤ C ∧ C ≤ B ∧ d C = d A + 1) : s.card ≤ q + 1 := by
  have h := mid hAB s hs 2 hk
  obtain ⟨r, hr⟩ := qr (F := F)
  rw [hr] at h ⊢
  have e : (r + 2) ^ 2 = (r + 3) * (r + 1) + 1 := by ring
  have e1 : r + 2 - 1 = r + 1 := by omega
  rw [e1] at h
  have : s.card * (r + 1) ≤ (r + 3) * (r + 1) := by omega
  exact Nat.le_of_mul_le_mul_right this (by omega)

theorem mid3 {A B : W} (hAB : A ≤ B) (hk : d B = d A + 3) (s : Finset W)
    (hs : ∀ C ∈ s, A ≤ C ∧ C ≤ B ∧ d C = d A + 1) : s.card ≤ q ^ 2 + q + 1 := by
  have h := mid hAB s hs 3 hk
  obtain ⟨r, hr⟩ := qr (F := F)
  rw [hr] at h ⊢
  have e : (r + 2) ^ 3 = ((r + 2) ^ 2 + (r + 2) + 1) * (r + 1) + 1 := by ring
  have e1 : r + 2 - 1 = r + 1 := by omega
  rw [e1] at h
  have : s.card * (r + 1) ≤ ((r + 2) ^ 2 + (r + 2) + 1) * (r + 1) := by omega
  exact Nat.le_of_mul_le_mul_right this (by omega)

/-- Points of `B` outside a hyperplane `U` of `B`. -/
theorem off {U B : W} (hUB : U ≤ B) {k : ℕ} (hU : d U = k) (hB : d B = k + 1) (s : Finset W)
    (hs : ∀ C ∈ s, C ≤ B ∧ d C = 1 ∧ ¬C ≤ U) : s.card ≤ q ^ k := by
  have h := count ⊥ U B bot_le hUB s fun C hC => by
    refine ⟨bot_le, (hs C hC).1, ?_, (hs C hC).2.2⟩
    rw [finrank_bot, (hs C hC).2.1]
  rw [finrank_bot, pow_zero, one_mul, hU, hB, pow_succ] at h
  obtain ⟨r, hr⟩ := qr (F := F)
  rw [hr] at h ⊢
  have e1 : r + 2 - 1 = r + 1 := by omega
  rw [e1] at h
  have e : (r + 2) ^ k * (r + 2) = (r + 2) ^ k * (r + 1) + (r + 2) ^ k := by ring
  have : s.card * (r + 1) ≤ (r + 2) ^ k * (r + 1) := by omega
  exact Nat.le_of_mul_le_mul_right this (by omega)

/-- Hyperplanes containing `A` but not `U`. -/
theorem planes {A U : W} (hAU : A ≤ U) (s : Finset W) (hs : ∀ K ∈ s, d K = 3 ∧ A ≤ K ∧ ¬U ≤ K) :
    s.card * (q - 1) + q ^ (4 - d U) ≤ q ^ (4 - d A) := by
  have : Finite (Module.Dual F V) := Module.finite_of_finite F
  have : Fintype (Module.Dual F V) := Fintype.ofFinite _
  have dim : ∀ X : W, d X.dualAnnihilator = 4 - d X := fun X => by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq X
    rw [finrank_fin_fun] at this
    omega
  have inj : Set.InjOn (fun K : W => K.dualAnnihilator) s := fun a _ b _ h =>
    le_antisymm (Subspace.dualAnnihilator_le_dualAnnihilator_iff.1 h.ge)
      (Subspace.dualAnnihilator_le_dualAnnihilator_iff.1 h.le)
  have h := count (F := F) (M := Module.Dual F V) ⊥ U.dualAnnihilator A.dualAnnihilator bot_le
    (Subspace.dualAnnihilator_le_dualAnnihilator_iff.2 hAU) (s.image fun K => K.dualAnnihilator)
    fun C hC => by
      obtain ⟨K, hK, rfl⟩ := mem_image.1 hC
      have a := hs K hK
      refine ⟨bot_le, Subspace.dualAnnihilator_le_dualAnnihilator_iff.2 a.2.1, ?_, fun h =>
        a.2.2 (Subspace.dualAnnihilator_le_dualAnnihilator_iff.1 h)⟩
      rw [finrank_bot, dim, a.1]
  rw [card_image_of_injOn inj, finrank_bot, pow_zero, one_mul, dim, dim] at h
  exact h

theorem planes1 {p : W} (hp : d p = 1) (s : Finset W) (hs : ∀ K ∈ s, d K = 3 ∧ p ≤ K) :
    s.card ≤ q ^ 2 + q + 1 := by
  have h := planes (le_top : p ≤ ⊤) s fun K hK => ⟨(hs K hK).1, (hs K hK).2, fun h => by
    have := finrank_mono (R := F) h
    rw [finrank_top, finrank_fin_fun, (hs K hK).1] at this
    omega⟩
  rw [finrank_top, finrank_fin_fun, hp] at h
  obtain ⟨r, hr⟩ := qr (F := F)
  rw [hr] at h ⊢
  have e : (r + 2) ^ (4 - 1) = ((r + 2) ^ 2 + (r + 2) + 1) * (r + 1) + 1 := by
    show (r + 2) ^ 3 = _
    ring
  have e1 : r + 2 - 1 = r + 1 := by omega
  rw [e1, e, Nat.sub_self, pow_zero] at h
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h) (by omega)

theorem planes2 {p : W} (hp : d p = 2) (s : Finset W) (hs : ∀ K ∈ s, d K = 3 ∧ p ≤ K) :
    s.card ≤ q + 1 := by
  have h := planes (le_top : p ≤ ⊤) s fun K hK => ⟨(hs K hK).1, (hs K hK).2, fun h => by
    have := finrank_mono (R := F) h
    rw [finrank_top, finrank_fin_fun, (hs K hK).1] at this
    omega⟩
  rw [finrank_top, finrank_fin_fun, hp] at h
  obtain ⟨r, hr⟩ := qr (F := F)
  rw [hr] at h ⊢
  have e : (r + 2) ^ (4 - 2) = (r + 3) * (r + 1) + 1 := by
    show (r + 2) ^ 2 = _
    ring
  have e1 : r + 2 - 1 = r + 1 := by omega
  rw [e1, e, Nat.sub_self, pow_zero] at h
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h) (by omega)

theorem planes2' {m H : W} (hm : d m = 2) (hH : d H = 3) (hmH : m ≤ H) (s : Finset W)
    (hs : ∀ K ∈ s, d K = 3 ∧ m ≤ K ∧ K ≠ H) : s.card ≤ q := by
  have h := planes hmH s fun K hK => ⟨(hs K hK).1, (hs K hK).2.1, fun h =>
    (hs K hK).2.2 (eqf h (by rw [(hs K hK).1, hH])).symm⟩
  rw [hm, hH] at h
  obtain ⟨r, hr⟩ := qr (F := F)
  rw [hr] at h ⊢
  have e1 : r + 2 - 1 = r + 1 := by omega
  have e : (r + 2) ^ (4 - 2) = (r + 2) * (r + 1) + (r + 2) ^ (4 - 3) := by
    show (r + 2) ^ 2 = (r + 2) * (r + 1) + (r + 2) ^ 1
    ring
  rw [e1, e] at h
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h) (by omega)

theorem planes3 {a L : W} (ha : d a = 1) (hL : d L = 2) (haL : a ≤ L) (s : Finset W)
    (hs : ∀ K ∈ s, d K = 3 ∧ a ≤ K ∧ ¬L ≤ K) : s.card ≤ q ^ 2 := by
  have h := planes haL s hs
  rw [ha, hL] at h
  obtain ⟨r, hr⟩ := qr (F := F)
  rw [hr] at h ⊢
  have e1 : r + 2 - 1 = r + 1 := by omega
  have e : (r + 2) ^ (4 - 1) = (r + 2) ^ 2 * (r + 1) + (r + 2) ^ (4 - 2) := by
    show (r + 2) ^ 3 = (r + 2) ^ 2 * (r + 1) + (r + 2) ^ 2
    ring
  rw [e1, e] at h
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h) (by omega)

/-! ### Dimension facts -/

theorem pt_eq {a b : W} (ha : d a = 1) (hb : d b = 1) (h : a ≤ b) : a = b := eqf h (by omega)

theorem inf_planes {H K : W} (hH : d H = 3) (hK : d K = 3) (h : H ≠ K) :
    d (H ⊓ K : W) = 2 := by
  have h1 := finrank_sup_add_finrank_inf_eq H K
  have h2 := dim4 (H ⊔ K)
  have h3 : d (H ⊓ K : W) < d H := dlt inf_le_left fun c => by
    exact h (eqf (le_trans c inf_le_right) (by omega))
  omega

theorem inf_line_plane {L H : W} (hL : d L = 2) (hH : d H = 3) (h : ¬L ≤ H) :
    d (L ⊓ H : W) = 1 := by
  have h1 := finrank_sup_add_finrank_inf_eq L H
  have h2 := dim4 (L ⊔ H)
  have h3 : d (L ⊓ H : W) < d L := dlt inf_le_left fun c => h (le_trans c inf_le_right)
  omega

theorem sup_pts {a b : W} (ha : d a = 1) (hb : d b = 1) (h : a ≠ b) : d (a ⊔ b : W) = 2 := by
  have h1 := finrank_sup_add_finrank_inf_eq a b
  have h3 : d (a ⊓ b : W) < d a := dlt inf_le_left fun c =>
    h (pt_eq ha hb (le_trans c inf_le_right))
  omega

theorem sup_line_pt {L a : W} (hL : d L = 2) (ha : d a = 1) (h : ¬a ≤ L) :
    d (L ⊔ a : W) = 3 := by
  have h1 := finrank_sup_add_finrank_inf_eq L a
  have h3 : d (L ⊓ a : W) < d a := dlt inf_le_right fun c => h (le_trans c inf_le_left)
  omega

theorem inf_lines {L M H : W} (hL : d L = 2) (hM : d M = 2) (hH : d H = 3) (hLH : L ≤ H)
    (hMH : M ≤ H) (h : L ≠ M) : d (L ⊓ M : W) = 1 := by
  have h1 := finrank_sup_add_finrank_inf_eq L M
  have h2 := finrank_mono (R := F) (sup_le hLH hMH)
  have h3 : d (L ⊓ M : W) < d L := dlt inf_le_left fun c =>
    h (eqf (le_trans c inf_le_right) (by omega))
  omega

theorem inf_pt {a X Y : W} (ha : d a = 1) (hX : d (X ⊓ Y : W) ≤ 1) (h1 : a ≤ X) (h2 : a ≤ Y) :
    a = X ⊓ Y := eqf (le_inf h1 h2) (by omega)

/-! ### The projective planes inside the lattice -/

def Pt (A B p : W) : Prop := A ≤ p ∧ p ≤ B ∧ d p = d A + 1
def Ln (A B l : W) : Prop := A ≤ l ∧ l ≤ B ∧ d l = d A + 2
def Inc (A B p l : W) : Prop := Pt A B p ∧ Ln A B l ∧ p ≤ l

theorem plane {A B : W} (hk : d B = d A + 3) : Plane (Inc (F := F) A B) q where
  uniq p p' l l' h1 h2 h3 h4 := by
    by_cases hpp : p = p'
    · exact .inl hpp
    refine .inr ?_
    have hlt : d p < d (p ⊔ p' : W) := dlt le_sup_left fun c =>
      hpp (eqf (le_trans le_sup_right c) (by rw [h1.1.2.2, h2.1.2.2])).symm
    have e1 : (p ⊔ p' : W) = l := eqf (sup_le h1.2.2 h2.2.2) (by
      rw [h1.2.1.2.2]; rw [h1.1.2.2] at hlt; omega)
    have e2 : (p ⊔ p' : W) = l' := eqf (sup_le h3.2.2 h4.2.2) (by
      rw [h3.2.1.2.2]; rw [h1.1.2.2] at hlt; omega)
    exact e1.symm.trans e2
  line l s hs := by
    rcases s.eq_empty_or_nonempty with h | ⟨p0, h0⟩
    · simp [h]
    have hl := (hs p0 h0).2.1
    exact mid2 hl.1 hl.2.2 s fun C hC => ⟨(hs C hC).1.1, (hs C hC).2.2, (hs C hC).1.2.2⟩
  point p s hs := by
    rcases s.eq_empty_or_nonempty with h | ⟨l0, h0⟩
    · simp [h]
    have hp := (hs l0 h0).1
    exact mid2 hp.2.1 (by rw [hk, hp.2.2]) s fun C hC =>
      ⟨(hs C hC).2.2, (hs C hC).2.1.2.1, by rw [(hs C hC).2.1.2.2, hp.2.2]⟩

/-- Flags `X` and antiflags `Y` of a projective plane, given through a map `φ`. -/
theorem inPlane {A B : W} (hk : d B = d A + 3) (φ : W × W → W × W) (X Y : Finset (W × W))
    (hX : ∀ x ∈ X, Inc A B (φ x).1 (φ x).2)
    (hY : ∀ x ∈ Y, Pt A B (φ x).1 ∧ Ln A B (φ x).2 ∧ ¬(φ x).1 ≤ (φ x).2)
    (iX : Set.InjOn φ X) (iY : Set.InjOn φ Y)
    (hadj : ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, x ≠ y → (φ x).1 ≤ (φ y).2 ∨ (φ y).1 ≤ (φ x).2)
    (w : ℕ) (hw : 1 ≤ w) :
    X.card ≤ 2 * q + 1 ∧ w * X.card + Y.card ≤ (2 * q + 1) * w + 3 := by
  have pre : ∀ u ∈ X.image φ ∪ Y.image φ, ∃ x ∈ X ∪ Y, φ x = u ∧ Pt A B u.1 ∧ Ln A B u.2 := by
    intro u hu
    rcases mem_union.1 hu with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      exact ⟨x, mem_union_left _ hx, rfl, (hX x hx).1, (hX x hx).2.1⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      exact ⟨x, mem_union_right _ hx, rfl, (hY x hx).1, (hY x hx).2.1⟩
  have c : Cfg (Inc (F := F) A B) (X.image φ) (Y.image φ) ∅ := by
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun u hu v hv huv => ?_, by simp, by simp⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
      exact hX x hx
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
      exact (hY x hx).2.2 h.2.2
    · obtain ⟨x, hx, rfl, pu, lu⟩ := pre u hu
      obtain ⟨y, hy, rfl, pv, lv⟩ := pre v hv
      rcases hadj x hx y hy (fun h => huv (h ▸ rfl)) with h | h
      · exact .inl ⟨pu, lv, h⟩
      · exact .inr ⟨pv, lu, h⟩
  have h := bound (plane hk) c two_le w hw
  rw [card_image_of_injOn iX, card_image_of_injOn iY] at h
  exact ⟨h.1, by simpa using h.2⟩

/-! ### Directed edges -/

theorem edges {α β : Type*} [DecidableEq β] (X : Finset α) (s t : α → β)
    (ne : ∀ x ∈ X, s x ≠ t x) (h : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → s x = t y ∨ s y = t x) :
    X.card ≤ 3 ∧ (∀ x ∈ X, ∀ y ∈ X, s x = s y → x = y) ∧
      (∀ x ∈ X, ∀ y ∈ X, t x = t y → x = y) := by
  have is : ∀ x ∈ X, ∀ y ∈ X, s x = s y → x = y := by
    intro x hx y hy e
    by_contra hne
    rcases h x hx y hy hne with a | a
    · exact ne y hy (e.symm.trans a)
    · exact ne x hx (e.trans a)
  have it : ∀ x ∈ X, ∀ y ∈ X, t x = t y → x = y := by
    intro x hx y hy e
    by_contra hne
    rcases h x hx y hy hne with a | a
    · exact ne x hx (a.trans e.symm)
    · exact ne y hy (a.trans e)
  refine ⟨?_, is, it⟩
  rcases X.eq_empty_or_nonempty with he | ⟨x0, h0⟩
  · simp [he]
  have sub : X ⊆ insert x0 ((X.filter fun x => s x = t x0) ∪ (X.filter fun x => t x = s x0)) := by
    intro y hy
    rw [mem_insert, mem_union, mem_filter, mem_filter]
    by_cases e : y = x0
    · exact .inl e
    rcases h y hy x0 h0 e with a | a
    · exact .inr (.inl ⟨hy, a⟩)
    · exact .inr (.inr ⟨hy, a.symm⟩)
  have c1 : (X.filter fun x => s x = t x0).card ≤ 1 := card_le_one.2 fun a ha b hb => by
    rw [mem_filter] at ha hb
    exact is a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  have c2 : (X.filter fun x => t x = s x0).card ≤ 1 := card_le_one.2 fun a ha b hb => by
    rw [mem_filter] at ha hb
    exact it a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  have h1 := card_le_card sub
  have h2 := card_insert_le x0 ((X.filter fun x => s x = t x0) ∪ (X.filter fun x => t x = s x0))
  have h3 := card_union_le (X.filter fun x => s x = t x0) (X.filter fun x => t x = s x0)
  omega

/-! ### The model -/

def Adj (x y : W × W) : Prop := x.1 ≤ y.2 ∨ y.1 ≤ x.2

def Valid (x : W × W) : Prop := d x.1 + d x.2 = 4 ∧ 1 ≤ d x.1 ∧ d x.1 ≤ 3

def IsCl (T : Finset (W × W)) : Prop := (∀ x ∈ T, Valid x) ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Adj x y

theorem Adj.symm' {x y : W × W} (h : Adj x y) : Adj y x := Or.symm h

theorem card_fst (X : Finset (W × W)) (h : ∀ x ∈ X, ∀ y ∈ X, x.2 = y.2) :
    (X.image Prod.fst).card = X.card :=
  card_image_of_injOn fun x hx y hy e => Prod.ext e (h x hx y hy)

theorem card_snd (X : Finset (W × W)) (h : ∀ x ∈ X, ∀ y ∈ X, x.1 = y.1) :
    (X.image Prod.snd).card = X.card :=
  card_image_of_injOn fun x hx y hy e => Prod.ext (h x hx y hy) e

/-- The case with a three-dimensional image. -/
theorem case3 {M : Finset (W × W)} (hM : IsCl M) {z : W × W} (hz : z ∈ M) (h3 : d z.1 = 3) :
    M.card ≤ 3 * q ^ 2 + 2 * q + 6 := by
  have vz := hM.1 z hz
  have z2 : d z.2 = 1 := by have := vz.1; omega
  have key : ∀ x ∈ M, x ≠ z → (d x.1 = 1 ∧ d x.2 = 3) ∧ (x.2 = z.1 ∨ x.1 = z.2) := by
    intro x hx hne
    have v := hM.1 x hx
    rcases hM.2 z hz x hx (Ne.symm hne) with h | h
    · have := finrank_mono (R := F) h
      have := v.1
      have := v.2.1
      refine ⟨⟨by omega, by omega⟩, .inl (eqf h (by omega)).symm⟩
    · have := finrank_mono (R := F) h
      have := v.1
      have := v.2.1
      refine ⟨⟨by omega, by omega⟩, .inr (eqf h (by omega))⟩
  set A := M.filter fun x => x ≠ z ∧ x.2 = z.1 with hA
  set B := M.filter fun x => x ≠ z ∧ x.1 = z.2 with hB
  have sub : M ⊆ insert z (A ∪ B) := by
    intro x hx
    by_cases e : x = z
    · exact mem_insert.2 (.inl e)
    refine mem_insert_of_mem (mem_union.2 ?_)
    rcases (key x hx e).2 with a | a
    · exact .inl (mem_filter.2 ⟨hx, e, a⟩)
    · exact .inr (mem_filter.2 ⟨hx, e, a⟩)
  have mA : ∀ x ∈ A, x ∈ M ∧ x ≠ z ∧ x.2 = z.1 := fun x hx => mem_filter.1 hx
  have mB : ∀ x ∈ B, x ∈ M ∧ x ≠ z ∧ x.1 = z.2 := fun x hx => mem_filter.1 hx
  have cA : A.card ≤ q ^ 2 + q + 1 + 1 := by
    have s := card_filter_add_card_filter_not (s := A) (fun x => x.1 ≤ x.2)
    have a1 : (A.filter fun x => x.1 ≤ x.2).card ≤ q ^ 2 + q + 1 := by
      rw [← card_fst]
      · refine mid3 (bot_le : ⊥ ≤ z.1) (by rw [finrank_bot, h3]) _ fun C hC => ?_
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
        rw [mem_filter] at hx
        have a := mA x hx.1
        exact ⟨bot_le, a.2.2 ▸ hx.2, by rw [finrank_bot, (key x a.1 a.2.1).1.1]⟩
      · intro x hx y hy
        rw [(mA x (mem_filter.1 hx).1).2.2, (mA y (mem_filter.1 hy).1).2.2]
    have a2 : (A.filter fun x => ¬x.1 ≤ x.2).card ≤ 1 := card_le_one.2 fun x hx y hy => by
      rw [mem_filter] at hx hy
      have a := mA x hx.1
      have b := mA y hy.1
      by_contra hne
      rcases hM.2 x a.1 y b.1 hne with h | h
      · exact hx.2 (h.trans (b.2.2.trans a.2.2.symm).le)
      · exact hy.2 (h.trans (a.2.2.trans b.2.2.symm).le)
    omega
  have cB : B.card ≤ q ^ 2 + q + 1 + 1 := by
    have s := card_filter_add_card_filter_not (s := B) (fun x => x.1 ≤ x.2)
    have a1 : (B.filter fun x => x.1 ≤ x.2).card ≤ q ^ 2 + q + 1 := by
      rw [← card_snd]
      · refine planes1 z2 _ fun C hC => ?_
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
        rw [mem_filter] at hx
        have a := mB x hx.1
        exact ⟨(key x a.1 a.2.1).1.2, a.2.2 ▸ hx.2⟩
      · intro x hx y hy
        rw [(mB x (mem_filter.1 hx).1).2.2, (mB y (mem_filter.1 hy).1).2.2]
    have a2 : (B.filter fun x => ¬x.1 ≤ x.2).card ≤ 1 := card_le_one.2 fun x hx y hy => by
      rw [mem_filter] at hx hy
      have a := mB x hx.1
      have b := mB y hy.1
      by_contra hne
      rcases hM.2 x a.1 y b.1 hne with h | h
      · exact hy.2 ((b.2.2.trans a.2.2.symm).le.trans h)
      · exact hx.2 ((a.2.2.trans b.2.2.symm).le.trans h)
    omega
  have h1 := card_le_card sub
  have h2 := card_insert_le z (A ∪ B)
  have h4 := card_union_le A B
  have hq := two_le (F := F)
  nlinarith

/-- The case with a vertex whose image and kernel are the same plane of the projective space. -/
theorem caseDiag {M : Finset (W × W)} (hM : IsCl M) (no3 : ∀ x ∈ M, d x.1 ≠ 3) {L0 : W}
    (h0 : (L0, L0) ∈ M) (hL : d L0 = 2) : M.card ≤ 3 * q ^ 2 + 2 * q + 6 := by
  have hq := two_le (F := F)
  set T1 := M.filter fun x => d x.1 = 1 with hT1
  set T2 := M.filter fun x => ¬d x.1 = 1 with hT2
  have split : T1.card + T2.card = M.card := card_filter_add_card_filter_not _
  have m1 : ∀ x ∈ T1, x ∈ M ∧ d x.1 = 1 ∧ d x.2 = 3 := by
    intro x hx
    rw [hT1, mem_filter] at hx
    have := (hM.1 x hx.1).1
    exact ⟨hx.1, hx.2, by omega⟩
  have m2 : ∀ x ∈ T2, x ∈ M ∧ d x.1 = 2 ∧ d x.2 = 2 := by
    intro x hx
    rw [hT2, mem_filter] at hx
    have v := hM.1 x hx.1
    have := v.1
    have := v.2.1
    have := v.2.2
    have := no3 x hx.1
    have := hx.2
    exact ⟨hx.1, by omega, by omega⟩
  set ZL := T2.filter fun x => x.1 = L0 ∧ x.2 ≠ L0 with hZL
  set ZR := T2.filter fun x => x.2 = L0 ∧ x.1 ≠ L0 with hZR
  have mZL : ∀ x ∈ ZL, x ∈ M ∧ d x.2 = 2 ∧ x.1 = L0 ∧ x.2 ≠ L0 := fun x hx => by
    rw [hZL, mem_filter] at hx
    exact ⟨(m2 x hx.1).1, (m2 x hx.1).2.2, hx.2⟩
  have mZR : ∀ x ∈ ZR, x ∈ M ∧ d x.1 = 2 ∧ x.2 = L0 ∧ x.1 ≠ L0 := fun x hx => by
    rw [hZR, mem_filter] at hx
    exact ⟨(m2 x hx.1).1, (m2 x hx.1).2.1, hx.2⟩
  have zl1 : ZL.card ≤ 1 := card_le_one.2 fun x hx y hy => by
    have a := mZL x hx
    have b := mZL y hy
    by_contra hne
    rcases hM.2 x a.1 y b.1 hne with h | h
    · rw [a.2.2.1] at h
      exact b.2.2.2 (eqf h (by rw [b.2.1, hL])).symm
    · rw [b.2.2.1] at h
      exact a.2.2.2 (eqf h (by rw [a.2.1, hL])).symm
  have zr1 : ZR.card ≤ 1 := card_le_one.2 fun x hx y hy => by
    have a := mZR x hx
    have b := mZR y hy
    by_contra hne
    rcases hM.2 x a.1 y b.1 hne with h | h
    · rw [b.2.2.1] at h
      exact a.2.2.2 (eqf h (by rw [a.2.1, hL]))
    · rw [a.2.2.1] at h
      exact b.2.2.2 (eqf h (by rw [b.2.1, hL]))
  have c2 : T2.card ≤ 1 + ZL.card + ZR.card := by
    have sub : T2 ⊆ insert (L0, L0) (ZL ∪ ZR) := by
      intro x hx
      by_cases e : x = (L0, L0)
      · exact mem_insert.2 (.inl e)
      refine mem_insert_of_mem (mem_union.2 ?_)
      have a := m2 x hx
      rcases hM.2 x a.1 (L0, L0) h0 e with h | h
      · have e1 : x.1 = L0 := eqf h (by rw [a.2.1, hL])
        exact .inl (mem_filter.2 ⟨hx, e1, fun e2 => e (Prod.ext e1 e2)⟩)
      · have e2 : x.2 = L0 := (eqf h (by rw [a.2.2, hL])).symm
        exact .inr (mem_filter.2 ⟨hx, e2, fun e1 => e (Prod.ext e1 e2)⟩)
    have h1 := card_le_card sub
    have h2 := card_insert_le (L0, L0) (ZL ∪ ZR)
    have h3 := card_union_le ZL ZR
    omega
  have adj0 : ∀ x ∈ T1, x.1 ≤ L0 ∨ L0 ≤ x.2 := fun x hx => by
    have a := m1 x hx
    refine hM.2 x a.1 (L0, L0) h0 fun e => ?_
    have := a.2.1
    rw [e] at this
    change d L0 = 1 at this
    omega
  set X := T1.filter fun x => x.1 ≤ L0 ∧ L0 ≤ x.2 with hX
  set U := T1.filter fun x => x.1 ≤ L0 ∧ ¬L0 ≤ x.2 with hU
  set Y := T1.filter fun x => ¬x.1 ≤ L0 ∧ L0 ≤ x.2 with hY
  have c1 : T1.card ≤ X.card + U.card + Y.card := by
    have sub : T1 ⊆ (X ∪ U) ∪ Y := by
      intro x hx
      by_cases a : x.1 ≤ L0
      · by_cases b : L0 ≤ x.2
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, a, b⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hx, a, (adj0 x hx).resolve_left a⟩)
    have h1 := card_le_card sub
    have h2 := card_union_le (X ∪ U) Y
    have h3 := card_union_le X U
    omega
  have cX : X.card ≤ (q + 1) * (q + 1) := by
    have sub : X ⊆ (X.image Prod.fst) ×ˢ (X.image Prod.snd) := fun x hx =>
      mem_product.2 ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
    have a : (X.image Prod.fst).card ≤ q + 1 := by
      refine mid2 (bot_le : ⊥ ≤ L0) (by rw [finrank_bot, hL]) _ fun C hC => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
      rw [hX, mem_filter] at hx
      exact ⟨bot_le, hx.2.1, by rw [finrank_bot, (m1 x hx.1).2.1]⟩
    have b : (X.image Prod.snd).card ≤ q + 1 := by
      refine planes2 hL _ fun C hC => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
      rw [hX, mem_filter] at hx
      exact ⟨(m1 x hx.1).2.2, hx.2.2⟩
    have h1 := card_le_card sub
    rw [card_product] at h1
    exact le_trans h1 (Nat.mul_le_mul a b)
  have mU : ∀ x ∈ U, x ∈ M ∧ d x.1 = 1 ∧ d x.2 = 3 ∧ x.1 ≤ L0 ∧ ¬L0 ≤ x.2 := fun x hx => by
    rw [hU, mem_filter] at hx
    exact ⟨(m1 x hx.1).1, (m1 x hx.1).2.1, (m1 x hx.1).2.2, hx.2⟩
  have mY : ∀ x ∈ Y, x ∈ M ∧ d x.1 = 1 ∧ d x.2 = 3 ∧ ¬x.1 ≤ L0 ∧ L0 ≤ x.2 := fun x hx => by
    rw [hY, mem_filter] at hx
    exact ⟨(m1 x hx.1).1, (m1 x hx.1).2.1, (m1 x hx.1).2.2, hx.2⟩
  have cut : ∀ x ∈ U, d (x.2 ⊓ L0 : W) = 1 := fun x hx => by
    rw [inf_comm]
    exact inf_line_plane hL (mU x hx).2.2.1 (mU x hx).2.2.2.2
  have cU : U.card + ZL.card ≤ q ^ 2 + 2 := by
    set A0 := U.filter fun x => x.1 ≤ x.2 with hA0
    set AA := U.filter fun x => ¬x.1 ≤ x.2 with hAA
    have s : A0.card + AA.card = U.card := card_filter_add_card_filter_not _
    have mA0 : ∀ x ∈ A0, x ∈ U ∧ x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
    have mAA : ∀ x ∈ AA, x ∈ U ∧ ¬x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
    have self : ∀ x ∈ A0, x.1 = x.2 ⊓ L0 := fun x hx =>
      inf_pt (mU x (mA0 x hx).1).2.1 (cut x (mA0 x hx).1).le (mA0 x hx).2
        (mU x (mA0 x hx).1).2.2.2.1
    have same : ∀ x ∈ A0, ∀ y ∈ A0, x.1 = y.1 := by
      intro x hx y hy
      by_cases e : x = y
      · rw [e]
      have a := mU x (mA0 x hx).1
      have b := mU y (mA0 y hy).1
      rcases hM.2 x a.1 y b.1 e with h | h
      · have := inf_pt a.2.1 (cut y (mA0 y hy).1).le h a.2.2.2.1
        exact this.trans (self y hy).symm
      · have := inf_pt b.2.1 (cut x (mA0 x hx).1).le h b.2.2.2.1
        exact (this.trans (self x hx).symm).symm
    have E := edges AA (fun x => x.1) (fun x => x.2 ⊓ L0)
      (fun x hx h => (mAA x hx).2 (h.le.trans inf_le_left))
      (fun x hx y hy e => by
        have a := mU x (mAA x hx).1
        have b := mU y (mAA y hy).1
        rcases hM.2 x a.1 y b.1 e with h | h
        · exact .inl (inf_pt a.2.1 (cut y (mAA y hy).1).le h a.2.2.2.1)
        · exact .inr (inf_pt b.2.1 (cut x (mAA x hx).1).le h b.2.2.2.1))
    have viaZ : ∀ z ∈ ZL, ∀ x ∈ U, x.1 = z.2 ⊓ L0 := by
      intro z hz x hx
      have c := mZL z hz
      have a := mU x hx
      have dz : d (z.2 ⊓ L0 : W) ≤ 1 := by
        have h3 : d (z.2 ⊓ L0 : W) < d L0 := dlt inf_le_right fun h =>
          c.2.2.2 (eqf (le_trans h inf_le_left) (by rw [c.2.1, hL])).symm
        omega
      have ne : x ≠ z := fun e => by
        have h1 := a.2.1
        rw [e, c.2.2.1, hL] at h1
        omega
      rcases hM.2 x a.1 z c.1 ne with h | h
      · exact inf_pt a.2.1 dz h a.2.2.2.1
      · exact absurd (c.2.2.1 ▸ h) a.2.2.2.2
    rcases A0.eq_empty_or_nonempty with he | ⟨a0, ha0⟩
    · have : A0.card = 0 := by rw [he, card_empty]
      have h1 := E.1
      have h4 : 4 ≤ q ^ 2 + 2 := by nlinarith
      omega
    have cA0 : A0.card ≤ q ^ 2 := by
      rw [← card_snd _ same]
      refine planes3 (mU a0 (mA0 a0 ha0).1).2.1 hL (mU a0 (mA0 a0 ha0).1).2.2.2.1 _ fun C hC => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
      have a := mU x (mA0 x hx).1
      exact ⟨a.2.2.1, (same a0 ha0 x hx).le.trans (mA0 x hx).2, a.2.2.2.2⟩
    have star : ∀ x ∈ AA, x.1 = a0.1 ∨ x.2 ⊓ L0 = a0.1 := by
      intro x hx
      have a := mU x (mAA x hx).1
      have b := mU a0 (mA0 a0 ha0).1
      have ne : x ≠ a0 := fun e => (mAA x hx).2 (e ▸ (mA0 a0 ha0).2)
      rcases hM.2 x a.1 a0 b.1 ne with h | h
      · exact .inl ((inf_pt a.2.1 (cut a0 (mA0 a0 ha0).1).le h a.2.2.2.1).trans (self a0 ha0).symm)
      · exact .inr (inf_pt b.2.1 (cut x (mAA x hx).1).le h b.2.2.2.1).symm
    have cAA : AA.card ≤ 2 := by
      have sub : AA ⊆ (AA.filter fun x => x.1 = a0.1) ∪ (AA.filter fun x => x.2 ⊓ L0 = a0.1) := by
        intro x hx
        rcases star x hx with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
      have b1 : (AA.filter fun x => x.1 = a0.1).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        exact E.2.1 x hx.1 y hy.1 (hx.2.trans hy.2.symm)
      have b2 : (AA.filter fun x => x.2 ⊓ L0 = a0.1).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        exact E.2.2 x hx.1 y hy.1 (hx.2.trans hy.2.symm)
      have h1 := card_le_card sub
      have h2 := card_union_le (AA.filter fun x => x.1 = a0.1) (AA.filter fun x => x.2 ⊓ L0 = a0.1)
      omega
    rcases ZL.eq_empty_or_nonempty with hz | ⟨z, hz⟩
    · have : ZL.card = 0 := by rw [hz, card_empty]
      omega
    have : AA.card ≤ 1 := card_le_one.2 fun x hx y hy =>
      E.2.1 x hx y hy ((viaZ z hz x (mAA x hx).1).trans (viaZ z hz y (mAA y hy).1).symm)
    omega
  have join : ∀ x ∈ Y, d (L0 ⊔ x.1 : W) = 3 := fun x hx =>
    sup_line_pt hL (mY x hx).2.1 (mY x hx).2.2.2.1
  have up : ∀ x ∈ Y, ∀ K : W, d K = 3 → L0 ≤ K → x.1 ≤ K → L0 ⊔ x.1 = K := fun x hx K hK a b =>
    eqf (sup_le a b) (by rw [join x hx, hK])
  have cY : Y.card + ZR.card ≤ q ^ 2 + 2 := by
    set B0 := Y.filter fun x => x.1 ≤ x.2 with hB0
    set BA := Y.filter fun x => ¬x.1 ≤ x.2 with hBA
    have s : B0.card + BA.card = Y.card := card_filter_add_card_filter_not _
    have mB0 : ∀ x ∈ B0, x ∈ Y ∧ x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
    have mBA : ∀ x ∈ BA, x ∈ Y ∧ ¬x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
    have self : ∀ x ∈ B0, L0 ⊔ x.1 = x.2 := fun x hx =>
      up x (mB0 x hx).1 x.2 (mY x (mB0 x hx).1).2.2.1 (mY x (mB0 x hx).1).2.2.2.2 (mB0 x hx).2
    have same : ∀ x ∈ B0, ∀ y ∈ B0, x.2 = y.2 := by
      intro x hx y hy
      by_cases e : x = y
      · rw [e]
      have a := mY x (mB0 x hx).1
      have b := mY y (mB0 y hy).1
      rcases hM.2 x a.1 y b.1 e with h | h
      · exact (self x hx).symm.trans (up x (mB0 x hx).1 y.2 b.2.2.1 b.2.2.2.2 h)
      · exact ((self y hy).symm.trans (up y (mB0 y hy).1 x.2 a.2.2.1 a.2.2.2.2 h)).symm
    have E := edges BA (fun x => L0 ⊔ x.1) (fun x => x.2)
      (fun x hx h => (mBA x hx).2 (le_sup_right.trans h.le))
      (fun x hx y hy e => by
        have a := mY x (mBA x hx).1
        have b := mY y (mBA y hy).1
        rcases hM.2 x a.1 y b.1 e with h | h
        · exact .inl (up x (mBA x hx).1 y.2 b.2.2.1 b.2.2.2.2 h)
        · exact .inr (up y (mBA y hy).1 x.2 a.2.2.1 a.2.2.2.2 h))
    have viaZ : ∀ z ∈ ZR, ∀ x ∈ Y, x.2 = L0 ⊔ z.1 := by
      intro z hz x hx
      have c := mZR z hz
      have a := mY x hx
      have ne : x ≠ z := fun e => by
        have h1 := a.2.1
        rw [e, c.2.1] at h1
        omega
      rcases hM.2 x a.1 z c.1 ne with h | h
      · exact absurd (c.2.2.1 ▸ h) a.2.2.2.1
      · have h3 : d L0 < d (L0 ⊔ z.1 : W) := dlt le_sup_left fun k =>
          c.2.2.2 (eqf (le_trans le_sup_right k) (by rw [c.2.1, hL]))
        exact (eqf (sup_le a.2.2.2.2 h) (by rw [a.2.2.1]; omega)).symm
    rcases B0.eq_empty_or_nonempty with he | ⟨b0, hb0⟩
    · have : B0.card = 0 := by rw [he, card_empty]
      have h1 := E.1
      have h4 : 4 ≤ q ^ 2 + 2 := by nlinarith
      omega
    have cB0 : B0.card ≤ q ^ 2 := by
      rw [← card_fst _ same]
      have hb := mY b0 (mB0 b0 hb0).1
      refine off (U := L0) (B := b0.2) hb.2.2.2.2 hL hb.2.2.1 _ fun C hC => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
      have a := mY x (mB0 x hx).1
      exact ⟨(mB0 x hx).2.trans (same x hx b0 hb0).le, a.2.1, a.2.2.2.1⟩
    have star : ∀ x ∈ BA, L0 ⊔ x.1 = b0.2 ∨ x.2 = b0.2 := by
      intro x hx
      have a := mY x (mBA x hx).1
      have b := mY b0 (mB0 b0 hb0).1
      have ne : x ≠ b0 := fun e => (mBA x hx).2 (e ▸ (mB0 b0 hb0).2)
      rcases hM.2 x a.1 b0 b.1 ne with h | h
      · exact .inl (up x (mBA x hx).1 b0.2 b.2.2.1 b.2.2.2.2 h)
      · exact .inr ((up b0 (mB0 b0 hb0).1 x.2 a.2.2.1 a.2.2.2.2 h).symm.trans (self b0 hb0))
    have cBA : BA.card ≤ 2 := by
      have sub : BA ⊆ (BA.filter fun x => L0 ⊔ x.1 = b0.2) ∪ (BA.filter fun x => x.2 = b0.2) := by
        intro x hx
        rcases star x hx with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
      have b1 : (BA.filter fun x => L0 ⊔ x.1 = b0.2).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        exact E.2.1 x hx.1 y hy.1 (hx.2.trans hy.2.symm)
      have b2 : (BA.filter fun x => x.2 = b0.2).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        exact E.2.2 x hx.1 y hy.1 (hx.2.trans hy.2.symm)
      have h1 := card_le_card sub
      have h2 := card_union_le (BA.filter fun x => L0 ⊔ x.1 = b0.2) (BA.filter fun x => x.2 = b0.2)
      omega
    rcases ZR.eq_empty_or_nonempty with hz | ⟨z, hz⟩
    · have : ZR.card = 0 := by rw [hz, card_empty]
      omega
    have : BA.card ≤ 1 := card_le_one.2 fun x hx y hy =>
      E.2.2 x hx y hy ((viaZ z hz x (mBA x hx).1).trans (viaZ z hz y (mBA y hy).1).symm)
    omega
  nlinarith

end ZdgMat4
