import Mathlib.Analysis.Convex.Exposed
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Faces of a polyhedron and sets of active constraints

For a polyhedron `{x | ∀ i ∈ I, 0 ≤ s i x}` given by finitely many affine functions, the nonempty
exposed faces correspond to the sets of constraints that are active at some point, and the
dimension of a face is the dimension of the common kernel of the linear parts.
-/

namespace PolyFace

open Set Filter Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polyhedron cut out by `0 ≤ s i x`, `i ∈ I`. -/
def poly (I : Finset ι) (s : ι → E → ℝ) : Set E := {x | ∀ i ∈ I, 0 ≤ s i x}

/-- The constraints active at `x`. -/
def act (I : Finset ι) (s : ι → E → ℝ) (x : E) : Set ι := {i | i ∈ I ∧ s i x = 0}

/-- The common kernel of the linear forms with index in `S`. -/
def dir (l : ι → E →ₗ[ℝ] ℝ) (S : Set ι) : Submodule ℝ E where
  carrier := {v | ∀ i ∈ S, l i v = 0}
  add_mem' := by intro a b ha hb i hi; rw [map_add, ha i hi, hb i hi, add_zero]
  zero_mem' := by intro i _; exact map_zero _
  smul_mem' := by intro c x hx i hi; rw [map_smul, hx i hi, smul_zero]

/-- The points of the polyhedron where all constraints in `S` are active. -/
def face (I : Finset ι) (s : ι → E → ℝ) (S : Set ι) : Set E :=
  {x | x ∈ poly I s ∧ S ⊆ act I s x}

variable {I : Finset ι} {s : ι → E → ℝ} {l : ι → E →ₗ[ℝ] ℝ}
  (h : ∀ i x v, s i (x + v) = s i x + l i v)

include h

theorem l_sub (i : ι) (x y : E) : l i (x - y) = s i x - s i y := by
  have := h i y (x - y)
  rw [add_sub_cancel] at this
  linarith

theorem convex_poly : Convex ℝ (poly I s) := by
  intro x hx y hy a b ha hb hab i hi
  obtain rfl : b = 1 - a := by linarith
  have e : a • x + (1 - a) • y = y + a • (x - y) := by module
  rw [e, h, map_smul, l_sub h, smul_eq_mul]
  nlinarith [mul_nonneg ha (hx i hi), mul_nonneg hb (hy i hi)]

theorem isExposed_face [FiniteDimensional ℝ E] (S : Set ι) :
    IsExposed ℝ (poly I s) (face I s S) := by
  classical
  rintro ⟨x0, hx0, hS⟩
  let L : E →ₗ[ℝ] ℝ := -∑ i ∈ I.filter (· ∈ S), l i
  have hL : ∀ x y, L y - L x = ∑ i ∈ I.filter (· ∈ S), (s i x - s i y) := by
    intro x y
    simp only [L, LinearMap.neg_apply, LinearMap.sum_apply]
    rw [neg_sub_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_sub, l_sub h]
  refine ⟨LinearMap.toContinuousLinearMap L, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxS⟩
    refine ⟨hx, fun y hy => ?_⟩
    have h1 := hL x y
    have h2 : ∑ i ∈ I.filter (· ∈ S), (s i x - s i y) ≤ 0 := Finset.sum_nonpos fun i hi => by
      have h3 := (hxS (Finset.mem_filter.1 hi).2).2
      have h4 := hy i (Finset.mem_filter.1 hi).1
      linarith
    change L y ≤ L x
    linarith
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun i hi => ?_⟩
    have hiI := (hS hi).1
    refine ⟨hiI, le_antisymm ?_ (hx i hiI)⟩
    have h1 : L x0 ≤ L x := hm x0 hx0
    have h2 := hL x x0
    have h3 : ∑ i ∈ I.filter (· ∈ S), (s i x - s i x0) = ∑ i ∈ I.filter (· ∈ S), s i x :=
      Finset.sum_congr rfl fun j hj => by rw [(hS (Finset.mem_filter.1 hj).2).2, sub_zero]
    have h4 := Finset.single_le_sum (f := fun i => s i x)
      (fun j hj => hx j (Finset.mem_filter.1 hj).1) (Finset.mem_filter.2 ⟨hiI, hi⟩)
    linarith

theorem exists_min {F : Set E} (hF : F ⊆ poly I s) (hc : Convex ℝ F) (hn : F.Nonempty) :
    ∃ x ∈ F, ∀ y ∈ F, act I s x ⊆ act I s y := by
  have hfin : ∀ x, (act I s x).Finite := fun x => I.finite_toSet.subset fun i hi => hi.1
  obtain ⟨x, hx, hmin⟩ :=
    (InvImage.wf (fun x => (act I s x).ncard) Nat.lt_wfRel.wf).has_min F hn
  refine ⟨x, hx, fun y hy => ?_⟩
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ F :=
    hc hx hy (by norm_num) (by norm_num) (by norm_num)
  set m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y with hmd
  have e : m = y + (1 / 2 : ℝ) • (x - y) := by rw [hmd]; module
  have hs : ∀ i, s i m = (s i x + s i y) / 2 := by
    intro i
    rw [e, h, map_smul, l_sub h, smul_eq_mul]
    ring
  have hsub : act I s m ⊆ act I s x ∩ act I s y := by
    rintro i ⟨hi, h0⟩
    have h1 := hF hx i hi
    have h2 := hF hy i hi
    rw [hs] at h0
    exact ⟨⟨hi, by linarith⟩, ⟨hi, by linarith⟩⟩
  have hle : (act I s x).ncard ≤ (act I s m).ncard := not_lt.1 (hmin m hm)
  have heq := Set.eq_of_subset_of_ncard_le (fun i hi => (hsub hi).1) hle (hfin x)
  intro i hi
  rw [← heq] at hi
  exact (hsub hi).2

theorem exists_step {x v : E} (hx : x ∈ poly I s) (hv : v ∈ dir l (act I s x)) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ poly I s := by
  have key : ∀ i ∈ I, ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ s i (x + ε • v) := by
    intro i hi
    rcases (hx i hi).eq_or_lt with h0 | h0
    · refine Eventually.of_forall fun ε => ?_
      rw [h, map_smul, hv i ⟨hi, h0.symm⟩, ← h0, smul_zero, add_zero]
    · have ht : Tendsto (fun ε : ℝ => s i x + ε * l i v) (𝓝[>] 0) (𝓝 (s i x + 0 * l i v)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul, add_zero] at ht
      filter_upwards [ht.eventually (lt_mem_nhds h0)] with ε hε
      rw [h, map_smul, smul_eq_mul]
      exact hε.le
  obtain ⟨ε, h1, h2⟩ :=
    (((Filter.eventually_all_finset I).2 key).and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- A nonempty convex extreme subset is the face of the constraints active at one of its points. -/
theorem eq_face {F : Set E} (hF : IsExtreme ℝ (poly I s) F) (hc : Convex ℝ F)
    (hn : F.Nonempty) : ∃ x ∈ poly I s, F = face I s (act I s x) := by
  obtain ⟨x, hx, hm⟩ := exists_min h hF.subset hc hn
  refine ⟨x, hF.subset hx, Subset.antisymm (fun y hy => ⟨hF.subset hy, hm y hy⟩) ?_⟩
  rintro y ⟨hy, hxy⟩
  obtain ⟨ε, he, hz⟩ := exists_step h (v := x - y) (hF.subset hx)
    (fun i hi => by rw [l_sub h, hi.2, (hxy hi).2, sub_zero])
  refine hF.left_mem_of_mem_openSegment hy hz hx ?_
  have h1 : (0 : ℝ) < 1 + ε := by linarith
  have h2 : 1 / (1 + ε) * ε = 1 - 1 / (1 + ε) := by field_simp; ring
  refine ⟨1 - 1 / (1 + ε), 1 / (1 + ε), ?_, by positivity, by ring, ?_⟩
  · rw [← h2]; positivity
  · rw [smul_add, smul_smul, h2]; module

/-- For a polyhedron, exposed faces and convex extreme subsets are the same. -/
theorem isExposed_iff [FiniteDimensional ℝ E] {F : Set E} (hn : F.Nonempty) :
    IsExposed ℝ (poly I s) F ↔ IsExtreme ℝ (poly I s) F ∧ Convex ℝ F := by
  constructor
  · exact fun hF => ⟨hF.isExtreme, hF.convex (convex_poly h)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x, -, rfl⟩ := eq_face h h1 h2 hn
    exact isExposed_face h _

theorem vectorSpan_face {x : E} (hx : x ∈ poly I s) :
    vectorSpan ℝ (face I s (act I s x)) = dir l (act I s x) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨y, hy, z, hz, rfl⟩ i hi
    change l i (y - z) = 0
    rw [l_sub h, (hy.2 hi).2, (hz.2 hi).2, sub_zero]
  · intro v hv
    obtain ⟨ε, he, hz⟩ := exists_step h hx hv
    have h1 : x + ε • v ∈ face I s (act I s x) :=
      ⟨hz, fun i hi => ⟨hi.1, by rw [h, map_smul, hv i hi, hi.2, smul_zero, add_zero]⟩⟩
    have h0 : x ∈ face I s (act I s x) := ⟨hx, subset_rfl⟩
    have h2 := vsub_mem_vectorSpan ℝ h1 h0
    rw [vsub_eq_sub, add_sub_cancel_left] at h2
    have h3 := Submodule.smul_mem _ ε⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ he.ne', one_smul] at h3

/-- Counting faces by dimension is counting active sets by the dimension of their kernel. -/
theorem ncard_faces [FiniteDimensional ℝ E] (d : ℕ) :
    {F | IsExposed ℝ (poly I s) F ∧ F.Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ F) = d}.ncard =
    {S | (∃ x ∈ poly I s, act I s x = S) ∧ Module.finrank ℝ (dir l S) = d}.ncard := by
  have hinj : Set.InjOn (face I s)
      {S | (∃ x ∈ poly I s, act I s x = S) ∧ Module.finrank ℝ (dir l S) = d} := by
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩ _ ⟨⟨y, hy, rfl⟩, -⟩ e
    have h1 : x ∈ face I s (act I s y) := e ▸ ⟨hx, subset_rfl⟩
    have h2 : y ∈ face I s (act I s x) := e ▸ ⟨hy, subset_rfl⟩
    exact Subset.antisymm h2.2 h1.2
  rw [← hinj.ncard_image]
  congr 1
  ext F
  constructor
  · rintro ⟨hF, hn, hd⟩
    obtain ⟨x, hx, rfl⟩ := eq_face h hF.isExtreme (hF.convex (convex_poly h)) hn
    exact ⟨_, ⟨⟨x, hx, rfl⟩, by rw [← vectorSpan_face h hx]; exact hd⟩, rfl⟩
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hd⟩, rfl⟩
    exact ⟨isExposed_face h _, ⟨x, hx, subset_rfl⟩, by rw [vectorSpan_face h hx]; exact hd⟩

end PolyFace
