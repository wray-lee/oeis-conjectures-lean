import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Domination in unit graphs of rings

Answers Open problem 2 of Du and Gan, *Domination parameters of unit graphs of rings*,
Axioms 14 (2025), 399: if the Jacobson radical of a ring is nonzero, then the domination number
and the total domination number of its unit graph coincide.
-/

universe u

namespace UnitDom

open Cardinal

variable (R : Type u) [Ring R]

/-- The unit graph of `R`: distinct `x`, `y` are adjacent iff `x + y` is a unit. -/
def unitGraph : SimpleGraph R where
  Adj x y := x ≠ y ∧ IsUnit (x + y)
  symm := ⟨fun x y h => ⟨h.1.symm, add_comm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {R}

/-- Every vertex outside `D` has a neighbour in `D`. -/
def IsDom (D : Set R) : Prop := ∀ x, x ∉ D → ∃ d ∈ D, (unitGraph R).Adj x d

/-- Every vertex has a neighbour in `D`. -/
def IsTotalDom (D : Set R) : Prop := ∀ x, ∃ d ∈ D, (unitGraph R).Adj x d

/-- Total domination in the closed unit graph, where loops are allowed. -/
def IsClosedTotalDom (D : Set R) : Prop := ∀ x : R, ∃ d ∈ D, IsUnit (x + d)

variable (R)

/-- Domination number of the unit graph. -/
noncomputable def domNum : Cardinal.{u} := sInf {c | ∃ D : Set R, IsDom D ∧ #D = c}

/-- Total domination number of the unit graph. -/
noncomputable def totalDomNum : Cardinal.{u} := sInf {c | ∃ D : Set R, IsTotalDom D ∧ #D = c}

/-- Total domination number of the closed unit graph. -/
noncomputable def closedTotalDomNum : Cardinal.{u} :=
  sInf {c | ∃ D : Set R, IsClosedTotalDom D ∧ #D = c}

variable {R}

theorem IsTotalDom.isDom {D : Set R} (h : IsTotalDom D) : IsDom D := fun x _ => h x

theorem IsTotalDom.closed {D : Set R} (h : IsTotalDom D) : IsClosedTotalDom D := fun x =>
  let ⟨d, hd, ha⟩ := h x
  ⟨d, hd, ha.2⟩

/-- A closed total dominating set containing `0` is a total dominating set. -/
theorem isTotalDom_of_zero_mem [Nontrivial R] {D : Set R} (h : IsClosedTotalDom D)
    (h0 : (0 : R) ∈ D) : IsTotalDom D := by
  intro x
  obtain ⟨d, hd, hu⟩ := h x
  by_cases hxd : x = d
  · have h2 : IsUnit ((2 : R) * x) := by rw [two_mul]; rwa [← hxd] at hu
    have hc : Commute (2 : R) x := Commute.ofNat_left 2 x
    have hx : IsUnit x := (hc.isUnit_mul_iff.1 h2).2
    exact ⟨0, h0, hx.ne_zero, by rwa [add_zero]⟩
  · exact ⟨d, hd, hxd, hu⟩

/-- Translating a closed total dominating set gives a total dominating set of no larger size. -/
theorem exists_totalDom_of_closed [Nontrivial R] {D : Set R} (h : IsClosedTotalDom D) :
    ∃ E : Set R, IsTotalDom E ∧ #E ≤ #D := by
  obtain ⟨a, ha, -⟩ := h 0
  refine ⟨(fun d => d - a) '' D, isTotalDom_of_zero_mem (fun x => ?_) ⟨a, ha, sub_self a⟩,
    mk_image_le⟩
  obtain ⟨d, hd, hu⟩ := h (x - a)
  refine ⟨d - a, ⟨d, hd, rfl⟩, ?_⟩
  rwa [show x + (d - a) = x - a + d by abel]

theorem isUnit_add_of_mem_jacobson {u j : R} (hu : IsUnit u) (hj : j ∈ Ring.jacobson R) :
    IsUnit (u + j) := by
  obtain ⟨u, rfl⟩ := hu
  have h1 : (↑u⁻¹ : R) * j ∈ Ideal.jacobson (⊥ : Ideal R) := by
    rw [Ideal.jacobson_bot]; exact Ideal.mul_mem_left _ _ hj
  have h2 : IsUnit ((↑u⁻¹ : R) * j + 1) := by
    have left : ∀ t ∈ Ideal.jacobson (⊥ : Ideal R), ∃ z : R, z * (t + 1) = 1 := by
      intro t ht
      obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.1 ht 1
      rw [Ideal.mem_bot, sub_eq_zero, mul_one] at hz
      exact ⟨z, by rw [mul_add, mul_one]; exact hz⟩
    obtain ⟨z, hz⟩ := left _ h1
    have hz1 : z = -(z * (↑u⁻¹ * j)) + 1 := by
      rw [mul_add, mul_one] at hz
      rw [← hz]; abel
    obtain ⟨w, hw⟩ := left _ (neg_mem (Ideal.mul_mem_left _ z h1))
    rw [← hz1] at hw
    have hwt : w = ↑u⁻¹ * j + 1 := left_inv_eq_right_inv hw hz
    exact ⟨⟨_, z, hwt ▸ hw, hz⟩, rfl⟩
  have h3 : (u : R) + j = u * ((↑u⁻¹ : R) * j + 1) := by
    rw [mul_add, mul_one, Units.mul_inv_cancel_left, add_comm]
  rw [h3]
  exact u.isUnit.mul h2

/-- With a nonzero radical, a dominating set can be turned into a closed total dominating set
of no larger size. -/
theorem exists_closed_of_isDom (hJ : Ring.jacobson R ≠ ⊥) {D : Set R} (h : IsDom D) :
    ∃ E : Set R, IsClosedTotalDom E ∧ #E ≤ #D := by
  classical
  obtain ⟨j, hj, hj0⟩ := (Submodule.ne_bot_iff _).1 hJ
  let π : R → R ⧸ Ring.jacobson R := Submodule.Quotient.mk
  let s : R ⧸ Ring.jacobson R → R := Quotient.out
  have hs : ∀ z, π (s z) = z := fun z => Quotient.out_eq z
  have hsub : ∀ x y, π x = π y → x - y ∈ Ring.jacobson R := fun x y e =>
    (Submodule.Quotient.eq _).1 e
  let F : Set (R ⧸ Ring.jacobson R) := {z | ∀ y, π y = z → y ∈ D}
  let A : Set (R ⧸ Ring.jacobson R) := π '' D
  refine ⟨s '' A ∪ (fun z => 1 - s z) '' F, fun x => ?_, ?_⟩
  · by_cases hx : π x ∈ F
    · refine ⟨1 - s (π x), Or.inr ⟨_, hx, rfl⟩, ?_⟩
      rw [show x + (1 - s (π x)) = 1 + (x - s (π x)) by abel]
      exact isUnit_add_of_mem_jacobson isUnit_one (hsub _ _ (hs _).symm)
    · simp only [F, Set.mem_ofPred_eq, not_forall] at hx
      obtain ⟨y, hy, hyD⟩ := hx
      obtain ⟨d, hd, ha⟩ := h y hyD
      refine ⟨s (π d), Or.inl ⟨_, ⟨d, hd, rfl⟩, rfl⟩, ?_⟩
      rw [show x + s (π d) = y + d + ((x - y) + (s (π d) - d)) by abel]
      exact isUnit_add_of_mem_jacobson ha.2
        (add_mem (hsub _ _ hy.symm) (hsub _ _ (hs _)))
  · have hA : ∀ a : A, ∃ d ∈ D, π d = a.1 ∧ (a.1 ∈ F → d = s a.1) := by
      rintro ⟨a, d, hd, rfl⟩
      by_cases hF : π d ∈ F
      · exact ⟨s (π d), hF _ (hs _), hs _, fun _ => rfl⟩
      · exact ⟨d, hd, rfl, fun c => absurd c hF⟩
    choose f hfD hfπ hfF using hA
    have hπj : ∀ z, π (s z + j) = z := fun z => by
      conv_rhs => rw [← hs z]
      exact (Submodule.Quotient.eq _).2 (by rwa [add_sub_cancel_left])
    let g : A ⊕ F → D := Sum.elim (fun a => ⟨f a, hfD a⟩)
      (fun z => ⟨s z.1 + j, z.2 _ (hπj _)⟩)
    have hmix : ∀ (a : A) (z : F), f a ≠ s z.1 + j := by
      intro a z e
      have haz : a.1 = z.1 := by rw [← hfπ a, e, hπj]
      have := hfF a (haz ▸ z.2)
      rw [e, haz] at this
      exact hj0 (by simpa using this)
    have hg : Function.Injective g := by
      rintro (a | z) (b | w) e <;> simp only [g, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at e
      · exact congrArg _ (Subtype.ext (by rw [← hfπ a, ← hfπ b, e]))
      · exact absurd e (hmix a w)
      · exact absurd e.symm (hmix b z)
      · exact congrArg _ (Subtype.ext (by rw [← hπj z.1, ← hπj w.1, e]))
    calc #(s '' A ∪ (fun z => 1 - s z) '' F : Set R)
        ≤ #(s '' A) + #((fun z => 1 - s z) '' F) := mk_union_le _ _
      _ ≤ #A + #F := add_le_add mk_image_le mk_image_le
      _ = #(A ⊕ F) := by rw [mk_sum, lift_id, lift_id]
      _ ≤ #D := mk_le_of_injective hg

/-- `γ_t` of the unit graph equals `γ_t` of the closed unit graph, for every nonzero ring. -/
theorem totalDomNum_eq_closed (R : Type u) [Ring R] [Nontrivial R] :
    totalDomNum R = closedTotalDomNum R := by
  have huniv : IsClosedTotalDom (Set.univ : Set R) := fun x =>
    ⟨1 - x, trivial, by rw [add_sub_cancel]; exact isUnit_one⟩
  obtain ⟨E, hE, -⟩ := exists_totalDom_of_closed huniv
  apply le_antisymm
  · refine le_csInf ⟨_, _, huniv, rfl⟩ ?_
    rintro c ⟨D, hD, rfl⟩
    obtain ⟨E', hE', hle⟩ := exists_totalDom_of_closed hD
    exact (csInf_le' ⟨E', hE', rfl⟩ : totalDomNum R ≤ #E').trans hle
  · refine le_csInf ⟨_, E, hE, rfl⟩ ?_
    rintro c ⟨D, hD, rfl⟩
    exact csInf_le' ⟨D, hD.closed, rfl⟩

/-- **Open problem 2 of Du and Gan**, for arbitrary rings: if the Jacobson radical is nonzero,
then the domination number of the unit graph equals its total domination number. -/
theorem domNum_eq_totalDomNum (hJ : Ring.jacobson R ≠ ⊥) : domNum R = totalDomNum R := by
  have : Nontrivial R := by
    obtain ⟨j, -, hj0⟩ := (Submodule.ne_bot_iff _).1 hJ
    exact ⟨j, 0, hj0⟩
  have huniv : IsClosedTotalDom (Set.univ : Set R) := fun x =>
    ⟨1 - x, trivial, by rw [add_sub_cancel]; exact isUnit_one⟩
  obtain ⟨E, hE, -⟩ := exists_totalDom_of_closed huniv
  apply le_antisymm
  · refine le_csInf ⟨_, E, hE, rfl⟩ ?_
    rintro c ⟨D, hD, rfl⟩
    exact csInf_le' ⟨D, hD.isDom, rfl⟩
  · refine le_csInf ⟨_, E, hE.isDom, rfl⟩ ?_
    rintro c ⟨D, hD, rfl⟩
    obtain ⟨E1, hE1, h1⟩ := exists_closed_of_isDom hJ hD
    obtain ⟨E2, hE2, h2⟩ := exists_totalDom_of_closed hE1
    exact (csInf_le' ⟨E2, hE2, rfl⟩ : totalDomNum R ≤ #E2).trans (h2.trans h1)

end UnitDom
