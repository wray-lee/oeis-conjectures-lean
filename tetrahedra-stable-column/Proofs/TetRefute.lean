module

public import Papers.arxiv_2112_00899.StableColumns

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Refutation and sharp lower bound for the stable column conjecture

ConjStableColumn asserts that for every d >= 1, whenever ceil(5.035 * d) < 6d - k, one has
tnd (6d - k) d = stableColumnSeq k. This file refutes it with the explicit witness d = 3657,
k = 3528, and proves the sharp lower bound for the stability threshold: the constant
4 + sqrt 6 - sqrt 2 (about 5.0352761804) cannot be improved.

The extremal family is the K4EdgeGraph with four edges equal to d and the two adjacent edges
B, C (sharing vertex 0) equal to m. Its deficit tuple, in the slot order (A, B, C, a, b, c), is
(0, d - m, d - m, 0, 0, 0), of sum k = 2(d - m). By condT6_iff_condT6Int, condition (T6) for
this graph is equivalent to the integer inequality whose right-minus-left side equals
-4 d^4 (d^4 - 4 d^2 m^2 + m^4). Hence whenever m^4 + d^4 >= 4 d^2 m^2, condition (T6) fails,
the deficit class of this graph is absent from Tnd (6d - k) d, and
tnd (6d - k) d < stableColumnSeq k.
-/

open Papers.arxiv_2112_00899

public section

namespace Tet
/- Local copies of the private slot machinery of StableColumns. -/

/-- The vertex pair read at deficit slot j, in the slot order (A, B, C, a, b, c). -/
private def edgePairT : Fin 6 → Fin 4 × Fin 4
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)
  | 3 => (0, 3)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- The deficit slot of the vertex pair (u, v). -/
private def edgeIdxT (u v : Fin 4) : Fin 6 :=
  match u, v with
  | 1, 2 | 2, 1 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 1 | 1, 0 => 2
  | 0, 3 | 3, 0 => 3
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 5
  | _, _ => 0

private lemma edgePairT_ne (j : Fin 6) : (edgePairT j).1 ≠ (edgePairT j).2 := by
  fin_cases j <;> decide

private lemma edgeIdxT_comm (u v : Fin 4) : edgeIdxT u v = edgeIdxT v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma edgeIdxT_edgePairT (j : Fin 6) :
    edgeIdxT (edgePairT j).1 (edgePairT j).2 = j := by
  fin_cases j <;> rfl

private lemma edgePairT_edgeIdxT {u v : Fin 4} (huv : u ≠ v) :
    edgePairT (edgeIdxT u v) = (u, v) ∨ edgePairT (edgeIdxT u v) = (v, u) := by
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | simp [edgeIdxT, edgePairT]

private def edgePermFunT (σ : Equiv.Perm (Fin 4)) (j : Fin 6) : Fin 6 :=
  edgeIdxT (σ (edgePairT j).1) (σ (edgePairT j).2)

private lemma edgePermFunT_one (j : Fin 6) : edgePermFunT 1 j = j := by
  simp [edgePermFunT, edgeIdxT_edgePairT]

private lemma edgePermFunT_mul (σ τ : Equiv.Perm (Fin 4)) (j : Fin 6) :
    edgePermFunT (σ * τ) j = edgePermFunT σ (edgePermFunT τ j) := by
  dsimp [edgePermFunT]
  have hne : τ (edgePairT j).1 ≠ τ (edgePairT j).2 := τ.injective.ne (edgePairT_ne j)
  rcases edgePairT_edgeIdxT hne with h | h
  · rw [h]
  · rw [h]; exact (edgeIdxT_comm _ _).symm

/-- Permutation of the six deficit slots induced by a vertex permutation. -/
private def edgePermT (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun := edgePermFunT σ
  invFun := edgePermFunT σ⁻¹
  left_inv j := by rw [← edgePermFunT_mul, inv_mul_cancel, edgePermFunT_one]
  right_inv j := by rw [← edgePermFunT_mul, mul_inv_cancel, edgePermFunT_one]

private lemma edgePermT_apply (σ : Equiv.Perm (Fin 4)) (j : Fin 6) :
    edgePermT σ j = edgeIdxT (σ (edgePairT j).1) (σ (edgePairT j).2) := rfl

private lemma edgePermT_mul (σ τ : Equiv.Perm (Fin 4)) :
    edgePermT (σ * τ) = edgePermT σ * edgePermT τ :=
  Equiv.Perm.ext fun j ↦ edgePermFunT_mul σ τ j

private lemma edgePermT_one : edgePermT 1 = 1 :=
  Equiv.Perm.ext edgePermFunT_one

/-- The edge label of G read at deficit slot j. -/
private def graphEdgeAtT (G : K4EdgeGraph) (j : Fin 6) : ℕ :=
  match j with
  | 0 => G.A
  | 1 => G.B
  | 2 => G.C
  | 3 => G.a
  | 4 => G.b
  | 5 => G.c

private lemma graphEdgeAtT_eq_edge (G : K4EdgeGraph) (j : Fin 6) :
    graphEdgeAtT G j = G.edge (edgePairT j).1 (edgePairT j).2 := by
  fin_cases j <;> rfl

private lemma graphEdgeAtT_smul (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) (j : Fin 6) :
    graphEdgeAtT (σ • G) j = graphEdgeAtT G (edgePermT σ⁻¹ j) := by
  rw [graphEdgeAtT_eq_edge, K4EdgeGraph.smul_edge, graphEdgeAtT_eq_edge]
  have hne : σ⁻¹ (edgePairT j).1 ≠ σ⁻¹ (edgePairT j).2 := σ⁻¹.injective.ne (edgePairT_ne j)
  rcases edgePairT_edgeIdxT hne with h | h
  · rw [edgePermT_apply, h]
  · rw [edgePermT_apply, h, G.edge_comm]
/-- The deficit map from Tnd (6d - k) d to ZeroDiffTuple k. -/
private def graphToZeroDiffT {d k : ℕ} (G : Tnd (6 * d - k) d) : ZeroDiffTuple k := by
  have hp : G.1.perimeter = 6 * d - k := G.2.1
  have hd : G.1.diameter = d := G.2.2.1
  have hle : ∀ j : Fin 6, graphEdgeAtT G.1 j ≤ d := fun j ↦ by
    rw [graphEdgeAtT_eq_edge]
    exact Nat.le_trans (G.1.edge_le_diameter _ _) hd.le
  have hsum_pos : G.1.perimeter ≤ 6 * d :=
    Nat.le_trans G.1.perimeter_le_six_mul_diameter (Nat.mul_le_mul_left 6 hd.le)
  have hk_le : k ≤ 6 * d := by
    have h6 := hle 0; have := G.1.hA
    rw [K4EdgeGraph.perimeter_def] at hp; omega
  refine ⟨⟨fun j ↦ d - graphEdgeAtT G.1 j, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_six]
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
    rw [K4EdgeGraph.perimeter_def] at hp
    dsimp [graphEdgeAtT] at h0 h1 h2 h3 h4 h5 ⊢
    omega
  · obtain ⟨u, v, huv, huv_eq⟩ := G.1.exists_edge_eq_diameter
    refine ⟨edgeIdxT u v, ?_⟩
    rw [hd] at huv_eq
    rcases edgePairT_edgeIdxT huv with h | h
    · have hge : graphEdgeAtT G.1 (edgeIdxT u v) = d := by
        rw [graphEdgeAtT_eq_edge, h, huv_eq]
      simp [hge]
    · have hge : graphEdgeAtT G.1 (edgeIdxT u v) = d := by
        rw [graphEdgeAtT_eq_edge, h, G.1.edge_comm, huv_eq]
      simp [hge]

private lemma graphToZeroDiffT_injective (d k : ℕ) :
    Function.Injective (graphToZeroDiffT (d := d) (k := k)) := by
  intro G₁ G₂ h
  have hd1 : G₁.1.diameter = d := G₁.2.2.1
  have hd2 : G₂.1.diameter = d := G₂.2.2.1
  have hle1 : ∀ j : Fin 6, graphEdgeAtT G₁.1 j ≤ d := fun j ↦ by
    rw [graphEdgeAtT_eq_edge]; exact Nat.le_trans (G₁.1.edge_le_diameter _ _) hd1.le
  have hle2 : ∀ j : Fin 6, graphEdgeAtT G₂.1 j ≤ d := fun j ↦ by
    rw [graphEdgeAtT_eq_edge]; exact Nat.le_trans (G₂.1.edge_le_diameter _ _) hd2.le
  have hco : ∀ j : Fin 6, d - graphEdgeAtT G₁.1 j = d - graphEdgeAtT G₂.1 j :=
    fun j ↦ congrArg (fun x : ZeroDiffTuple k ↦ x.1.1 j) h
  have hedge : ∀ j : Fin 6, graphEdgeAtT G₁.1 j = graphEdgeAtT G₂.1 j := fun j ↦ by
    have := hle1 j; have := hle2 j; have := hco j; omega
  exact Subtype.ext (K4EdgeGraph.ext (hedge 0) (hedge 1) (hedge 2) (hedge 3) (hedge 4) (hedge 5))

private instance instMulActionPermFin6 (k : ℕ) :
    MulAction (Equiv.Perm (Fin 4)) (ZeroDiffTuple k) where
  smul σ x := ⟨⟨fun j ↦ x.1.1 (edgePermT σ⁻¹ j), by
    rw [Fintype.sum_equiv (edgePermT σ⁻¹) _ x.1.1 (fun _ ↦ rfl), x.1.2]⟩, by
    obtain ⟨i, hi⟩ := x.2
    refine ⟨edgePermT σ i, ?_⟩
    show x.1.1 (edgePermT σ⁻¹ (edgePermT σ i)) = 0
    have e : edgePermT σ⁻¹ (edgePermT σ i) = i := by
      have hmul := congrFun (congrArg DFunLike.coe (edgePermT_mul σ⁻¹ σ)) i
      rw [Equiv.Perm.mul_apply, inv_mul_cancel, edgePermT_one] at hmul
      have := hmul.symm
      simpa using this
    rw [e]
    exact hi⟩
  one_smul x := Subtype.ext (Subtype.ext (funext fun j ↦ by
    show x.1.1 (edgePermT (1 : Equiv.Perm (Fin 4))⁻¹ j) = x.1.1 j
    rw [inv_one, edgePermT_one]
    rfl))
  mul_smul σ τ x := Subtype.ext (Subtype.ext (funext fun j ↦ by
    show x.1.1 (edgePermT (σ * τ)⁻¹ j) = x.1.1 (edgePermT τ⁻¹ (edgePermT σ⁻¹ j))
    rw [mul_inv_rev, edgePermT_mul, Equiv.Perm.mul_apply]))

private lemma graphToZeroDiffT_smul {d k : ℕ} (σ : Equiv.Perm (Fin 4)) (G : Tnd (6 * d - k) d) :
    graphToZeroDiffT (σ • G) = σ • graphToZeroDiffT G := by
  refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
  change d - graphEdgeAtT (σ • G).1 j = (σ • graphToZeroDiffT G).1.1 j
  rw [smul_tnd_coe, graphEdgeAtT_smul]
  rfl
private lemma card_lt_of_inj_not_surjT {A B : Type*} [Finite A] [Finite B]
    (f : A → B) (hf : Function.Injective f) {b₀ : B} (hb₀ : ∀ a, f a ≠ b₀) :
    Nat.card A < Nat.card B := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem f hf (b := b₀) ?_
  rintro ⟨a, ha⟩
  exact hb₀ a ha

private noncomputable def orbitMapOfEquivInjT {G A B : Type*} [Group G]
    [MulAction G A] [MulAction G B] (f : A → B) (hf_smul : ∀ (g : G) (a : A), f (g • a) = g • f a) :
    MulAction.orbitRel.Quotient G A → MulAction.orbitRel.Quotient G B :=
  Quotient.lift (fun a ↦ Quotient.mk'' (f a)) fun a₁ a₂ h ↦ by
    change (MulAction.orbitRel G A) a₁ a₂ at h
    rcases MulAction.orbitRel_apply.mp h with ⟨g, hg⟩
    apply Quotient.sound; change (MulAction.orbitRel G B) _ _
    rw [MulAction.orbitRel_apply]; exact ⟨g, by dsimp only at hg ⊢; rw [← hf_smul g a₂, hg]⟩

private lemma orbitMapOfEquivInjT_injective {G A B : Type*} [Group G]
    [MulAction G A] [MulAction G B] (f : A → B) (hf : Function.Injective f)
    (hf_smul : ∀ (g : G) (a : A), f (g • a) = g • f a) :
    Function.Injective (orbitMapOfEquivInjT f hf_smul) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.ind with | _ a₁ =>
  induction q₂ using Quotient.ind with | _ a₂ =>
  dsimp [orbitMapOfEquivInjT] at hq
  rcases MulAction.orbitRel_apply.mp (Quotient.exact hq) with ⟨g, hg⟩
  change g • f a₂ = f a₁ at hg
  rw [← hf_smul g a₂] at hg
  have ha : g • a₂ = a₁ := hf hg
  apply Quotient.sound; change (MulAction.orbitRel G A) _ _
  rw [MulAction.orbitRel_apply]; exact ⟨g, ha⟩

/-! ### The extremal family -/

/-- The extremal graph with four edges equal to d and the two adjacent edges B, C equal to m. -/
def badGraph (d m : ℕ) (hm : 0 < m) (hd : m ≤ d) : K4EdgeGraph :=
  ⟨d, m, m, d, d, d, by omega, hm, hm, by omega, by omega, by omega⟩

/-- The cleared (T6) difference for the extremal graph factors as -4 d^4 (d^4 - 4 d^2 m^2 + m^4). -/
theorem badGraph_condT6Int_diff (d m : ℕ) (hm : 0 < m) (hd : m ≤ d) :
    (4 * (d : ℤ) ^ 2 * (m : ℤ) ^ 2 - ((d : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2) ^ 2) *
        (4 * (d : ℤ) ^ 2 * (d : ℤ) ^ 2 - ((d : ℤ) ^ 2 + (d : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2) -
      (2 * (d : ℤ) ^ 2 * ((d : ℤ) ^ 2 - (m : ℤ) ^ 2 - (d : ℤ) ^ 2) +
        ((d : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2) *
          ((d : ℤ) ^ 2 + (d : ℤ) ^ 2 - (d : ℤ) ^ 2)) ^ 2 =
    -4 * (d : ℤ) ^ 4 * ((d : ℤ) ^ 4 - 4 * (d : ℤ) ^ 2 * (m : ℤ) ^ 2 + (m : ℤ) ^ 4) := by ring

/-- The extremal graph fails (T6) whenever m^4 + d^4 >= 4 d^2 m^2. -/
theorem not_condT6_badGraph {d m : ℕ} (hm : 0 < m) (hd : m ≤ d)
    (hge : 4 * d ^ 2 * m ^ 2 ≤ m ^ 4 + d ^ 4) :
    ¬ CondT6 (badGraph d m hm hd) := by
  rw [condT6_iff_condT6Int, condT6Int_def]
  have hdiff := badGraph_condT6Int_diff d m hm hd
  have hgeZ : (0 : ℤ) ≤ (d : ℤ) ^ 4 - 4 * (d : ℤ) ^ 2 * (m : ℤ) ^ 2 + (m : ℤ) ^ 4 := by
    have h : (4 * d ^ 2 * m ^ 2 : ℤ) ≤ (m ^ 4 + d ^ 4 : ℤ) := by exact_mod_cast hge
    push_cast at h ⊢; linarith
  have hsign : -4 * (d : ℤ) ^ 4 * ((d : ℤ) ^ 4 - 4 * (d : ℤ) ^ 2 * (m : ℤ) ^ 2 + (m : ℤ) ^ 4) ≤ 0 := by
    have hd0 : (0 : ℤ) ≤ (d : ℤ) ^ 4 := by positivity
    nlinarith [hgeZ, hd0]
  have hnotlt : ¬ ((2 * (d : ℤ) ^ 2 * ((d : ℤ) ^ 2 - (m : ℤ) ^ 2 - (d : ℤ) ^ 2) +
        ((d : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2) *
          ((d : ℤ) ^ 2 + (d : ℤ) ^ 2 - (d : ℤ) ^ 2)) ^ 2 <
      (4 * (d : ℤ) ^ 2 * (m : ℤ) ^ 2 - ((d : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2) ^ 2) *
        (4 * (d : ℤ) ^ 2 * (d : ℤ) ^ 2 - ((d : ℤ) ^ 2 + (d : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2)) := by
    intro hlt; linarith [hdiff, hsign, hlt]
  exact hnotlt

private instance instMulActionPermDiffTupleRho (k : ℕ) :
    MulAction (Equiv.Perm (Fin 4)) (DiffTuple k) where
  smul σ x := ⟨fun j ↦ x.1 (edgePermT σ⁻¹ j), by
    rw [Fintype.sum_equiv (edgePermT σ⁻¹) _ x.1 (fun _ ↦ rfl), x.2]⟩
  one_smul x := Subtype.ext (funext fun j ↦ by
    show x.1 (edgePermT (1 : Equiv.Perm (Fin 4))⁻¹ j) = x.1 j
    rw [inv_one, edgePermT_one]
    rfl)
  mul_smul σ τ x := Subtype.ext (funext fun j ↦ by
    show x.1 (edgePermT (σ * τ)⁻¹ j) = x.1 (edgePermT τ⁻¹ (edgePermT σ⁻¹ j))
    rw [mul_inv_rev, edgePermT_mul, Equiv.Perm.mul_apply])

private lemma smul_diffTupleRho_apply {k : ℕ} (σ : Equiv.Perm (Fin 4)) (x : DiffTuple k)
    (j : Fin 6) : (σ • x).1 j = x.1 (edgePermT σ⁻¹ j) := rfl

private lemma fixedDiffRho_iff {k : ℕ} (σ : Equiv.Perm (Fin 4)) (x : DiffTuple k)
    (p : Fin 6 → Fin 6) (hp : ∀ j, edgePermT σ⁻¹ j = p j) :
    σ • x = x ↔ ∀ j, x.1 (p j) = x.1 j := by
  rw [Subtype.ext_iff]
  constructor
  · intro h j
    have := congrFun h j
    rw [smul_diffTupleRho_apply, hp] at this
    exact this
  · intro h
    funext j
    rw [smul_diffTupleRho_apply, hp]
    exact h j

private lemma orbitCountAux (k : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (ZeroDiffTuple k)) * 24 =
      ∑ᶠ σ : Equiv.Perm (Fin 4), Nat.card (MulAction.fixedBy (ZeroDiffTuple k) σ) := by
  have h := MulAction.natCard_orbitRel_quotient_mul_natCard_eq_sum_card_fixedBy
    (G := Equiv.Perm (Fin 4)) (X := ZeroDiffTuple k)
  have hcard : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [hcard] at h
  exact h

private lemma fixedCycle012Rho {k : ℕ} (x : DiffTuple k) :
    x ∈ MulAction.fixedBy (DiffTuple k) permCycle012 ↔
      x.1 0 = x.1 1 ∧ x.1 1 = x.1 2 ∧ x.1 3 = x.1 4 ∧ x.1 4 = x.1 5 := by
  rw [MulAction.mem_fixedBy]
  rw [fixedDiffRho_iff permCycle012 x (fun j ↦ match j with
      | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 4) (by
    intro j
    fin_cases j <;> rfl)]
  constructor
  · intro h
    have h0 := h 1; have h1 := h 2; have h3 := h 4; have h4 := h 5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h3 h4
    exact ⟨h0, h1, h3, h4⟩
  · intro h j
    fin_cases j <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

private lemma fixedDoubleSwapRho {k : ℕ} (x : DiffTuple k) :
    x ∈ MulAction.fixedBy (DiffTuple k) permDoubleSwap ↔ x.1 1 = x.1 4 ∧ x.1 2 = x.1 5 := by
  rw [MulAction.mem_fixedBy]
  rw [fixedDiffRho_iff permDoubleSwap x (fun j ↦ match j with
      | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 2) (by
    intro j
    fin_cases j <;> rfl)]
  constructor
  · intro h
    exact ⟨h 4, h 5⟩
  · intro h j
    fin_cases j <;> simp [h.1, h.2]

private lemma fixedSwap12Rho {k : ℕ} (x : DiffTuple k) :
    x ∈ MulAction.fixedBy (DiffTuple k) permSwap12 ↔ x.1 1 = x.1 2 ∧ x.1 4 = x.1 5 := by
  rw [MulAction.mem_fixedBy]
  rw [fixedDiffRho_iff permSwap12 x (fun j ↦ match j with
      | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 4) (by
    intro j
    fin_cases j <;> rfl)]
  constructor
  · intro h
    exact ⟨h 2, h 5⟩
  · intro h j
    fin_cases j <;> simp [h.1, h.2]

private lemma fixedCycle0132Rho {k : ℕ} (x : DiffTuple k) :
    x ∈ MulAction.fixedBy (DiffTuple k) permCycle0132 ↔
      x.1 0 = x.1 3 ∧ x.1 1 = x.1 2 ∧ x.1 2 = x.1 4 ∧ x.1 4 = x.1 5 := by
  rw [MulAction.mem_fixedBy]
  rw [fixedDiffRho_iff permCycle0132 x (fun j ↦ match j with
      | 0 => 3 | 1 => 5 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 4) (by
    intro j
    fin_cases j <;> rfl)]
  constructor
  · intro h
    have h3 := h 3; have h2 := h 2; have h4 := h 4; have h5 := h 5
    exact ⟨h3, h2, h4, h5⟩
  · intro h j
    fin_cases j <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

private lemma fixedIdRho {k : ℕ} (x : DiffTuple k) :
    x ∈ MulAction.fixedBy (DiffTuple k) permId4 ↔ True := by
  rw [MulAction.mem_fixedBy, permId4_def, one_smul]
  exact ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩

private lemma finite_tupleSumT (m k : ℕ) : Finite { x : Fin m → ℕ // ∑ i, x i = k } :=
  Finite.of_injective
    (fun x (i : Fin m) ↦ (⟨x.1 i, Nat.lt_succ_of_le (by
      have h := Finset.single_le_sum (f := x.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega)⟩ : Fin (k + 1)))
    (fun x y h ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i)))

private lemma card_tupleSum_eq_chooseT :
    ∀ m k : ℕ, Nat.card { x : Fin (m + 1) → ℕ // ∑ i, x i = k } = (k + m).choose m
  | 0, k => by
    have heqv : { x : Fin 1 → ℕ // ∑ i, x i = k } ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨fun _ ↦ k, by simp⟩,
        fun ⟨x, hx⟩ ↦ Subtype.ext (funext fun i ↦ by
          fin_cases i; dsimp; simp only [Fin.sum_univ_one] at hx; exact hx.symm),
        fun _ ↦ rfl⟩
    rw [Nat.card_congr heqv, Nat.card_unique, Nat.choose_zero_right]
  | m + 1, 0 => by
    have heqv : { x : Fin (m + 2) → ℕ // ∑ i, x i = 0 } ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨0, by simp⟩,
        fun ⟨x, hx⟩ ↦ Subtype.ext (funext fun i ↦ by
          have h := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have h0 : x i = 0 := by omega
          exact h0.symm),
        fun _ ↦ rfl⟩
    rw [Nat.card_congr heqv, Nat.card_unique, zero_add, Nat.choose_self]
  | m + 1, k + 1 => by
    let S := { x : Fin (m + 2) → ℕ // ∑ i, x i = k + 1 }
    have hfinS : Finite S := finite_tupleSumT (m + 2) (k + 1)
    have hsplit : S ≃ { x : S // x.1 0 = 0 } ⊕ { x : S // x.1 0 ≠ 0 } :=
      (Equiv.sumCompl fun x : S ↦ x.1 0 = 0).symm
    have heqv0 : { x : S // x.1 0 = 0 } ≃ { y : Fin (m + 1) → ℕ // ∑ i, y i = k + 1 } :=
      { toFun := fun x ↦ ⟨Fin.tail x.1.1, by
          have h := x.1.2
          rw [Fin.sum_univ_succ] at h
          have hx0 : x.1.1 0 = 0 := x.2
          change ∑ i : Fin (m + 1), x.1.1 i.succ = k + 1
          omega⟩
        invFun := fun y ↦ ⟨⟨Fin.cons 0 y.1, by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, zero_add]; exact y.2⟩,
          rfl⟩
        left_inv := fun ⟨⟨x, hx⟩, hx0⟩ ↦ Subtype.ext (Subtype.ext (by
          ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; exact hx0.symm))
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext rfl }
    have heqv1 : { x : S // x.1 0 ≠ 0 } ≃ { y : Fin (m + 2) → ℕ // ∑ i, y i = k } :=
      { toFun := fun x ↦ ⟨Fin.cons (x.1.1 0 - 1) (Fin.tail x.1.1), by
          have h := x.1.2
          rw [Fin.sum_univ_succ] at h
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          have h0 : 1 ≤ x.1.1 0 := Nat.pos_of_ne_zero x.2
          change (x.1.1 0 - 1) + ∑ i : Fin (m + 1), x.1.1 i.succ = k
          omega⟩
        invFun := fun y ↦ ⟨⟨Fin.cons (y.1 0 + 1) (Fin.tail y.1), by
          have h := y.2
          rw [Fin.sum_univ_succ] at h ⊢
          simp only [Fin.cons_zero, Fin.cons_succ]
          change (y.1 0 + 1) + ∑ i : Fin (m + 1), y.1 i.succ = k + 1
          omega⟩, by simp⟩
        left_inv := fun ⟨⟨x, hx⟩, hx0⟩ ↦ Subtype.ext (Subtype.ext (by
          ext i; refine Fin.cases ?_ (fun j ↦ rfl) i
          simp only [Fin.cons_zero]; have h0 : 1 ≤ x 0 := Nat.pos_of_ne_zero hx0; omega))
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by
          ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; simp) }
    rw [Nat.card_congr hsplit, Nat.card_sum, Nat.card_congr heqv0, Nat.card_congr heqv1,
      card_tupleSum_eq_chooseT m (k + 1), card_tupleSum_eq_chooseT (m + 1) k,
      show k + 1 + (m + 1) = (k + m + 1) + 1 by omega, Nat.choose_succ_succ,
      show k + 1 + m = k + m + 1 by omega, show k + (m + 1) = k + m + 1 by omega, add_comm]

private lemma two_mul_sum_succT (m : ℕ) : 2 * (∑ s ∈ Finset.range (m + 1), (s + 1)) =
    (m + 1) * (m + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_sym22_evenT (m : ℕ) :
    6 * (∑ s ∈ Finset.range (m + 1), (s + 1) * (2 * m - 2 * s + 1)) =
      (m + 1) * (m + 2) * (2 * m + 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show 2 * (m + 1) - 2 * (m + 1) + 1 = 1 by omega, mul_one]
    have hcongr : ∑ s ∈ Finset.range (m + 1), (s + 1) * (2 * (m + 1) - 2 * s + 1) =
        ∑ s ∈ Finset.range (m + 1), ((s + 1) * (2 * m - 2 * s + 1) + 2 * (s + 1)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [show 2 * (m + 1) - 2 * s + 1 = (2 * m - 2 * s + 1) + 2 by omega]
      ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, two_mul_sum_succT]
    linarith

private lemma sum_sym22_oddT (m : ℕ) :
    3 * (∑ s ∈ Finset.range (m + 1), (s + 1) * (2 * m + 1 - 2 * s + 1)) =
      (m + 1) * (m + 2) * (m + 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show 2 * (m + 1) + 1 - 2 * (m + 1) + 1 = 2 by omega]
    have hcongr : ∑ s ∈ Finset.range (m + 1), (s + 1) * (2 * (m + 1) + 1 - 2 * s + 1) =
        ∑ s ∈ Finset.range (m + 1), ((s + 1) * (2 * m + 1 - 2 * s + 1) + 2 * (s + 1)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [show 2 * (m + 1) + 1 - 2 * s + 1 = (2 * m + 1 - 2 * s + 1) + 2 by omega]
      ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, two_mul_sum_succT]
    linarith

private abbrev Sym22SetT (k : ℕ) : Type :=
  { p : (ℕ × ℕ) × (ℕ × ℕ) // p.1.1 + p.1.2 + 2 * (p.2.1 + p.2.2) = k }

private lemma finite_sym22SetT (k : ℕ) : Finite (Sym22SetT k) :=
  Finite.of_injective
    (fun p : Sym22SetT k ↦ ((⟨p.1.1.1, by have := p.2; omega⟩ : Fin (k + 1)),
      (⟨p.1.1.2, by have := p.2; omega⟩ : Fin (k + 1)),
      (⟨p.1.2.1, by have := p.2; omega⟩ : Fin (k + 1)),
      (⟨p.1.2.2, by have := p.2; omega⟩ : Fin (k + 1))))
    (fun p₁ p₂ h ↦ Subtype.ext (by
      rcases p₁ with ⟨⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩, _⟩
      rcases p₂ with ⟨⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩, _⟩
      have ha : a1 = a2 := congrArg (fun t ↦ t.1.1) h
      have hb : b1 = b2 := congrArg (fun t ↦ t.2.1.1) h
      have hc : c1 = c2 := congrArg (fun t ↦ t.2.2.1.1) h
      have hd : d1 = d2 := congrArg (fun t ↦ t.2.2.2.1) h
      simp [ha, hb, hc, hd]))

private lemma card_sym22SetT (k : ℕ) :
    Nat.card (Sym22SetT k) =
      let m := k / 2
      if 2 ∣ k then (m + 1) * (m + 2) * (2 * m + 3) / 6
      else (m + 1) * (m + 2) * (m + 3) / 3 := by
  let proj (p : Sym22SetT k) : Fin (k / 2 + 1) :=
    ⟨p.1.2.1 + p.1.2.2, by have := p.2; omega⟩
  have hfib : Sym22SetT k ≃ Σ s : Fin (k / 2 + 1), { p : Sym22SetT k // proj p = s } :=
    (Equiv.sigmaFiberEquiv proj).symm
  have hpart : ∀ s : Fin (k / 2 + 1),
      { p : Sym22SetT k // proj p = s } ≃
        { u : Fin 2 → ℕ // ∑ i, u i = k - 2 * s.1 } × { v : Fin 2 → ℕ // ∑ i, v i = s.1 } :=
    fun s ↦
    { toFun := fun ⟨p, hp⟩ ↦
        have hps : p.1.2.1 + p.1.2.2 = s.1 := congrArg Fin.val hp
        (⟨![p.1.1.1, p.1.1.2], by
          have hp2 := p.2; rw [Fin.sum_univ_two]; dsimp; omega⟩,
         ⟨![p.1.2.1, p.1.2.2], by rw [Fin.sum_univ_two]; exact hps⟩)
      invFun := fun (u, v) ↦
        ⟨⟨((u.1 0, u.1 1), (v.1 0, v.1 1)), by
          have hu := u.2; have hv := v.2; rw [Fin.sum_univ_two] at hu hv
          have hs : 2 * s.1 ≤ k := by have := s.2; omega
          dsimp only; omega⟩,
         Fin.ext (by have hv := v.2; rw [Fin.sum_univ_two] at hv; exact hv)⟩
      left_inv := fun ⟨⟨((a, b), (c, d)), _⟩, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun (u, v) ↦ by
        ext i <;> fin_cases i <;> rfl }
  have hfinS : Finite (Sym22SetT k) := finite_sym22SetT k
  let _ := Fintype.ofFinite (Sym22SetT k)
  let _ : ∀ s : Fin (k / 2 + 1), Fintype { p : Sym22SetT k // proj p = s } := fun _ ↦
    Fintype.ofFinite _
  have hcard : Nat.card (Sym22SetT k) =
      ∑ s : Fin (k / 2 + 1), Nat.card { p : Sym22SetT k // proj p = s } := by
    rw [Nat.card_congr hfib, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.card_eq_fintype_card]
  have hsum : ∑ s : Fin (k / 2 + 1), Nat.card { p : Sym22SetT k // proj p = s } =
      ∑ s ∈ Finset.range (k / 2 + 1), (s + 1) * (k - 2 * s + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun s ↦ (s + 1) * (k - 2 * s + 1)) (k / 2 + 1)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.card_congr (hpart s), Nat.card_prod,
      card_tupleSum_eq_chooseT 1 (k - 2 * s.1), card_tupleSum_eq_chooseT 1 s.1,
      Nat.choose_one_right, Nat.choose_one_right, mul_comm]
  rw [hcard, hsum]
  dsimp only
  by_cases h2 : 2 ∣ k
  · rw [ite_eq_left h2]
    obtain ⟨m, rfl⟩ := h2
    have hm : 2 * m / 2 = m := by omega
    rw [hm]
    exact Nat.eq_div_of_mul_eq_right (by decide) (sum_sym22_evenT m)
  · rw [ite_eq_right h2]
    have hmod : k = 2 * (k / 2) + 1 := by omega
    have hm : (2 * (k / 2) + 1) / 2 = k / 2 := by omega
    conv_lhs => rw [hmod, hm]
    exact Nat.eq_div_of_mul_eq_right (by decide) (sum_sym22_oddT (k / 2))

private lemma fixRhoId (k : ℕ) :
    Nat.card (MulAction.fixedBy (DiffTuple k) permId4) = (k + 5).choose 5 := by
  have heqv : MulAction.fixedBy (DiffTuple k) permId4 ≃ { x : Fin 6 → ℕ // ∑ i, x i = k } :=
    ⟨fun x ↦ x.1, fun x ↦ ⟨x, (fixedIdRho x).mpr trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr heqv]
  exact card_tupleSum_eq_chooseT 5 k

private lemma fixRhoCycle012 (k : ℕ) :
    Nat.card (MulAction.fixedBy (DiffTuple k) permCycle012) =
      if 3 ∣ k then k / 3 + 1 else 0 := by
  by_cases h3 : 3 ∣ k
  · rw [ite_eq_left h3]
    have heqv : MulAction.fixedBy (DiffTuple k) permCycle012 ≃
        { y : Fin 2 → ℕ // ∑ i, y i = k / 3 } :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨![x.1 0, x.1 3], by
          obtain ⟨h01, h12, h34, h45⟩ := (fixedCycle012Rho x).mp hx
          have hsum := x.2
          rw [Fin.sum_univ_six] at hsum
          rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega⟩
        invFun := fun y ↦ ⟨⟨![y.1 0, y.1 0, y.1 0, y.1 1, y.1 1, y.1 1], by
          have hsum := y.2
          rw [Fin.sum_univ_two] at hsum
          rw [Fin.sum_univ_six]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          omega⟩, (fixedCycle012Rho _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          obtain ⟨h01, h12, h34, h45⟩ := (fixedCycle012Rho x).mp hx
          refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
          fin_cases j <;> simp [h01, h12, h34, h45]
        right_inv := fun y ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl) }
    rw [Nat.card_congr heqv, card_tupleSum_eq_chooseT 1 (k / 3), Nat.choose_one_right]
  · rw [ite_eq_right h3, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨x, hx⟩ ↦ h3 ?_⟩
    obtain ⟨h01, h12, h34, h45⟩ := (fixedCycle012Rho x).mp hx
    have hsum := x.2
    rw [Fin.sum_univ_six] at hsum
    exact ⟨x.1 0 + x.1 3, by omega⟩

private lemma fixRhoDoubleSwap (k : ℕ) :
    Nat.card (MulAction.fixedBy (DiffTuple k) permDoubleSwap) =
      let m := k / 2
      if 2 ∣ k then (m + 1) * (m + 2) * (2 * m + 3) / 6
      else (m + 1) * (m + 2) * (m + 3) / 3 := by
  have heqv : MulAction.fixedBy (DiffTuple k) permDoubleSwap ≃ Sym22SetT k :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨((x.1 0, x.1 3), (x.1 1, x.1 2)), by
        obtain ⟨h14, h25⟩ := (fixedDoubleSwapRho x).mp hx
        have hsum := x.2; rw [Fin.sum_univ_six] at hsum; dsimp; omega⟩
      invFun := fun ⟨((u, v), (p, q)), hp⟩ ↦ ⟨⟨![u, p, q, v, p, q], by
        rw [Fin.sum_univ_six]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        dsimp at hp; omega⟩, (fixedDoubleSwapRho _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨h14, h25⟩ := (fixedDoubleSwapRho x).mp hx
        refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
        fin_cases j <;> simp [h14, h25]
      right_inv := fun ⟨((_, _), (_, _)), _⟩ ↦ Subtype.ext rfl }
  rw [Nat.card_congr heqv]
  exact card_sym22SetT k

private lemma fixRhoSwap12 (k : ℕ) :
    Nat.card (MulAction.fixedBy (DiffTuple k) permSwap12) =
      let m := k / 2
      if 2 ∣ k then (m + 1) * (m + 2) * (2 * m + 3) / 6
      else (m + 1) * (m + 2) * (m + 3) / 3 := by
  have heqv : MulAction.fixedBy (DiffTuple k) permSwap12 ≃ Sym22SetT k :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨((x.1 0, x.1 3), (x.1 1, x.1 4)), by
        obtain ⟨h12, h45⟩ := (fixedSwap12Rho x).mp hx
        have hsum := x.2; rw [Fin.sum_univ_six] at hsum; dsimp; omega⟩
      invFun := fun ⟨((u, v), (p, q)), hp⟩ ↦ ⟨⟨![u, p, p, v, q, q], by
        rw [Fin.sum_univ_six]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        dsimp at hp; omega⟩, (fixedSwap12Rho _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨h12, h45⟩ := (fixedSwap12Rho x).mp hx
        refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
        fin_cases j <;> simp [h12, h45]
      right_inv := fun ⟨((_, _), (_, _)), _⟩ ↦ Subtype.ext rfl }
  rw [Nat.card_congr heqv]
  exact card_sym22SetT k

private lemma fixRhoCycle0132 (k : ℕ) :
    Nat.card (MulAction.fixedBy (DiffTuple k) permCycle0132) =
      if 2 ∣ k then k / 4 + 1 else 0 := by
  by_cases h2 : 2 ∣ k
  · rw [ite_eq_left h2]
    have heqv : MulAction.fixedBy (DiffTuple k) permCycle0132 ≃ Fin (k / 4 + 1) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1 1, by
          obtain ⟨h03, h12, h24, h45⟩ := (fixedCycle0132Rho x).mp hx
          have hsum := x.2; rw [Fin.sum_univ_six] at hsum; omega⟩
        invFun := fun j ↦ ⟨⟨![k / 2 - 2 * j.1, j.1, j.1, k / 2 - 2 * j.1, j.1, j.1], by
          rw [Fin.sum_univ_six]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hj : 4 * j.1 ≤ k := by have := j.2; omega
          omega⟩, (fixedCycle0132Rho _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          obtain ⟨h03, h12, h24, h45⟩ := (fixedCycle0132Rho x).mp hx
          have hsum := x.2; rw [Fin.sum_univ_six] at hsum
          refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
          fin_cases j <;> simp <;> omega
        right_inv := fun j ↦ Fin.ext (by simp) }
    rw [Nat.card_congr heqv, Nat.card_fin]
  · rw [ite_eq_right h2, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨x, hx⟩ ↦ h2 ?_⟩
    obtain ⟨h03, h12, h24, h45⟩ := (fixedCycle0132Rho x).mp hx
    have hsum := x.2; rw [Fin.sum_univ_six] at hsum
    exact ⟨x.1 0 + 2 * x.1 1, by omega⟩

private lemma sum_class_eqT {f : Equiv.Perm (Fin 4) → ℕ}
    (hf : ∀ σ τ, IsConj σ τ → f σ = f τ)
    (s : Finset (Equiv.Perm (Fin 4))) (rep : Equiv.Perm (Fin 4)) (k : ℕ)
    (hc : s.card = k) (hconj : ∀ σ ∈ s, IsConj σ rep) : ∑ σ ∈ s, f σ = k * f rep := by
  rw [Finset.sum_congr rfl fun σ h ↦ hf σ rep (hconj σ h), Finset.sum_const, hc, smul_eq_mul]

private lemma mem_perm_fin4_partitionT (σ : Equiv.Perm (Fin 4)) :
    σ ∈ classId4 ∨ σ ∈ classCycle012 ∨ σ ∈ classDoubleSwap ∨
      σ ∈ classSwap12 ∨ σ ∈ classCycle0132 := by revert σ; decide

private lemma classes_pairwise_disjointT :
    Disjoint classId4 classCycle012 ∧ Disjoint classId4 classDoubleSwap ∧
    Disjoint classId4 classSwap12 ∧ Disjoint classId4 classCycle0132 ∧
    Disjoint classCycle012 classDoubleSwap ∧ Disjoint classCycle012 classSwap12 ∧
    Disjoint classCycle012 classCycle0132 ∧ Disjoint classDoubleSwap classSwap12 ∧
    Disjoint classDoubleSwap classCycle0132 ∧ Disjoint classSwap12 classCycle0132 := by decide

private lemma sum_perm_fin4_rho (f : Equiv.Perm (Fin 4) → ℕ)
    (hf : ∀ σ τ, IsConj σ τ → f σ = f τ) :
    ∑ σ : Equiv.Perm (Fin 4), f σ = f permId4 + 8 * f permCycle012 +
      3 * f permDoubleSwap + 6 * f permSwap12 + 6 * f permCycle0132 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 4))) =
      classId4 ∪ (classCycle012 ∪ (classDoubleSwap ∪ (classSwap12 ∪ classCycle0132))) := by
    ext σ; simp [mem_perm_fin4_partitionT σ]
  have hd := classes_pairwise_disjointT
  have hd4 := hd.2.2.2.2.2.2.2.2.2
  have hd3 := Finset.disjoint_union_right.mpr ⟨hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1⟩
  have hd2 := Finset.disjoint_union_right.mpr
    ⟨hd.2.2.2.2.1, Finset.disjoint_union_right.mpr ⟨hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1⟩⟩
  have hd1 := Finset.disjoint_union_right.mpr ⟨hd.1, Finset.disjoint_union_right.mpr
    ⟨hd.2.1, Finset.disjoint_union_right.mpr ⟨hd.2.2.1, hd.2.2.2.1⟩⟩⟩
  rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3, Finset.sum_union hd4,
    sum_class_eqT hf classId4 permId4 1 card_classId4 (fun _ ↦ mem_classId4_iff_isConj.mp),
    sum_class_eqT hf classCycle012 permCycle012 8 card_classCycle012
      (fun _ ↦ mem_classCycle012_iff_isConj.mp),
    sum_class_eqT hf classDoubleSwap permDoubleSwap 3 card_classDoubleSwap
      (fun _ ↦ mem_classDoubleSwap_iff_isConj.mp),
    sum_class_eqT hf classSwap12 permSwap12 6 card_classSwap12
      (fun _ ↦ mem_classSwap12_iff_isConj.mp),
    sum_class_eqT hf classCycle0132 permCycle0132 6 card_classCycle0132
      (fun _ ↦ mem_classCycle0132_iff_isConj.mp)]; omega

private lemma rhoDiffOrbit_eq_diffOrbitCount (k : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (DiffTuple k)) =
      diffOrbitCount k := by
  have hburnRho := MulAction.natCard_orbitRel_quotient_mul_natCard_eq_sum_card_fixedBy
    (G := Equiv.Perm (Fin 4)) (X := DiffTuple k)
  have hcard : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  rw [hcard] at hburnRho
  have hsum : (∑ᶠ σ : Equiv.Perm (Fin 4),
        Nat.card (MulAction.fixedBy (DiffTuple k) σ)) =
      Nat.card (MulAction.fixedBy (DiffTuple k) permId4) +
        8 * Nat.card (MulAction.fixedBy (DiffTuple k) permCycle012) +
        3 * Nat.card (MulAction.fixedBy (DiffTuple k) permDoubleSwap) +
        6 * Nat.card (MulAction.fixedBy (DiffTuple k) permSwap12) +
        6 * Nat.card (MulAction.fixedBy (DiffTuple k) permCycle0132) := by
    rw [finsum_eq_sum_of_fintype]
    exact sum_perm_fin4_rho _ (fun σ τ h ↦ natCard_fixedBy_eq_of_isConj h)
  have hcoll := twentyFour_mul_diffOrbitCount_eq_collapsed k
  rw [fixDiff_permId4, fixDiff_permCycle012, fixDiff_permDoubleSwap, fixDiff_permSwap12,
    fixDiff_permCycle0132] at hcoll
  have h24 : Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (DiffTuple k)) * 24
      = 24 * diffOrbitCount k := by
    rw [hburnRho, hsum, fixRhoId, fixRhoCycle012, fixRhoDoubleSwap, fixRhoSwap12,
      fixRhoCycle0132, hcoll]
  omega

private noncomputable def orbitQuotientSumEquivT {G X : Type*} [Group G] [MulAction G X]
    (P : X → Prop) (hP : ∀ (g : G) (x : X), P (g • x) ↔ P x)
    [MulAction G { x : X // P x }] [MulAction G { x : X // ¬ P x }]
    (hsmul1 : ∀ (g : G) (x : { x : X // P x }), (g • x).1 = g • x.1)
    (hsmul2 : ∀ (g : G) (x : { x : X // ¬ P x }), (g • x).1 = g • x.1) :
    MulAction.orbitRel.Quotient G X ≃
      MulAction.orbitRel.Quotient G { x : X // P x } ⊕
        MulAction.orbitRel.Quotient G { x : X // ¬ P x } := by
  classical
  refine
    { toFun := Quotient.lift
        (fun x ↦ if hx : P x then Sum.inl (Quotient.mk (MulAction.orbitRel G _) ⟨x, hx⟩)
          else Sum.inr (Quotient.mk (MulAction.orbitRel G _) ⟨x, hx⟩))
        (fun x y hxy ↦ by
          change (MulAction.orbitRel G X) x y at hxy
          obtain ⟨g, hgx⟩ := MulAction.orbitRel_apply.mp hxy
          dsimp only at hgx
          by_cases hy : P y
          · have hx : P x := by rw [← hgx]; exact (hP g y).mpr hy
            rw [dite_eq_left hx, dite_eq_left hy]
            congr 1; apply Quotient.sound
            change (MulAction.orbitRel G { x : X // P x }) _ _
            rw [MulAction.orbitRel_apply]
            exact ⟨g, Subtype.ext ((hsmul1 g ⟨y, hy⟩).trans hgx)⟩
          · have hx : ¬ P x := fun h ↦ by apply hy; rw [← hgx] at h; exact (hP g y).mp h
            rw [dite_eq_right hx, dite_eq_right hy]
            congr 1; apply Quotient.sound
            change (MulAction.orbitRel G { x : X // ¬ P x }) _ _
            rw [MulAction.orbitRel_apply]
            exact ⟨g, Subtype.ext ((hsmul2 g ⟨y, hy⟩).trans hgx)⟩)
      invFun := Sum.elim
        (Quotient.lift (fun x ↦ Quotient.mk (MulAction.orbitRel G X) x.1) fun x y hxy ↦ by
          change (MulAction.orbitRel G { x : X // P x }) x y at hxy
          obtain ⟨g, hgx⟩ := MulAction.orbitRel_apply.mp hxy
          dsimp only at hgx
          apply Quotient.sound; change (MulAction.orbitRel G X) _ _
          rw [MulAction.orbitRel_apply]
          exact ⟨g, (hsmul1 g y).symm.trans (congrArg Subtype.val hgx)⟩)
        (Quotient.lift (fun x ↦ Quotient.mk (MulAction.orbitRel G X) x.1) fun x y hxy ↦ by
          change (MulAction.orbitRel G { x : X // ¬ P x }) x y at hxy
          obtain ⟨g, hgx⟩ := MulAction.orbitRel_apply.mp hxy
          dsimp only at hgx
          apply Quotient.sound; change (MulAction.orbitRel G X) _ _
          rw [MulAction.orbitRel_apply]
          exact ⟨g, (hsmul2 g y).symm.trans (congrArg Subtype.val hgx)⟩)
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        change Sum.elim _ _ (Quotient.lift _ _ (Quotient.mk _ x)) = Quotient.mk _ x
        rw [Quotient.lift_mk]
        split_ifs
        · rw [Sum.elim_inl, Quotient.lift_mk]
        · rw [Sum.elim_inr, Quotient.lift_mk]
      right_inv := fun s ↦ by
        rcases s with q | q
        · refine Quotient.inductionOn q fun x ↦ ?_
          change Quotient.lift _ _ (Sum.elim _ _ (Sum.inl (Quotient.mk _ x))) =
            Sum.inl (Quotient.mk _ x)
          rw [Sum.elim_inl, Quotient.lift_mk, Quotient.lift_mk, dite_eq_left x.2]
        · refine Quotient.inductionOn q fun x ↦ ?_
          change Quotient.lift _ _ (Sum.elim _ _ (Sum.inr (Quotient.mk _ x))) =
            Sum.inr (Quotient.mk _ x)
          rw [Sum.elim_inr, Quotient.lift_mk, Quotient.lift_mk, dite_eq_right x.2] }

private noncomputable def orbitQuotientEquivOfEquivT {G A B : Type*} [Group G]
    [MulAction G A] [MulAction G B] (e : A ≃ B)
    (he : ∀ (g : G) (a : A), e (g • a) = g • e a) :
    MulAction.orbitRel.Quotient G A ≃ MulAction.orbitRel.Quotient G B where
  toFun := Quotient.lift (fun a ↦ Quotient.mk'' (e a)) fun a₁ a₂ h ↦ by
    change (MulAction.orbitRel G A) a₁ a₂ at h
    rcases MulAction.orbitRel_apply.mp h with ⟨g, hg⟩
    apply Quotient.sound; change (MulAction.orbitRel G B) _ _
    rw [MulAction.orbitRel_apply]; exact ⟨g, by dsimp only at hg ⊢; rw [← he g a₂, hg]⟩
  invFun := Quotient.lift (fun b ↦ Quotient.mk'' (e.symm b)) fun b₁ b₂ h ↦ by
    change (MulAction.orbitRel G B) b₁ b₂ at h
    rcases MulAction.orbitRel_apply.mp h with ⟨g, hg⟩
    apply Quotient.sound; change (MulAction.orbitRel G A) _ _
    rw [MulAction.orbitRel_apply]
    refine ⟨g, e.injective ?_⟩
    dsimp only at hg
    rw [he g (e.symm b₂), e.apply_symm_apply, e.apply_symm_apply, hg]
  left_inv q := Quotient.inductionOn q fun a ↦ by simp
  right_inv q := Quotient.inductionOn q fun b ↦ by simp

private abbrev PosDiffTupleT (k : ℕ) : Type := { x : DiffTuple k // ¬ ∃ i : Fin 6, x.1 i = 0 }

private instance instMulActionPermPosDiffTupleT (k : ℕ) :
    MulAction (Equiv.Perm (Fin 4)) (PosDiffTupleT k) where
  smul σ x := ⟨σ • x.1, by
    rintro ⟨i, hi⟩
    apply x.2
    refine ⟨edgePermT σ⁻¹ i, ?_⟩
    rw [smul_diffTupleRho_apply] at hi
    exact hi⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ x.1)

private lemma natCard_rhoZeroDiffTuple_eq (k : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (ZeroDiffTuple k)) =
      stableColumnSeq k := by
  have hP : ∀ (σ : Equiv.Perm (Fin 4)) (x : DiffTuple k),
      (∃ i : Fin 6, (σ • x).1 i = 0) ↔ (∃ i : Fin 6, x.1 i = 0) := by
    intro σ x
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨edgePermT σ⁻¹ i, ?_⟩
      rw [smul_diffTupleRho_apply] at hi
      exact hi
    · rintro ⟨i, hi⟩
      refine ⟨edgePermT σ i, ?_⟩
      rw [smul_diffTupleRho_apply]
      have h2 : (edgePermT σ⁻¹) (edgePermT σ i) = i := by
        have hmul := congrFun (congrArg DFunLike.coe (edgePermT_mul σ⁻¹ σ)) i
        rw [Equiv.Perm.mul_apply, inv_mul_cancel, edgePermT_one] at hmul
        exact hmul.symm
      rw [h2, hi]
  have heqv := orbitQuotientSumEquivT (G := Equiv.Perm (Fin 4)) (X := DiffTuple k)
    (fun x ↦ ∃ i : Fin 6, x.1 i = 0) hP (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hcard : Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (DiffTuple k)) =
      Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (ZeroDiffTuple k)) +
        Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (PosDiffTupleT k)) := by
    rw [Nat.card_congr heqv, Nat.card_sum]
  rw [rhoDiffOrbit_eq_diffOrbitCount] at hcard
  by_cases hk : k < 6
  · have hemp : IsEmpty (PosDiffTupleT k) := ⟨fun x ↦ by
      have hpos : ∀ i : Fin 6, 1 ≤ x.1.1 i := fun i ↦ Nat.pos_of_ne_zero fun h ↦ x.2 ⟨i, h⟩
      have hsum := x.1.2
      have h6 : 6 ≤ ∑ i : Fin 6, x.1.1 i := by
        calc 6 = ∑ _i : Fin 6, 1 := by simp
          _ ≤ ∑ i : Fin 6, x.1.1 i := Finset.sum_le_sum fun i _ ↦ hpos i
      omega⟩
    have hempQ : IsEmpty (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (PosDiffTupleT k)) :=
      ⟨fun q ↦ Quotient.inductionOn' q fun x ↦ hemp.false x⟩
    have h0 : Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4))
        (PosDiffTupleT k)) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl hempQ)
    rw [h0, add_zero] at hcard
    rw [← hcard, diffOrbitCount_eq_stableColumnSeq_of_lt_six hk]
  · have hk6 : 6 ≤ k := Nat.le_of_not_lt hk
    let hshift : PosDiffTupleT k ≃ DiffTuple (k - 6) :=
      { toFun := fun x ↦ ⟨fun i ↦ x.1.1 i - 1, by
          have hpos : ∀ i : Fin 6, 1 ≤ x.1.1 i := fun i ↦ Nat.pos_of_ne_zero fun h ↦ x.2 ⟨i, h⟩
          have hsum := x.1.2
          rw [Fin.sum_univ_six] at hsum ⊢
          have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
          have h3 := hpos 3; have h4 := hpos 4; have h5 := hpos 5
          omega⟩
        invFun := fun y ↦ ⟨⟨fun i ↦ y.1 i + 1, by
          have hsum := y.2
          rw [Fin.sum_univ_six] at hsum ⊢
          omega⟩, by rintro ⟨i, hi⟩; dsimp only at hi; omega⟩
        left_inv := fun ⟨⟨x, hx⟩, hne⟩ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          have hpos : 1 ≤ x i := Nat.pos_of_ne_zero fun h ↦ hne ⟨i, h⟩
          dsimp only
          omega))
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (funext fun i ↦ by simp) }
    have hshift_eq : ∀ (σ : Equiv.Perm (Fin 4)) (x : PosDiffTupleT k),
        hshift (σ • x) = σ • hshift x := fun σ x ↦
      Subtype.ext (funext fun i ↦ by
        change (σ • x.1).1 i - 1 = x.1.1 (edgePermT σ⁻¹ i) - 1
        rw [smul_diffTupleRho_apply])
    have hq := orbitQuotientEquivOfEquivT hshift hshift_eq
    have hpos_card : Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4))
        (PosDiffTupleT k)) = diffOrbitCount (k - 6) := by
      rw [Nat.card_congr hq, ← rhoDiffOrbit_eq_diffOrbitCount]
    rw [hpos_card] at hcard
    have hrec := diffOrbitCount_sub_six_add_stableColumnSeq hk6
    omega


/-- The extremal graph misses the deficit class: if a realizable graph has the same
deficit tuple as the extremal graph, then it equals the extremal graph, contradicting
the failure of (T6). This is the general orbit obstruction. -/
theorem tnd_lt_of_badGraph {d m : ℕ} (hm : 0 < m) (hd : m ≤ d)
    (hge : 4 * d ^ 2 * m ^ 2 ≤ m ^ 4 + d ^ 4) :
    tnd (6 * d - 2 * (d - m)) d < stableColumnSeq (2 * (d - m)) := by
  set k := 2 * (d - m) with hk
  let b₀ : ZeroDiffTuple k :=
    ⟨⟨![0, d - m, d - m, 0, 0, 0], by rw [Fin.sum_univ_six]; simp [hk, two_mul]⟩, ⟨0, by simp⟩⟩
  have hnot : ∀ G : Tnd (6 * d - k) d, graphToZeroDiffT G ≠ b₀ := by
    intro G hG
    have hle : ∀ j : Fin 6, graphEdgeAtT G.1 j ≤ d := fun j ↦ by
      rw [graphEdgeAtT_eq_edge]; exact Nat.le_trans (G.1.edge_le_diameter _ _) G.2.2.1.le
    have hco : ∀ j : Fin 6, d - graphEdgeAtT G.1 j = b₀.1.1 j :=
      fun j ↦ congrArg (fun x : ZeroDiffTuple k ↦ x.1.1 j) hG
    have hGeq : G.1 = badGraph d m hm hd := by
      have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
      have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
      have c0 := hco 0; have c1 := hco 1; have c2 := hco 2
      have c3 := hco 3; have c4 := hco 4; have c5 := hco 5
      dsimp [graphEdgeAtT, b₀] at h0 h1 h2 h3 h4 h5 c0 c1 c2 c3 c4 c5
      rw [K4EdgeGraph.ext_iff]
      simp only [badGraph]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have h6 : CondT6 G.1 := G.2.2.2.2.2.2.2
    rw [hGeq] at h6
    exact not_condT6_badGraph hm hd hge h6
  let φ := orbitMapOfEquivInjT (G := Equiv.Perm (Fin 4))
    (graphToZeroDiffT (d := d) (k := k)) (fun σ G ↦ graphToZeroDiffT_smul σ G)
  have hφ_inj : Function.Injective φ :=
    orbitMapOfEquivInjT_injective _ (graphToZeroDiffT_injective d k) _
  have hφ_miss : ∀ q, φ q ≠ Quotient.mk'' b₀ := fun q hq ↦ by
    induction q using Quotient.ind with | _ G =>
    dsimp [φ, orbitMapOfEquivInjT] at hq
    rcases MulAction.orbitRel_apply.mp (Quotient.exact hq) with ⟨σ, hσ⟩
    change σ • b₀ = graphToZeroDiffT G at hσ
    have hinv : graphToZeroDiffT (σ⁻¹ • G) = b₀ := by
      rw [graphToZeroDiffT_smul, ← hσ, inv_smul_smul]
    exact hnot (σ⁻¹ • G) hinv
  have hlt := card_lt_of_inj_not_surjT φ hφ_inj hφ_miss
  rw [← tnd_def, natCard_rhoZeroDiffTuple_eq] at hlt
  exact hlt
/-! ### The explicit witness d = 3657, k = 3528 -/

/-- At d = 3657, m = 1893, the extremal graph fails (T6): its deficit sum is k = 3528. -/
theorem tnd_3657_lt : tnd (6 * 3657 - 3528) 3657 < stableColumnSeq 3528 := by
  have h := tnd_lt_of_badGraph (d := 3657) (m := 1893) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The explicit witness refutes the stable column conjecture ConjStableColumn. -/
theorem not_conjStableColumn : ¬ Papers.arxiv_2112_00899.ConjStableColumn := by
  intro hconj
  have hlt := tnd_3657_lt
  have hceil : Int.ceil ((5.035 : ℝ) * ((3657 : ℕ) : ℝ)) ≤ 18413 :=
    Int.ceil_le.mpr (by norm_num)
  have heq := hconj 3657 3528 (by norm_num) (by omega)
  omega

/-- For every c < 4 + sqrt 6 - sqrt 2 and every N, there are arbitrarily large d with
an unstable deficit k = 2(d - m) whose perimeter ratio (6d - k)/d exceeds c. -/
theorem exists_unstable_above_lt_cStar : ∀ c : ℝ, c < 4 + Real.sqrt 6 - Real.sqrt 2 →
    ∀ N : ℕ, ∃ d k : ℕ, N ≤ d ∧ c * d < (6 * (d : ℝ) - k) ∧
      tnd (6 * d - k) d < stableColumnSeq k := by
  intro c hc N
  set α : ℝ := (Real.sqrt 6 - Real.sqrt 2) / 2 with hα
  have hαpos : 0 < α := by
    have h62 : Real.sqrt 2 < Real.sqrt 6 :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hα]; linarith
  have hαlt1 : α < 1 := by
    have h6 : Real.sqrt 6 < 2 + Real.sqrt 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    rw [hα]; linarith
  have hcα : c < 4 + 2 * α := by rw [hα]; linarith [hc]
  have hα2 : α ^ 2 = 2 - Real.sqrt 3 := by
    rw [hα]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h26 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    have hprod : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6)]
      rw [show (6 : ℝ) * 2 = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ (2 : ℝ) ^ 2),
        Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [h2, h6, hprod]
  -- Choose d large enough that the floor error is absorbed.
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (max (N : ℝ) ((2 : ℝ) / (4 + 2 * α - c)))
  set d := d₀ + 1 with hddef
  set m := Nat.floor (α * d) with hmdef
  have hdpos : 0 < d := by rw [hddef]; omega
  have hdR : (N : ℝ) ≤ d := by
    have h1 : (N : ℝ) < d₀ := lt_of_le_of_lt (le_max_left _ _) hd₀
    have : (d₀ : ℝ) ≤ d := by rw [hddef]; exact_mod_cast Nat.le_succ d₀
    linarith
  have hdlarge : (2 : ℝ) / (4 + 2 * α - c) < d := by
    have h1 : (2 : ℝ) / (4 + 2 * α - c) < d₀ := lt_of_le_of_lt (le_max_right _ _) hd₀
    have h2 : (d₀ : ℝ) ≤ d := by rw [hddef]; exact_mod_cast Nat.le_succ d₀
    linarith
  have hgap : (0 : ℝ) < 4 + 2 * α - c := by linarith [hcα]
  have hαd_nonneg : (0 : ℝ) ≤ α * d := mul_nonneg hαpos.le (Nat.cast_nonneg _)
  have hm_le : (m : ℝ) ≤ α * d := by
    rw [hmdef]; exact Nat.floor_le hαd_nonneg
  have hm_gt : α * d - 1 < m := by
    have h := Nat.lt_floor_add_one (α * d)
    rw [← hmdef] at h
    linarith [h]
  have hαgt : (1 : ℝ) / 2 < α := by
    rw [hα]
    have h2lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]; norm_num
    have hlt : (1 : ℝ) + Real.sqrt 2 < Real.sqrt 6 := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith [h2lt, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hmpos : 0 < m := by
    have hd0pos : 0 < d₀ := by
      have h1 : (0 : ℝ) < d₀ :=
        lt_of_le_of_lt (le_trans (Nat.cast_nonneg N) (le_max_left _ _)) hd₀
      exact_mod_cast h1
    have hd2 : 2 ≤ d := by omega
    have h1 : (0 : ℝ) < α * d - 1 := by
      have hdR2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      have hmul : α * 2 ≤ α * d := mul_le_mul_of_nonneg_left hdR2 hαpos.le
      linarith [hαgt, hmul]
    exact_mod_cast lt_trans h1 hm_gt
  have hm_le_d : m ≤ d := by
    have h : (m : ℝ) ≤ d := le_trans hm_le (by nlinarith [hαlt1, show (0:ℝ) ≤ d by exact_mod_cast hdpos.le]);
    exact_mod_cast h
  have hge : 4 * d ^ 2 * m ^ 2 ≤ m ^ 4 + d ^ 4 := by
    have hαeq : α ^ 4 - 4 * α ^ 2 + 1 = 0 := by rw [hα2]; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num)]
    have hR : (4 : ℝ) * d ^ 2 * m ^ 2 ≤ m ^ 4 + d ^ 4 := by
      have hmR : (m : ℝ) ^ 2 ≤ α ^ 2 * d ^ 2 := by
        have h1 : (m : ℝ) ≤ α * d := hm_le
        have h2 : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
        nlinarith [sq_nonneg ((m:ℝ) - α * d), h1, h2, hαd_nonneg]
      have hα2le2 : α ^ 2 ≤ 2 := by
        rw [hα2]
        have h3pos := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)
        linarith
      have hvle : (m : ℝ) ^ 2 + α ^ 2 * d ^ 2 ≤ 4 * d ^ 2 := by
        have hvd : α ^ 2 * d ^ 2 ≤ 2 * d ^ 2 :=
          mul_le_mul_of_nonneg_right hα2le2 (sq_nonneg (d : ℝ))
        nlinarith [hmR, hvd]
      have hmono : (m : ℝ) ^ 4 - 4 * d ^ 2 * m ^ 2 + d ^ 4 ≥ α ^ 4 * d ^ 4 - 4 * d ^ 2 * (α ^ 2 * d ^ 2) + d ^ 4 := by
        have hprod2 : (0 : ℝ) ≤ (α ^ 2 * d ^ 2 - (m : ℝ) ^ 2) *
            (4 * d ^ 2 - ((m : ℝ) ^ 2 + α ^ 2 * d ^ 2)) :=
          mul_nonneg (by linarith [hmR]) (by linarith [hvle])
        nlinarith [hprod2]
      nlinarith [hαeq, hmono, show (0:ℝ) ≤ d ^ 4 by positivity]
    exact_mod_cast hR
  refine ⟨d, 2 * (d - m), ?_, ?_, tnd_lt_of_badGraph hmpos hm_le_d hge⟩
  · exact_mod_cast hdR
  · have h2 : (2 : ℝ) / (4 + 2 * α - c) < d := hdlarge
    have h3 : (2 : ℝ) < (4 + 2 * α - c) * d := by
      rw [div_lt_iff₀ hgap] at h2; linarith [h2]
    have hcast : ((2 * (d - m) : ℕ) : ℝ) = 2 * (d : ℝ) - 2 * m := by
      have : 2 * (d - m) ≤ 2 * d := by omega
      push_cast [Nat.cast_sub hm_le_d]; ring
    rw [hcast]
    nlinarith [hm_gt, h3, hcα]

end Tet
