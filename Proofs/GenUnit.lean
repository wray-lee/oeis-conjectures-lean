import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Well-covered generalized unit graphs of finite rings

The generalized unit graph of a ring `R` has vertex set `R`; distinct `x`, `y` are adjacent when
`x + u y` is a unit for some unit `u`.  Problem 2.14 of Rahimi and Nikseresht
(arXiv:2404.07189) asks for the finite rings whose generalized unit graph is well-covered or
Cohen--Macaulay.  We prove that it is well-covered exactly when `R` is a field or `R ⧸ J(R)` is a
Boolean ring.
-/

namespace GenUnit

open Matrix Finset
open scoped Classical

/-! ### Properties of the simple factors -/

/-- The three properties of a semisimple ring without a factor `F₂` used below. -/
structure Big (S : Type*) [Ring S] : Prop where
  one_add : ∀ b : S, ∃ v : Sˣ, IsUnit (1 + v * b)
  comp : ∀ b : S, b ≠ 0 → ∃ c : S, ¬IsUnit c ∧ IsUnit (c + b)
  unit_ne : ∃ w : Sˣ, (w : S) ≠ 1

section Matrices

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

theorem isUnit_diag {d : Fin n → F} (h : ∀ i, d i ≠ 0) : IsUnit (diagonal d) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, prod_ne_zero_iff]
  exact fun i _ => h i

theorem decomp (b : Matrix (Fin n) (Fin n) F) : ∃ (P Q : (Matrix (Fin n) (Fin n) F)ˣ)
    (d : Fin n → F), b = P * diagonal d * Q := by
  obtain ⟨L, L', D, h⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec b
  have u : ∀ l : List (TransvectionStruct (Fin n) F),
      IsUnit (l.map TransvectionStruct.toMatrix).prod := fun l => by
    rw [isUnit_iff_isUnit_det, TransvectionStruct.det_toMatrix_prod]
    exact isUnit_one
  refine ⟨(u L).unit, (u L').unit, D, ?_⟩
  simpa using h

theorem exists_unit_diag (hn : n ≠ 0) (h2 : ¬(n = 1 ∧ Fintype.card F = 2)) (d : Fin n → F) :
    ∃ w : (Matrix (Fin n) (Fin n) F)ˣ, IsUnit (1 + w * diagonal d) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have mk : ∀ w : Matrix (Fin n) (Fin n) F, IsUnit w → IsUnit (1 + w * diagonal d) →
      ∃ w : (Matrix (Fin n) (Fin n) F)ˣ, IsUnit (1 + w * diagonal d) :=
    fun w hw h => ⟨hw.unit, by simpa using h⟩
  by_cases h3 : 3 ≤ Fintype.card F
  · have : ∀ i, ∃ c : F, c ≠ 0 ∧ 1 + c * d i ≠ 0 := by
      intro i
      by_contra h
      push Not at h
      have sub : (univ : Finset F) ⊆ {0, -(d i)⁻¹} := by
        intro c _
        rw [mem_insert, mem_singleton]
        by_cases c0 : c = 0
        · exact .inl c0
        have e := h c c0
        have d0 : d i ≠ 0 := fun k => by simp [k] at e
        refine .inr ?_
        field_simp
        linear_combination e
      have := le_trans (card_le_card sub) card_le_two
      rw [card_univ] at this
      omega
    choose w hw0 hw1 using this
    refine mk (diagonal w) (isUnit_diag hw0) ?_
    rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_add]
    exact isUnit_diag hw1
  have q2 : Fintype.card F = 2 := by omega
  have n2 : 2 ≤ n := by
    by_contra h
    exact h2 ⟨by omega, q2⟩
  have el : ∀ a : F, a ≠ 0 → a = 1 := by
    intro a ha
    have := FiniteField.pow_card_sub_one_eq_one a ha
    rwa [q2, pow_one] at this
  set T : Finset (Fin n) := univ.filter fun i => d i ≠ 0 with hT
  have dT : ∀ i, d i = if i ∈ T then 1 else 0 := by
    intro i
    by_cases h : d i = 0
    · simp [hT, h]
    · simp [hT, h, el _ h]
  have two : (1 : F) + 1 = 0 := by
    have := FiniteField.cast_card_eq_zero F
    rw [q2] at this
    rw [one_add_one_eq_two]
    exact_mod_cast this
  by_cases t1 : T.card = 1
  · obtain ⟨i, hi⟩ := card_eq_one.1 t1
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 n2
    obtain ⟨j, hj⟩ := exists_ne i
    set σ := Equiv.swap i j with hσ
    have di : d i = 1 := by rw [dT, hi]; simp
    have d0 : ∀ k, k ≠ i → d k = 0 := fun k hk => by rw [dT, hi]; simp [hk]
    set w : Matrix (Fin n) (Fin n) F := σ.toPEquiv.toMatrix with hw
    have wu : IsUnit w := by
      rw [isUnit_iff_isUnit_det, hw, det_permutation]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    refine mk w wu ?_
    have ent : ∀ a b, (w * diagonal d) a b = if a = j ∧ b = i then 1 else 0 := by
      intro a b
      rw [mul_diagonal, hw, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
      by_cases hb : b = i
      · subst hb
        rw [di, mul_one]
        have : b = σ a ↔ a = j := by
          rw [eq_comm, hσ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
        simp [this]
      · rw [d0 b hb, mul_zero, if_neg fun h => hb h.2]
    have sq : (w * diagonal d) * (w * diagonal d) = 0 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine sum_eq_zero fun c _ => ?_
      rw [ent, ent]
      by_cases h : a = j ∧ c = i
      · have : ¬(c = j ∧ b = i) := fun k => hj (k.1.symm.trans h.2)
        rw [if_neg this, mul_zero]
      · rw [if_neg h, zero_mul]
    refine IsNilpotent.isUnit_one_add ⟨2, ?_⟩
    rw [pow_two, sq]
  -- at least two or no non-zero entries: use a field with `2 ^ t` elements
  by_cases t0 : T.card = 0
  · have : diagonal d = 0 := by
      rw [← diagonal_zero]
      congr 1
      funext i
      rw [dT, card_eq_zero.1 t0]
      simp
    exact ⟨1, by rw [this]; simp⟩
  have t2 : 2 ≤ T.card := by omega
  have : ∃ A : Matrix T T F, IsUnit A ∧ IsUnit (1 + A) := by
    have : CharP F 2 := by
      have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two]; exact two
      exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    letI := ZMod.algebra F 2
    have bij : Function.Bijective (algebraMap (ZMod 2) F) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨(algebraMap (ZMod 2) F).injective, by rw [ZMod.card, q2]⟩
    set e : ZMod 2 ≃+* F := RingEquiv.ofBijective _ bij with he
    set t := T.card with ht
    have ht0 : t ≠ 0 := by omega
    have fr := GaloisField.finrank 2 ht0
    have cK := GaloisField.card 2 t ht0
    obtain ⟨α, hα0, hα1⟩ : ∃ α : GaloisField 2 t, α ≠ 0 ∧ α ≠ 1 := by
      by_contra h
      push Not at h
      have : Fintype (GaloisField 2 t) := Fintype.ofFinite _
      have sub : (univ : Finset (GaloisField 2 t)) ⊆ {0, 1} := fun x _ => by
        rw [mem_insert, mem_singleton]
        by_cases x0 : x = 0
        · exact .inl x0
        · exact .inr (h x x0)
      have := le_trans (card_le_card sub) card_le_two
      rw [card_univ, ← Nat.card_eq_fintype_card, cK] at this
      have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) t2
      omega
    set b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 t) fr with hb
    set φ := Algebra.leftMulMatrix b with hφ
    have one_add : α + 1 ≠ 0 := fun h => by
      apply hα1
      have := eq_neg_of_add_eq_zero_left h
      rwa [CharTwo.neg_eq] at this
    set ψ : Matrix (Fin t) (Fin t) (ZMod 2) →+* Matrix T T F :=
      (reindexRingEquiv F (T.equivFinOfCardEq ht.symm).symm).toRingHom.comp
        e.toRingHom.mapMatrix with hψ
    refine ⟨ψ (φ α), ?_, ?_⟩
    · exact ((isUnit_iff_ne_zero.2 hα0).map φ).map ψ
    · have : 1 + ψ (φ α) = ψ (φ (α + 1)) := by
        rw [map_add, map_one, map_add, map_one, add_comm]
      rw [this]
      exact ((isUnit_iff_ne_zero.2 one_add).map φ).map ψ
  obtain ⟨A, hA, hA1⟩ := this
  set s := (Equiv.sumCompl fun i => i ∈ T) with hs
  set W : Matrix (Fin n) (Fin n) F := reindex s s (fromBlocks A 0 0 1) with hW
  have wu : IsUnit W := by
    rw [isUnit_iff_isUnit_det, hW, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact (isUnit_iff_isUnit_det A).1 hA
  refine mk W wu ?_
  have dd : diagonal d = reindex s s (fromBlocks 1 0 0 0) := by
    ext a b
    obtain ⟨a, rfl⟩ := s.surjective a
    obtain ⟨b, rfl⟩ := s.surjective b
    rw [reindex_apply, submatrix_apply, s.symm_apply_apply, s.symm_apply_apply]
    rcases a with a | a <;> rcases b with b | b
    · have sa : s (.inl a) = a.1 := rfl
      have sb : s (.inl b) = b.1 := rfl
      rw [sa, sb, fromBlocks_apply₁₁]
      by_cases h : a = b
      · subst h
        rw [diagonal_apply_eq, one_apply_eq, dT, if_pos a.2]
      · rw [diagonal_apply_ne _ fun k => h (Subtype.ext k), one_apply_ne h]
    · have sa : s (.inl a) = a.1 := rfl
      have sb : s (.inr b) = b.1 := rfl
      rw [sa, sb, fromBlocks_apply₁₂, diagonal_apply_ne _ fun k : (a : Fin n) = (b : Fin n) => b.2 (k ▸ a.2)]
      rfl
    · have sa : s (.inr a) = a.1 := rfl
      have sb : s (.inl b) = b.1 := rfl
      rw [sa, sb, fromBlocks_apply₂₁, diagonal_apply_ne _ fun k : (a : Fin n) = (b : Fin n) => a.2 (k.symm ▸ b.2)]
      rfl
    · have sa : s (.inr a) = a.1 := rfl
      have sb : s (.inr b) = b.1 := rfl
      rw [sa, sb, fromBlocks_apply₂₂, Matrix.zero_apply]
      by_cases h : a = b
      · subst h
        rw [diagonal_apply_eq, dT, if_neg a.2]
      · rw [diagonal_apply_ne _ fun k => h (Subtype.ext k)]
  have : 1 + W * diagonal d = reindex s s (fromBlocks (1 + A) 0 0 1) := by
    rw [dd, hW]
    simp only [reindex_apply]
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    conv_lhs => rw [← submatrix_one_equiv s.symm, ← fromBlocks_one]
    ext a b
    simp only [Matrix.add_apply, submatrix_apply]
    rcases s.symm a with x | x <;> rcases s.symm b with y | y <;> simp [Matrix.add_apply]
  rw [this, isUnit_iff_isUnit_det, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
  exact (isUnit_iff_isUnit_det _).1 hA1

theorem big_matrix (hn : n ≠ 0) (h2 : ¬(n = 1 ∧ Fintype.card F = 2)) :
    Big (Matrix (Fin n) (Fin n) F) where
  one_add b := by
    obtain ⟨P, Q, d, rfl⟩ := decomp b
    obtain ⟨w, hw⟩ := exists_unit_diag hn h2 d
    refine ⟨Q⁻¹ * w * P⁻¹, ?_⟩
    have : 1 + (Q⁻¹ * w * P⁻¹).val * (P.val * diagonal d * Q.val)
        = (Q⁻¹).val * (1 + w.val * diagonal d) * Q.val := by
      simp only [Units.val_mul, mul_add, add_mul, mul_one, Units.inv_mul, mul_assoc,
        Units.inv_mul_cancel_left]
    rw [this]
    exact (Q⁻¹.isUnit.mul hw).mul Q.isUnit
  comp b hb := by
    obtain ⟨P, Q, d, rfl⟩ := decomp b
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      push Not at h
      apply hb
      have : diagonal d = 0 := by
        rw [← diagonal_zero]
        exact congrArg diagonal (funext h)
      rw [this, mul_zero, zero_mul]
    set c : Fin n → F := fun j => if d j = 0 then 1 else 0 with hc
    refine ⟨P.val * diagonal c * Q.val, fun h => ?_, ?_⟩
    · have : IsUnit (diagonal c) := by
        have e : diagonal c = (P⁻¹).val * (P.val * diagonal c * Q.val) * (Q⁻¹).val := by
          simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one]
        rw [e]
        exact (P⁻¹.isUnit.mul h).mul Q⁻¹.isUnit
      rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, prod_ne_zero_iff] at this
      exact this i (mem_univ _) (by simp [hc, hi])
    · have : P.val * diagonal c * Q.val + P.val * diagonal d * Q.val
          = P.val * diagonal (fun j => c j + d j) * Q.val := by
        rw [← add_mul, ← mul_add, diagonal_add]
      rw [this]
      refine (P.isUnit.mul (isUnit_diag fun j => ?_)).mul Q.isUnit
      by_cases h : d j = 0 <;> simp [hc, h]
  unit_ne := by
    by_cases h : n = 1
    · have q3 : 3 ≤ Fintype.card F := by
        have : 2 ≤ Fintype.card F := Fintype.one_lt_card
        have : Fintype.card F ≠ 2 := fun k => h2 ⟨h, k⟩
        omega
      obtain ⟨a, ha⟩ : ∃ a : F, a ∉ ({0, 1} : Finset F) := by
        by_contra h
        push Not at h
        have := le_trans (card_le_card (fun x (_ : x ∈ univ) => h x)) card_le_two
        rw [card_univ] at this
        omega
      rw [mem_insert, mem_singleton, not_or] at ha
      have u := isUnit_diag (n := n) (d := fun _ => a) fun _ => ha.1
      refine ⟨u.unit, fun e => ?_⟩
      have i : Fin n := ⟨0, by omega⟩
      have := congrFun (congrFun e i) i
      simp at this
      exact ha.2 this
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin n)
    have u : IsUnit (transvection i j (1 : F)) := by
      rw [isUnit_iff_isUnit_det, det_transvection_of_ne _ _ hij]
      exact isUnit_one
    refine ⟨u.unit, fun e => ?_⟩
    have := congrFun (congrFun e i) j
    simp [transvection, hij] at this

end Matrices

theorem big_pi {ι : Type*} [Fintype ι] [Nonempty ι] {M : ι → Type*} [∀ i, Ring (M i)]
    (h : ∀ i, Big (M i)) : Big (∀ i, M i) where
  one_add b := by
    choose v hv using fun i => (h i).one_add (b i)
    refine ⟨MulEquiv.piUnits.symm v, Pi.isUnit_iff.2 fun i => hv i⟩
  comp b hb := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    obtain ⟨c, hc, hcb⟩ := (h i).comp (b i) hi
    refine ⟨Function.update (fun j => 1 - b j) i c, fun k => ?_, Pi.isUnit_iff.2 fun j => ?_⟩
    · have := Pi.isUnit_iff.1 k i
      rw [Function.update_self] at this
      exact hc this
    · rw [Pi.add_apply]
      by_cases hj : j = i
      · subst hj
        rwa [Function.update_self]
      · rw [Function.update_of_ne hj, sub_add_cancel]
        exact isUnit_one
  unit_ne := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨w, hw⟩ := (h i).unit_ne
    refine ⟨MulEquiv.piUnits.symm (Function.update 1 i w), fun e => hw ?_⟩
    have := congrFun e i
    simpa [MulEquiv.piUnits] using this

/-! ### The graph -/

variable {R : Type*} [Ring R]

/-- The generalized unit graph. -/
def G (R : Type*) [Ring R] : SimpleGraph R where
  Adj x y := x ≠ y ∧ ∃ u : Rˣ, IsUnit (x + u * y)
  symm := ⟨fun x y ⟨h, u, hu⟩ => ⟨h.symm, u⁻¹, by
    have e : y + ↑u⁻¹ * x = ↑u⁻¹ * (x + u * y) := by
      rw [mul_add, Units.inv_mul_cancel_left, add_comm]
    rw [e]
    exact u⁻¹.isUnit.mul hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A maximal independent set. -/
def MaxIndep (s : Finset R) : Prop :=
  (∀ x ∈ s, ∀ y ∈ s, ¬(G R).Adj x y) ∧ ∀ z ∉ s, ∃ x ∈ s, (G R).Adj z x

/-- All maximal independent sets have the same size. -/
def WellCovered (R : Type*) [Ring R] : Prop :=
  ∀ s t : Finset R, MaxIndep s → MaxIndep t → s.card = t.card

theorem exists_maxIndep [Finite R] (s : Finset R) (h : ∀ x ∈ s, ∀ y ∈ s, ¬(G R).Adj x y) :
    ∃ t, s ⊆ t ∧ MaxIndep t := by
  have := Fintype.ofFinite R
  obtain ⟨t, ht, hm⟩ := exists_max_image
    (univ.filter fun t : Finset R => s ⊆ t ∧ ∀ x ∈ t, ∀ y ∈ t, ¬(G R).Adj x y) card
    ⟨s, mem_filter.2 ⟨mem_univ _, Subset.refl s, h⟩⟩
  rw [mem_filter] at ht
  refine ⟨t, ht.2.1, ht.2.2, fun z hz => ?_⟩
  by_contra hc
  push Not at hc
  have ind : ∀ x ∈ insert z t, ∀ y ∈ insert z t, ¬(G R).Adj x y := by
    intro x hx y hy a
    rcases mem_insert.1 hx with ex | hx' <;> rcases mem_insert.1 hy with ey | hy'
    · rw [ex, ey] at a
      exact a.1 rfl
    · rw [ex] at a
      exact hc y hy' a
    · rw [ey] at a
      exact hc x hx' a.symm
    · exact ht.2.2 x hx' y hy' a
  have := hm (insert z t) (mem_filter.2 ⟨mem_univ _, ht.2.1.trans (subset_insert _ _), ind⟩)
  rw [card_insert_of_notMem hz] at this
  omega

/-- A finite division ring: the graph is complete. -/
theorem wellCovered_of_isField (h : IsField R) : WellCovered R := by
  have unit : ∀ a : R, a ≠ 0 → IsUnit a := by
    intro a ha
    obtain ⟨b, hb⟩ := h.mul_inv_cancel ha
    exact ⟨⟨a, b, hb, (h.mul_comm b a).trans hb⟩, rfl⟩
  have : Nontrivial R := ⟨h.exists_pair_ne⟩
  have adj : ∀ x y : R, x ≠ y → (G R).Adj x y := by
    intro x y hxy
    refine ⟨hxy, ?_⟩
    by_cases y0 : y = 0
    · exact ⟨1, by rw [y0, mul_zero, add_zero]; exact unit x (y0 ▸ hxy)⟩
    by_cases e : x + y = 0
    · refine ⟨-1, unit _ fun k => hxy ?_⟩
      rw [Units.val_neg, Units.val_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at k
      exact k
    · exact ⟨1, by rw [Units.val_one, one_mul]; exact unit _ e⟩
  have one : ∀ s : Finset R, MaxIndep s → s.card = 1 := by
    intro s hs
    have le : s.card ≤ 1 := card_le_one.2 fun x hx y hy => by
      by_contra hxy
      exact hs.1 x hx y hy (adj x y hxy)
    have : s.Nonempty := by
      by_cases z : (0 : R) ∈ s
      · exact ⟨0, z⟩
      obtain ⟨x, hx, _⟩ := hs.2 0 z
      exact ⟨x, hx⟩
    have := this.card_pos
    omega
  exact fun s t hs ht => (one s hs).trans (one t ht).symm

/-! ### The Jacobson radical -/

theorem isUnit_of_map [Finite R] {S : Type*} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hk : ∀ x, f x = 0 → x ∈ Ideal.jacobson (⊥ : Ideal R)) (x : R)
    (h : IsUnit (f x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := hf ↑h.unit⁻¹
  have j : x * y - 1 ∈ Ideal.jacobson (⊥ : Ideal R) :=
    hk _ (by rw [map_sub, map_mul, map_one, hy, h.mul_val_inv, sub_self])
  obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.1 j 1
  have hz' : z * (x * y) = 1 := by
    rw [Ideal.mem_bot, sub_eq_zero, mul_one, mul_sub, mul_one, sub_add_cancel] at hz
    exact hz
  have : IsDedekindFiniteMonoid R := inferInstance
  have u : IsUnit (x * y) := IsUnit.of_mul_eq_one_right _ hz'
  obtain ⟨w, hw⟩ := u.exists_right_inv
  exact IsUnit.of_mul_eq_one _ ((mul_assoc x y w).symm.trans hw)

/-! ### The case of a Boolean quotient -/

section Boolean

variable [Finite R] {S : Type*} [Ring S] (f : R →+* S) (hf : Function.Surjective f)
  (hk : ∀ x, f x = 0 → x ∈ Ideal.jacobson (⊥ : Ideal R)) (hb : ∀ a : S, a * a = a)

include hf hk hb in
theorem adj_bool [Nontrivial S] (x y : R) : (G R).Adj x y ↔ f x + f y = 1 := by
  have unit : ∀ a : S, IsUnit a → a = 1 := by
    intro a ha
    exact ha.mul_left_cancel ((hb a).trans (mul_one a).symm)
  have two : (1 : S) + 1 = 0 := by
    have h := hb (1 + 1)
    rw [mul_add, mul_one] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  constructor
  · rintro ⟨_, u, hu⟩
    have e := unit _ (hu.map f)
    rwa [map_add, map_mul, unit _ (u.isUnit.map f), one_mul] at e
  · intro h
    refine ⟨fun e => ?_, 1, isUnit_of_map f hf hk _ ?_⟩
    · have : f x + f x = 0 := by
        calc f x + f x = f x * (1 + 1) := by rw [mul_add, mul_one]
          _ = 0 := by rw [two, mul_zero]
      rw [← e, this] at h
      exact zero_ne_one h
    · rw [Units.val_one, one_mul, map_add, h]
      exact isUnit_one

include hf hk hb in
/-- A maximal independent set and its image under `x ↦ 1 - x` partition the ring. -/
theorem mem_iff_bool [Nontrivial S] {s : Finset R} (hs : MaxIndep s) (x : R) :
    x ∈ s ↔ 1 - x ∉ s := by
  have adj := adj_bool f hf hk hb
  have fc : f x + f (1 - x) = 1 := by rw [map_sub, map_one, add_sub_cancel]
  constructor
  · intro hx h
    exact hs.1 x hx _ h ((adj _ _).2 fc)
  · intro h
    by_contra hx
    obtain ⟨y, hy, a⟩ := hs.2 x hx
    obtain ⟨z, hz, c⟩ := hs.2 _ h
    refine hs.1 z hz y hy ((adj _ _).2 ?_)
    have e1 := (adj _ _).1 a
    have e2 := (adj _ _).1 c
    have : f y = f (1 - x) := by
      rw [map_sub, map_one]
      exact eq_sub_of_add_eq' e1
    have e3 : f z = f x := by
      rw [map_sub, map_one] at e2
      have := eq_sub_of_add_eq' e2
      rwa [sub_sub_cancel] at this
    rw [e3, this]
    exact fc

include hf hk hb in
theorem wellCovered_bool : WellCovered R := by
  have := Fintype.ofFinite R
  rcases subsingleton_or_nontrivial S with hS | hS
  · have : Subsingleton R := by
      refine subsingleton_of_zero_eq_one ?_
      have h : IsUnit (0 : R) := isUnit_of_map f hf hk 0 (isUnit_of_subsingleton _)
      have := isUnit_zero_iff.1 h
      exact this
    have one : ∀ s : Finset R, MaxIndep s → s.card = 1 := by
      intro s hs
      have le : s.card ≤ 1 := card_le_one.2 fun x _ y _ => Subsingleton.elim x y
      have : s.Nonempty := by
        by_cases z : (0 : R) ∈ s
        · exact ⟨0, z⟩
        obtain ⟨x, hx, _⟩ := hs.2 0 z
        exact ⟨x, hx⟩
      have := this.card_pos
      omega
    exact fun s t hs ht => (one s hs).trans (one t ht).symm
  have half : ∀ s : Finset R, MaxIndep s → 2 * s.card = Fintype.card R := by
    intro s hs
    have e : s.image (fun x => 1 - x) = sᶜ := by
      ext y
      rw [mem_image, mem_compl]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (mem_iff_bool f hf hk hb hs x).1 hx
      · intro hy
        refine ⟨1 - y, ?_, sub_sub_cancel _ _⟩
        rw [mem_iff_bool f hf hk hb hs, sub_sub_cancel]
        exact hy
    have c := congrArg card e
    rw [card_image_of_injective _ (sub_right_injective), card_compl] at c
    have := card_le_univ s
    omega
  intro s t hs ht
  have := half s hs
  have := half t ht
  omega

include hf hk hb in
/-- If moreover the radical is non-zero, no two maximal independent sets differ in exactly one
vertex, and there are at least two of them.  Hence the independence complex is not connected in
codimension one, so it is not Cohen--Macaulay. -/
theorem not_one_diff [Nontrivial S] {j : R} (j0 : j ≠ 0) (hj : f j = 0) :
    (∃ s t : Finset R, MaxIndep s ∧ MaxIndep t ∧ s ≠ t) ∧
      ∀ s t : Finset R, MaxIndep s → MaxIndep t → (s \ t).card ≠ 1 := by
  have := Fintype.ofFinite R
  have adj := adj_bool f hf hk hb
  have sat : ∀ s : Finset R, MaxIndep s → ∀ x ∈ s, x + j ∈ s := by
    intro s hs x hx
    by_contra h
    obtain ⟨y, hy, a⟩ := hs.2 _ h
    refine hs.1 x hx y hy ((adj _ _).2 ?_)
    have := (adj _ _).1 a
    rwa [map_add, hj, add_zero] at this
  refine ⟨?_, fun s t hs ht h => ?_⟩
  · obtain ⟨s, _, hs⟩ := exists_maxIndep (R := R) ∅ (by simp)
    refine ⟨s, s.image (fun x => 1 - x), hs, ?_, fun e => ?_⟩
    · have mem : ∀ y, y ∈ s.image (fun x => 1 - x) ↔ y ∉ s := by
        intro y
        rw [mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (mem_iff_bool f hf hk hb hs x).1 hx
        · intro hy
          refine ⟨1 - y, ?_, sub_sub_cancel _ _⟩
          rw [mem_iff_bool f hf hk hb hs, sub_sub_cancel]
          exact hy
      refine ⟨fun x hx y hy a => ?_, fun z hz => ?_⟩
      · rw [mem] at hx hy
        obtain ⟨w, hw, c⟩ := hs.2 x hx
        refine hy ?_
        have e1 := (adj _ _).1 a
        have e2 := (adj _ _).1 c
        have e : f y = f w := add_left_cancel (e1.trans e2.symm)
        by_contra hy'
        obtain ⟨v, hv, c'⟩ := hs.2 y hy'
        refine hs.1 w hw v hv ((adj _ _).2 ?_)
        rw [← e]
        exact (adj _ _).1 c'
      · rw [mem, not_not] at hz
        refine ⟨1 - z, (mem _).2 ((mem_iff_bool f hf hk hb hs z).1 hz), (adj _ _).2 ?_⟩
        rw [map_sub, map_one, add_sub_cancel]
    · have h0 : (0 : R) ∈ s ∨ (0 : R) ∉ s := em _
      rcases h0 with h0 | h0
      · have h1 := h0
        rw [e, mem_image] at h1
        obtain ⟨x, hx, ex⟩ := h1
        have : x = 1 := (sub_eq_zero.1 ex).symm
        have h2 := (mem_iff_bool f hf hk hb hs 0).1 h0
        rw [sub_zero] at h2
        exact h2 (this ▸ hx)
      · have h1 : (1 : R) ∈ s := by
          rw [mem_iff_bool f hf hk hb hs, sub_self]
          exact h0
        refine h0 ?_
        rw [e, mem_image]
        exact ⟨1, h1, sub_self _⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 h
    have m : x ∈ s \ t := by rw [hx]; exact mem_singleton_self _
    rw [mem_sdiff] at m
    have : x + j ∈ s \ t := by
      rw [mem_sdiff]
      refine ⟨sat s hs x m.1, fun k => m.2 ?_⟩
      by_contra c
      obtain ⟨y, hy, a⟩ := ht.2 x c
      refine ht.1 _ k y hy ((adj _ _).2 ?_)
      rw [map_add, hj, add_zero]
      exact (adj _ _).1 a
    rw [hx, mem_singleton] at this
    exact j0 (by simpa using this)

end Boolean

end GenUnit
