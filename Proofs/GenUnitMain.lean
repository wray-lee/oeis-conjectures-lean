import Proofs.GenUnit

/-!
# The classification of finite rings with a well-covered generalized unit graph
-/

namespace GenUnit

open Matrix Finset
open scoped Classical

variable {R : Type*} [Ring R] [Finite R]

section Product

variable {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, Ring (M i)] [∀ i, Nontrivial (M i)]
  (g : R →+* ∀ i, M i) (hg : Function.Surjective g)
  (hk : ∀ x, g x = 0 → x ∈ Ideal.jacobson (⊥ : Ideal R))
  (K : ι → Prop) (two : ∀ i, K i → ∀ m : M i, m = 0 ∨ m = 1) (big : ∀ i, ¬K i → Big (M i))

include hg hk two big in
theorem all_two (hR : ¬IsField R) (hw : WellCovered R) : ∀ i, K i := by
  have := Fintype.ofFinite R
  have := Fintype.ofFinite ι
  by_contra hc
  push Not at hc
  obtain ⟨i1, h1⟩ := hc
  have : Nontrivial R := by
    refine ⟨0, 1, fun h => ?_⟩
    have := congrArg (fun x => g x i1) h
    simp at this
  have lift : ∀ (x y : R) (v : ∀ i, (M i)ˣ), (∀ i, IsUnit (g x i + v i * g y i)) →
      ∃ u : Rˣ, IsUnit (x + u * y) := by
    intro x y v h
    obtain ⟨u, hu⟩ := hg (fun i => (v i).val)
    have uu : IsUnit u := isUnit_of_map g hg hk u
      (by rw [hu]; exact Pi.isUnit_iff.2 fun i => (v i).isUnit)
    refine ⟨uu.unit, isUnit_of_map g hg hk _ (Pi.isUnit_iff.2 fun i => ?_)⟩
    rw [map_add, map_mul, IsUnit.unit_spec, hu]
    exact h i
  have lift1 : ∀ x y : R, x ≠ y → (∀ i, IsUnit (g x i + g y i)) → (G R).Adj x y := by
    intro x y hxy h
    exact ⟨hxy, lift x y 1 fun i => by simpa using h i⟩
  have down : ∀ x y : R, (G R).Adj x y → ∃ u : Rˣ, ∀ i, IsUnit (g x i + g u i * g y i) := by
    rintro x y ⟨_, u, hu⟩
    refine ⟨u, fun i => ?_⟩
    have := Pi.isUnit_iff.1 (hu.map g) i
    rwa [map_add, map_mul] at this
  by_cases hK : ∃ i0, K i0
  swap
  · push Not at hK
    have one : MaxIndep ({1} : Finset R) := by
      refine ⟨fun x hx y hy a => a.1 ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm),
        fun z hz => ⟨1, mem_singleton_self _, ?_⟩⟩
      rw [mem_singleton] at hz
      have : ∀ i, ∃ v : (M i)ˣ, IsUnit (g z i + v * g 1 i) := by
        intro i
        obtain ⟨v, hv⟩ := (big i (hK i)).one_add (g z i)
        refine ⟨v⁻¹, ?_⟩
        have e : g z i + (v⁻¹).val * g 1 i = (v⁻¹).val * (1 + v.val * g z i) := by
          rw [map_one, Pi.one_apply, mul_one, mul_add, mul_one, Units.inv_mul_cancel_left,
            add_comm]
        rw [e]
        exact v⁻¹.isUnit.mul hv
      choose v hv using this
      exact ⟨hz, lift z 1 v hv⟩
    obtain ⟨c, c0, cu⟩ : ∃ c : R, c ≠ 0 ∧ ¬IsUnit c := by
      by_contra h
      push Not at h
      apply hR
      letI : DivisionRing R := DivisionRing.ofIsUnitOrEqZero fun a =>
        (em (a = 0)).symm.imp (h a) id
      letI := littleWedderburn R
      exact Field.toIsField R
    obtain ⟨t, ht, mt⟩ := exists_maxIndep ({0, c} : Finset R) (by
      have nadj : ¬(G R).Adj 0 c := by
        rintro ⟨_, u, hu⟩
        rw [zero_add] at hu
        exact cu (u.isUnit_units_mul c |>.1 hu)
      intro x hx y hy a
      rw [mem_insert, mem_singleton] at hx hy
      rcases hx with ex | ex <;> rcases hy with ey | ey <;> rw [ex, ey] at a
      · exact a.1 rfl
      · exact nadj a
      · exact nadj a.symm
      · exact a.1 rfl)
    have h2 := card_le_card ht
    rw [card_pair c0.symm] at h2
    have := hw _ _ one mt
    rw [card_singleton] at this
    omega
  obtain ⟨i0, h0⟩ := hK
  have unit1 : ∀ i, K i → ∀ m : M i, IsUnit m → m = 1 := by
    intro i hi m hm
    rcases two i hi m with h | h
    · rw [h] at hm
      exact absurd hm not_isUnit_zero
    · exact h
  have add1 : ∀ i, K i → (1 : M i) + 1 = 0 := by
    intro i hi
    rcases two i hi (1 + 1) with h | h
    · exact h
    · exact absurd (add_left_cancel (h.trans (add_zero (1 : M i)).symm)) one_ne_zero
  have zu : ∀ x y : R, ∀ u : Rˣ, ∀ i, g x i = 0 → g y i = 0 → ¬IsUnit (g x i + g u i * g y i) := by
    intro x y u i hx hy h
    rw [hx, hy, mul_zero, add_zero] at h
    exact not_isUnit_zero h
  set Y : Finset R := univ.filter fun y => ∀ i, g y i = if K i then 1 else 0 with hY
  set A : Finset R := univ.filter fun x => g x i0 = 0 with hA
  set N : Finset R := univ.filter fun x => (∀ i, K i → g x i = 0) ∧ ∀ i, ¬K i → IsUnit (g x i)
    with hN
  have mY : ∀ y, y ∈ Y ↔ ∀ i, g y i = if K i then 1 else 0 := fun y => by simp [hY]
  have mA : ∀ x, x ∈ A ↔ g x i0 = 0 := fun x => by simp [hA]
  have mN : ∀ x, x ∈ N ↔ (∀ i, K i → g x i = 0) ∧ ∀ i, ¬K i → IsUnit (g x i) := fun x => by
    simp [hN]
  have NA : N ⊆ A := fun x hx => (mA x).2 (((mN x).1 hx).1 i0 h0)
  have YA : ∀ y ∈ Y, y ∉ A := fun y hy h => by
    rw [mA, (mY y).1 hy i0, if_pos h0] at h
    exact one_ne_zero h
  have Aind : ∀ x ∈ A, ∀ y ∈ A, ¬(G R).Adj x y := by
    intro x hx y hy a
    obtain ⟨u, hu⟩ := down x y a
    exact zu x y u i0 ((mA x).1 hx) ((mA y).1 hy) (hu i0)
  have YY : ∀ x ∈ Y, ∀ y ∈ Y, ¬(G R).Adj x y := by
    intro x hx y hy a
    obtain ⟨u, hu⟩ := down x y a
    exact zu x y u i1 (by rw [(mY x).1 hx i1, if_neg h1]) (by rw [(mY y).1 hy i1, if_neg h1])
      (hu i1)
  have YN : ∀ y ∈ Y, ∀ x, (G R).Adj y x → x ∈ N := by
    intro y hy x a
    obtain ⟨u, hu⟩ := down y x a
    have uu : ∀ i, IsUnit (g u i) := fun i => Pi.isUnit_iff.1 (u.isUnit.map g) i
    refine (mN x).2 ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h := unit1 i hi _ (hu i)
      rw [(mY y).1 hy i, if_pos hi, unit1 i hi _ (uu i), one_mul] at h
      exact add_left_cancel (h.trans (add_zero (1 : M i)).symm)
    · have h := hu i
      rw [(mY y).1 hy i, if_neg hi, zero_add] at h
      exact ((uu i).unit.isUnit_units_mul _).1 h
  have Amax : MaxIndep A := by
    refine ⟨Aind, fun z hz => ?_⟩
    obtain ⟨x, hx⟩ := hg (1 - g z)
    have z0 : g z i0 = 1 := (two i0 h0 _).resolve_left fun h => hz ((mA z).2 h)
    have xA : x ∈ A := (mA x).2 (by rw [hx, Pi.sub_apply, Pi.one_apply, z0, sub_self])
    refine ⟨x, xA, lift1 z x (fun e => hz (e ▸ xA)) fun i => ?_⟩
    rw [hx, Pi.sub_apply, Pi.one_apply, add_sub_cancel]
    exact isUnit_one
  have Imax : MaxIndep (Y ∪ (A \ N)) := by
    refine ⟨fun x hx y hy a => ?_, fun z hz => ?_⟩
    · rcases mem_union.1 hx with hx' | hx' <;> rcases mem_union.1 hy with hy' | hy'
      · exact YY x hx' y hy' a
      · exact (mem_sdiff.1 hy').2 (YN x hx' y a)
      · exact (mem_sdiff.1 hx').2 (YN y hy' x a.symm)
      · exact Aind x (mem_sdiff.1 hx').1 y (mem_sdiff.1 hy').1 a
    rw [mem_union, not_or, mem_sdiff, not_and, not_not] at hz
    by_cases z0 : g z i0 = 0
    · have zN := (mN z).1 (hz.2 ((mA z).2 z0))
      obtain ⟨y, hy⟩ := hg (fun i => if K i then 1 else 0)
      have yY : y ∈ Y := (mY y).2 fun i => by rw [hy]
      refine ⟨y, mem_union_left _ yY, lift1 z y (fun e => hz.1 (e ▸ yY)) fun i => ?_⟩
      rw [(mY y).1 yY i]
      by_cases hi : K i
      · rw [zN.1 i hi, if_pos hi, zero_add]
        exact isUnit_one
      · rw [if_neg hi, add_zero]
        exact zN.2 i hi
    have z1 : g z i0 = 1 := (two i0 h0 _).resolve_left z0
    have key : ∃ p : ∀ i, M i, (∀ i, K i → p i = 1 - g z i) ∧ (∀ i, IsUnit (g z i + p i)) ∧
        ¬((∀ i, K i → p i = 0) ∧ ∀ i, ¬K i → IsUnit (p i)) := by
      by_cases zT : ∀ i, ¬K i → g z i = 0
      · have : ∃ k, K k ∧ g z k ≠ 1 := by
          by_contra h
          push Not at h
          refine hz.1 ((mY z).2 fun i => ?_)
          by_cases hi : K i
          · rw [if_pos hi, h i hi]
          · rw [if_neg hi, zT i hi]
        obtain ⟨k, hk1, hk2⟩ := this
        have zk : g z k = 0 := (two k hk1 _).resolve_right hk2
        refine ⟨fun i => if K i then 1 - g z i else 1, fun i hi => if_pos hi, fun i => ?_,
          fun h => ?_⟩
        · dsimp only
          by_cases hi : K i
          · rw [if_pos hi, add_sub_cancel]
            exact isUnit_one
          · rw [if_neg hi, zT i hi, zero_add]
            exact isUnit_one
        · have := h.1 k hk1
          dsimp only at this
          rw [if_pos hk1, zk, sub_zero] at this
          exact one_ne_zero this
      · push Not at zT
        obtain ⟨j, hj, zj⟩ := zT
        obtain ⟨c, cu, cs⟩ := (big j hj).comp _ zj
        refine ⟨Function.update (fun i => 1 - g z i) j c, fun i hi => ?_, fun i => ?_,
          fun h => ?_⟩
        · rw [Function.update_of_ne fun e => hj (by rwa [e] at hi)]
        · by_cases e : i = j
          · subst e
            rw [Function.update_self, add_comm]
            exact cs
          · rw [Function.update_of_ne e, add_sub_cancel]
            exact isUnit_one
        · have := h.2 j hj
          rw [Function.update_self] at this
          exact cu this
    obtain ⟨p, p1, p2, p3⟩ := key
    obtain ⟨x, hx⟩ := hg p
    have xA : x ∈ A := (mA x).2 (by rw [hx, p1 i0 h0, z1, sub_self])
    have xN : x ∉ N := fun h => p3 (by rw [← hx]; exact (mN x).1 h)
    refine ⟨x, mem_union_right _ (mem_sdiff.2 ⟨xA, xN⟩),
      lift1 z x (fun e => z0 (by rw [e]; exact (mA x).1 xA)) fun i => ?_⟩
    rw [hx]
    exact p2 i
  have YN_lt : Y.card < N.card := by
    obtain ⟨e, he⟩ := hg (fun i => if K i then 1 else -1)
    have img : Y.image (fun y => y - e) ⊆ N := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      have v : ∀ i, g (y - e) i = if K i then 0 else 1 := by
        intro i
        rw [map_sub, Pi.sub_apply, (mY y).1 hy i, he]
        by_cases hi : K i <;> simp [hi]
      exact (mN _).2 ⟨fun i hi => by rw [v, if_pos hi], fun i hi => by
        rw [v, if_neg hi]; exact isUnit_one⟩
    obtain ⟨w, hw1⟩ := (big i1 h1).unit_ne
    obtain ⟨x, hx⟩ := hg (Function.update (fun i => if K i then 0 else 1) i1 w.val)
    have xN : x ∈ N := by
      refine (mN x).2 ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [hx, Function.update_of_ne fun e => h1 (by rwa [e] at hi), if_pos hi]
      · rw [hx]
        by_cases k : i = i1
        · subst k
          rw [Function.update_self]
          exact w.isUnit
        · rw [Function.update_of_ne k, if_neg hi]
          exact isUnit_one
    have xn : x ∉ Y.image fun y => y - e := by
      intro h
      obtain ⟨y, hy, k⟩ := mem_image.1 h
      have := congrArg (fun z => g z i1) k
      simp only [map_sub, Pi.sub_apply, (mY y).1 hy i1, he, if_neg h1, hx,
        Function.update_self, zero_sub, neg_neg] at this
      exact hw1 this.symm
    have h := card_le_card (insert_subset xN img)
    rw [card_insert_of_notMem xn, card_image_of_injective _ sub_left_injective] at h
    omega
  have dis : Disjoint Y (A \ N) :=
    disjoint_left.2 fun y hy h => YA y hy (mem_sdiff.1 h).1
  have := hw _ _ Imax Amax
  rw [card_union_of_disjoint dis, card_sdiff_of_subset NA] at this
  have := card_le_card NA
  omega

end Product

theorem mk_ker (x : R) (h : Ideal.Quotient.mk (Ring.jacobson R) x = 0) :
    x ∈ Ideal.jacobson (⊥ : Ideal R) := by
  rw [Ideal.jacobson_bot]
  exact Ideal.Quotient.eq_zero_iff_mem.1 h

theorem boolean_of_mem (h : ∀ x : R, x * x - x ∈ Ring.jacobson R) (a : R ⧸ Ring.jacobson R) :
    a * a = a := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul]
  exact Ideal.Quotient.eq.2 (h x)

/-- **Problem 2.14, well-covered part.**  The generalized unit graph of a finite ring is
well-covered if and only if the ring is a field or its quotient by the Jacobson radical is
Boolean. -/
theorem wellCovered_iff :
    WellCovered R ↔ IsField R ∨ ∀ x : R, x * x - x ∈ Ring.jacobson R := by
  constructor
  swap
  · rintro (h | h)
    · exact wellCovered_of_isField h
    exact wellCovered_bool (Ideal.Quotient.mk (Ring.jacobson R)) Ideal.Quotient.mk_surjective
      mk_ker (boolean_of_mem h)
  intro hw
  by_cases hR : IsField R
  · exact .inl hR
  refine .inr fun x => ?_
  have : Finite (R ⧸ Ring.jacobson R) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨n, D, d, _, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ Ring.jacobson R)
  have : Finite (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := Finite.of_equiv _ e.toEquiv
  have fin : ∀ i, Finite (D i) := by
    intro i
    have : Finite (Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
      Finite.of_surjective (fun p : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i) => p i)
        (Function.surjective_eval i)
    have : NeZero (d i) := hd i
    refine Finite.of_injective (fun a : D i => Matrix.scalar (Fin (d i)) a) fun a b h => ?_
    exact Matrix.scalar_inj.1 h
  letI : ∀ i, Field (D i) := fun i => by
    have := fin i
    exact littleWedderburn (D i)
  have : ∀ i, Fintype (D i) := fun i => by
    have := fin i
    exact Fintype.ofFinite _
  have : ∀ i, Nonempty (Fin (d i)) := fun i =>
    have : NeZero (d i) := hd i
    ⟨0⟩
  set g : R →+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i) :=
    e.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson R)) with hg
  have gs : Function.Surjective g := e.surjective.comp Ideal.Quotient.mk_surjective
  have gk : ∀ x, g x = 0 → x ∈ Ideal.jacobson (⊥ : Ideal R) := fun x h =>
    mk_ker x (e.injective (h.trans (map_zero e).symm))
  set K : Fin n → Prop := fun i => d i = 1 ∧ Fintype.card (D i) = 2 with hK
  have two : ∀ i, K i → ∀ m : Matrix (Fin (d i)) (Fin (d i)) (D i), m = 0 ∨ m = 1 := by
    intro i hi m
    have : Subsingleton (Fin (d i)) := by
      rw [hi.1]
      infer_instance
    have el : ∀ a : D i, a = 0 ∨ a = 1 := by
      intro a
      by_cases h : a = 0
      · exact .inl h
      have := FiniteField.pow_card_sub_one_eq_one a h
      rw [hi.2, pow_one] at this
      exact .inr this
    have : NeZero (d i) := hd i
    obtain ⟨k⟩ : Nonempty (Fin (d i)) := ⟨0⟩
    rcases el (m k k) with h | h
    · left
      ext a b
      rw [Subsingleton.elim a k, Subsingleton.elim b k, h, Matrix.zero_apply]
    · right
      ext a b
      rw [Subsingleton.elim a k, Subsingleton.elim b k, h, one_apply_eq]
  have big : ∀ i, ¬K i → Big (Matrix (Fin (d i)) (Fin (d i)) (D i)) := fun i hi =>
    big_matrix (hd i).out hi
  have all := all_two g gs gk K two big hR hw
  refine Ideal.Quotient.eq.1 ?_
  rw [map_mul]
  apply e.injective
  rw [map_mul]
  funext i
  rcases two i (all i) (e (Ideal.Quotient.mk (Ring.jacobson R) x) i) with h | h <;>
    rw [Pi.mul_apply, h] <;> simp

/-- **Problem 2.14, the obstruction to Cohen--Macaulayness.**  If the quotient by the radical is
Boolean and the radical is non-zero, there are at least two maximal independent sets and no two of
them differ in exactly one vertex, so the independence complex is not Cohen--Macaulay. -/
theorem not_one_diff_of_radical [Nontrivial R] (h : ∀ x : R, x * x - x ∈ Ring.jacobson R)
    (j : R) (j0 : j ≠ 0) (hj : j ∈ Ring.jacobson R) :
    (∃ s t : Finset R, MaxIndep s ∧ MaxIndep t ∧ s ≠ t) ∧
      ∀ s t : Finset R, MaxIndep s → MaxIndep t → (s \ t).card ≠ 1 := by
  have : Nontrivial (R ⧸ Ring.jacobson R) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun top => ?_
    have h1 : (1 : R) ∈ Ideal.jacobson (⊥ : Ideal R) := by
      rw [Ideal.jacobson_bot, top]
      exact Submodule.mem_top
    obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.1 h1 (-1)
    rw [Ideal.mem_bot, mul_one, mul_neg_one, neg_add_cancel, zero_sub, neg_eq_zero] at hz
    exact one_ne_zero hz
  exact not_one_diff (Ideal.Quotient.mk (Ring.jacobson R)) Ideal.Quotient.mk_surjective mk_ker
    (boolean_of_mem h) j0 (Ideal.Quotient.eq_zero_iff_mem.2 hj)

/-- If `R` is Boolean (quotient Boolean and radical zero), the maximal independent sets are exactly
the sets containing one of `x`, `1 - x` for every `x`: the independence complex is the boundary of a
cross-polytope. -/
theorem maxIndep_iff_of_radical_eq_bot [Nontrivial R] (h : ∀ x : R, x * x - x ∈ Ring.jacobson R)
    (h0 : Ring.jacobson R = ⊥) (s : Finset R) : MaxIndep s ↔ ∀ x, x ∈ s ↔ 1 - x ∉ s := by
  have inj : ∀ x : R, x * x = x := fun x => by
    have := h x
    rw [h0, Ideal.mem_bot, sub_eq_zero] at this
    exact this
  have adj := adj_bool (RingHom.id R) Function.surjective_id (fun x (hx : x = 0) => by
    rw [hx]; exact zero_mem _) inj
  simp only [RingHom.id_apply] at adj
  constructor
  · exact fun hs x => mem_iff_bool (RingHom.id R) Function.surjective_id (fun x (hx : x = 0) => by
      rw [hx]; exact zero_mem _) inj hs x
  intro hs
  refine ⟨fun x hx y hy a => ?_, fun z hz => ?_⟩
  · have e : y = 1 - x := eq_sub_of_add_eq' ((adj x y).1 a)
    exact (hs x).1 hx (e ▸ hy)
  · refine ⟨1 - z, ?_, (adj _ _).2 (add_sub_cancel _ _)⟩
    by_contra c
    exact hz ((hs z).2 c)

end GenUnit
