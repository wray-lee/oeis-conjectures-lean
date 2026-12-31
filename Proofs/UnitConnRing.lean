import Proofs.UnitConn
import Proofs.UnitDom
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

/-!
# The vertex connectivity formula and the two disproofs
-/

namespace UnitConn

open Finset UnitDom

/-- `X` is a separating set of the unit graph: deleting it leaves a disconnected graph. -/
def IsSeparator {R : Type*} [CommRing R] (X : Set R) : Prop :=
  ¬ ((unitGraph R).induce Xᶜ).Preconnected

/-- Two nonempty disjoint sets with no unit sum across them give a separator. -/
theorem isSeparator_of_parts {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (A B : Finset R) (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ IsUnit (a + b)) : IsSeparator (((A : Set R) ∪ (B : Set R))ᶜ) := by
  intro hp
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  set Y : Set R := (((A : Set R) ∪ (B : Set R))ᶜ)ᶜ with hY
  have ma : a ∈ Y := by simp [hY, ha]
  have mb : b ∈ Y := by simp [hY, hb]
  have stay : ∀ u v : Y, ((unitGraph R).induce Y).Reachable u v → u.1 ∈ A → v.1 ∈ A := by
    intro u v r
    rw [SimpleGraph.reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact id
    | tail _ adj ih =>
      intro hu
      rename_i w z _
      have hw := ih hu
      have mem : ∀ y ∈ Y, y ∈ A ∨ y ∈ B := fun y hy => by simpa [hY] using hy
      have hz := mem z.1 z.2
      exact hz.resolve_right fun c => h _ hw _ c adj.2
  exact disjoint_left.1 hd (stay _ _ (hp ⟨a, ma⟩ ⟨b, mb⟩) ha) hb

section Ring

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]

/-- A separator of size `|Rˣ| - 1`: the neighbours of `1`. -/
theorem exists_separator_units [Nontrivial R] (h2 : IsUnit (2 : R)) [Fintype Rˣ] :
    ∃ X : Finset R, IsSeparator (X : Set R) ∧ X.card + 1 = Fintype.card Rˣ := by
  classical
  set U := univ.filter fun y : R => IsUnit (1 + y) with hU
  have cardU : U.card = Fintype.card Rˣ := by
    rw [← card_univ]
    refine card_bij (fun y hy => (mem_filter.1 hy).2.unit) (fun _ _ => mem_univ _)
      (fun a ha b hb e => ?_) (fun u _ => ?_)
    · have := congrArg Units.val e
      simpa using this
    · refine ⟨u.1 - 1, mem_filter.2 ⟨mem_univ _, by simp⟩, Units.ext ?_⟩
      simp
  have m1 : (1 : R) ∈ U := mem_filter.2 ⟨mem_univ _, by rwa [one_add_one_eq_two]⟩
  set B := univ.filter fun y : R => y ≠ 1 ∧ ¬ IsUnit (1 + y)
  have mB : (-1 : R) ∈ B := by
    refine mem_filter.2 ⟨mem_univ _, fun e => h2.ne_zero ?_, by simp⟩
    rw [← one_add_one_eq_two]
    nth_rewrite 2 [← e]
    exact add_neg_cancel 1
  refine ⟨U.erase 1, ?_, by rw [card_erase_add_one m1, cardU]⟩
  have e : (U.erase 1 : Set R) = ((({1} : Finset R) : Set R) ∪ (B : Set R))ᶜ := by
    ext y
    simp [U, B]
    tauto
  rw [e]
  refine isSeparator_of_parts {1} B (singleton_nonempty _) ⟨_, mB⟩ ?_ fun a ha b hb => ?_
  · simp [B]
  · rw [mem_singleton.1 ha]
    exact (mem_filter.1 hb).2.2

variable (R) in
/-- The number of maximal ideals. -/
noncomputable def nmax : ℕ := Nat.card (MaximalSpectrum R)

variable (R) in
/-- An enumeration of the maximal ideals. -/
noncomputable def enum : MaximalSpectrum R ≃ Fin (nmax R) := Finite.equivFin _

/-- The `i`-th maximal ideal. -/
noncomputable def mx (i : Fin (nmax R)) : Ideal R := ((enum R).symm i).asIdeal

instance (i : Fin (nmax R)) : (mx i : Ideal R).IsMaximal := ((enum R).symm i).isMaximal

/-- Reduction modulo all maximal ideals. -/
noncomputable def red : R →+* ∀ i : Fin (nmax R), R ⧸ (mx i : Ideal R) :=
  RingHom.pi fun i => Ideal.Quotient.mk _

theorem red_surjective : Function.Surjective (red (R := R)) := by
  intro y
  have co : Pairwise (Function.onFun IsCoprime (mx (R := R))) := by
    intro i j hij
    refine Ideal.isCoprime_of_isMaximal fun e => hij ?_
    exact (enum R).symm.injective (MaximalSpectrum.ext e)
  obtain ⟨x, hx⟩ := Ideal.quotientInfToPiQuotient_surj co y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨x, by rw [← hx]; rfl⟩

theorem isUnit_iff_red (x : R) : IsUnit x ↔ ∀ i, red x i ≠ 0 := by
  constructor
  · intro h i e
    exact (mx i).ne_top_iff_one.1 (Ideal.IsMaximal.ne_top inferInstance)
      ((mx i).eq_top_of_isUnit_mem (Ideal.Quotient.eq_zero_iff_mem.1 e) h ▸ Submodule.mem_top)
  · intro h
    by_contra c
    have : Ideal.span {x} ≠ ⊤ := fun e => c (Ideal.span_singleton_eq_top.1 e)
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ this
    have hx : x ∈ m := le (Ideal.mem_span_singleton_self x)
    refine h (enum R ⟨m, hm⟩) (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    rwa [mx, Equiv.symm_apply_apply]

/-- The size of the Jacobson radical. -/
noncomputable def jcard (R : Type) [CommRing R] [Fintype R] : ℕ :=
  Nat.card (red (R := R)).toAddMonoidHom.ker

theorem card_preimage [∀ i : Fin (nmax R), DecidableEq (R ⧸ (mx i : Ideal R))]
    (W : Finset (∀ i : Fin (nmax R), R ⧸ (mx i : Ideal R))) :
    (univ.filter fun x => red x ∈ W).card = jcard R * W.card := by
  classical
  have fib : ∀ w ∈ W, ((univ.filter fun x => red x ∈ W).filter fun x => red x = w).card
      = jcard R := by
    intro w hw
    rw [filter_filter, jcard, Nat.card_eq_fintype_card]
    obtain ⟨x0, hx0⟩ := red_surjective w
    rw [show (univ.filter fun x => red x ∈ W ∧ red x = w) = univ.filter fun x => red x = w from
      filter_congr fun x _ => ⟨And.right, fun e => ⟨e ▸ hw, e⟩⟩]
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1 - x0, ?_⟩
        invFun := fun k => ⟨k.1 + x0, ?_⟩
        left_inv := fun x => by simp
        right_inv := fun k => by simp }
    · change red (x.1 - x0) = 0
      rw [map_sub, x.2, hx0, sub_self]
    · have : red k.1 = 0 := k.2
      rw [map_add, this, hx0, zero_add]
  rw [card_eq_sum_card_fiberwise (s := univ.filter fun x => red x ∈ W) (f := red) (t := W)
      (fun x hx => (mem_filter.1 (mem_coe.1 hx)).2),
    sum_congr rfl fib, sum_const, smul_eq_mul, mul_comm]

/-- The order of the `i`-th residue field. -/
noncomputable def qq (i : Fin (nmax R)) : ℕ := Nat.card (R ⧸ (mx i : Ideal R))

theorem two_le_qq (i : Fin (nmax R)) : 2 ≤ qq (R := R) i :=
  Finite.one_lt_card

theorem card_ring : Fintype.card R = jcard R * ∏ i, qq (R := R) i := by
  classical
  have : ∀ i : Fin (nmax R), Fintype (R ⧸ (mx i : Ideal R)) := fun i => Fintype.ofFinite _
  have := card_preimage (R := R) univ
  simp only [mem_univ, filter_true, card_univ, Fintype.card_pi] at this
  simpa only [qq, Nat.card_eq_fintype_card] using this

/-- The product over the coordinates outside `T`. -/
noncomputable def out (T : Finset (Fin (nmax R))) : ℕ := ∏ i, if i ∈ T then 1 else qq (R := R) i

/-- The product of the residue field orders in `T`. -/
noncomputable def inq (T : Finset (Fin (nmax R))) : ℕ := ∏ i, if i ∈ T then qq (R := R) i else 1

/-- The product of the residue field orders minus one in `T`. -/
noncomputable def inp (T : Finset (Fin (nmax R))) : ℕ :=
  ∏ i, if i ∈ T then qq (R := R) i - 1 else 1

theorem out_mul_inq (T : Finset (Fin (nmax R))) :
    out (R := R) T * inq T = ∏ i, qq (R := R) i := by
  rw [out, inq, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by split <;> simp

theorem inp_le_inq (T : Finset (Fin (nmax R))) : inp (R := R) T ≤ inq T :=
  prod_le_prod' fun i _ => by split <;> omega

theorem one_le_inp (T : Finset (Fin (nmax R))) : 1 ≤ inp (R := R) T :=
  one_le_prod' fun i _ => by
    split
    · have := two_le_qq (R := R) i
      omega
    · exact le_rfl

/-- **Lower bound.** -/
theorem le_card_separator (X : Finset R) (hX : IsSeparator (X : Set R)) :
    ∃ T : Finset (Fin (nmax R)), T.Nonempty ∧ jcard R * (out (R := R) T * (inp T - 1)) ≤ X.card := by
  classical
  have : ∀ i : Fin (nmax R), Fintype (R ⧸ (mx i : Ideal R)) := fun i => Fintype.ofFinite _
  simp only [IsSeparator, SimpleGraph.Preconnected, not_forall] at hX
  obtain ⟨u, v, huv⟩ := hX
  set G := (unitGraph R).induce (X : Set R)ᶜ with hG
  set A := univ.filter fun a => ∃ h : a ∈ (X : Set R)ᶜ, G.Reachable u ⟨a, h⟩ with hAd
  set B := (univ \ X) \ A with hBd
  have uA : u.1 ∈ A := mem_filter.2 ⟨mem_univ _, u.2, SimpleGraph.Reachable.refl _⟩
  have vB : v.1 ∈ B := by
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, v.2⟩, fun c => ?_⟩
    obtain ⟨-, h, r⟩ := mem_filter.1 c
    exact huv r
  have noedge : ∀ a ∈ A, ∀ b ∈ B, ¬ IsUnit (a + b) := by
    intro a ha b hb c
    obtain ⟨-, haX, r⟩ := mem_filter.1 ha
    obtain ⟨hbX, hbA⟩ := mem_sdiff.1 hb
    have hbX' : b ∈ (X : Set R)ᶜ := (mem_sdiff.1 hbX).2
    have ne : a ≠ b := fun e => hbA (e ▸ ha)
    have adj : G.Adj ⟨a, haX⟩ ⟨b, hbX'⟩ := ⟨ne, c⟩
    exact hbA (mem_filter.2 ⟨mem_univ _, hbX', r.trans adj.reachable⟩)
  set SA := A.image red with hSA
  set SC := B.image (fun b => -red b) with hSC
  have cross : Cross SA SC := by
    intro a ha c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
    have := noedge x hx y hy
    rw [isUnit_iff_red] at this
    simp only [not_forall, not_not] at this
    obtain ⟨i, hi⟩ := this
    rw [map_add, Pi.add_apply] at hi
    exact ⟨i, eq_neg_of_add_eq_zero_left hi⟩
  have main := holds (nmax R) (fun i => R ⧸ (mx i : Ideal R))
    (fun i => by rw [← Nat.card_eq_fintype_card]; exact two_le_qq i) 1 1 SA SC
    (Nonempty.image ⟨_, uA⟩ _) (Nonempty.image ⟨_, vB⟩ _) cross
  have hq : (fun i => Fintype.card (R ⧸ (mx i : Ideal R))) = qq (R := R) := by
    funext i
    rw [qq, Nat.card_eq_fintype_card]
  rw [hq, one_mul, one_mul] at main
  have hne : (univ.filter fun T : Finset (Fin (nmax R)) => T.Nonempty).Nonempty := by
    obtain ⟨i, -⟩ := cross _ (mem_image_of_mem _ uA) _ (mem_image_of_mem _ vB)
    exact ⟨{i}, by simp⟩
  obtain ⟨T, hT, eT⟩ := exists_mem_eq_sup _ hne (val (qq (R := R)) 1 1)
  refine ⟨T, (mem_filter.1 hT).2, ?_⟩
  rw [bound, eT] at main
  have vT : val (qq (R := R)) 1 1 T = out (R := R) T * (1 + (inq (R := R) T - inp T)) := by
    unfold val out inq inp
    rw [max_self, one_mul]
  rw [vT] at main
  have sizeA : A.card ≤ jcard R * SA.card := by
    rw [← card_preimage]
    exact card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, mem_image_of_mem _ hx⟩
  have sizeB : B.card ≤ jcard R * SC.card := by
    have : SC.card = (B.image red).card := by
      rw [hSC, show (fun b => -red b) = (fun w => -w) ∘ red from rfl, ← image_image,
        card_image_of_injective _ neg_injective]
    rw [this, ← card_preimage]
    exact card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, mem_image_of_mem _ hx⟩
  have total : Fintype.card R ≤ X.card + A.card + B.card := by
    have : (univ : Finset R) ⊆ X ∪ A ∪ B := by
      intro x _
      by_cases h1 : x ∈ X
      · exact mem_union_left _ (mem_union_left _ h1)
      by_cases h2 : x ∈ A
      · exact mem_union_left _ (mem_union_right _ h2)
      exact mem_union_right _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, h1⟩, h2⟩)
    calc Fintype.card R ≤ (X ∪ A ∪ B).card := card_le_card this
      _ ≤ (X ∪ A).card + B.card := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
  have key : jcard R * (out (R := R) T * (inp T - 1)) + (A.card + B.card) ≤ Fintype.card R := by
    have s : A.card + B.card ≤ jcard R * (out (R := R) T * (1 + (inq (R := R) T - inp T))) :=
      calc A.card + B.card ≤ jcard R * (SA.card + SC.card) := by
            rw [mul_add]; exact add_le_add sizeA sizeB
        _ ≤ _ := Nat.mul_le_mul_left _ main
    refine le_trans (Nat.add_le_add_left s _) (le_of_eq ?_)
    rw [card_ring, ← out_mul_inq T, ← mul_add, ← mul_add]
    congr 2
    have := inp_le_inq (R := R) T
    have := one_le_inp (R := R) T
    omega
  omega

/-- **Upper bound.** -/
theorem exists_separator (h2 : IsUnit (2 : R)) (T : Finset (Fin (nmax R))) (hT : T.Nonempty) :
    ∃ X : Finset R, IsSeparator (X : Set R) ∧
      X.card = jcard R * (out (R := R) T * (inp T - 1)) := by
  classical
  have : ∀ i : Fin (nmax R), Fintype (R ⧸ (mx i : Ideal R)) := fun i => Fintype.ofFinite _
  have two : ∀ i : Fin (nmax R), (1 : R ⧸ (mx i : Ideal R)) ≠ -1 := by
    intro i e
    have h := (isUnit_iff_red (R := R) 2).1 h2 i
    apply h
    rw [map_ofNat]
    change (2 : R ⧸ (mx i : Ideal R)) = 0
    rw [← one_add_one_eq_two]
    nth_rewrite 2 [e]
    exact add_neg_cancel 1
  set SA : Finset (∀ i : Fin (nmax R), R ⧸ (mx i : Ideal R)) :=
    Fintype.piFinset fun i => if i ∈ T then {1} else univ with hSA
  set SN : Finset (∀ i : Fin (nmax R), R ⧸ (mx i : Ideal R)) :=
    Fintype.piFinset fun i => if i ∈ T then univ.erase (-1) else univ with hSN
  set A := univ.filter fun x => red x ∈ SA
  set B := univ.filter fun x => red x ∈ SNᶜ
  have cA : SA.card = out (R := R) T := by
    rw [hSA, Fintype.card_piFinset]
    exact prod_congr rfl fun i _ => by
      split
      · rw [card_singleton]
      · rw [card_univ, qq, Nat.card_eq_fintype_card]
  have cN : SN.card = out (R := R) T * inp T := by
    rw [hSN, Fintype.card_piFinset, out, inp, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by
      split
      · rw [card_erase_of_mem (mem_univ _), card_univ, one_mul, qq, Nat.card_eq_fintype_card]
      · rw [card_univ, qq, mul_one, Nat.card_eq_fintype_card]
  have memA : ∀ x ∈ A, ∀ i ∈ T, red x i = 1 := by
    intro x hx i hi
    have := Fintype.mem_piFinset.1 (mem_filter.1 hx).2 i
    rwa [if_pos hi, mem_singleton] at this
  have memB : ∀ x ∈ B, ∃ i ∈ T, red x i = -1 := by
    intro x hx
    have := mem_compl.1 (mem_filter.1 hx).2
    simp only [hSN, Fintype.mem_piFinset, not_forall] at this
    obtain ⟨i, hi⟩ := this
    split at hi
    · rename_i h
      exact ⟨i, h, by simpa using hi⟩
    · exact absurd (mem_univ _) hi
  have disj : Disjoint A B := disjoint_left.2 fun x ha hb => by
    obtain ⟨i, hi, e⟩ := memB x hb
    exact two i ((memA x ha i hi).symm.trans e)
  have neA : A.Nonempty := ⟨1, mem_filter.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun i => by
    rw [map_one]
    split <;> simp⟩⟩
  have neB : B.Nonempty := by
    obtain ⟨i, hi⟩ := hT
    refine ⟨-1, mem_filter.2 ⟨mem_univ _, mem_compl.2 fun c => ?_⟩⟩
    have := Fintype.mem_piFinset.1 c i
    rw [if_pos hi, map_neg, map_one] at this
    exact (mem_erase.1 this).1 rfl
  refine ⟨(A ∪ B)ᶜ, ?_, ?_⟩
  · rw [coe_compl, coe_union]
    exact isSeparator_of_parts A B neA neB disj fun a ha b hb c => by
      obtain ⟨i, hi, e⟩ := memB b hb
      apply (isUnit_iff_red _).1 c i
      rw [map_add, Pi.add_apply, memA a ha i hi, e, add_neg_cancel]
  · have hA : A.card = jcard R * out (R := R) T := by rw [card_preimage, cA]
    have hB : B.card + jcard R * (out (R := R) T * inp T) = Fintype.card R := by
      have h1 : B.card = jcard R * SNᶜ.card := card_preimage _
      rw [h1, ← cN, ← mul_add, card_compl_add_card, card_ring (R := R), Fintype.card_pi]
      congr 1
      exact prod_congr rfl fun i _ => by rw [qq, Nat.card_eq_fintype_card]
    have hu : (A ∪ B).card = A.card + B.card := card_union_of_disjoint disj
    have hc := card_compl_add_card (A ∪ B)
    have hR : Fintype.card R = jcard R * (out (R := R) T * inq T) := by
      rw [card_ring, out_mul_inq]
    have split : jcard R * (out (R := R) T * inq T) = jcard R * (out (R := R) T * (inp T - 1))
        + (jcard R * out (R := R) T + (jcard R * (out (R := R) T * inq T)
          - jcard R * (out (R := R) T * inp T))) := by
      obtain ⟨a, ha⟩ : ∃ a, inp (R := R) T = a + 1 :=
        ⟨inp (R := R) T - 1, by have := one_le_inp (R := R) T; omega⟩
      obtain ⟨b, hb⟩ : ∃ b, inq (R := R) T = a + 1 + b := by
        have := inp_le_inq (R := R) T
        exact ⟨inq (R := R) T - (a + 1), by omega⟩
      rw [ha, hb, Nat.add_sub_cancel]
      rw [show jcard R * (out (R := R) T * (a + 1 + b)) - jcard R * (out (R := R) T * (a + 1))
        = jcard R * (out (R := R) T * b) from Nat.sub_eq_of_eq_add (by ring)]
      ring
    omega

/-- **Vertex connectivity of the unit graph** of a finite commutative ring in which `2` is a unit:
the least size of a separator is the least value of `(|R| / ∏ q) * (∏ (q - 1) - 1)` over nonempty
sets of maximal ideals. -/
theorem vertex_connectivity (h2 : IsUnit (2 : R)) :
    (∀ X : Finset R, IsSeparator (X : Set R) → ∃ T : Finset (MaximalSpectrum R), T.Nonempty ∧
      Nat.card R / (∏ m ∈ T, Nat.card (R ⧸ m.asIdeal))
        * ((∏ m ∈ T, (Nat.card (R ⧸ m.asIdeal) - 1)) - 1) ≤ X.card) ∧
    ∀ T : Finset (MaximalSpectrum R), T.Nonempty → ∃ X : Finset R, IsSeparator (X : Set R) ∧
      X.card = Nat.card R / (∏ m ∈ T, Nat.card (R ⧸ m.asIdeal))
        * ((∏ m ∈ T, (Nat.card (R ⧸ m.asIdeal) - 1)) - 1) := by
  classical
  have conv : ∀ T : Finset (MaximalSpectrum R),
      Nat.card R / (∏ m ∈ T, Nat.card (R ⧸ m.asIdeal))
        * ((∏ m ∈ T, (Nat.card (R ⧸ m.asIdeal) - 1)) - 1)
      = jcard R * (out (R := R) (T.map (enum R).toEmbedding)
        * (inp (R := R) (T.map (enum R).toEmbedding) - 1)) := by
    intro T
    have id : ∀ m : MaximalSpectrum R, Nat.card (R ⧸ m.asIdeal) = qq (R := R) (enum R m) := by
      intro m
      rw [qq, mx, Equiv.symm_apply_apply]
    have e1 : ∏ m ∈ T, Nat.card (R ⧸ m.asIdeal) = inq (R := R) (T.map (enum R).toEmbedding) := by
      rw [inq, prod_ite_mem, univ_inter, prod_map]
      exact prod_congr rfl fun m _ => id m
    have e2 : ∏ m ∈ T, (Nat.card (R ⧸ m.asIdeal) - 1)
        = inp (R := R) (T.map (enum R).toEmbedding) := by
      rw [inp, prod_ite_mem, univ_inter, prod_map]
      exact prod_congr rfl fun m _ => by rw [id m]; rfl
    have pos : 0 < inq (R := R) (T.map (enum R).toEmbedding) :=
      lt_of_lt_of_le (one_le_inp _) (inp_le_inq _)
    rw [e1, e2, Nat.card_eq_fintype_card, card_ring,
      ← out_mul_inq (T.map (enum R).toEmbedding), ← mul_assoc, Nat.mul_div_cancel _ pos, mul_assoc]
  constructor
  · intro X hX
    obtain ⟨T, hT, h⟩ := le_card_separator X hX
    refine ⟨T.map (enum R).symm.toEmbedding, hT.map, ?_⟩
    rw [conv]
    have : (T.map (enum R).symm.toEmbedding).map (enum R).toEmbedding = T := by
      ext i
      simp
    rwa [this]
  · intro T hT
    obtain ⟨X, hX, h⟩ := exists_separator h2 (T.map (enum R).toEmbedding) hT.map
    exact ⟨X, hX, by rw [conv, h]⟩

end Ring

theorem isUnit_two_of_coprime (n : ℕ) (h : Nat.Coprime 2 n) : IsUnit (2 : ZMod n) := by
  have := (ZMod.isUnit_iff_coprime 2 n).2 h
  simpa using this

/-- Conjecture I of Alsaluli, Fakieh and Alashwali fails at `n = 11 * 13 * 17`. -/
theorem not_conjectureI : ∃ X : Finset (ZMod (11 * 13 * 17)),
    IsSeparator (X : Set (ZMod (11 * 13 * 17))) ∧ X.card < (11 - 2) * (13 * 17) := by
  have : NeZero (11 * 13 * 17) := ⟨by norm_num⟩
  have : Fact (1 < 11 * 13 * 17) := ⟨by norm_num⟩
  obtain ⟨X, hX, e⟩ := exists_separator_units (R := ZMod (11 * 13 * 17))
    (isUnit_two_of_coprime _ (by norm_num))
  refine ⟨X, hX, ?_⟩
  have t : Nat.totient (11 * 13 * 17) = 1920 := by
    rw [Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
  rw [ZMod.card_units_eq_totient, t] at e
  omega

/-- Conjecture II of Alsaluli, Fakieh and Alashwali fails at `n = 5 ^ 2 * 7 * 11 * 13`. -/
theorem not_conjectureII : ∃ X : Finset (ZMod (5 ^ 2 * 7 * 11 * 13)),
    IsSeparator (X : Set (ZMod (5 ^ 2 * 7 * 11 * 13))) ∧
      X.card < (5 - 2) * 5 ^ (2 - 1) * (7 * 11 * 13) := by
  have : NeZero (5 ^ 2 * 7 * 11 * 13) := ⟨by norm_num⟩
  have : Fact (1 < 5 ^ 2 * 7 * 11 * 13) := ⟨by norm_num⟩
  obtain ⟨X, hX, e⟩ := exists_separator_units (R := ZMod (5 ^ 2 * 7 * 11 * 13))
    (isUnit_two_of_coprime _ (by norm_num))
  refine ⟨X, hX, ?_⟩
  have t : Nat.totient (5 ^ 2 * 7 * 11 * 13) = 14400 := by
    rw [Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
      Nat.totient_mul (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
    norm_num
  rw [ZMod.card_units_eq_totient, t] at e
  omega

end UnitConn
