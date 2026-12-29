import Proofs.TrDefs
import Mathlib.Data.List.TFAE
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Graph-Theoretic Characterization of Finite Commutative PIRs

Proves that for any finite nontrivial commutative ring `R`, the following are equivalent:
1. `IsPrincipalIdealRing R`,
2. every pair `(x, y) : R × R` is a scalar multiple of a unimodular pair,
3. `cliqueCoverNum (commGraph (Tri2 R)) = Nat.card (ProjLine R)`,
4. `(commGraph (Tri2 R)).indepNum = Nat.card (ProjLine R)`.
-/

namespace TriCommGraph

/-- Every pair `(x, y)` in `R × R` factors as `d * (u, v)` with `(u, v)` unimodular. -/
def EveryPairFactors (R : Type*) [CommRing R] : Prop :=
  ∀ x y : R, ∃ (d : R) (p : Unimodular R), x = d * p.1.1 ∧ y = d * p.1.2

/-- In a finite commutative PIR, every pair `(x, y)` factors as `d * (u, v)`
with `(u, v)` unimodular. -/
theorem everyPairFactors_of_isPrincipalIdealRing (R : Type*) [CommRing R] [Finite R]
    [IsPrincipalIdealRing R] : EveryPairFactors R := by
  classical
  intro x y
  let I : Ideal R := Ideal.span ({x, y} : Set R)
  let d : R := Submodule.IsPrincipal.generator I
  have hd : Ideal.span ({d} : Set R) = I := Ideal.span_singleton_generator I
  have hx_mem : x ∈ Ideal.span ({d} : Set R) := by
    rw [hd]; exact Ideal.subset_span (by simp)
  have hy_mem : y ∈ Ideal.span ({d} : Set R) := by
    rw [hd]; exact Ideal.subset_span (by simp)
  rw [Ideal.mem_span_singleton] at hx_mem hy_mem
  obtain ⟨a, ha⟩ := hx_mem
  obtain ⟨b, hb⟩ := hy_mem
  have hd_mem : d ∈ I := by
    rw [← hd]; exact Ideal.subset_span (Set.mem_singleton d)
  rw [Ideal.mem_span_pair] at hd_mem
  obtain ⟨p, q, hpq⟩ := hd_mem
  let t : R := 1 - (p * a + q * b)
  have hdt : d * t = 0 := by
    have : d * (p * a + q * b) = d := by
      calc d * (p * a + q * b) = p * (d * a) + q * (d * b) := by ring
        _ = p * x + q * y := by rw [← ha, ← hb]
        _ = d := hpq
    dsimp only [t]
    linear_combination -this
  let S : Set (Ideal R) := { M | M.IsMaximal ∧ b ∈ M }
  have hFinIdeal : Finite (Ideal R) :=
    Finite.of_injective (fun J : Ideal R => (J : Set R)) SetLike.coe_injective
  have : Fintype S := Fintype.ofFinite S
  let f : S → Ideal R := fun M => M.1
  have hf : Pairwise (Function.onFun IsCoprime f) := by
    intro M₁ M₂ hne
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne M₁.2.1 M₂.2.1 (Subtype.coe_ne_coe.mpr hne))
  let e := Ideal.quotientInfRingEquivPiQuotient f hf
  let target : (M : S) → R ⧸ f M := fun M => if a ∈ M.1 then 1 else 0
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (e.symm target)
  have hc_eval : ∀ M : S, Ideal.Quotient.mk M.1 c = target M := by
    intro M
    have h1 : e (Ideal.Quotient.mk (⨅ i, f i) c) = target := by
      rw [hc, e.apply_symm_apply]
    have h2 := congrFun h1 M
    simpa [e, Ideal.quotientInfRingEquivPiQuotient_mk_apply] using h2
  have hunim : Ideal.span ({a + c * t, b} : Set R) = ⊤ := by
    by_contra hne
    obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
    have hact : a + c * t ∈ M := hle (Ideal.subset_span (by simp))
    have hbM : b ∈ M := hle (Ideal.subset_span (by simp))
    let Ms : S := ⟨M, hMmax, hbM⟩
    have hcM := hc_eval Ms
    by_cases haM : a ∈ M
    · have hc1 : Ideal.Quotient.mk M c = 1 := by simpa [target, Ms, haM] using hcM
      have h1mc : 1 - c ∈ M := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hc1, sub_self]
      have hct : c * t ∈ M := by
        have : c * t = (a + c * t) - a := by ring
        rw [this]; exact M.sub_mem hact haM
      have htM : t ∈ M := by
        have : t = (1 - c) * t + c * t := by ring
        rw [this]; exact M.add_mem (M.mul_mem_right t h1mc) hct
      have h1M : (1 : R) ∈ M := by
        have : (1 : R) = p * a + q * b + t := by dsimp only [t]; ring
        rw [this]
        exact M.add_mem (M.add_mem (M.mul_mem_left p haM) (M.mul_mem_left q hbM)) htM
      exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
    · have hc0 : Ideal.Quotient.mk M c = 0 := by simpa [target, Ms, haM] using hcM
      have hc_mem : c ∈ M := Ideal.Quotient.eq_zero_iff_mem.mp hc0
      have hct : c * t ∈ M := M.mul_mem_right t hc_mem
      have ha_mem : a ∈ M := by
        have : a = (a + c * t) - c * t := by ring
        rw [this]; exact M.sub_mem hact hct
      exact haM ha_mem
  refine ⟨d, ⟨(a + c * t, b), hunim⟩, ?_, hb⟩
  calc x = d * a := ha
    _ = d * a + c * (d * t) := by rw [hdt, mul_zero, add_zero]
    _ = d * (a + c * t) := by ring

/-- If every pair factors through a unimodular pair, the commuting graph has a clique cover
of size `Nat.card (ProjLine R)`. -/
theorem hasCliqueCover_of_everyPairFactors (R : Type*) [CommRing R] [Finite R] [Nontrivial R]
    (hfac : EveryPairFactors R) :
    HasCliqueCover (commGraph (Tri2 R)) (Nat.card (ProjLine R)) := by
  classical
  have : Fintype (ProjLine R) := Fintype.ofFinite (ProjLine R)
  rw [Nat.card_eq_fintype_card]
  let e : ProjLine R ≃ Fin (Fintype.card (ProjLine R)) := Fintype.equivFin (ProjLine R)
  let pick : { x : Tri2 R // x ∉ Subring.center (Tri2 R) } → Unimodular R :=
    fun v => (hfac (v.1.a - v.1.c) v.1.b).choose_spec.choose
  have hpick : ∀ v, ∃ d : R,
      v.1.a - v.1.c = d * (pick v).1.1 ∧ v.1.b = d * (pick v).1.2 := fun v =>
    ⟨(hfac (v.1.a - v.1.c) v.1.b).choose,
      (hfac (v.1.a - v.1.c) v.1.b).choose_spec.choose_spec⟩
  refine ⟨fun v => e (Quotient.mk (projSetoid R) (pick v)), fun i v hv w hw hvw => ?_⟩
  refine ⟨hvw, ?_⟩
  rw [Tri2.comm_iff]
  have hq : Quotient.mk (projSetoid R) (pick v) = Quotient.mk (projSetoid R) (pick w) :=
    e.injective (hv.trans hw.symm)
  obtain ⟨u, hux, huy⟩ := Quotient.exact hq
  obtain ⟨dv, hvx, hvy⟩ := hpick v
  obtain ⟨dw, hwx, hwy⟩ := hpick w
  rw [hvx, hvy, hwx, hwy, hux, huy]
  ring

/-- In a finite non-PIR commutative ring, some 2-generated ideal is not principal. -/
theorem exists_pair_not_isPrincipal (R : Type*) [CommRing R] [Finite R]
    (hnot : ¬ IsPrincipalIdealRing R) :
    ∃ x y : R, ¬ (Ideal.span ({x, y} : Set R)).IsPrincipal := by
  classical
  by_contra hall
  push Not at hall
  have hfin_span : ∀ s : Finset R, (Ideal.span (s : Set R)).IsPrincipal := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⟨0, ?_⟩⟩
      simp
    | @insert a s _ ih =>
      obtain ⟨⟨b, hb⟩⟩ := ih
      have hEq : Ideal.span ((insert a s : Finset R) : Set R) = Ideal.span ({a, b} : Set R) := by
        rw [Finset.coe_insert, Ideal.span_insert, hb]
        apply le_antisymm
        · refine sup_le ?_ ?_
          · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span (by simp)
          · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span (by simp)
        · rw [Ideal.span_le]
          intro z hz
          rcases hz with hz | hz
          · rw [hz]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton a))
          · rw [hz]; exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton b))
      rw [hEq]
      exact hall a b
  apply hnot
  refine ⟨fun I => ?_⟩
  have : Fintype R := Fintype.ofFinite R
  let s : Finset R := Finset.univ.filter (· ∈ I)
  have hs : Ideal.span (s : Set R) = I := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro z hz
      exact (Finset.mem_filter.mp hz).2
    · intro z hz
      apply Ideal.subset_span
      simp [s, hz]
  rw [← hs]
  exact hfin_span s

/-- Strictly exceeds `|P^1(R)|` for every finite non-PIR commutative ring `R`. -/
theorem card_projLine_add_one_le_indepNum_of_not_pir (R : Type*) [CommRing R] [Finite R]
    [Nontrivial R] (hnot : ¬ IsPrincipalIdealRing R) :
    Nat.card (ProjLine R) + 1 ≤ (commGraph (Tri2 R)).indepNum := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_not_isPrincipal R hnot
  have hnc : Tri2.mk x y 0 ∉ Subring.center (Tri2 R) := by
    rw [Tri2.mem_center_iff]
    rintro ⟨hx, hy⟩
    change x = 0 at hx
    change y = 0 at hy
    apply hxy
    refine ⟨⟨0, ?_⟩⟩
    rw [hx, hy]
    simp
  let v₀ : { m : Tri2 R // m ∉ Subring.center (Tri2 R) } := ⟨Tri2.mk x y 0, hnc⟩
  have : Fintype (ProjLine R) := Fintype.ofFinite (ProjLine R)
  let S : Finset { m : Tri2 R // m ∉ Subring.center (Tri2 R) } :=
    Finset.univ.image (projLineEmb R)
  have hv₀_not_mem : v₀ ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro q hq
    have hx : (Quotient.out q).1.1 = x := congrArg (fun v => v.1.a) hq
    have hy : (Quotient.out q).1.2 = y := congrArg (fun v => v.1.b) hq
    apply hxy
    refine ⟨⟨1, ?_⟩⟩
    rw [← hx, ← hy, (Quotient.out q).2]
    exact Ideal.span_singleton_one.symm
  have hv₀_nonadj : ∀ q : ProjLine R, ¬ (commGraph (Tri2 R)).Adj v₀ (projLineEmb R q) := by
    intro q hadj
    have hcomm := (Tri2.comm_iff _ _).mp hadj.2
    have hdet : (Quotient.out q).1.1 * y = x * (Quotient.out q).1.2 := by
      simpa [v₀, projLineEmb] using hcomm.symm
    exact hxy (unimodular_det_zero_principal (Quotient.out q).2 hdet)
  have hind : (commGraph (Tri2 R)).IsIndepSet ((insert v₀ S : Finset _) : Set _) := by
    intro u hu v hv huv hadj
    rw [Finset.coe_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact huv rfl
    · simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and] at hv
      obtain ⟨q, rfl⟩ := hv
      exact hv₀_nonadj q hadj
    · simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and] at hu
      obtain ⟨q, rfl⟩ := hu
      exact hv₀_nonadj q hadj.symm
    · have hS : (S : Set _) = Set.range (projLineEmb R) := by ext z; simp [S]
      rw [hS] at hu hv
      exact isIndepSet_range_projLineEmb R hu hv huv hadj
  have hcard : (insert v₀ S).card = Nat.card (ProjLine R) + 1 := by
    rw [Finset.card_insert_of_notMem hv₀_not_mem, Nat.card_eq_fintype_card,
      Finset.card_image_of_injective _ (projLineEmb_injective R), Finset.card_univ]
  rw [← hcard]
  exact hind.card_le_indepNum

/-- Four-way equivalence characterizing finite commutative principal ideal rings via
the commuting graph of 2x2 upper triangular matrices. -/
theorem isPrincipalIdealRing_tfae (R : Type*) [CommRing R] [Finite R] [Nontrivial R] :
    List.TFAE [
      IsPrincipalIdealRing R,
      EveryPairFactors R,
      cliqueCoverNum (commGraph (Tri2 R)) = Nat.card (ProjLine R),
      (commGraph (Tri2 R)).indepNum = Nat.card (ProjLine R)] := by
  tfae_have 1 → 2 := fun h => @everyPairFactors_of_isPrincipalIdealRing R _ _ h
  tfae_have 2 → 3 := fun h => by
    have hle := cliqueCoverNum_le (hasCliqueCover_of_everyPairFactors R h)
    have hge := le_trans (card_projLine_le_indepNum R)
      (indepNum_le_cliqueCoverNum (commGraph (Tri2 R)))
    exact le_antisymm hle hge
  tfae_have 3 → 4 := fun h => by
    have h1 := card_projLine_le_indepNum R
    have h2 := indepNum_le_cliqueCoverNum (commGraph (Tri2 R))
    omega
  tfae_have 4 → 1 := fun h => by
    by_contra hnot
    have hgt := card_projLine_add_one_le_indepNum_of_not_pir R hnot
    omega
  tfae_finish

end TriCommGraph
