import Proofs.TrZMod
import Proofs.TrWitness

/-!
# Main Theorems for the Commuting Graph of 2x2 Upper Triangular Matrices

Transfers results from `Tri2 R` to the literal upper triangular matrix subring
`Tri2.upperTriSubring R ≤ Matrix (Fin 2) (Fin 2) R`, and exports the four headline theorems:
1. Exact formula `alpha = theta = dedekindPsi n` for `Gamma(Tr(ZMod n))` (`n >= 2`).
2. Refutation of both the conjecture and Corollary 2.9 of Cheraghpour et al. (arXiv:2402.12619v1).
3. Exact four-way characterization of finite commutative PIRs.
4. Minimal non-PIR witness `R8 = F_2[x, y]/(x, y)^2` of order 8 (`|P^1| = 12 < 13 = alpha`).
-/

namespace TriCommGraph

/-- A ring isomorphism induces an isomorphism of commuting graphs. -/
def commGraphIsoOfRingEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) :
    commGraph A ≃g commGraph B where
  toFun x := ⟨e x.1, fun hx => x.2 (by
    rw [Subring.mem_center_iff] at hx ⊢
    intro a
    apply e.injective
    rw [map_mul, map_mul, hx (e a)])⟩
  invFun y := ⟨e.symm y.1, fun hy => y.2 (by
    rw [Subring.mem_center_iff] at hy ⊢
    intro b
    apply e.symm.injective
    rw [map_mul, map_mul, hy (e.symm b)])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {u v} := by
    change (⟨e u.1, _⟩ : { b : B // b ∉ Subring.center B }) ≠ ⟨e v.1, _⟩ ∧
      e u.1 * e v.1 = e v.1 * e u.1 ↔ u ≠ v ∧ u.1 * v.1 = v.1 * u.1
    constructor
    · rintro ⟨hne, hcomm⟩
      refine ⟨fun h => hne (by subst h; rfl), e.injective ?_⟩
      rw [map_mul, map_mul, hcomm]
    · rintro ⟨hne, hcomm⟩
      refine ⟨fun h => hne (Subtype.ext (e.injective (congrArg Subtype.val h))), ?_⟩
      rw [← map_mul, ← map_mul, hcomm]

private theorem indepNum_le_of_iso {X Y : Type*} {GX : SimpleGraph X} {GY : SimpleGraph Y}
    [Finite X] [Finite Y] (f : GX ≃g GY) : GX.indepNum ≤ GY.indepNum := by
  classical
  obtain ⟨s, hs⟩ := GX.exists_isNIndepSet_indepNum
  have hind : GY.IsIndepSet ((s.image f : Finset Y) : Set Y) := by
    intro u hu v hv huv hadj
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    exact hs.1 hx hy (fun h => huv (congrArg f h)) (f.map_rel_iff.mp hadj)
  have hcard : (s.image f).card = GX.indepNum := by
    rw [Finset.card_image_of_injective _ f.injective, hs.2]
  rw [← hcard]
  exact hind.card_le_indepNum

/-- Graph isomorphisms preserve `indepNum`. -/
theorem indepNum_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (e : G ≃g H) : G.indepNum = H.indepNum :=
  le_antisymm (indepNum_le_of_iso e) (indepNum_le_of_iso e.symm)

/-- Graph isomorphisms preserve `cliqueCoverNum`. -/
theorem cliqueCoverNum_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : cliqueCoverNum G = cliqueCoverNum H := by
  have hiff : ∀ k, HasCliqueCover G k ↔ HasCliqueCover H k := by
    intro k
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨fun w => f (e.symm w), fun i u hu v hv huv => ?_⟩
      have h1 := hf i hu hv (fun h => huv (e.symm.injective h))
      exact e.symm.map_rel_iff.mp h1
    · rintro ⟨f, hf⟩
      refine ⟨fun v => f (e v), fun i u hu v hv huv => ?_⟩
      have h1 := hf i hu hv (fun h => huv (e.injective h))
      exact e.map_rel_iff.mp h1
  simp only [cliqueCoverNum, hiff]

/-- Exact theorem on `Tri2.upperTriSubring (ZMod n)`:
both independence number and clique cover number equal `dedekindPsi n`. -/
theorem upperTriSubring_zmod_indepNum_and_cliqueCoverNum {n : ℕ} (hn : 2 ≤ n) :
    (commGraph (Tri2.upperTriSubring (ZMod n))).indepNum = dedekindPsi n ∧
    cliqueCoverNum (commGraph (Tri2.upperTriSubring (ZMod n))) = dedekindPsi n := by
  have : NeZero n := ⟨by omega⟩
  let iso := commGraphIsoOfRingEquiv (Tri2.ringEquivUpperTri (ZMod n))
  rw [← indepNum_eq_of_iso iso, ← cliqueCoverNum_eq_of_iso iso]
  exact ⟨indepNum_commGraph_tri2_zmod hn, cliqueCoverNum_commGraph_tri2_zmod hn⟩

/-- Exact four-way PIR characterization stated on `Tri2.upperTriSubring R`. -/
theorem upperTriSubring_isPrincipalIdealRing_tfae (R : Type*) [CommRing R] [Finite R]
    [Nontrivial R] :
    List.TFAE [
      IsPrincipalIdealRing R,
      EveryPairFactors R,
      cliqueCoverNum (commGraph (Tri2.upperTriSubring R)) = Nat.card (ProjLine R),
      (commGraph (Tri2.upperTriSubring R)).indepNum = Nat.card (ProjLine R)] := by
  let iso := commGraphIsoOfRingEquiv (Tri2.ringEquivUpperTri R)
  rw [← cliqueCoverNum_eq_of_iso iso, ← indepNum_eq_of_iso iso]
  exact isPrincipalIdealRing_tfae R

/-- Refutation of Cheraghpour et al.'s guess on `Tri2.upperTriSubring (ZMod n)` (`n >= 2`). -/
theorem upperTriSubring_zmod_lt_guess {n : ℕ} (hn : 2 ≤ n) :
    (commGraph (Tri2.upperTriSubring (ZMod n))).indepNum <
      n * n.totient * (2 * n - n.totient) := by
  have : NeZero n := ⟨by omega⟩
  let iso := commGraphIsoOfRingEquiv (Tri2.ringEquivUpperTri (ZMod n))
  rw [← indepNum_eq_of_iso iso]
  exact indepNum_commGraph_tri2_zmod_lt_guess hn

/-- Refutation of Corollary 2.9 on `Tri2.upperTriSubring (ZMod (p^k))` (`k >= 2`). -/
theorem upperTriSubring_zmod_prime_pow_lt_cor29 {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    (commGraph (Tri2.upperTriSubring (ZMod (p ^ k)))).indepNum <
      p ^ k * (p ^ (2 * k) - p ^ (2 * k - 2)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let iso := commGraphIsoOfRingEquiv (Tri2.ringEquivUpperTri (ZMod (p ^ k)))
  rw [← indepNum_eq_of_iso iso]
  exact indepNum_commGraph_tri2_zmod_prime_pow_lt_cor29 hp hk

/-- Exact witness theorem on `Tri2.upperTriSubring R8`: `alpha = theta = 13 > 12 = |P^1(R8)|`. -/
theorem upperTriSubring_r8_indepNum_and_cliqueCoverNum :
    (commGraph (Tri2.upperTriSubring R8)).indepNum = 13 ∧
    cliqueCoverNum (commGraph (Tri2.upperTriSubring R8)) = 13 := by
  let iso := commGraphIsoOfRingEquiv (Tri2.ringEquivUpperTri R8)
  rw [← indepNum_eq_of_iso iso, ← cliqueCoverNum_eq_of_iso iso]
  exact R8.indepNum_and_cliqueCoverNum

end TriCommGraph
