import Papers.arxiv_2607_19588.Realization
import Papers.arxiv_2607_19588.Defs
import Proofs.CdPair
import Mathlib.GroupTheory.SemidirectProduct
import Proofs.CdModel

/-!
# The Chermak-Delgado ratio: reduction and realization

The ratio and its basic properties come from `formal-papers-2026` (arXiv:2607.19588).
-/

namespace CdRatio

open Subgroup Papers.arxiv_2607_19588

section Reduction

variable {G : Type*} [Group G] [Finite G] {p q k : ℕ}

theorem one_div_inj {a b : ℕ} (h : (1 : ℚ) / a = 1 / b) : a = b := by
  rw [one_div, one_div, inv_inj] at h
  exact_mod_cast h

theorem squarefree_ne {d : ℕ} (hd : 1 < d) (hs : Squarefree d) (H : Type*) [Group H] [Finite H] :
    chermakDelgadoRatio H ≠ 1 / (d : ℚ) := by
  refine chermakDelgadoRatio_ne_inv_of_squarefree hd (fun r hr => ?_) H
  have h1 := (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd (by omega)
    (Nat.dvd_of_mem_primeFactors hr)
  have h2 := hs.natFactorization_le_one r
  omega

/-- If the ratio is `1 / (q p ^ k)` with `k = 2` or `k = 3`, then the center has index `q p ^ k`
and `G` itself has maximal measure. -/
theorem reduction (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hk : k = 2 ∨ k = 3)
    (h : chermakDelgadoRatio G = 1 / ((q * p ^ k : ℕ) : ℚ)) :
    Nat.card (Qt G) = q * p ^ k ∧ CD G := by
  set M := Group.chermakDelgadoMax G with hM
  have h1 : (Group.chermakDelgadoMin G).index * M.index = q * p ^ k := by
    apply one_div_inj
    rw [← h, chermakDelgadoRatio_eq_inv_index_min_mul_index_max]
    push_cast
    rfl
  have h2 : M.index ^ 2 ∣ q * p ^ k := by
    rw [sq, ← h1]
    exact Nat.mul_dvd_mul_right (chermakDelgadoMax_index_dvd_chermakDelgadoMin_index G) _
  have hcop : q.Coprime (p ^ k) := ((Nat.coprime_primes hq hp).2 hpq.symm).pow_right k
  have h3 : ¬ q ∣ M.index := by
    intro h4
    have h5 : q * q ∣ q * p ^ k := by
      rw [← sq]; exact (pow_dvd_pow_of_dvd h4 2).trans h2
    have h6 := Nat.dvd_of_mul_dvd_mul_left hq.pos h5
    exact hq.one_lt.ne' (hcop.eq_one_of_dvd h6)
  have h4 : M.index ^ 2 ∣ p ^ k :=
    (((Nat.Prime.coprime_iff_not_dvd hq).2 h3).symm.pow_left 2).dvd_of_dvd_mul_left h2
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 ((dvd_pow_self _ two_ne_zero).trans h4)
  rw [hi, ← pow_mul] at h4
  have h5 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h4
  have h6 : i = 0 := by
    by_contra h6
    have h7 : i = 1 := by omega
    have h8 := chermakDelgadoRatio_eq_chermakDelgadoMax_div_index_sq G
    rw [← hM, hi, h7, pow_one, h] at h8
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    rcases hk with rfl | rfl
    · apply squarefree_ne hq.one_lt hq.squarefree M
      rw [eq_div_iff (pow_ne_zero 2 hp0)] at h8
      rw [← h8]
      push_cast
      field_simp
    · have h9 : 1 < q * p := by nlinarith [hq.one_lt, hp.one_lt]
      apply squarefree_ne h9 ((Nat.squarefree_mul ((Nat.coprime_primes hq hp).2 hpq.symm)).2
        ⟨hq.squarefree, hp.squarefree⟩) M
      rw [eq_div_iff (pow_ne_zero 2 hp0)] at h8
      rw [← h8]
      push_cast
      field_simp
  rw [h6, pow_zero] at hi
  have hMt : M = ⊤ := Subgroup.index_eq_one.1 hi
  have hL : Group.chermakDelgadoMin G = center G := by
    rw [Group.chermakDelgadoMin_eq_centralizer_max, ← hM, hMt, coe_top, centralizer_univ]
  rw [hi, mul_one, hL] at h1
  have hcard : Nat.card (Qt G) = q * p ^ k := h1
  refine ⟨hcard, fun B hB => ?_⟩
  -- the preimage of `B` is abelian
  let A : Subgroup G := B.comap (QuotientGroup.mk' (center G))
  have hA : A ≤ centralizer (A : Set G) := by
    intro x hx y hy
    have h7 : br (y : Qt G) (x : Qt G) = 1 := hB _ hy _ hx
    rw [br_mk] at h7
    exact commutatorElement_eq_one_iff_mul_comm.1 h7
  have h7 : Nat.card A * Nat.card A ≤ Nat.card G * Nat.card (center G) := by
    refine (Nat.mul_le_mul_left _ (card_le_of_le hA)).trans ?_
    have h8 := Group.chermakDelgadoMeasure_le_max A
    have h9 := Subgroup.isChermakDelgado_iff.1 (Group.isChermakDelgado_chermakDelgadoMax G)
    rw [← hM, hMt, chermakDelgadoMeasure_top] at h9
    rwa [← h9, chermakDelgadoMeasure_def] at h8
  have h8 : Nat.card A = Nat.card B * Nat.card (center G) := by
    have e1 := A.card_mul_index
    have e2 := B.card_mul_index
    have e3 := (center G).card_mul_index
    rw [index_comap_of_surjective B (QuotientGroup.mk'_surjective _)] at e1
    have e4 : Nat.card (Qt G) = (center G).index := rfl
    have e5 : 0 < B.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    apply Nat.eq_of_mul_eq_mul_right e5
    rw [e1, ← e3, ← e4, ← e2]
    ring
  have h9 : Nat.card G = Nat.card (Qt G) * Nat.card (center G) := by
    rw [← (center G).card_mul_index, mul_comm]
    rfl
  have h10 : 0 < Nat.card (center G) := Nat.card_pos
  rw [h8, h9] at h7
  have h11 : Nat.card B ^ 2 * (Nat.card (center G) * Nat.card (center G)) ≤
      Nat.card (Qt G) * (Nat.card (center G) * Nat.card (center G)) := by nlinarith
  exact Nat.le_of_mul_le_mul_right h11 (Nat.mul_pos h10 h10)

end Reduction

section Realization

variable {G : Type*} [Group G] [Finite G] {p q n : ℕ}

theorem card_le_of_inf {H Z K : Subgroup G} [H.Normal] (hH : H.index = q) (hK : K ⊓ H ≤ Z) :
    Nat.card K ≤ q * Nat.card Z := by
  have h1 := (H.subgroupOf K).card_mul_index
  have h2 : (H.subgroupOf K).index ≤ q := by
    rw [← hH]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite)
      (Subgroup.relIndex_dvd_index_of_normal H K)
  have h3 : Nat.card (H.subgroupOf K) ≤ Nat.card Z :=
    Nat.card_le_card_of_injective
      (fun x : H.subgroupOf K => (⟨x.1.1, hK ⟨x.1.2, x.2⟩⟩ : Z))
      fun a b hab => Subtype.ext (Subtype.ext (by simpa using hab))
  rw [← h1, mul_comm q]
  exact Nat.mul_le_mul h3 h2

/-- Lemma E. -/
theorem ratio_eq {H Z : Subgroup G} [H.Normal] (hH : H.index = q) (hZH : Z ≤ H) (hZ : Z ≤ center G)
    (h1 : ∀ u ∈ H, u ∉ Z → Nat.card (H ⊓ centralizer {u} : Subgroup G) ≤ p * Nat.card Z)
    (h2 : ∀ g ∉ H, ∀ v ∈ H, g * v = v * g → v ∈ Z) (hn : Nat.card H = n * Nat.card Z)
    (hpn : p ^ 2 ≤ q * n) (hqn : q ≤ n) : chermakDelgadoRatio G = 1 / ((q * n : ℕ) : ℚ) := by
  have hG : Nat.card G = q * n * Nat.card Z := by
    rw [← H.card_mul_index, hH, hn]; ring
  have hz : 0 < Nat.card Z := Nat.card_pos
  have hmain : ∀ A : Subgroup G, A.chermakDelgadoMeasure ≤ Nat.card G * Nat.card Z := by
    intro A
    rw [chermakDelgadoMeasure_def]
    by_cases hA : A ≤ Z
    · rw [mul_comm]
      exact Nat.mul_le_mul (card_le_card_group _) (card_le_of_le hA)
    by_cases hC : centralizer (A : Set G) ≤ Z
    · exact Nat.mul_le_mul (card_le_card_group _) (card_le_of_le hC)
    obtain ⟨u, hu, huZ⟩ := IsConcreteLE.not_le_iff_exists.1 hA
    obtain ⟨v, hv, hvZ⟩ := IsConcreteLE.not_le_iff_exists.1 hC
    have hcomm : ∀ a ∈ A, ∀ b ∈ centralizer (A : Set G), a * b = b * a := fun a ha b hb => hb a ha
    by_cases hAH : A ≤ H
    · have h3 : centralizer (A : Set G) ≤ H := by
        intro g hg
        by_contra hgH
        exact huZ (h2 g hgH u (hAH hu) (hcomm u hu g hg).symm)
      have h4 : A ≤ H ⊓ centralizer {v} := fun a ha =>
        ⟨hAH ha, mem_centralizer_singleton_iff.2 (hcomm a ha v hv)⟩
      have h5 : centralizer (A : Set G) ≤ H ⊓ centralizer {u} := fun b hb =>
        ⟨h3 hb, mem_centralizer_singleton_iff.2 (hcomm u hu b hb).symm⟩
      have h6 := (card_le_of_le h4).trans (h1 v (h3 hv) hvZ)
      have h7 := (card_le_of_le h5).trans (h1 u (hAH hu) huZ)
      refine (Nat.mul_le_mul h6 h7).trans ?_
      rw [hG]
      calc p * Nat.card Z * (p * Nat.card Z) = p ^ 2 * (Nat.card Z * Nat.card Z) := by ring
        _ ≤ q * n * (Nat.card Z * Nat.card Z) := Nat.mul_le_mul_right _ hpn
        _ = _ := by ring
    · obtain ⟨g, hg, hgH⟩ := IsConcreteLE.not_le_iff_exists.1 hAH
      have h3 : centralizer (A : Set G) ⊓ H ≤ Z := fun b hb =>
        h2 g hgH b hb.2 (hcomm g hg b hb.1)
      have hvH : v ∉ H := fun h => hvZ (h3 ⟨hv, h⟩)
      have h4 : A ⊓ H ≤ Z := fun a ha => h2 v hvH a ha.2 (hcomm a ha.1 v hv).symm
      refine (Nat.mul_le_mul (card_le_of_inf hH h4) (card_le_of_inf hH h3)).trans ?_
      rw [hG]
      calc q * Nat.card Z * (q * Nat.card Z) = q * q * (Nat.card Z * Nat.card Z) := by ring
        _ ≤ q * n * (Nat.card Z * Nat.card Z) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqn)
        _ = _ := by ring
  have hmax : Group.maxChermakDelgadoMeasure G = Nat.card G * Nat.card Z := by
    apply le_antisymm
    · obtain ⟨A, hA⟩ := Group.exists_chermakDelgadoMeasure_eq_max G
      rw [← hA]; exact hmain A
    · refine le_trans (Nat.mul_le_mul_left _ (card_le_of_le hZ)) ?_
      exact Group.natCard_mul_center_le_maxChermakDelgadoMeasure G
  have hG0 : 0 < Nat.card G := Nat.card_pos
  have hqn0 : 0 < q * n := by
    rw [hG] at hG0
    exact Nat.pos_of_mul_pos_right hG0
  rw [chermakDelgadoRatio_def, hmax, div_eq_div_iff (by positivity) (by positivity)]
  rw [hG]
  push_cast
  ring

theorem exists_ratio (h : Good p q n) (hpn : p ^ 2 ≤ q * n) (hqn : q ≤ n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      chermakDelgadoRatio G = 1 / ((q * n : ℕ) : ℚ) := by
  obtain ⟨H, C, _, _, _, _, φ, Z, hC, hn, hZ, hfix, h1, h2⟩ := h
  haveI : Finite (H ⋊[φ] C) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  refine ⟨H ⋊[φ] C, inferInstance, inferInstance, ?_⟩
  have hinl : Function.Injective (SemidirectProduct.inl : H →* H ⋊[φ] C) :=
    SemidirectProduct.inl_injective
  have hmem : ∀ g : H ⋊[φ] C, g ∈ (SemidirectProduct.inl : H →* H ⋊[φ] C).range ↔ g.right = 1 := by
    intro g
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    rfl
  haveI : (SemidirectProduct.inl : H →* H ⋊[φ] C).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact MonoidHom.normal_ker _
  refine ratio_eq (p := p) (H := (SemidirectProduct.inl : H →* H ⋊[φ] C).range)
    (Z := Z.map SemidirectProduct.inl) ?_ ?_ ?_ ?_ ?_ ?_ hpn hqn
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom, Subgroup.index_ker,
      MonoidHom.range_eq_top.2 SemidirectProduct.rightHom_surjective, Subgroup.card_top, hC]
  · rintro _ ⟨z, -, rfl⟩
    exact ⟨z, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_center_iff]
    intro g
    ext
    · simp [hfix g.right z hz, hZ z hz]
    · simp
  · rintro _ ⟨u, rfl⟩ hu
    have hu' : u ∉ Z := fun h => hu ⟨u, h, rfl⟩
    rw [card_map_of_injective hinl]
    refine le_trans ?_ (h1 u hu')
    rw [← card_map_of_injective (K := (centralizer {u} : Subgroup H)) hinl]
    refine card_le_of_le ?_
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    refine ⟨a, ?_, rfl⟩
    have h3 : (SemidirectProduct.inl a : H ⋊[φ] C) * SemidirectProduct.inl u =
        SemidirectProduct.inl u * SemidirectProduct.inl a := mem_centralizer_singleton_iff.1 ha
    rw [← map_mul, ← map_mul] at h3
    exact mem_centralizer_singleton_iff.2 (hinl h3)
  · rintro g hg _ ⟨v, rfl⟩ hv
    rw [hmem] at hg
    refine ⟨v, h2 g.right hg g.left v ?_, rfl⟩
    have h3 := congrArg SemidirectProduct.left hv
    simpa using h3
  · rw [card_map_of_injective hinl, ← hn]
    exact Nat.card_congr (MonoidHom.ofInjective hinl).toEquiv.symm

end Realization

end CdRatio
