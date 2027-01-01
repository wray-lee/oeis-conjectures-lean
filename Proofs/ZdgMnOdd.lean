import Proofs.ZdgPIR
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

/-!
# The chromatic number of the zero-divisor graph of `M_{2k+1}(F_q)`

With `[m] = 1 + q + ... + q^(m-1)`, the chromatic number of the zero-divisor graph of the ring of
`(2k+1) x (2k+1)` matrices over `F_q` (`k >= 1`) is at least
`[k+1]^2 |GL_k(F_q)| / (1 + sqrt q * [k])`, of order `q^(k^2+k+1/2)`.

A square-zero matrix of rank `k` has image `U` inside its kernel `K`, of dimensions `k` and
`k+1`. The pairs `(U, K)` met by an independent set form an induced matching in the inclusion
graph of `k`- and `(k+1)`-subspaces, whose size is bounded by a variance estimate for the
inclusion operator, proved by induction on the dimension.
-/

namespace ZdgMnOdd

open Matrix Finset Module ZdgPIR
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

local notation "q" => Fintype.card F

/-- `[m] = 1 + q + ... + q^(m-1)`. -/
def qb (F : Type*) [Fintype F] (m : ℕ) : ℕ := ∑ i ∈ range m, Fintype.card F ^ i

theorem qb_mono {a b : ℕ} (h : a ≤ b) : qb F a ≤ qb F b :=
  sum_le_sum_of_subset (range_mono h)

noncomputable instance subFintype {W : Type*} [AddCommGroup W] [Module F W] [Finite W] :
    Fintype (Submodule F W) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun s : Submodule F W => (s : Set W))
    SetLike.coe_injective)

/-- The subspaces of dimension `j`. -/
noncomputable def L (F W : Type*) [Field F] [Fintype F] [AddCommGroup W] [Module F W] [Finite W]
    (j : ℕ) : Finset (Submodule F W) :=
  univ.filter fun U => finrank F U = j

section Counting

variable {W : Type*} [AddCommGroup W] [Module F W] [Finite W]

theorem mem_L {j : ℕ} {U : Submodule F W} : U ∈ L F W j ↔ finrank F U = j := by simp [L]

theorem card_points : (L F W 1).card = qb F (finrank F W) := by
  rw [L, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (Projectivization.equivSubmodule F W),
    Projectivization.card_of_finrank F W rfl]
  simp [qb, Nat.card_eq_fintype_card]

theorem finrank_comap_mkQ (U : Submodule F W) (Y : Submodule F (W ⧸ U)) :
    finrank F (Y.comap U.mkQ) = finrank F Y + finrank F U := by
  have hle : U ≤ Y.comap U.mkQ := U.le_comap_mkQ Y
  have h := LinearMap.finrank_range_add_finrank_ker (U.mkQ.domRestrict (Y.comap U.mkQ))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    Submodule.map_comap_eq_of_surjective U.mkQ_surjective,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  exact h.symm

/-- The number of subspaces with one more dimension containing `U`. -/
theorem card_over (U : Submodule F W) :
    ((L F W (finrank F U + 1)).filter fun Z => U ≤ Z).card
      = qb F (finrank F W - finrank F U) := by
  have : Finite (W ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  have hq : finrank F (W ⧸ U) = finrank F W - finrank F U := by
    have := U.finrank_quotient_add_finrank
    omega
  rw [← hq, ← card_points]
  symm
  refine card_bij (fun Y _ => Y.comap U.mkQ) (fun Y hY => ?_) (fun a _ b _ h => ?_) fun Z hZ => ?_
  · rw [mem_L] at hY
    rw [mem_filter, mem_L, finrank_comap_mkQ, hY, add_comm]
    exact ⟨rfl, U.le_comap_mkQ Y⟩
  · exact Submodule.comap_injective_of_surjective U.mkQ_surjective h
  · rw [mem_filter, mem_L] at hZ
    have h : (Z.map U.mkQ).comap U.mkQ = Z := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.2 hZ.2]
    refine ⟨Z.map U.mkQ, ?_, h⟩
    have := finrank_comap_mkQ U (Z.map U.mkQ)
    rw [h, hZ.1] at this
    rw [mem_L]
    omega

theorem card_hyperplanes (U : Type*) [AddCommGroup U] [Module F U] [Finite U] :
    (univ.filter fun Y : Submodule F U => finrank F Y + 1 = finrank F U).card
      = qb F (finrank F U) := by
  have : Finite (Module.Dual F U) :=
    Finite.of_injective (fun f => (f : U → F)) DFunLike.coe_injective
  rw [← Subspace.dual_finrank_eq (K := F) (V := U), ← card_points]
  refine card_bij (fun Y _ => Y.dualAnnihilator) (fun Y hY => ?_)
    (fun a _ b _ h => Subspace.dualAnnihilator_inj.1 h) fun P hP => ?_
  · have := Subspace.finrank_add_finrank_dualAnnihilator_eq Y
    rw [mem_filter, Subspace.dual_finrank_eq] at hY
    rw [mem_L]
    omega
  · have e : P.dualCoannihilator.dualAnnihilator = P :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    refine ⟨P.dualCoannihilator, ?_, e⟩
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq P.dualCoannihilator
    rw [e] at this
    rw [mem_L] at hP
    rw [mem_filter, Subspace.dual_finrank_eq]
    exact ⟨mem_univ _, by omega⟩

/-- The number of hyperplanes of the subspace `U`. -/
theorem card_under (U : Submodule F W) {j : ℕ} (h : finrank F U = j + 1) :
    ((L F W j).filter fun Y => Y ≤ U).card = qb F (j + 1) := by
  rw [← h, ← card_hyperplanes (F := F) U]
  symm
  refine card_bij (fun Y _ => Y.map U.subtype) (fun Y hY => ?_)
    (fun a _ b _ e => Submodule.map_injective_of_injective U.injective_subtype e) fun Z hZ => ?_
  · rw [mem_filter] at hY
    rw [mem_filter, mem_L, Submodule.finrank_map_subtype_eq]
    exact ⟨by omega, Submodule.map_subtype_le U Y⟩
  · rw [mem_filter, mem_L] at hZ
    have e : (Z.comap U.subtype).map U.subtype = Z := by
      rw [Submodule.map_comap_subtype, inf_eq_right.2 hZ.2]
    refine ⟨Z.comap U.subtype, ?_, e⟩
    rw [mem_filter, (Submodule.comapSubtypeEquivOfLe hZ.2).finrank_eq]
    exact ⟨mem_univ _, by omega⟩

end Counting

theorem sq_expand {α β : Type*} (A : Finset α) (B : Finset β) (r : α → β → Prop) (g : α → ℝ) :
    ∑ b ∈ B, (∑ a ∈ A.filter (fun a => r a b), g a) ^ 2
      = ∑ a ∈ A, ∑ a' ∈ A, g a * g a' * ((B.filter fun b => r a b ∧ r a' b).card : ℝ) := by
  simp_rw [sq, sum_filter, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a' _ => ?_
  rw [natCast_card_filter, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : r a b <;> by_cases h' : r a' b <;> simp [h, h']

theorem adj_swap {α β : Type*} (A : Finset α) (B : Finset β) (r : α → β → Prop) (g : α → ℝ)
    (h : β → ℝ) :
    ∑ b ∈ B, (∑ a ∈ A.filter (fun a => r a b), g a) * h b
      = ∑ a ∈ A, g a * ∑ b ∈ B.filter (fun b => r a b), h b := by
  simp_rw [sum_filter, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split <;> simp

/-- The constant in the variance estimate at level `j`. -/
noncomputable def beta (F : Type*) [Fintype F] (n j : ℕ) : ℝ :=
  ∑ i ∈ range j, ((qb F (n - (i + 1)) : ℝ) - qb F (i + 1))

theorem beta_nonneg {n j : ℕ} (h : 2 * j ≤ n) : 0 ≤ beta F n j := by
  refine sum_nonneg fun i hi => sub_nonneg.2 ?_
  rw [mem_range] at hi
  by_cases e : i + 1 ≤ n - (i + 1)
  · exact_mod_cast qb_mono e
  · omega

section Variance

variable {W : Type*} [AddCommGroup W] [Module F W] [Finite W]

theorem common (j : ℕ) {U U' : Submodule F W} (hU : finrank F U = j + 1)
    (hU' : finrank F U' = j + 1) :
    (((L F W (j + 2)).filter fun Z => U ≤ Z ∧ U' ≤ Z).card : ℝ)
      = ((L F W j).filter fun Y => Y ≤ U ∧ Y ≤ U').card
        + if U = U' then (qb F (finrank F W - (j + 1)) : ℝ) - qb F (j + 1) else 0 := by
  by_cases e : U = U'
  · subst e
    have h1 := card_over (F := F) U
    rw [hU] at h1
    simp only [and_self, if_true]
    rw [h1, card_under U hU]
    ring
  rw [if_neg e, add_zero]
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have lt : j + 1 < finrank F (U ⊔ U' : Submodule F W) := by
    by_contra c
    have h1 : U = U ⊔ U' := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    have h2 : U' = U ⊔ U' := Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
    exact e (h1.trans h2.symm)
  congr 1
  by_cases h2 : finrank F (U ⊔ U' : Submodule F W) = j + 2
  · have a : ((L F W (j + 2)).filter fun Z => U ≤ Z ∧ U' ≤ Z) = {U ⊔ U'} := by
      ext Z
      rw [mem_filter, mem_L, mem_singleton, ← sup_le_iff]
      constructor
      · rintro ⟨hZ, le⟩
        exact (Submodule.eq_of_le_of_finrank_le le (by omega)).symm
      · rintro rfl
        exact ⟨h2, le_rfl⟩
    have b : ((L F W j).filter fun Y => Y ≤ U ∧ Y ≤ U') = {U ⊓ U'} := by
      ext Y
      rw [mem_filter, mem_L, mem_singleton, ← le_inf_iff]
      constructor
      · rintro ⟨hY, le⟩
        exact Submodule.eq_of_le_of_finrank_le le (by omega)
      · rintro rfl
        exact ⟨by omega, le_rfl⟩
    rw [a, b, card_singleton, card_singleton]
  · have a : ((L F W (j + 2)).filter fun Z => U ≤ Z ∧ U' ≤ Z) = ∅ := by
      refine filter_eq_empty_iff.2 fun Z hZ h => ?_
      have := Submodule.finrank_mono (sup_le h.1 h.2)
      rw [mem_L] at hZ
      omega
    have b : ((L F W j).filter fun Y => Y ≤ U ∧ Y ≤ U') = ∅ := by
      refine filter_eq_empty_iff.2 fun Y hY h => ?_
      have := Submodule.finrank_mono (le_inf h.1 h.2)
      rw [mem_L] at hY
      omega
    rw [a, b]

/-- The inclusion operator from `j`- to `(j+1)`-subspaces on functions with zero sum. -/
theorem variance (j : ℕ) (hj : 2 * j ≤ finrank F W) (g : Submodule F W → ℝ)
    (hg : ∑ U ∈ L F W j, g U = 0) :
    ∑ Z ∈ L F W (j + 1), (∑ U ∈ (L F W j).filter (fun U => U ≤ Z), g U) ^ 2
      ≤ beta F (finrank F W) j * ∑ U ∈ L F W j, g U ^ 2 := by
  induction j generalizing g with
  | zero =>
    have one : L F W 0 = {⊥} := by
      ext U
      rw [mem_L, mem_singleton, Submodule.finrank_eq_zero]
    have z : g ⊥ = 0 := by rwa [one, sum_singleton] at hg
    have : ∀ Z : Submodule F W, ∑ U ∈ (L F W 0).filter (fun U => U ≤ Z), g U = 0 :=
      fun Z => sum_eq_zero fun U hU => by
        rw [one, mem_filter, mem_singleton] at hU
        rw [hU.1, z]
    simp [this, beta]
  | succ j ih =>
    set h : Submodule F W → ℝ := fun Y => ∑ U ∈ (L F W (j + 1)).filter (fun U => Y ≤ U), g U
      with hh
    set c : ℝ := (qb F (finrank F W - (j + 1)) : ℝ) - qb F (j + 1) with hc
    have split : ∑ Z ∈ L F W (j + 2), (∑ U ∈ (L F W (j + 1)).filter (fun U => U ≤ Z), g U) ^ 2
        = ∑ Y ∈ L F W j, h Y ^ 2 + c * ∑ U ∈ L F W (j + 1), g U ^ 2 := by
      rw [sq_expand (L F W (j + 1)) (L F W (j + 2)) (fun U Z => U ≤ Z) g, hh,
        sq_expand (L F W (j + 1)) (L F W j) (fun U Y => Y ≤ U) g, mul_sum,
        ← sum_add_distrib]
      refine sum_congr rfl fun U hU => ?_
      have diag : c * g U ^ 2
          = ∑ U' ∈ L F W (j + 1), g U * g U' * (if U = U' then c else 0) := by
        simp only [mul_ite, mul_zero, sum_ite_eq, if_pos hU]
        ring
      rw [diag, ← sum_add_distrib]
      refine sum_congr rfl fun U' hU' => ?_
      rw [common j (mem_L.1 hU) (mem_L.1 hU'), mul_add]
    have zero : ∑ Y ∈ L F W j, h Y = 0 := by
      have := adj_swap (L F W (j + 1)) (L F W j) (fun U Y => Y ≤ U) g fun _ => (1 : ℝ)
      simp only [mul_one, sum_const, nsmul_eq_mul] at this
      rw [hh, this]
      have : ∀ U ∈ L F W (j + 1),
          g U * (((L F W j).filter fun Y => Y ≤ U).card : ℝ) = g U * qb F (j + 1) :=
        fun U hU => by rw [card_under U (mem_L.1 hU)]
      rw [sum_congr rfl this, ← sum_mul, hg, zero_mul]
    have le : ∑ Y ∈ L F W j, h Y ^ 2
        ≤ beta F (finrank F W) j * ∑ U ∈ L F W (j + 1), g U ^ 2 := by
      have b0 : 0 ≤ beta F (finrank F W) j := beta_nonneg (by omega)
      have e : ∑ Y ∈ L F W j, h Y ^ 2
          = ∑ U ∈ L F W (j + 1), g U * ∑ Y ∈ (L F W j).filter (fun Y => Y ≤ U), h Y := by
        rw [← adj_swap (L F W (j + 1)) (L F W j) (fun U Y => Y ≤ U) g h]
        exact sum_congr rfl fun Y _ => sq _
      have cs := sum_mul_sq_le_sq_mul_sq (L F W (j + 1)) g
        (fun U => ∑ Y ∈ (L F W j).filter (fun Y => Y ≤ U), h Y)
      rw [← e] at cs
      have G : 0 ≤ ∑ U ∈ L F W (j + 1), g U ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have H : 0 ≤ ∑ Y ∈ L F W j, h Y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have := cs.trans (mul_le_mul_of_nonneg_left (ih (by omega) h zero) G)
      rcases H.eq_or_lt with H0 | H0
      · rw [← H0]
        exact mul_nonneg b0 G
      · refine le_of_mul_le_mul_right ?_ H0
        nlinarith
    rw [split, beta, sum_range_succ, ← beta, ← hc, add_mul]
    exact add_le_add le le_rfl

end Variance

section Matching

variable {k : ℕ}

local notation "V" => (Fin (2 * k + 1) → F)

theorem dimV : finrank F V = 2 * k + 1 := finrank_fin_fun F

/-- An induced matching between `k`-subspaces and `(k+1)`-subspaces of `F^(2k+1)`. -/
theorem matching (S : Finset (Submodule F V × Submodule F V))
    (hS : ∀ p ∈ S, finrank F p.1 = k ∧ finrank F p.2 = k + 1 ∧ p.1 ≤ p.2)
    (hI : ∀ p ∈ S, ∀ p' ∈ S, p.1 ≤ p'.2 → p = p') :
    (S.card : ℝ) * qb F (k + 1)
      ≤ (1 + Real.sqrt (beta F (2 * k + 1) k)) * (L F V k).card := by
  have b0 : 0 ≤ beta F (2 * k + 1) k := beta_nonneg (by omega)
  have rhs : 0 ≤ (1 + Real.sqrt (beta F (2 * k + 1) k)) * (L F V k).card :=
    mul_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simpa using rhs
  set T := S.image Prod.fst with hT
  have inj1 : Set.InjOn Prod.fst (S : Set (Submodule F V × Submodule F V)) :=
    fun p hp p' hp' e => hI p hp p' hp' (e.le.trans (hS p' hp').2.2)
  have inj2 : Set.InjOn Prod.snd (S : Set (Submodule F V × Submodule F V)) :=
    fun p hp p' hp' e => hI p hp p' hp' ((hS p hp).2.2.trans e.le)
  have cT : T.card = S.card := card_image_of_injOn inj1
  have sub : T ⊆ L F V k := fun U hU => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hU
    exact mem_L.2 (hS p hp).1
  have m0 : (0 : ℝ) < S.card := by exact_mod_cast ne.card_pos
  have N0 : (0 : ℝ) < (L F V k).card := by
    have : T.Nonempty := ne.image _
    exact_mod_cast (this.mono sub).card_pos
  set m : ℝ := (S.card : ℝ) with hm
  set N : ℝ := ((L F V k).card : ℝ) with hN
  set g : Submodule F V → ℝ := fun U => (if U ∈ T then 1 else 0) - m / N with hg
  have ind : ∑ U ∈ L F V k, (if U ∈ T then (1 : ℝ) else 0) = m := by
    rw [sum_ite_mem, inter_eq_right.2 sub, sum_const, nsmul_eq_mul, mul_one, cT]
  have zero : ∑ U ∈ L F V k, g U = 0 := by
    rw [hg, sum_sub_distrib, ind, sum_const, nsmul_eq_mul, ← hN]
    field_simp
    ring
  have sq : ∑ U ∈ L F V k, g U ^ 2 ≤ m := by
    have e : ∀ U ∈ L F V k, g U ^ 2
        = (1 - 2 * (m / N)) * (if U ∈ T then (1 : ℝ) else 0) + (m / N) ^ 2 := fun U _ => by
      simp only [hg]
      split <;> ring
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ind, sum_const, nsmul_eq_mul, ← hN]
    have : (1 - 2 * (m / N)) * m + N * (m / N) ^ 2 = m - m ^ 2 / N := by
      field_simp
      ring
    rw [this]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) N0.le)
  have var := variance (F := F) (W := V) k (by rw [dimV]; omega) g zero
  rw [dimV] at var
  set μ : ℝ := m / N * qb F (k + 1) with hμ
  have at_ : ∀ p ∈ S, ∑ U ∈ (L F V k).filter (fun U => U ≤ p.2), g U = 1 - μ := fun p hp => by
    have one : ((L F V k).filter fun U => U ≤ p.2).filter (fun U => U ∈ T) = {p.1} := by
      ext U
      rw [mem_filter, mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨-, le⟩, hU⟩
        obtain ⟨p', hp', rfl⟩ := mem_image.1 hU
        rw [hI p' hp' p hp le]
      · rintro rfl
        exact ⟨⟨mem_L.2 (hS p hp).1, (hS p hp).2.2⟩, mem_image_of_mem _ hp⟩
    rw [hg, sum_sub_distrib, ← sum_filter, one, sum_const, card_singleton, one_smul, sum_const,
      card_under p.2 (hS p hp).2.1, nsmul_eq_mul, hμ, mul_comm]
  have low : m * (1 - μ) ^ 2
      ≤ ∑ Z ∈ L F V (k + 1), (∑ U ∈ (L F V k).filter (fun U => U ≤ Z), g U) ^ 2 := by
    have sub2 : S.image Prod.snd ⊆ L F V (k + 1) := fun Z hZ => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hZ
      exact mem_L.2 (hS p hp).2.1
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub2 fun _ _ _ => sq_nonneg _)
    rw [sum_image inj2, sum_congr rfl fun p hp => by rw [at_ p hp], sum_const, nsmul_eq_mul, hm]
  have key : (1 - μ) ^ 2 ≤ beta F (2 * k + 1) k := by
    have := (low.trans var).trans (mul_le_mul_of_nonneg_left sq b0)
    rw [mul_comm (beta F (2 * k + 1) k)] at this
    exact le_of_mul_le_mul_left this m0
  have : μ ≤ 1 + Real.sqrt (beta F (2 * k + 1) k) := by
    have h1 := Real.abs_le_sqrt key
    have h2 := neg_le_abs (1 - μ)
    linarith
  have e : m * qb F (k + 1) = μ * N := by
    rw [hμ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right this N0.le

theorem qbk (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    beta F (2 * k + 1) k = (Fintype.card F : ℝ) * (qb F k : ℝ) ^ 2 := by
  set x : ℝ := (Fintype.card F : ℝ) with hx
  have cast : ∀ m, (qb F m : ℝ) = ∑ i ∈ range m, x ^ i := fun m => by simp [qb, hx]
  have x1 : x - 1 ≠ 0 := by
    have : (1 : ℝ) < x := by rw [hx]; exact_mod_cast Fintype.one_lt_card (α := F)
    exact (sub_pos.2 this).ne'
  have geo : ∀ m, (qb F m : ℝ) * (x - 1) = x ^ m - 1 := fun m => by rw [cast, geom_sum_mul]
  have e1 : ∑ i ∈ range k, x ^ (2 * k + 1 - (i + 1)) = x ^ (k + 1) * qb F k := by
    rw [cast, mul_sum, ← sum_range_reflect (fun i => x ^ (k + 1) * x ^ i)]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [← pow_add]
    congr 1
    omega
  have e2 : ∑ i ∈ range k, x ^ (i + 1) = x * qb F k := by
    rw [cast, mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_succ, mul_comm]
  refine mul_right_cancel₀ x1 ?_
  have : beta F (2 * k + 1) k * (x - 1) = x ^ (k + 1) * qb F k - x * qb F k := by
    rw [beta, sum_mul, ← e1, ← e2, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_mul, geo, geo]
    ring
  rw [this]
  linear_combination (-(x * (qb F k : ℝ))) * geo k

end Matching

section Graph

variable {k : ℕ}

local notation "V" => (Fin (2 * k + 1) → F)
local notation "Mat" => Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) F

/-- The pairs `U ≤ K` with `dim U = k` and `dim K = k + 1`. -/
noncomputable def flags (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Finset (Submodule F (Fin (2 * k + 1) → F) × Submodule F (Fin (2 * k + 1) → F)) :=
  (L F _ k ×ˢ L F _ (k + 1)).filter fun p => p.1 ≤ p.2

theorem mem_flags {p : Submodule F V × Submodule F V} :
    p ∈ flags F k ↔ finrank F p.1 = k ∧ finrank F p.2 = k + 1 ∧ p.1 ≤ p.2 := by
  simp [flags, mem_L, and_assoc]

theorem card_flags : (flags F k).card = (L F V k).card * qb F (k + 1) := by
  rw [flags, card_filter, sum_product,
    show (L F V k).card * qb F (k + 1) = ∑ _U ∈ L F V k, qb F (k + 1) by
      rw [sum_const, smul_eq_mul]]
  refine sum_congr rfl fun U hU => ?_
  rw [← card_filter]
  have h := card_over (F := F) U
  rw [mem_L] at hU
  rw [hU, dimV] at h
  rw [h]
  congr 1
  omega

/-- A square-zero matrix of rank `k` with image `p.1` and kernel `p.2`, for each `g ∈ GL_k`. -/
theorem exists_family (hk : 1 ≤ k) : ∃ M : {p // p ∈ flags F k} → GL (Fin k) F → Mat,
    (∀ p p' g g', M p g * M p' g' = 0 ↔ p'.1.1 ≤ p.1.2) ∧
    (∀ p g, M p g ≠ 0) ∧ ∀ p p' g g', M p g = M p' g' → p = p' ∧ g = g' := by
  have hp : ∀ p : {p // p ∈ flags F k}, ∃ a : (V ⧸ p.1.2) ≃ₗ[F] (Fin k → F),
      ∃ b : (Fin k → F) ≃ₗ[F] p.1.1, True := fun p => by
    obtain ⟨h1, h2, -⟩ := mem_flags.1 p.2
    have e : finrank F (V ⧸ p.1.2) = k := by
      have := p.1.2.finrank_quotient_add_finrank
      rw [h2, dimV] at this
      omega
    exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [e, finrank_fin_fun]),
      LinearEquiv.ofFinrankEq _ _ (by rw [h1, finrank_fin_fun]), trivial⟩
  choose a b _ using hp
  have unit : ∀ g : GL (Fin k) F, Function.Bijective (g : Matrix (Fin k) (Fin k) F).mulVecLin :=
    fun g => ⟨mulVec_injective_iff_isUnit.2 g.isUnit, mulVec_surjective_iff_isUnit.2 g.isUnit⟩
  set f : {p // p ∈ flags F k} → GL (Fin k) F → (V →ₗ[F] V) := fun p g =>
    p.1.1.subtype ∘ₗ (b p).toLinearMap ∘ₗ (g : Matrix (Fin k) (Fin k) F).mulVecLin ∘ₗ
      (a p).toLinearMap ∘ₗ p.1.2.mkQ with hf
  have surj : ∀ p (g : GL (Fin k) F), Function.Surjective
      (fun x => (g : Matrix (Fin k) (Fin k) F).mulVecLin (a p (p.1.2.mkQ x))) := fun p g =>
    (unit g).2.comp ((a p).surjective.comp p.1.2.mkQ_surjective)
  have rng : ∀ p g, LinearMap.range (f p g) = p.1.1 := fun p g => by
    have : f p g = p.1.1.subtype ∘ₗ ((b p).toLinearMap ∘ₗ
        (g : Matrix (Fin k) (Fin k) F).mulVecLin ∘ₗ (a p).toLinearMap ∘ₗ p.1.2.mkQ) := rfl
    rw [this, LinearMap.range_comp, LinearMap.range_eq_top.2, Submodule.map_subtype_top]
    exact (b p).surjective.comp (surj p g)
  have ker : ∀ p g, LinearMap.ker (f p g) = p.1.2 := fun p g => by
    ext x
    have : f p g x = 0 ↔ p.1.2.mkQ x = 0 := by
      simp only [hf, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
        ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff]
      rw [← (a p).map_eq_zero_iff]
      exact map_eq_zero_iff _ (unit g).1
    rw [LinearMap.mem_ker, this, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun p g => LinearMap.toMatrix' (f p g), fun p p' g g' => ?_, fun p g h => ?_,
    fun p p' g g' h => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.map_eq_zero_iff, ← LinearMap.range_le_ker_iff,
      rng, ker]
  · rw [LinearEquiv.map_eq_zero_iff] at h
    have e := rng p g
    rw [h, LinearMap.range_zero] at e
    have := (mem_flags.1 p.2).1
    rw [← e, finrank_bot] at this
    omega
  · have h' : f p g = f p' g' := LinearMap.toMatrix'.injective h
    have e : p = p' := Subtype.ext (Prod.ext (by rw [← rng p g, h', rng])
      (by rw [← ker p g, h', ker]))
    subst e
    refine ⟨rfl, Units.ext (Matrix.toLin'.injective ?_)⟩
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := ((a p).surjective.comp p.1.2.mkQ_surjective) y
    have := LinearMap.congr_fun h' x
    exact (b p).injective (Subtype.val_injective this)

/-- Every proper colouring of the zero-divisor graph of `M_{2k+1}(F_q)` uses at least
`[k+1]^2 |GL_k(F_q)| / (1 + sqrt beta)` colours. -/
theorem le_of_colorable (hk : 1 ≤ k) {c : ℕ} (h : (zdg Mat).Colorable c) :
    (qb F (k + 1) : ℝ) ^ 2 * Nat.card (GL (Fin k) F)
      ≤ c * (1 + Real.sqrt (beta F (2 * k + 1) k)) := by
  obtain ⟨col⟩ := h
  obtain ⟨M, mul, ne, inj⟩ := exists_family (F := F) (k := k) hk
  have le : ∀ p : {p // p ∈ flags F k}, p.1.1 ≤ p.1.2 := fun p => (mem_flags.1 p.2).2.2
  have vert : ∀ p g, IsVertex (M p g) := fun p g =>
    ⟨ne p g, M p g, ne p g, Or.inl ((mul p p g g).2 (le p))⟩
  set κ : {p // p ∈ flags F k} × GL (Fin k) F → Fin c := fun x => col ⟨M x.1 x.2, vert _ _⟩
    with hκ
  have edge : ∀ x y, κ x = κ y → M x.1 x.2 * M y.1 y.2 = 0 → x = y := fun x y e z => by
    by_contra n
    have adj : (zdg Mat).Adj ⟨M x.1 x.2, vert _ _⟩ ⟨M y.1 y.2, vert _ _⟩ := by
      refine ⟨fun w => n ?_, Or.inl z⟩
      have := inj _ _ _ _ (congrArg Subtype.val w)
      exact Prod.ext this.1 this.2
    exact col.valid adj e
  set d : ℝ := (qb F (k + 1) : ℝ) with hd
  set N : ℝ := ((L F V k).card : ℝ) with hN
  set s := 1 + Real.sqrt (beta F (2 * k + 1) k) with hs
  have cls : ∀ i, ((univ.filter fun x => κ x = i).card : ℝ) * d ≤ s * N := fun i => by
    set A := univ.filter fun x => κ x = i with hA
    have col_eq : ∀ x ∈ A, ∀ y ∈ A, κ x = κ y := fun x hx y hy =>
      (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
    have i1 : Set.InjOn (fun x : {p // p ∈ flags F k} × GL (Fin k) F => x.1.1) A :=
      fun x hx y hy e => by
        have e' : x.1 = y.1 := Subtype.ext e
        exact edge x y (col_eq x hx y hy) ((mul _ _ _ _).2 (e' ▸ le y.1))
    rw [← card_image_of_injOn i1]
    refine matching _ (fun p hp => ?_) fun p hp p' hp' z => ?_
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hp
      exact mem_flags.1 x.1.2
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hp'
      have := edge y x (col_eq y hy x hx) ((mul _ _ _ _).2 z)
      rw [this]
  have total : ((flags F k).card : ℝ) * Nat.card (GL (Fin k) F)
      = ∑ i, ((univ.filter fun x => κ x = i).card : ℝ) := by
    have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := κ) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_prod, Fintype.card_coe, ← Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have N0 : 0 < N := by
    have inc : k ≤ 2 * k + 1 := by omega
    have li := (Pi.basisFun F (Fin (2 * k + 1))).linearIndependent.comp _
      (Fin.castLE_injective inc)
    have : (L F V k).Nonempty :=
      ⟨_, mem_L.2 ((finrank_span_eq_card li).trans (Fintype.card_fin k))⟩
    rw [hN]
    exact_mod_cast this.card_pos
  have sum := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin c))) => cls i
  rw [← sum_mul, ← total, card_flags, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, ← hN, ← hd] at sum
  refine le_of_mul_le_mul_right ?_ N0
  calc d ^ 2 * (Nat.card (GL (Fin k) F) : ℝ) * N
      = N * d * (Nat.card (GL (Fin k) F) : ℝ) * d := by ring
    _ ≤ (c : ℝ) * (s * N) := sum
    _ = (c : ℝ) * s * N := by ring

/-- The lower bound for the chromatic number of the zero-divisor graph of `M_{2k+1}(F_q)`. -/
theorem le_chromaticNumber (hk : 1 ≤ k) : ∃ c : ℕ, (zdg Mat).chromaticNumber = c ∧
    (qb F (k + 1) : ℝ) ^ 2 * Nat.card (GL (Fin k) F)
      ≤ c * (1 + Real.sqrt (Fintype.card F) * qb F k) := by
  have : Fintype {x : Mat // IsVertex x} := Fintype.ofFinite _
  have col := (zdg Mat).colorable_of_fintype
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℕ∞) = (zdg Mat).chromaticNumber :=
    ENat.ne_top_iff_exists.1 (SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, col⟩)
  refine ⟨c, hc.symm, ?_⟩
  have h := le_of_colorable hk (SimpleGraph.chromaticNumber_le_iff_colorable.1 hc.symm.le)
  rwa [qbk, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at h

end Graph

end ZdgMnOdd
