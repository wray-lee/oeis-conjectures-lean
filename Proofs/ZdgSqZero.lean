import Proofs.ZdgMnClique
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The clique number of `Γ(M_n(R))` for a local ring with square-zero maximal ideal

Let `R` be a finite commutative local ring whose maximal ideal `m` is nonzero with `m ^ 2 = 0`,
let `q` be the order of the residue field and `μ` the order of `m`. For `n ≥ 2` the clique number
of the zero-divisor graph of `M_n(R)` is `O(μ ^ (n ^ 2))`, and it equals `μ ^ (n ^ 2) - 1` as soon
as `q` is large in terms of `n`.

Members of a clique with all entries in `m` are counted directly. The others are grouped by their
reduction modulo `m`. A reduction whose square is not zero has one lift. The lifts of a square-zero
reduction of rank `r` form a tournament, which forces all but a bounded number of them into a
coset of size `μ ^ ((n - r) ^ 2)`, and there are few square-zero matrices of rank `r`.
-/

namespace ZdgSqZero

open Matrix Finset Module ZdgPIR ZdgMnOdd ZdgMnClique IsLocalRing
open scoped Classical

/-- A finite set in which any two elements satisfy `a t = e t' ∨ a t' = e t` is, up to four
elements, contained in one class `a = e = c`. -/
theorem card_le_of_tournament {α X : Type*} (T : Finset α) (a e : α → X)
    (h : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → a t = e u ∨ a u = e t) (K : ℕ)
    (hK : ∀ c, (T.filter fun t => a t = c ∧ e t = c).card ≤ K) : T.card ≤ K + 4 := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨t0, ht0⟩
  · simp
  by_cases hc : ∃ u ∈ T, a u = e u
  · obtain ⟨u, hu, hue⟩ := hc
    set c := a u with hcu
    have cover : T ⊆ (T.filter fun t => a t = c ∧ e t = c) ∪ (T.filter fun t => a t = c ∧ e t ≠ c)
        ∪ (T.filter fun t => e t = c ∧ a t ≠ c) := fun t ht => by
      have : a t = c ∨ e t = c := by
        by_cases tu : t = u
        · exact Or.inl (by rw [tu])
        rcases h t ht u hu tu with h1 | h1
        · exact Or.inl (h1.trans hue.symm)
        · exact Or.inr h1.symm
      simp only [mem_union, mem_filter, ht, true_and]
      tauto
    have one : (T.filter fun t => a t = c ∧ e t ≠ c).card ≤ 1 :=
      card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        by_contra ne
        rcases h x hx.1 y hy.1 ne with h1 | h1
        · exact hy.2.2 (h1.symm.trans hx.2.1)
        · exact hx.2.2 (h1.symm.trans hy.2.1)
    have two : (T.filter fun t => e t = c ∧ a t ≠ c).card ≤ 1 :=
      card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        by_contra ne
        rcases h x hx.1 y hy.1 ne with h1 | h1
        · exact hx.2.2 (h1.trans hy.2.1)
        · exact hy.2.2 (h1.trans hx.2.1)
    have := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have := hK c
    omega
  · push Not at hc
    have cover : T ⊆ {t0} ∪ (T.filter fun t => a t = e t0) ∪ (T.filter fun t => e t = a t0) :=
      fun t ht => by
        by_cases tu : t = t0
        · simp [tu]
        simp only [mem_union, mem_filter, ht, true_and, mem_singleton]
        rcases h t ht t0 ht0 tu with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1.symm
    have one : (T.filter fun t => a t = e t0).card ≤ 1 :=
      card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        by_contra ne
        rcases h x hx.1 y hy.1 ne with h1 | h1
        · exact hc y hy.1 (hy.2.trans (hx.2.symm.trans h1))
        · exact hc x hx.1 (hx.2.trans (hy.2.symm.trans h1))
    have two : (T.filter fun t => e t = a t0).card ≤ 1 :=
      card_le_one.2 fun x hx y hy => by
        rw [mem_filter] at hx hy
        by_contra ne
        rcases h x hx.1 y hy.1 ne with h1 | h1
        · exact hc x hx.1 (h1.trans (hy.2.trans hx.2.symm))
        · exact hc y hy.1 (h1.trans (hx.2.trans hy.2.symm))
    have := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_singleton] at this
    omega

section Field

variable {F : Type*} [Field F] [Fintype F] {n r : ℕ}

local notation "q" => Fintype.card F

theorem card_maps (W U : Type*) [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
    [Finite W] [Finite U] [Fintype (W →ₗ[F] U)] :
    Fintype.card (W →ₗ[F] U) = q ^ (finrank F W * finrank F U) := by
  rw [Module.card_eq_pow_finrank (K := F), finrank_linearMap]

/-- At most `2 ^ r q ^ (r (2 n - r))` matrices have rank `r`. -/
theorem card_rank (S : Finset (Matrix (Fin n) (Fin n) F)) (hS : ∀ x ∈ S, x.rank = r) :
    S.card ≤ 2 ^ r * q ^ (r * (n - r)) * q ^ (n * r) := by
  have cover : S ⊆ (L F (Fin n → F) r).biUnion fun U =>
      S.filter fun x => LinearMap.range x.mulVecLin = U := fun x hx => by
    rw [mem_biUnion]
    exact ⟨_, mem_L.2 (hS x hx), mem_filter.2 ⟨hx, rfl⟩⟩
  have fib : ∀ U ∈ L F (Fin n → F) r,
      (S.filter fun x => LinearMap.range x.mulVecLin = U).card ≤ q ^ (n * r) := fun U hU => by
    have : Finite ((Fin n → F) →ₗ[F] U) := Finite.of_injective _ DFunLike.coe_injective
    have : Fintype ((Fin n → F) →ₗ[F] U) := Fintype.ofFinite _
    have key : (S.filter fun x => LinearMap.range x.mulVecLin = U).card
        ≤ Fintype.card ((Fin n → F) →ₗ[F] U) := by
      refine card_le_card_of_injOn (fun x => if h : ∀ v, x.mulVecLin v ∈ U
        then x.mulVecLin.codRestrict U h else 0) (fun _ _ => mem_univ _) fun x hx y hy e => ?_
      rw [mem_coe, mem_filter] at hx hy
      have hx' : ∀ v, x.mulVecLin v ∈ U := fun v => hx.2 ▸ LinearMap.mem_range_self _ v
      have hy' : ∀ v, y.mulVecLin v ∈ U := fun v => hy.2 ▸ LinearMap.mem_range_self _ v
      simp only [dif_pos hx', dif_pos hy'] at e
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      exact congrArg Subtype.val (LinearMap.congr_fun e v)
    rwa [card_maps, finrank_fin_fun, mem_L.1 hU] at key
  have hL := card_L_le (F := F) (Fin n → F) r
  rw [finrank_fin_fun] at hL
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  exact (sum_le_card_nsmul _ _ _ fib).trans (Nat.mul_le_mul_right _ hL)

/-- At most `2 ^ r q ^ (2 r (n - r))` square-zero matrices have rank `r`. -/
theorem card_rank_sq (S : Finset (Matrix (Fin n) (Fin n) F))
    (hS : ∀ x ∈ S, x.rank = r ∧ x * x = 0) :
    S.card ≤ 2 ^ r * q ^ (r * (n - r)) * q ^ ((n - r) * r) := by
  have cover : S ⊆ (L F (Fin n → F) r).biUnion fun U =>
      S.filter fun x => LinearMap.range x.mulVecLin = U := fun x hx => by
    rw [mem_biUnion]
    exact ⟨_, mem_L.2 (hS x hx).1, mem_filter.2 ⟨hx, rfl⟩⟩
  have fib : ∀ U ∈ L F (Fin n → F) r,
      (S.filter fun x => LinearMap.range x.mulVecLin = U).card ≤ q ^ ((n - r) * r) := fun U hU => by
    have : Finite (((Fin n → F) ⧸ U) →ₗ[F] U) := Finite.of_injective _ DFunLike.coe_injective
    have : Fintype (((Fin n → F) ⧸ U) →ₗ[F] U) := Fintype.ofFinite _
    have key : (S.filter fun x => LinearMap.range x.mulVecLin = U).card
        ≤ Fintype.card (((Fin n → F) ⧸ U) →ₗ[F] U) := by
      have good : ∀ x ∈ S, LinearMap.range x.mulVecLin = U →
          (∀ v, x.mulVecLin v ∈ U) ∧ U ≤ LinearMap.ker x.mulVecLin := fun x hx e => by
        refine ⟨fun v => e ▸ LinearMap.mem_range_self _ v, ?_⟩
        rw [← e, LinearMap.range_le_ker_iff, ← mulVecLin_mul, (hS x hx).2, mulVecLin_zero]
      refine card_le_card_of_injOn (fun x => if h : (∀ v, x.mulVecLin v ∈ U)
          ∧ U ≤ LinearMap.ker x.mulVecLin
        then U.liftQ (x.mulVecLin.codRestrict U h.1) (by rw [LinearMap.ker_codRestrict]; exact h.2)
        else 0) (fun _ _ => mem_univ _) fun x hx y hy e => ?_
      rw [mem_coe, mem_filter] at hx hy
      simp only [dif_pos (good x hx.1 hx.2), dif_pos (good y hy.1 hy.2)] at e
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      exact congrArg Subtype.val (LinearMap.congr_fun e (Submodule.Quotient.mk v))
    have dim := U.finrank_quotient_add_finrank
    rw [finrank_fin_fun, mem_L.1 hU] at dim
    rwa [card_maps, mem_L.1 hU, show finrank F ((Fin n → F) ⧸ U) = n - r by omega] at key
  have hL := card_L_le (F := F) (Fin n → F) r
  rw [finrank_fin_fun] at hL
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  exact (sum_le_card_nsmul _ _ _ fib).trans (Nat.mul_le_mul_right _ hL)

end Field

section Ring

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [IsLocalRing R]

noncomputable instance : Fintype (ResidueField R) :=
  have := Finite.of_surjective (residue R) residue_surjective
  Fintype.ofFinite _

variable (R) in
/-- The maximal ideal as a finite set. -/
noncomputable def M0 : Finset R := univ.filter fun a => a ∈ maximalIdeal R

variable {n r : ℕ}

local notation "F" => ResidueField R
local notation "q" => Fintype.card (ResidueField R)
local notation "μ" => Finset.card (M0 R)
local notation "Mat" => Matrix (Fin n) (Fin n) R

theorem mem_M0 {a : R} : a ∈ M0 R ↔ residue R a = 0 := by
  rw [M0, mem_filter, residue_eq_zero_iff]
  simp

theorem q_le_mu (hne : ∃ a ∈ maximalIdeal R, a ≠ 0) : q ≤ μ := by
  obtain ⟨a, ha, a0⟩ := hne
  choose lift hl using (residue_surjective (R := R))
  rw [← card_univ]
  refine card_le_card_of_injOn (fun x => lift x * a) (fun x _ => ?_) fun x _ y _ e => ?_
  · exact mem_M0.2 (by rw [map_mul, (residue_eq_zero_iff a).2 ha, mul_zero])
  · by_contra ne
    have u : IsUnit (lift x - lift y) := by
      rw [← residue_ne_zero_iff_isUnit, map_sub, hl, hl]
      exact sub_ne_zero.2 ne
    exact a0 (u.mul_right_eq_zero.1 (by rw [sub_mul]; exact sub_eq_zero.2 e))

/-- The number of functions on `α × β` with values in the maximal ideal. -/
theorem card_entries {α β : Type*} [Fintype α] [Fintype β] (S : Finset (Matrix α β R))
    {γ δ : Type*} [Fintype γ] [Fintype δ] (f : γ → α) (g : δ → β)
    (hm : ∀ x ∈ S, ∀ i j, x (f i) (g j) ∈ M0 R)
    (inj : ∀ x ∈ S, ∀ y ∈ S, (∀ i j, x (f i) (g j) = y (f i) (g j)) → x = y) :
    S.card ≤ μ ^ (Fintype.card γ * Fintype.card δ) := by
  have key : S.card ≤ (Fintype.piFinset fun _ : γ => Fintype.piFinset fun _ : δ => M0 R).card := by
    refine card_le_card_of_injOn (fun x i j => x (f i) (g j)) (fun x hx => ?_) fun x hx y hy e => ?_
    · exact Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => hm x hx i j
    · exact inj x hx y hy fun i j => congrFun (congrFun e i) j
  simpa [Fintype.card_piFinset, ← pow_mul, mul_comm] using key

/-- A matrix with a left inverse has an invertible maximal minor. -/
theorem exists_minor (A : Matrix (Fin n) (Fin r) R) (A' : Matrix (Fin r) (Fin n) R)
    (h : A' * A = 1) : ∃ f : Fin r → Fin n, Function.Injective f ∧ IsUnit (A.submatrix f id) := by
  set B := A.map (residue R) with hB
  have hBB : A'.map (residue R) * B = 1 := by
    rw [hB, ← Matrix.map_mul, h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have top : Submodule.span F (Set.range B.row) = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    have e : v = ∑ k, (v ᵥ* A'.map (residue R)) k • B.row k := by
      have : (v ᵥ* A'.map (residue R)) ᵥ* B = v := by rw [vecMul_vecMul, hBB, vecMul_one]
      conv_lhs => rw [← this]
      exact vecMul_eq_sum _ _
    rw [e]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨b, sub, sp, li⟩ := exists_linearIndependent F (Set.range B.row)
  have : Fintype b := ((Set.finite_range B.row).subset sub).fintype
  have bas : Basis b F (Fin r → F) := Basis.mk li (by rw [Subtype.range_coe, sp, top])
  have cb : Fintype.card b = r := by
    rw [← finrank_eq_card_basis bas, finrank_fin_fun]
  let e : Fin r ≃ b := (Fintype.equivFinOfCardEq cb).symm
  choose f hf using fun i : Fin r => sub (e i).2
  refine ⟨f, fun i j ij => e.injective (Subtype.ext (by rw [← hf i, ← hf j, ij])), ?_⟩
  have rows : LinearIndependent F (B.submatrix f id).row := by
    have : (B.submatrix f id).row = fun i => (e i : Fin r → F) := funext fun i => hf i
    rw [this]
    exact li.comp _ e.injective
  have u := Matrix.linearIndependent_rows_iff_isUnit.1 rows
  rw [isUnit_iff_isUnit_det] at u ⊢
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
  exact u.ne_zero

/-- Square-zero matrices over the residue field lift with their factorisation. -/
theorem exists_lift (E : Matrix (Fin n) (Fin n) F) (hE : E * E = 0) (hr : E.rank = r) :
    ∃ (A B' : Matrix (Fin n) (Fin r) R) (B A' : Matrix (Fin r) (Fin n) R),
      A' * A = 1 ∧ B * B' = 1 ∧ B * A = 0 ∧ (A * B).map (residue R) = E := by
  set U := LinearMap.range E.mulVecLin with hU
  have dim : finrank F U = r := hr
  let b : Basis (Fin r) F U := finBasisOfFinrankEq F U dim
  let a : (Fin r → F) →ₗ[F] (Fin n → F) := U.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let c : (Fin n → F) →ₗ[F] (Fin r → F) := b.equivFun.toLinearMap ∘ₗ E.mulVecLin.rangeRestrict
  have ac : a ∘ₗ c = E.mulVecLin := LinearMap.ext fun v => by
    simp [a, c, -Basis.equivFun_apply, -Basis.equivFun_symm_apply]
  have ca : c ∘ₗ a = 0 := LinearMap.ext fun v => by
    have z : E.mulVecLin.rangeRestrict (a v) = 0 := by
      refine Subtype.ext ?_
      obtain ⟨w, hw⟩ := (b.equivFun.symm v).2
      have : a v = E.mulVecLin w := hw.symm
      rw [LinearMap.codRestrict_apply, this, ← LinearMap.comp_apply, ← mulVecLin_mul, hE,
        mulVecLin_zero]
      rfl
    simp only [LinearMap.comp_apply, c, z, map_zero, LinearMap.zero_apply]
  have ainj : LinearMap.ker a = ⊥ := LinearMap.ker_eq_bot.2
    (U.injective_subtype.comp b.equivFun.symm.injective)
  have csurj : LinearMap.range c = ⊤ := LinearMap.range_eq_top.2
    (b.equivFun.surjective.comp E.mulVecLin.surjective_rangeRestrict)
  obtain ⟨a', ha'⟩ := a.exists_leftInverse_of_injective ainj
  obtain ⟨c', hc'⟩ := c.exists_rightInverse_of_surjective csurj
  set Ab := LinearMap.toMatrix' a with hAb
  set Bb := LinearMap.toMatrix' c with hBb
  set Ab' := LinearMap.toMatrix' a' with hAb'
  set Bb' := LinearMap.toMatrix' c' with hBb'
  have h1 : Ab' * Ab = 1 := by
    rw [hAb', hAb, ← LinearMap.toMatrix'_comp, ha', LinearMap.toMatrix'_id]
  have h2 : Bb * Bb' = 1 := by
    rw [hBb, hBb', ← LinearMap.toMatrix'_comp, hc', LinearMap.toMatrix'_id]
  have h3 : Bb * Ab = 0 := by
    rw [hBb, hAb, ← LinearMap.toMatrix'_comp, ca, map_zero]
  have h4 : Ab * Bb = E := by
    rw [hAb, hBb, ← LinearMap.toMatrix'_comp, ac, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  choose lift hl using (residue_surjective (R := R))
  have res : ∀ {α β : Type} (M : Matrix α β F), (M.map lift).map (residue R) = M := fun M =>
    Matrix.ext fun i j => hl _
  have one : ∀ k : ℕ, (1 : Matrix (Fin k) (Fin k) R).map (residue R) = 1 := fun k =>
    Matrix.map_one _ (map_zero _) (map_one _)
  have unit : ∀ N : Matrix (Fin r) (Fin r) R, N.map (residue R) = 1 → IsUnit N.det := fun N hN => by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
    change (N.map (residue R)).det ≠ 0
    rw [hN, det_one]
    exact one_ne_zero
  set A := Ab.map lift with hA
  set N := Ab'.map lift * A with hN
  have Nres : N.map (residue R) = 1 := by rw [hN, Matrix.map_mul, hA, res, res, h1]
  set A' := N⁻¹ * Ab'.map lift with hA'
  have AA : A' * A = 1 := by rw [hA', Matrix.mul_assoc, ← hN, nonsing_inv_mul _ (unit N Nres)]
  have Ninv : N⁻¹.map (residue R) = 1 := by
    have := congrArg (fun M => M.map (residue R)) (mul_nonsing_inv _ (unit N Nres))
    simpa only [Matrix.map_mul, Nres, Matrix.one_mul, one] using this
  have A'res : A'.map (residue R) = Ab' := by rw [hA', Matrix.map_mul, Ninv, res, Matrix.one_mul]
  set B := Bb.map lift * (1 - A * A') with hB
  have BA : B * A = 0 := by
    rw [hB, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, AA, Matrix.mul_one,
      sub_self, Matrix.mul_zero]
  have Bres : B.map (residue R) = Bb := by
    have e : (1 - A * A').map (residue R) = 1 - Ab * Ab' := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul,
        hA, res, A'res]
    rw [hB, Matrix.map_mul, e, res, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h3,
      Matrix.zero_mul, sub_zero]
  set P := B * Bb'.map lift with hP
  have Pres : P.map (residue R) = 1 := by rw [hP, Matrix.map_mul, Bres, res, h2]
  refine ⟨A, Bb'.map lift * P⁻¹, B, A', AA, ?_, BA, ?_⟩
  · rw [← Matrix.mul_assoc, ← hP, mul_nonsing_inv _ (unit P Pres)]
  · rw [Matrix.map_mul, Bres, hA, res, h4]

/-- Matrices over the maximal ideal annihilated by `A` on the right and `B` on the left. -/
theorem card_annihilated (A B' : Matrix (Fin n) (Fin r) R) (B A' : Matrix (Fin r) (Fin n) R)
    (hA : A' * A = 1) (hB : B * B' = 1) (S : Finset Mat)
    (hS : ∀ x ∈ S, ∀ y ∈ S, (∀ i j, x i j - y i j ∈ M0 R) ∧ (x - y) * A = 0 ∧ B * (x - y) = 0)
    (hm : ∀ x ∈ S, ∀ i j, x i j ∈ M0 R) : S.card ≤ μ ^ ((n - r) * (n - r)) := by
  obtain ⟨f, finj, fu⟩ := exists_minor A A' hA
  obtain ⟨g, ginj, gu⟩ := exists_minor Bᵀ B'ᵀ (by rw [← transpose_mul, hB, transpose_one])
  have card : ∀ h : Fin r → Fin n, Function.Injective h →
      Fintype.card {i // i ∉ Set.range h} = n - r := fun h hi => by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective hi, Fintype.card_fin,
      Fintype.card_fin]
  have key := card_entries S (γ := {i // i ∉ Set.range g}) (δ := {i // i ∉ Set.range f})
    Subtype.val Subtype.val (fun x hx i j => hm x hx _ _) fun x hx y hy e => ?_
  · rwa [card g ginj, card f finj] at key
  set d := x - y with hd
  obtain ⟨-, dA, Bd⟩ := hS x hx y hy
  rw [← hd] at dA Bd
  have split : ∀ (h : Fin r → Fin n), Function.Injective h → ∀ v : Fin n → R,
      (∀ i, i ∉ Set.range h → v i = 0) → ∑ i, v i = ∑ k, v (h k) := fun h hi v z => by
    refine (Fintype.sum_of_injective h hi _ v z fun _ => rfl).symm
  have rows : ∀ k, k ∉ Set.range g → ∀ j, d k j = 0 := fun k hk => by
    have van : ∀ i, i ∉ Set.range f → d k i = 0 := fun i hi =>
      sub_eq_zero.2 (e ⟨k, hk⟩ ⟨i, hi⟩)
    have : (fun a => d k (f a)) ᵥ* A.submatrix f id = 0 := funext fun l => by
      have := congrFun (congrFun dA k) l
      rw [Matrix.mul_apply, split f finj _ fun i hi => by rw [van i hi, zero_mul]] at this
      exact this
    have z : (fun a => d k (f a)) = 0 :=
      vecMul_injective_of_isUnit fu (by beta_reduce; rw [this, zero_vecMul])
    intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hj
      exact congrFun z a
    · exact van j hj
  have all : ∀ k j, d k j = 0 := fun k j => by
    have : (fun a => d (g a) j) ᵥ* Bᵀ.submatrix g id = 0 := funext fun l => by
      have := congrFun (congrFun Bd l) j
      rw [Matrix.mul_apply, split g ginj _ fun i hi => by rw [rows i hi, mul_zero]] at this
      simpa [vecMul, dotProduct, mul_comm] using this
    have z : (fun a => d (g a) j) = 0 :=
      vecMul_injective_of_isUnit gu (by beta_reduce; rw [this, zero_vecMul])
    by_cases hk : k ∈ Set.range g
    · obtain ⟨a, rfl⟩ := hk
      exact congrFun z a
    · exact rows k hk j
  exact Matrix.ext fun i j => sub_eq_zero.1 (all i j)

/-- A finite clique: distinct members annihilate each other on one side. -/
def IsCl (T : Finset Mat) : Prop := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x * y = 0 ∨ y * x = 0

/-- The reduction of a matrix modulo the maximal ideal. -/
noncomputable def res (x : Mat) : Matrix (Fin n) (Fin n) F := x.map (residue R)

theorem res_mul (x y : Mat) : res (x * y) = res x * res y := Matrix.map_mul

theorem res_zero : res (0 : Mat) = 0 := Matrix.map_zero _ (map_zero _)

theorem res_eq_zero {x : Mat} : res x = 0 ↔ ∀ i j, x i j ∈ M0 R := by
  simp only [res, ← Matrix.ext_iff, map_apply, Matrix.zero_apply, mem_M0]

theorem mul_of_mem (hm : ∀ a ∈ maximalIdeal R, ∀ b ∈ maximalIdeal R, a * b = 0) {x y : Mat}
    (hx : res x = 0) (hy : res y = 0) : x * y = 0 :=
  Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine sum_eq_zero fun k _ => hm _ ?_ _ ?_
    · exact (residue_eq_zero_iff _).1 (mem_M0.1 (res_eq_zero.1 hx i k))
    · exact (residue_eq_zero_iff _).1 (mem_M0.1 (res_eq_zero.1 hy k j))

/-- A clique of lifts of one square-zero matrix of rank `r`. -/
theorem card_fibre (hm : ∀ a ∈ maximalIdeal R, ∀ b ∈ maximalIdeal R, a * b = 0)
    (E : Matrix (Fin n) (Fin n) F) (hE : E * E = 0) (hr : E.rank = r)
    (T : Finset Mat) (hT : IsCl T) (hres : ∀ y ∈ T, res y = E) :
    T.card ≤ μ ^ ((n - r) * (n - r)) + 6 := by
  obtain ⟨A, B', B, A', AA, BB, BA, hAB⟩ := exists_lift E hE hr
  set Et := A * B with hEt
  have EE : Et * Et = 0 := by
    rw [hEt, Matrix.mul_assoc, ← Matrix.mul_assoc B, BA, Matrix.zero_mul, Matrix.mul_zero]
  have wres : ∀ y ∈ T, res (y - Et) = 0 := fun y hy => by
    have : res (y - Et) = res y - res Et := Matrix.map_sub _ (map_sub _) _ _
    rw [this, hres y hy]
    exact sub_eq_zero.2 hAB.symm
  have arc : ∀ y ∈ T, ∀ z ∈ T, y * z = 0 → Et * (z - Et) + (y - Et) * Et = 0 := by
    intro y hy z hz h
    have e : y * z = Et * Et + (Et * (z - Et) + (y - Et) * Et) + (y - Et) * (z - Et) := by
      noncomm_ring
    rw [h, EE, mul_of_mem hm (wres y hy) (wres z hz), zero_add, add_zero] at e
    exact e.symm
  set a : Mat → Matrix (Fin r) (Fin r) R := fun y => A' * (y - Et) * A with ha
  set e : Mat → Matrix (Fin r) (Fin r) R := fun y => -(B * (y - Et) * B') with he
  have out : ∀ y ∈ T, ∀ z ∈ T, y * z = 0 → a y = e z ∧ (y - Et) * A = A * a y := by
    intro y hy z hz h
    have k := congrArg (fun M => M * B') (arc y hy z hz h)
    simp only [Matrix.add_mul, Matrix.zero_mul] at k
    have k1 : Et * (z - Et) * B' = -(A * e z) := by
      simp only [he, hEt, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have k2 : (y - Et) * Et * B' = (y - Et) * A := by
      rw [hEt, Matrix.mul_assoc, Matrix.mul_assoc, BB, Matrix.mul_one]
    rw [k1, k2, neg_add_eq_zero] at k
    have ae : a y = e z := by
      rw [ha]
      change A' * (y - Et) * A = e z
      rw [Matrix.mul_assoc, ← k, ← Matrix.mul_assoc, AA, Matrix.one_mul]
    exact ⟨ae, by rw [ae, k]⟩
  have inn : ∀ y ∈ T, ∀ z ∈ T, z * y = 0 → B * (y - Et) = -(e y * B) := by
    intro y hy z hz h
    have k := congrArg (fun M => A' * M) (arc z hz y hy h)
    simp only [Matrix.mul_add, Matrix.mul_zero] at k
    have k1 : A' * (Et * (y - Et)) = B * (y - Et) := by
      rw [hEt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, AA, Matrix.one_mul]
    have k2 : A' * ((z - Et) * Et) = a z * B := by
      simp only [ha, hEt, Matrix.mul_assoc]
    rw [k1, k2, add_eq_zero_iff_eq_neg] at k
    have ey : e y = a z := by
      change -(B * (y - Et) * B') = a z
      rw [k, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, BB, Matrix.mul_one]
    rw [ey, k]
  set S := T.filter fun y => ∀ z ∈ T, z ≠ y → y * z ≠ 0 with hS
  set K := T.filter fun y => ∀ z ∈ T, z ≠ y → z * y ≠ 0 with hK
  have S1 : S.card ≤ 1 := card_le_one.2 fun x hx y hy => by
    rw [mem_filter] at hx hy
    by_contra ne
    rcases hT x hx.1 y hy.1 ne with h | h
    · exact hx.2 y hy.1 (Ne.symm ne) h
    · exact hy.2 x hx.1 ne h
  have K1 : K.card ≤ 1 := card_le_one.2 fun x hx y hy => by
    rw [mem_filter] at hx hy
    by_contra ne
    rcases hT x hx.1 y hy.1 ne with h | h
    · exact hy.2 x hx.1 ne h
    · exact hx.2 y hy.1 (Ne.symm ne) h
  set U := T \ (S ∪ K) with hU
  have mem : ∀ y ∈ U, y ∈ T ∧ (y - Et) * A = A * a y ∧ B * (y - Et) = -(e y * B) := by
    intro y hy
    rw [hU, mem_sdiff, mem_union, not_or] at hy
    obtain ⟨yT, nS, nK⟩ := hy
    obtain ⟨z, hz, -, yz⟩ : ∃ z ∈ T, z ≠ y ∧ y * z = 0 := by
      by_contra h
      exact nS (mem_filter.2 ⟨yT, fun z hz ne h0 => h ⟨z, hz, ne, h0⟩⟩)
    obtain ⟨u, hu, -, uy⟩ : ∃ u ∈ T, u ≠ y ∧ u * y = 0 := by
      by_contra h
      exact nK (mem_filter.2 ⟨yT, fun u hu ne h0 => h ⟨u, hu, ne, h0⟩⟩)
    exact ⟨yT, (out y yT z hz yz).2, inn y yT u hu uy⟩
  have UU : U.card ≤ μ ^ ((n - r) * (n - r)) + 4 := by
    refine card_le_of_tournament U a e (fun x hx y hy ne => ?_) _ fun c => ?_
    · rcases hT x (mem x hx).1 y (mem y hy).1 ne with h | h
      · exact Or.inl (out x (mem x hx).1 y (mem y hy).1 h).1
      · exact Or.inr (out y (mem y hy).1 x (mem x hx).1 h).1
    set C := U.filter fun y => a y = c ∧ e y = c with hC
    have inj : Function.Injective fun y : Mat => y - Et := sub_left_injective
    suffices C.card ≤ μ ^ ((n - r) * (n - r)) by convert this
    rw [← card_image_of_injective C inj]
    refine card_annihilated A B' B A' AA BB _ (fun x hx y hy => ?_) fun x hx => ?_
    · obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hx
      obtain ⟨y0, hy0, rfl⟩ := mem_image.1 hy
      rw [hC, mem_filter] at hx0 hy0
      obtain ⟨xT, xA, xB⟩ := mem x0 hx0.1
      obtain ⟨yT, yA, yB⟩ := mem y0 hy0.1
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [mem_M0, map_sub, mem_M0.1 (res_eq_zero.1 (wres x0 xT) i j),
          mem_M0.1 (res_eq_zero.1 (wres y0 yT) i j), sub_zero]
      · rw [Matrix.sub_mul, xA, yA, hx0.2.1, hy0.2.1, sub_self]
      · rw [Matrix.mul_sub, xB, yB, hx0.2.2, hy0.2.2, sub_self]
    · obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hx
      rw [hC, mem_filter] at hx0
      exact res_eq_zero.1 (wres x0 (mem x0 hx0.1).1)
  have cover : T ⊆ U ∪ (S ∪ K) := fun y hy => by
    rw [hU, sdiff_union_self_eq_union]
    exact mem_union_left _ hy
  have := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  omega

/-- Matrices over `m` annihilating a matrix with a unit entry on one side. -/
theorem card_ann_unit (y : Mat) (hy : res y ≠ 0) (W : Finset Mat)
    (hW : ∀ w ∈ W, res w = 0 ∧ (w * y = 0 ∨ y * w = 0)) : W.card ≤ 2 * μ ^ (n * (n - 1)) := by
  obtain ⟨i, j, hij⟩ : ∃ i j, residue R (y i j) ≠ 0 := by
    by_contra h
    refine hy (Matrix.ext fun i j => ?_)
    by_contra h0
    exact h ⟨i, j, h0⟩
  have u : IsUnit (y i j) := (residue_ne_zero_iff_isUnit _).1 hij
  have ne : ∀ k : Fin n, Fintype.card {l // l ≠ k} = n - 1 := fun k => by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have L : (W.filter fun w => w * y = 0).card ≤ μ ^ (n * (n - 1)) := by
    have key := card_entries (W.filter fun w => w * y = 0) (γ := Fin n) (δ := {l // l ≠ i})
      id Subtype.val (fun w hw a b => res_eq_zero.1 (hW w (mem_filter.1 hw).1).1 _ _)
      fun w hw z hz h => ?_
    · rwa [Fintype.card_fin, ne] at key
    have d : (w - z) * y = 0 := by
      rw [Matrix.sub_mul, (mem_filter.1 hw).2, (mem_filter.1 hz).2, sub_self]
    have van : ∀ a l, l ≠ i → (w - z) a l = 0 := fun a l hl => sub_eq_zero.2 (h a ⟨l, hl⟩)
    refine Matrix.ext fun a b => ?_
    by_cases hb : b = i
    · subst hb
      have := congrFun (congrFun d a) j
      rw [Matrix.mul_apply, sum_eq_single b (fun l _ hl => by rw [van a l hl, zero_mul])
        (by simp), Matrix.zero_apply] at this
      exact sub_eq_zero.1 (u.mul_left_eq_zero.1 this)
    · exact sub_eq_zero.1 (van a b hb)
  have Rr : (W.filter fun w => y * w = 0).card ≤ μ ^ (n * (n - 1)) := by
    have key := card_entries (W.filter fun w => y * w = 0) (γ := {k // k ≠ j}) (δ := Fin n)
      Subtype.val id (fun w hw a b => res_eq_zero.1 (hW w (mem_filter.1 hw).1).1 _ _)
      fun w hw z hz h => ?_
    · rwa [Fintype.card_fin, ne, mul_comm] at key
    have d : y * (w - z) = 0 := by
      rw [Matrix.mul_sub, (mem_filter.1 hw).2, (mem_filter.1 hz).2, sub_self]
    have van : ∀ k b, k ≠ j → (w - z) k b = 0 := fun k b hk => sub_eq_zero.2 (h ⟨k, hk⟩ b)
    refine Matrix.ext fun a b => ?_
    by_cases ha : a = j
    · subst ha
      have := congrFun (congrFun d i) b
      rw [Matrix.mul_apply, sum_eq_single a (fun l _ hl => by rw [van l b hl, mul_zero])
        (by simp), Matrix.zero_apply] at this
      exact sub_eq_zero.1 (u.mul_right_eq_zero.1 this)
    · exact sub_eq_zero.1 (van a b ha)
  have cover : W ⊆ (W.filter fun w => w * y = 0) ∪ (W.filter fun w => y * w = 0) := fun w hw => by
    rw [mem_union, mem_filter, mem_filter]
    exact (hW w hw).2.imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩
  have := (card_le_card cover).trans (card_union_le _ _)
  omega

/-- The constant in the bound. -/
def cst (n : ℕ) : ℕ := 1 + 8 * n * 2 ^ n

theorem term_le {Q M n r : ℕ} (hQ : 1 ≤ Q) (hQM : Q ≤ M) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (h2 : 2 * r ≤ n) :
    Q * (2 ^ r * Q ^ (r * (n - r)) * Q ^ (n * r)
      + 2 ^ r * Q ^ (r * (n - r)) * Q ^ ((n - r) * r) * (M ^ ((n - r) * (n - r)) + 6))
      ≤ 8 * 2 ^ n * M ^ (n ^ 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = r + s := ⟨n - r, by omega⟩
  have rs : r ≤ s := by omega
  rw [Nat.add_sub_cancel_left]
  have hM : 1 ≤ M := hQ.trans hQM
  have p2 : 2 ^ r ≤ 2 ^ (r + s) := Nat.pow_le_pow_right (by omega) (by omega)
  have up : ∀ a b : ℕ, a + b ≤ (r + s) ^ 2 → Q ^ a * M ^ b ≤ M ^ ((r + s) ^ 2) := fun a b h =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQM _)).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right hM h)
  have e : (r + s) ^ 2 = r * r + 2 * (r * s) + s * s := by ring
  have rr : 1 ≤ r * r := Nat.mul_pos hr hr
  have ss : 1 ≤ s * s := Nat.mul_pos (by omega) (by omega)
  have c1 : Q ^ (1 + r * s + (r + s) * r) * M ^ 0 ≤ M ^ ((r + s) ^ 2) := by
    refine up _ _ ?_
    have : (r + s) * r = r * r + r * s := by ring
    omega
  have c2 : Q ^ (1 + r * s + s * r) * M ^ (s * s) ≤ M ^ ((r + s) ^ 2) := by
    refine up _ _ ?_
    rw [Nat.mul_comm s r]
    omega
  have c3 : Q ^ (1 + r * s + s * r) * M ^ 0 ≤ M ^ ((r + s) ^ 2) := by
    refine up _ _ ?_
    rw [Nat.mul_comm s r]
    have : 1 ≤ r * s := Nat.mul_pos hr (by omega)
    omega
  rw [pow_zero, mul_one] at c1 c3
  have split : Q * (2 ^ r * Q ^ (r * s) * Q ^ ((r + s) * r)
      + 2 ^ r * Q ^ (r * s) * Q ^ (s * r) * (M ^ (s * s) + 6))
      = 2 ^ r * (Q ^ (1 + r * s + (r + s) * r) + Q ^ (1 + r * s + s * r) * M ^ (s * s)
        + 6 * Q ^ (1 + r * s + s * r)) := by
    simp only [pow_add, pow_one]
    ring
  rw [split]
  refine (Nat.mul_le_mul p2 (Nat.add_le_add (Nat.add_le_add c1 c2)
    (Nat.mul_le_mul_left 6 c3))).trans_eq ?_
  ring

/-- The members with a unit entry, counted by rank. -/
theorem card_unit_sum (hm : ∀ a ∈ maximalIdeal R, ∀ b ∈ maximalIdeal R, a * b = 0)
    (T : Finset Mat) (hT : IsCl T) (hu : ∀ y ∈ T, res y ≠ 0) :
    T.card ≤ 1 + ∑ r ∈ Icc 1 (n / 2), (2 ^ r * q ^ (r * (n - r)) * q ^ (n * r)
      + 2 ^ r * q ^ (r * (n - r)) * q ^ ((n - r) * r) * (μ ^ ((n - r) * (n - r)) + 6)) := by
  have hq : 1 ≤ q := Fintype.card_pos
  set Rs := T.image res with hRs
  set fib : Matrix (Fin n) (Fin n) F → ℕ := fun E => (T.filter fun y => res y = E).card with hfib
  have total : T.card = ∑ E ∈ Rs, fib E := card_eq_sum_card_image res T
  have ann : ∀ E ∈ Rs, ∀ E' ∈ Rs, E ≠ E' → E * E' = 0 ∨ E' * E = 0 := by
    intro E hE E' hE' ne
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hE
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hE'
    rcases hT x hx y hy (fun h => ne (congrArg res h)) with h | h
    · exact Or.inl (by rw [← res_mul, h, res_zero])
    · exact Or.inr (by rw [← res_mul, h, res_zero])
  have rsum : ∀ E E' : Matrix (Fin n) (Fin n) F, E * E' = 0 → E.rank + E'.rank ≤ n :=
    fun E E' h => by
      have := Matrix.rank_add_rank_le_card_of_mul_eq_zero h
      rwa [Fintype.card_fin] at this
  have pos : ∀ E ∈ Rs, 1 ≤ E.rank := by
    intro E hE
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hE
    refine Nat.pos_of_ne_zero fun h => hu y hy ?_
    have bot : LinearMap.range (res y).mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    have : (res y).mulVecLin v ∈ (⊥ : Submodule F (Fin n → F)) :=
      bot ▸ LinearMap.mem_range_self _ v
    rw [map_zero]
    exact (Submodule.mem_bot F).1 this
  set Sn := Rs.filter fun E => ¬ E * E = 0 with hSn
  set Sz := Rs.filter fun E => E * E = 0 with hSz
  have one : ∀ E ∈ Sn, fib E ≤ 1 := fun E hE => card_le_one.2 fun x hx y hy => by
    rw [mem_filter] at hx hy
    by_contra ne
    refine (mem_filter.1 hE).2 ?_
    rcases hT x hx.1 y hy.1 ne with h | h
    · have := congrArg res h
      rwa [res_mul, hx.2, hy.2, res_zero] at this
    · have := congrArg res h
      rwa [res_mul, hx.2, hy.2, res_zero] at this
  set I := Icc 1 (n / 2) with hI
  have high : (Sn.filter fun E => ¬ 2 * E.rank ≤ n).card ≤ 1 := card_le_one.2 fun x hx y hy => by
    rw [mem_filter] at hx hy
    by_contra ne
    rcases ann x (mem_filter.1 hx.1).1 y (mem_filter.1 hy.1).1 ne with h | h
    · have := rsum _ _ h
      omega
    · have := rsum _ _ h
      omega
  have low : (Sn.filter fun E => 2 * E.rank ≤ n).card
      ≤ ∑ r ∈ I, 2 ^ r * q ^ (r * (n - r)) * q ^ (n * r) := by
    have cover : (Sn.filter fun E => 2 * E.rank ≤ n)
        ⊆ I.biUnion fun r => Sn.filter fun E => E.rank = r := fun E hE => by
      rw [mem_filter] at hE
      rw [mem_biUnion]
      have := pos E (mem_filter.1 hE.1).1
      exact ⟨E.rank, mem_Icc.2 ⟨this, by omega⟩, mem_filter.2 ⟨hE.1, rfl⟩⟩
    refine (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun r _ => ?_))
    exact card_rank _ fun x hx => (mem_filter.1 hx).2
  have sn : ∑ E ∈ Sn, fib E
      ≤ 1 + ∑ r ∈ I, 2 ^ r * q ^ (r * (n - r)) * q ^ (n * r) := by
    refine (sum_le_card_nsmul _ _ 1 one).trans ?_
    rw [smul_eq_mul, mul_one, ← card_filter_add_card_filter_not (s := Sn) fun E => 2 * E.rank ≤ n]
    omega
  have sz : ∑ E ∈ Sz, fib E ≤ ∑ r ∈ I,
      2 ^ r * q ^ (r * (n - r)) * q ^ ((n - r) * r) * (μ ^ ((n - r) * (n - r)) + 6) := by
    have maps : ∀ E ∈ Sz, E.rank ∈ I := fun E hE => by
      rw [mem_filter] at hE
      have := pos E hE.1
      have := rsum _ _ hE.2
      exact mem_Icc.2 ⟨by omega, by omega⟩
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_le_sum fun r _ => ?_
    have each : ∀ E ∈ Sz.filter (fun E => E.rank = r), fib E ≤ μ ^ ((n - r) * (n - r)) + 6 := by
      intro E hE
      rw [mem_filter, hSz, mem_filter] at hE
      refine card_fibre hm E hE.1.2 hE.2 _ (fun x hx y hy ne => ?_) fun y hy => (mem_filter.1 hy).2
      exact hT x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 ne
    refine (sum_le_card_nsmul _ _ _ each).trans (Nat.mul_le_mul_right _ ?_)
    refine card_rank_sq _ fun x hx => ?_
    rw [mem_filter, hSz, mem_filter] at hx
    exact ⟨hx.2, hx.1.2⟩
  have Tle : T.card ≤ 1 + ∑ r ∈ I, (2 ^ r * q ^ (r * (n - r)) * q ^ (n * r)
      + 2 ^ r * q ^ (r * (n - r)) * q ^ ((n - r) * r) * (μ ^ ((n - r) * (n - r)) + 6)) := by
    rw [total, ← sum_filter_add_sum_filter_not Rs fun E => E * E = 0, sum_add_distrib]
    have := Nat.add_le_add sz sn
    rw [← hSz, ← hSn]
    omega
  exact Tle

/-- The members with a unit entry are few. -/
theorem card_unit_part (hm : ∀ a ∈ maximalIdeal R, ∀ b ∈ maximalIdeal R, a * b = 0)
    (hne : ∃ a ∈ maximalIdeal R, a ≠ 0) (hn : 2 ≤ n)
    (T : Finset Mat) (hT : IsCl T) (hu : ∀ y ∈ T, res y ≠ 0) :
    q * T.card ≤ cst n * μ ^ (n ^ 2) := by
  have hq : 1 ≤ q := Fintype.card_pos
  have hqμ : q ≤ μ := q_le_mu hne
  have Tle := card_unit_sum hm T hT hu
  set I := Icc 1 (n / 2) with hI
  have first : q ≤ μ ^ (n ^ 2) :=
    hqμ.trans (le_self_pow₀ (by omega) (by positivity))
  have each : ∀ r ∈ I, q * (2 ^ r * q ^ (r * (n - r)) * q ^ (n * r)
      + 2 ^ r * q ^ (r * (n - r)) * q ^ ((n - r) * r) * (μ ^ ((n - r) * (n - r)) + 6))
      ≤ 8 * 2 ^ n * μ ^ (n ^ 2) := fun r hr => by
    rw [hI, mem_Icc] at hr
    exact term_le hq hqμ hn hr.1 (by omega)
  have cI : I.card ≤ n := by
    rw [hI, Nat.card_Icc]
    omega
  refine (Nat.mul_le_mul_left _ Tle).trans ?_
  rw [mul_add, mul_one, mul_sum]
  have := (sum_le_card_nsmul _ _ _ each).trans (Nat.mul_le_mul_right _ cI)
  refine (Nat.add_le_add first this).trans_eq ?_
  simp only [cst, smul_eq_mul]
  ring

/-- The members with all entries in `m`. -/
theorem card_ideal_part (T : Finset Mat) (h0 : (0 : Mat) ∉ T) (h : ∀ y ∈ T, res y = 0) :
    T.card + 1 ≤ μ ^ (n ^ 2) := by
  rw [← card_insert_of_notMem h0]
  have key := card_entries (insert 0 T) (γ := Fin n) (δ := Fin n) id id (fun x hx i j => ?_)
    fun x _ y _ e => Matrix.ext e
  · rwa [Fintype.card_fin, ← pow_two] at key
  rcases mem_insert.1 hx with rfl | hx
  · exact mem_M0.2 (by rw [id, id, Matrix.zero_apply, map_zero])
  · exact res_eq_zero.1 (h x hx) _ _

theorem exists_clique_finset (n : ℕ) : ∃ T : Finset Mat, IsCl T ∧ (0 : Mat) ∉ T
    ∧ (zdg Mat).cliqueNum = T.card := by
  have : Fintype {x : Mat // IsVertex x} := Fintype.ofFinite _
  obtain ⟨t, ht⟩ := (zdg Mat).exists_isNClique_cliqueNum
  refine ⟨t.image Subtype.val, fun x hx y hy ne => ?_, fun h => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    exact (ht.isClique ha hb fun e => ne (congrArg Subtype.val e)).2
  · obtain ⟨a, -, e⟩ := mem_image.1 h
    exact a.2.1 e
  · rw [card_image_of_injective _ Subtype.val_injective, ht.card_eq]

variable (R) in
/-- The clique number of `Γ(M_n(R))` is `O(μ ^ (n ^ 2))`. -/
theorem cliqueNum_le (hm : ∀ a ∈ maximalIdeal R, ∀ b ∈ maximalIdeal R, a * b = 0)
    (hne : ∃ a ∈ maximalIdeal R, a ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    (zdg (Matrix (Fin n) (Fin n) R)).cliqueNum ≤ (1 + cst n) * μ ^ (n ^ 2) := by
  obtain ⟨T, hT, h0, e⟩ := exists_clique_finset (R := R) n
  rw [e, ← card_filter_add_card_filter_not (s := T) fun y => res y = 0]
  have a := card_ideal_part (T.filter fun y => res y = 0) (fun h => h0 (mem_filter.1 h).1)
    fun y hy => (mem_filter.1 hy).2
  have b := card_unit_part hm hne hn (T.filter fun y => ¬ res y = 0)
    (fun x hx y hy ne => hT x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 ne)
    fun y hy => (mem_filter.1 hy).2
  have c := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans b
  rw [add_mul, one_mul]
  omega

variable (R) in
/-- The matrices over `m` form a clique. -/
theorem le_cliqueNum (hm : ∀ a ∈ maximalIdeal R, ∀ b ∈ maximalIdeal R, a * b = 0) (n : ℕ) :
    μ ^ (n ^ 2) - 1 ≤ (zdg (Matrix (Fin n) (Fin n) R)).cliqueNum := by
  have : Fintype {x : Matrix (Fin n) (Fin n) R // IsVertex x} := Fintype.ofFinite _
  set W : Finset (Matrix (Fin n) (Fin n) R) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => M0 R with hW
  have cW : W.card = μ ^ (n ^ 2) := by
    rw [hW]
    refine (Fintype.card_piFinset _).trans ?_
    simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← pow_mul, pow_two]
  have z : ∀ x ∈ W, res x = 0 := fun x hx => res_eq_zero.2 fun i j =>
    Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hx i) j
  set V : Finset {x : Matrix (Fin n) (Fin n) R // IsVertex x} :=
    univ.filter fun x => x.1 ∈ W with hV
  have img : V.image Subtype.val = W.erase 0 := by
    ext x
    rw [mem_image, mem_erase]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2.1, (mem_filter.1 hy).2⟩
    · rintro ⟨x0, hx⟩
      exact ⟨⟨x, x0, x, x0, Or.inl (mul_of_mem hm (z x hx) (z x hx))⟩,
        mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
  have cl : (zdg (Matrix (Fin n) (Fin n) R)).IsClique (V : Set _) := fun x hx y hy ne =>
    ⟨ne, Or.inl (mul_of_mem hm (z _ (mem_filter.1 hx).2) (z _ (mem_filter.1 hy).2))⟩
  have := cl.card_le_cliqueNum
  rw [← card_image_of_injective V Subtype.val_injective, img] at this
  exact (cW ▸ pred_card_le_card_erase (a := (0 : Matrix (Fin n) (Fin n) R))).trans this

variable (R) in
/-- For a residue field which is large in terms of `n` the clique number of `Γ(M_n(R))` is
`μ ^ (n ^ 2) - 1`. -/
theorem cliqueNum_eq (hm : ∀ a ∈ maximalIdeal R, ∀ b ∈ maximalIdeal R, a * b = 0)
    (hne : ∃ a ∈ maximalIdeal R, a ≠ 0) {n : ℕ} (hn : 2 ≤ n) (hq : cst n + 4 ≤ q) :
    (zdg (Matrix (Fin n) (Fin n) R)).cliqueNum = μ ^ (n ^ 2) - 1 := by
  refine le_antisymm ?_ (le_cliqueNum R hm n)
  obtain ⟨T, hT, h0, e⟩ := exists_clique_finset (R := R) n
  rw [e, ← card_filter_add_card_filter_not (s := T) fun y => res y = 0]
  set D := T.filter fun y => res y = 0 with hD
  set U := T.filter fun y => ¬ res y = 0 with hU
  have a := card_ideal_part D (fun h => h0 (mem_filter.1 h).1) fun y hy => (mem_filter.1 hy).2
  rcases U.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h, card_empty]
    omega
  have b := card_unit_part hm hne hn U
    (fun x hx y hy ne => hT x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 ne)
    fun y hy => (mem_filter.1 hy).2
  have d : D.card ≤ 2 * μ ^ (n * (n - 1)) := by
    refine card_ann_unit y (mem_filter.1 hy).2 D fun w hw => ?_
    rw [hD, mem_filter] at hw
    refine ⟨hw.2, hT w hw.1 y (mem_filter.1 hy).1 fun h => ?_⟩
    exact (mem_filter.1 hy).2 (h ▸ hw.2)
  have hqμ : q ≤ μ := q_le_mu hne
  have pw : μ ^ (n * (n - 1)) * μ ^ n = μ ^ (n ^ 2) := by
    rw [← pow_add, pow_two]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have Dq : D.card * q ≤ 2 * μ ^ (n ^ 2) := by
    have : q ≤ μ ^ n := hqμ.trans (le_self_pow₀ (by have := Fintype.card_pos (α := F); omega)
      (by omega))
    calc D.card * q ≤ 2 * μ ^ (n * (n - 1)) * μ ^ n := Nat.mul_le_mul d this
      _ = 2 * μ ^ (n ^ 2) := by rw [mul_assoc, pw]
  have qμ : q ≤ μ ^ (n ^ 2) :=
    hqμ.trans (le_self_pow₀ (by have := Fintype.card_pos (α := F); omega) (by positivity))
  have tot : (D.card + U.card) * q + 2 * μ ^ (n ^ 2) ≤ μ ^ (n ^ 2) * q := by
    have h1 : (D.card + U.card) * q ≤ (cst n + 2) * μ ^ (n ^ 2) := by
      rw [add_mul, mul_comm U.card, add_mul]
      omega
    have h2 : (cst n + 4) * μ ^ (n ^ 2) ≤ q * μ ^ (n ^ 2) := Nat.mul_le_mul_right _ hq
    have h3 : (cst n + 4) * μ ^ (n ^ 2) = (cst n + 2) * μ ^ (n ^ 2) + 2 * μ ^ (n ^ 2) := by ring
    rw [mul_comm (μ ^ (n ^ 2))]
    omega
  have lt : D.card + U.card < μ ^ (n ^ 2) := by
    refine Nat.lt_of_mul_lt_mul_right (a := q) ?_
    have := Fintype.card_pos (α := F)
    omega
  omega

/-- If `q ^ 2 ≤ μ`, the obvious clique is a largest one for every `n ≥ 2`. -/
theorem cliqueNum_eq_of_sq_le (hm : ∀ a ∈ maximalIdeal R, ∀ b ∈ maximalIdeal R, a * b = 0)
    (hq2 : q ^ 2 ≤ μ) {n : ℕ} (hn : 2 ≤ n) :
    (zdg (Matrix (Fin n) (Fin n) R)).cliqueNum = μ ^ (n ^ 2) - 1 := by
  refine le_antisymm ?_ (le_cliqueNum R hm n)
  obtain ⟨T, hT, h0, e⟩ := exists_clique_finset (R := R) n
  rw [e, ← card_filter_add_card_filter_not (s := T) fun y => res y = 0]
  set D0 := T.filter fun y => res y = 0 with hD0
  set D1 := T.filter fun y => ¬ res y = 0 with hD1
  have a : D0.card + 1 ≤ μ ^ (n ^ 2) :=
    card_ideal_part D0 (fun h => h0 (mem_filter.1 h).1) fun y hy => (mem_filter.1 hy).2
  rcases D1.eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [he, card_empty]
    omega
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hμ : 4 ≤ μ := le_trans (Nat.pow_le_pow_left hq 2) hq2
  have hμ1 : 1 ≤ μ := by omega
  set P := μ ^ (n * (n - 1)) with hP
  have half : ∀ a b : ℕ, a ≤ 2 * b → q ^ a ≤ μ ^ b := fun a b h =>
    (Nat.pow_le_pow_right (by omega) h).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hq2 b)
  have d0 : D0.card ≤ 2 * P := by
    refine card_ann_unit y (mem_filter.1 hy).2 D0 fun w hw => ⟨(mem_filter.1 hw).2, ?_⟩
    have ne : w ≠ y := fun h => (mem_filter.1 hy).2 (h ▸ (mem_filter.1 hw).2)
    exact hT w (mem_filter.1 hw).1 y (mem_filter.1 hy).1 ne
  have term : ∀ r ∈ Icc 1 (n / 2), 2 ^ r * q ^ (r * (n - r)) * q ^ (n * r)
      + 2 ^ r * q ^ (r * (n - r)) * q ^ ((n - r) * r) * (μ ^ ((n - r) * (n - r)) + 6)
      ≤ 4 * P * 2 ^ r := by
    intro r hr
    rw [mem_Icc] at hr
    obtain ⟨s, hs⟩ : ∃ s, n = r + s := ⟨n - r, by omega⟩
    have rs : r ≤ s := by omega
    have e1 : n - r = s := by omega
    have e2 : n * (n - 1) = r * r + 2 * (r * s) + s * s - r - s := by
      have : n * (n - 1) + n = n * n := by
        rw [Nat.mul_sub_one]
        exact Nat.sub_add_cancel (Nat.le_mul_self n)
      have : n * n = r * r + 2 * (r * s) + s * s := by rw [hs]; ring
      omega
    have r1 : r ≤ r * r := Nat.le_mul_self r
    have s1 : s ≤ s * s := Nat.le_mul_self s
    have rsr : r ≤ r * s := Nat.le_mul_of_pos_right r (by omega)
    have rss : s ≤ r * s := Nat.le_mul_of_pos_left s (by omega)
    have rr : r * r ≤ r * s := Nat.mul_le_mul_left r rs
    have A : q ^ (r * s) * q ^ (n * r) ≤ P := by
      rw [← pow_add]
      refine half _ _ ?_
      have : n * r = r * r + r * s := by rw [hs]; ring
      rcases Nat.lt_or_ge s 2 with h | h
      · obtain rfl : s = 1 := by omega
        obtain rfl : r = 1 := by omega
        subst hs
        omega
      have : 2 * s ≤ s * s := Nat.mul_le_mul_right s h
      omega
    have B : q ^ (r * s) * q ^ (s * r) * μ ^ (s * s) ≤ P := by
      rw [← pow_add]
      refine (Nat.mul_le_mul_right _ (half _ (r * s) (by rw [Nat.mul_comm s r]; omega))).trans ?_
      rw [← pow_add]
      refine Nat.pow_le_pow_right hμ1 ?_
      rcases Nat.lt_or_ge s 2 with h | h
      · obtain rfl : s = 1 := by omega
        obtain rfl : r = 1 := by omega
        subst hs
        omega
      have : 2 * s ≤ s * s := Nat.mul_le_mul_right s h
      omega
    have C : 6 * (q ^ (r * s) * q ^ (s * r)) ≤ 2 * P := by
      rw [← pow_add]
      have c1 : q ^ (r * s + s * r) ≤ μ ^ (r * s) := half _ _ (by rw [Nat.mul_comm s r]; omega)
      have c2 : μ ^ (r * s + 1) ≤ P := by
        refine Nat.pow_le_pow_right hμ1 ?_
        rcases Nat.lt_or_ge s 2 with h | h
        · obtain rfl : s = 1 := by omega
          obtain rfl : r = 1 := by omega
          subst hs
          omega
        have : 2 * s ≤ s * s := Nat.mul_le_mul_right s h
        omega
      have c3 : 4 * μ ^ (r * s) ≤ P := by
        refine le_trans ?_ c2
        rw [pow_succ, Nat.mul_comm (μ ^ (r * s))]
        exact Nat.mul_le_mul_right _ hμ
      omega
    rw [e1]
    have split : 2 ^ r * q ^ (r * s) * q ^ (n * r)
        + 2 ^ r * q ^ (r * s) * q ^ (s * r) * (μ ^ (s * s) + 6)
        = 2 ^ r * (q ^ (r * s) * q ^ (n * r) + q ^ (r * s) * q ^ (s * r) * μ ^ (s * s)
          + 6 * (q ^ (r * s) * q ^ (s * r))) := by ring
    rw [split, Nat.mul_comm (4 * P)]
    exact Nat.mul_le_mul_left _ (by omega)
  have d1 : D1.card ≤ 1 + 4 * P * ∑ r ∈ Icc 1 (n / 2), 2 ^ r := by
    have := card_unit_sum hm D1 (fun x hx y hy ne => hT x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 ne)
      fun y hy => (mem_filter.1 hy).2
    refine this.trans (Nat.add_le_add_left ?_ 1)
    rw [mul_sum]
    exact sum_le_sum term
  have geom : ∑ r ∈ Icc 1 (n / 2), 2 ^ r < 2 ^ n :=
    Nat.geomSum_lt le_rfl fun k hk => by rw [mem_Icc] at hk; omega
  have d1' : D1.card + 4 * P ≤ 1 + 4 * P * 2 ^ n := by
    have := Nat.mul_le_mul_left (4 * P) (show (∑ r ∈ Icc 1 (n / 2), 2 ^ r) + 1 ≤ 2 ^ n from geom)
    rw [mul_add, mul_one] at this
    omega
  have two : 4 ≤ 2 ^ n := show 2 ^ 2 ≤ 2 ^ n from Nat.pow_le_pow_right (by norm_num) hn
  have big : P * (4 * 2 ^ n) ≤ μ ^ (n ^ 2) := by
    have e : μ ^ (n ^ 2) = P * μ ^ n := by
      rw [hP, ← pow_add, pow_two, Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self n)]
    rw [e]
    refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ two).trans ?_)
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (show 2 * 2 ≤ μ by omega) n).trans_eq' (by rw [mul_pow])
  have Pp : 1 ≤ P := Nat.one_le_pow _ _ hμ1
  have eq4 : P * (4 * 2 ^ n) = 4 * P * 2 ^ n := by ring
  omega

variable (R) in
/-- A square-zero maximal ideal which is not principal has order at least `q ^ 2`. -/
theorem sq_le_of_not_principal (hm : ∀ a ∈ maximalIdeal R, ∀ b ∈ maximalIdeal R, a * b = 0)
    (hp : ∀ π : R, maximalIdeal R ≠ Ideal.span {π}) : q ^ 2 ≤ μ := by
  obtain ⟨a, ha, a0⟩ : ∃ a ∈ maximalIdeal R, a ≠ 0 := by
    by_contra h
    push Not at h
    refine hp 0 (le_antisymm (fun x hx => ?_) (by simp))
    rw [h x hx]
    exact zero_mem _
  obtain ⟨b, hb, nb⟩ : ∃ b ∈ maximalIdeal R, b ∉ Ideal.span {a} := by
    by_contra h
    push Not at h
    exact hp a (le_antisymm h (by rwa [Ideal.span_singleton_le_iff_mem]))
  choose s hs using (residue_surjective (R := R))
  have inm : ∀ x ∈ maximalIdeal R, ∀ r : R, r * x ∈ maximalIdeal R := fun x hx r =>
    Ideal.mul_mem_left _ r hx
  have unit : ∀ c c' : F, c ≠ c' → IsUnit (s c - s c') := fun c c' h => by
    rwa [← residue_ne_zero_iff_isUnit, map_sub, hs, hs, sub_ne_zero]
  have maps := card_le_card_of_injOn (fun p : F × F => s p.1 * a + s p.2 * b)
    (s := univ) (t := M0 R)
    (fun p _ => mem_M0.2 ((residue_eq_zero_iff _).2 (add_mem (inm a ha _) (inm b hb _))))
    (fun p _ p' _ h => by
      have e : (s p.2 - s p'.2) * b = (s p'.1 - s p.1) * a := by linear_combination h
      have c2 : p.2 = p'.2 := by
        by_contra c
        obtain ⟨u, hu⟩ := unit _ _ c
        refine nb (Ideal.mem_span_singleton.2 ⟨↑u⁻¹ * (s p'.1 - s p.1), ?_⟩)
        rw [← hu] at e
        linear_combination (↑u⁻¹ : R) * e - b * u.inv_mul
      have c1 : p.1 = p'.1 := by
        by_contra c
        obtain ⟨u, hu⟩ := unit _ _ (Ne.symm c)
        rw [c2, sub_self, zero_mul, ← hu] at e
        exact a0 ((u.mul_right_eq_zero).1 e.symm)
      exact Prod.ext c1 c2)
  rwa [card_univ, Fintype.card_prod, ← pow_two] at maps

variable (R) in
/-- For a square-zero maximal ideal which is not principal the clique number of `Γ(M_n(R))` is
`μ ^ (n ^ 2) - 1` for every `n ≥ 2`. -/
theorem cliqueNum_eq_of_not_principal
    (hm : ∀ a ∈ maximalIdeal R, ∀ b ∈ maximalIdeal R, a * b = 0)
    (hp : ∀ π : R, maximalIdeal R ≠ Ideal.span {π}) {n : ℕ} (hn : 2 ≤ n) :
    (zdg (Matrix (Fin n) (Fin n) R)).cliqueNum = μ ^ (n ^ 2) - 1 :=
  cliqueNum_eq_of_sq_le hm (sq_le_of_not_principal R hm hp) hn

end Ring

end ZdgSqZero
