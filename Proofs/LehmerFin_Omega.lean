import Proofs.LehmerFin_Fhat
import Proofs.LehmerSwapEq
import Proofs.LehmerChar_Avg
import Proofs.LehmerProduct_Fail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The limit of the counting function `cntFun`

`integral_pow_mul_exp` evaluates `∫₀¹ x^b e^{-2πiξx} dx` by repeated integration
by parts. `hasLim_cntFun` is the limit of the normalized Fourier coefficients of `cntFun`.
-/

open Finset Filter

namespace LehmerLim

theorem integral_pow_mul_exp (b : ℕ) (hb : 1 ≤ b) (ξ : ℤ) (hξ : ξ ≠ 0) :
    ∫ x in (0:ℝ)..1, (x:ℂ) ^ b * Complex.exp (-(2 * Real.pi * Complex.I * ξ) * x) =
      -∑ j ∈ range b, (b.factorial : ℂ) / (b - j).factorial *
        (2 * Real.pi * Complex.I * ξ)⁻¹ ^ (j + 1) := by
  classical
  set s : ℂ := -(2 * Real.pi * Complex.I * ξ) with hs
  have hs0 : s ≠ 0 := by
    rw [hs]
    simp only [neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hξ)
  have hexp1 : Complex.exp s = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨-ξ, by rw [hs]; push_cast; ring⟩
  have hexpderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (s * t))
      (s * Complex.exp (s * x)) x := by
    intro x
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x :=
      (hasDerivAt_id' x).ofReal_comp
    have h1 : HasDerivAt (fun t : ℝ => s * (t : ℂ)) (s * 1) x := hof.const_mul s
    have h2 := h1.cexp
    have h2' : HasDerivAt (fun t : ℝ => Complex.exp (s * (t:ℂ)))
        (Complex.exp (s * (x:ℂ)) * (s * 1)) x := h2
    rw [mul_one, mul_comm (Complex.exp (s * (x:ℂ))) s] at h2'
    exact h2'
  have hmain : ∀ b : ℕ, ∫ x in (0:ℝ)..1, (x:ℂ) ^ b * Complex.exp (s * x) =
      if b = 0 then (1 - Complex.exp s) / (-s)
      else -(∑ j ∈ range b, (b.factorial : ℂ) / (b - j).factorial * (-s)⁻¹ ^ (j + 1)) := by
    intro b
    induction b with
    | zero =>
      simp only [pow_zero, one_mul, ↓reduceIte]
      have hint : (∫ x in (0:ℝ)..1, Complex.exp (s * x)) =
          (Complex.exp s - 1) / s := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0:ℝ)) (b := 1)
          (f := fun t : ℝ => Complex.exp (s * t))
          (f' := fun t : ℝ => s * Complex.exp (s * t)) (by norm_num)
          ((by fun_prop : Continuous fun t : ℝ => Complex.exp (s * t)).continuousOn)
          (fun x _ => hexpderiv x)
          (((by fun_prop : Continuous fun t : ℝ => s * Complex.exp (s * t)).continuousOn).intervalIntegrable)
        have h2 : (∫ x in (0:ℝ)..1, s * Complex.exp (s * x)) =
            s * ∫ x in (0:ℝ)..1, Complex.exp (s * x) := by
          rw [← intervalIntegral.integral_const_mul]
        rw [h2] at h
        simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero] at h
        have hs0' : s ≠ 0 := hs0
        have hI : (∫ x in (0:ℝ)..1, Complex.exp (s * x)) = (Complex.exp s - 1) / s := by
          have h' : s * (∫ x in (0:ℝ)..1, Complex.exp (s * x)) = Complex.exp s - 1 := by
            have h1 : s * (1:ℂ) = s := mul_one s
            simp only [Complex.ofReal_one, h1] at h
            exact h
          field_simp [hs0']
          linear_combination h'
        exact hI
      rw [hint]
      field_simp
      ring
    | succ b ih =>
      rw [if_neg (Nat.succ_ne_zero b)]
      have ih' : (∫ x in (0:ℝ)..1, (x:ℂ) ^ b * Complex.exp (s * x)) =
          -∑ j ∈ range b, (b.factorial : ℂ) / (b - j).factorial * (-s)⁻¹ ^ (j + 1) := by
        by_cases hb0 : b = 0
        · subst hb0
          rw [if_pos rfl, hexp1] at ih
          simp at ih ⊢
          exact ih
        · rw [if_neg hb0] at ih
          exact ih
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun x : ℝ => (x:ℂ) ^ (b+1)) (u' := fun x => ((b+1 : ℂ) * (x:ℂ) ^ b))
        (v := fun x : ℝ => Complex.exp (s * x)) (v' := fun x => s * Complex.exp (s * x))
        (a := 0) (b := 1)
        (fun x _ => by
          have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := (hasDerivAt_id' x).ofReal_comp
          have h := hr.pow (b+1)
          have hfun : (fun t : ℝ => (t:ℂ) ^ (b+1)) = (fun t : ℝ => ((t:ℂ)) ^ (b+1)) := rfl
          convert h using 1
          · push_cast; ring)
        (fun x _ => hexpderiv x)
        (((by fun_prop : Continuous fun x : ℝ => ((b+1 : ℂ) * (x:ℂ) ^ b)).continuousOn).intervalIntegrable)
        (((by fun_prop : Continuous fun x : ℝ => s * Complex.exp (s * x)).continuousOn).intervalIntegrable)
      have hgoal : (∫ x in (0:ℝ)..1, (x:ℂ) ^ (b+1) * (s * Complex.exp (s * x))) =
          Complex.exp s - ∫ x in (0:ℝ)..1, ((b+1 : ℂ) * (x:ℂ) ^ b) * Complex.exp (s * x) := by
        rw [hparts]
        simp only [Complex.ofReal_one, Complex.ofReal_zero, one_pow, zero_pow (Nat.succ_ne_zero b),
          mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_one, sub_zero]
      have hL : (∫ x in (0:ℝ)..1, (x:ℂ) ^ (b+1) * Complex.exp (s * x)) =
          (1 / s) * (∫ x in (0:ℝ)..1, (x:ℂ) ^ (b+1) * (s * Complex.exp (s * x))) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        ext x
        field_simp [hs0]
      have hR : (∫ x in (0:ℝ)..1, ((b+1 : ℂ) * (x:ℂ) ^ b) * Complex.exp (s * x)) =
          (b+1 : ℂ) * ∫ x in (0:ℝ)..1, (x:ℂ) ^ b * Complex.exp (s * x) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext x; ring
      rw [hL, hgoal, hR, ih', hexp1]
      have hfac : ∀ j ∈ range b, ((b+1 : ℂ)) *
            ((b.factorial : ℂ) / (b - j).factorial * (-s)⁻¹ ^ (j + 1)) =
          ((b+1).factorial : ℂ) / (b - j).factorial * (-s)⁻¹ ^ (j + 1) := by
        intro j _
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hsum2 : ((b+1 : ℂ)) *
            (∑ j ∈ range b, (b.factorial : ℂ) / (b - j).factorial * (-s)⁻¹ ^ (j + 1)) =
          ∑ j ∈ range b, ((b+1).factorial : ℂ) / (b - j).factorial * (-s)⁻¹ ^ (j + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hfac
      have hRHS : (∑ j ∈ range (b+1), ((b+1).factorial : ℂ) / (b+1-j).factorial * (-s)⁻¹ ^ (j + 1)) =
          (∑ j ∈ range b, ((b+1).factorial : ℂ) / (b-j).factorial * (-s)⁻¹ ^ (j + 2)) + (-s)⁻¹ := by
        rw [Finset.sum_range_succ']
        have h0 : ((b+1).factorial : ℂ) / (b + 1 - 0).factorial * (-s)⁻¹ ^ (0 + 1) = (-s)⁻¹ := by
          have hne : (((b+1).factorial : ℕ) : ℂ) ≠ 0 := by
            exact_mod_cast (Nat.factorial_pos _).ne'
          simp [hne]
        have hsum3 : (∑ j ∈ range b, ((b+1).factorial : ℂ) / (b + 1 - (j + 1)).factorial *
            (-s)⁻¹ ^ (j + 1 + 1)) =
            ∑ j ∈ range b, ((b+1).factorial : ℂ) / (b-j).factorial * (-s)⁻¹ ^ (j + 2) := by
          apply Finset.sum_congr rfl
          intro j _
          have e1 : b + 1 - (j + 1) = b - j := by omega
          have e2 : j + 1 + 1 = j + 2 := by omega
          rw [e1, e2]
        rw [h0, hsum3, add_comm]
      have hS2 : (∑ j ∈ range b, ((b+1).factorial : ℂ) / (b-j).factorial * (-s)⁻¹ ^ (j + 2)) =
          (-s)⁻¹ * ∑ j ∈ range b, ((b+1).factorial : ℂ) / (b-j).factorial * (-s)⁻¹ ^ (j + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have e : j + 2 = (j + 1) + 1 := by omega
        rw [e, pow_succ]
        ring
      have hu : (1 / s : ℂ) = -(-s)⁻¹ := by rw [inv_neg, neg_neg, one_div]
      rw [mul_neg, hsum2, hRHS, hu, hS2]
      ring
  have hb0 : b ≠ 0 := by omega
  have h1 := hmain b
  rw [if_neg hb0] at h1
  have hneg : -s = 2 * Real.pi * Complex.I * ξ := by rw [hs]; ring
  have hInt : (∫ x in (0:ℝ)..1, (x:ℂ) ^ b * Complex.exp (-(2 * Real.pi * Complex.I * ξ) * x)) =
      ∫ x in (0:ℝ)..1, (x:ℂ) ^ b * Complex.exp (s * x) := by
    simp only [hs]
  rw [hInt, h1]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hneg]

/-- Step 1: the loose count `G` (configurations without disjointness). -/
noncomputable def looseCfg {n ρ : ℕ} (a b : Fin ρ → ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Fin ρ → Fin n)).filter (fun p => StrictMono p),
    ∏ i, (p i).1.choose (a i) * (digit σ (p i).1).choose (b i)

/-- A loose configuration on `Fin n`: positions `p`, sets `A i` left of `p i`,
sets `B i` right of `p i` with smaller values. -/
structure CfgSeq {n ρ : ℕ} (a b : Fin ρ → ℕ) (σ : Equiv.Perm (Fin n)) where
  p : Fin ρ → Fin n
  hp : StrictMono p
  A : Fin ρ → Finset (Fin n)
  B : Fin ρ → Finset (Fin n)
  hAcard : ∀ i, (A i).card = a i
  hBcard : ∀ i, (B i).card = b i
  hAleft : ∀ i, ∀ x ∈ A i, x.1 < (p i).1
  hBright : ∀ i, ∀ x ∈ B i, (p i).1 < x.1 ∧ σ x < σ (p i)

instance {n ρ : ℕ} (a b : Fin ρ → ℕ) (σ : Equiv.Perm (Fin n)) :
    Finite (CfgSeq a b σ) := by
  exact Finite.of_injective
    (fun c : CfgSeq a b σ => (c.p, c.A, c.B)) (by
      intro c₁ c₂ h
      cases c₁; cases c₂
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)

noncomputable instance {n ρ : ℕ} (a b : Fin ρ → ℕ) (σ : Equiv.Perm (Fin n)) :
    Fintype (CfgSeq a b σ) :=
  Fintype.ofFinite _

theorem looseCfg_eq_card {n ρ : ℕ} (a b : Fin ρ → ℕ) (σ : Equiv.Perm (Fin n)) :
    looseCfg a b σ = (Finset.univ.filter (fun _ : CfgSeq a b σ => True)).card := by
  classical
  have hdig : ∀ (p : Fin n), digit σ p.1 =
      ((Finset.univ.filter fun j => p < j ∧ σ j < σ p)).card := by
    intro p
    unfold digit
    rw [dif_pos p.2]
    rfl
  have hleftcard : ∀ p : Fin n, (Finset.Iio p).card = p.1 := fun p => by simp
  have hrightcard : ∀ p : Fin n,
      ((Finset.univ.filter fun j => p < j ∧ σ j < σ p)).card = digit σ p.1 := by
    intro p
    rw [← hdig p]
  classical
  rw [Finset.filter_true_of_mem (fun x _ => trivial), Finset.card_univ]
  have hfiber : ∀ p : Fin ρ → Fin n,
      (Finset.univ.filter (fun c : CfgSeq a b σ => c.p = p)).card =
        if StrictMono p then
          ∏ i, (p i).1.choose (a i) * (digit σ (p i).1).choose (b i) else 0 := by
    intro p
    by_cases hp : StrictMono p
    · rw [if_pos hp]
      have hcardmap : (Finset.univ.filter (fun c : CfgSeq a b σ => c.p = p)).card =
          ((Fintype.piFinset (fun i => Finset.powersetCard (a i) (Finset.Iio (p i)))) ×ˢ
            (Fintype.piFinset (fun i => Finset.powersetCard (b i)
              (Finset.univ.filter fun j => p i < j ∧ σ j < σ (p i))))).card := by
        apply Finset.card_bij (fun c _ => (c.A, c.B))
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_powersetCard]
          constructor
          · intro i
            constructor
            · intro x hx
              have hxA := c.hAleft i x hx
              have hxp : x.1 < (p i).1 := by rw [← hc]; exact hxA
              simp only [Finset.mem_Iio]
              exact hxp
            · rw [c.hAcard i]
          · intro i
            constructor
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hxB := c.hBright i x hx
              rw [← hc]
              exact hxB
            · rw [c.hBcard i]
        · intro c₁ hc₁ c₂ hc₂ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨hA, hB⟩ := h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          cases c₁; cases c₂
          simp only at hA hB hc₁ hc₂
          subst hc₁; subst hc₂
          congr
        · intro q hq
          simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_powersetCard] at hq
          obtain ⟨hA, hB⟩ := hq
          let ccfg : CfgSeq a b σ := ⟨p, hp, q.1, q.2,
            fun i => (hA i).2, fun i => (hB i).2,
            fun i x hx => by
              have hx2 := (hA i).1 hx
              rw [Finset.mem_Iio] at hx2
              exact hx2,
            fun i x hx => by have hx2 := (hB i).1 hx; simpa using hx2⟩
          refine ⟨ccfg, ?_, rfl⟩
          simp [ccfg]
      rw [hcardmap, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.card_powersetCard, Finset.card_powersetCard, hleftcard, hrightcard]
    · rw [if_neg hp]
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_false_of_mem]
      intro c _
      intro hcp
      apply hp
      rw [← hcp]
      exact c.hp
  have htotal : Fintype.card (CfgSeq a b σ) =
      ∑ p : Fin ρ → Fin n, (Finset.univ.filter (fun c : CfgSeq a b σ => c.p = p)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := fun c : CfgSeq a b σ => c.p)
      (s := Finset.univ) (t := (Finset.univ : Finset (Fin ρ → Fin n)))
      fun x _ => Finset.mem_univ _
  unfold looseCfg
  rw [htotal, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [hfiber p]

/-- The support of a loose configuration. -/
noncomputable def cfgSupport {n ρ : ℕ} {a b : Fin ρ → ℕ} {σ : Equiv.Perm (Fin n)}
    (c : CfgSeq a b σ) : Finset (Fin n) :=
  (Finset.univ.image c.p) ∪
    (Finset.univ.biUnion (fun i => c.A i) ∪ Finset.univ.biUnion (fun i => c.B i))

/-- Step 2 coefficient: loose configurations on `Fin u` using every slot. -/
noncomputable def suppCfg {u ρ : ℕ} (a b : Fin ρ → ℕ) (α : Equiv.Perm (Fin u)) : ℕ :=
  (Finset.univ.filter (fun c : CfgSeq a b α => cfgSupport c = Finset.univ)).card

/-- The rank of `y : Fin n` among the values of `ι`, for `y` in the image. -/
noncomputable def rankOfEmb {n u : ℕ} (ι : Fin u ↪o Fin n) (y : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => ι j < y)).card

theorem rankOfEmb_lt {n u : ℕ} (ι : Fin u ↪o Fin n) {y : Fin n} (hy : y ∈ Finset.univ.image ι) :
    rankOfEmb ι y < u := by
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hy
  have hset : (Finset.univ.filter (fun j' => ι j' < y)) = Finset.univ.filter (· < j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hj]
    exact ι.lt_iff_lt
  rw [rankOfEmb, hset]
  have hcard : (Finset.univ.filter (· < j)).card = j.1 := by
    have hset2 : (Finset.univ.filter (· < j)) = Finset.Iio j := by
      ext x
      simp [Finset.mem_Iio]
    rw [hset2]
    simp
  rw [hcard]
  exact j.2

theorem rankOfEmb_apply {n u : ℕ} (ι : Fin u ↪o Fin n) (j : Fin u) :
    rankOfEmb ι (ι j) = j.1 := by
  have hset : (Finset.univ.filter (fun j' => ι j' < ι j)) = Finset.univ.filter (· < j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ι.lt_iff_lt
  rw [rankOfEmb, hset]
  have hset2 : (Finset.univ.filter (· < j)) = Finset.Iio j := by
    ext x
    simp [Finset.mem_Iio]
  rw [hset2]
  simp

theorem ι_eq_of_rankOfEmb {n u : ℕ} (ι : Fin u ↪o Fin n) {y : Fin n} (hy : y ∈ Finset.univ.image ι)
    (j : Fin u) (hj : rankOfEmb ι y = j.1) : ι j = y := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hy
  have hkj : rankOfEmb ι y = k.1 := by rw [← hk]; exact rankOfEmb_apply ι k
  have : j = k := Fin.ext (hj.symm.trans hkj)
  rw [this, hk]

/-- Preimage of `ι` on a finset contained in its image. -/
noncomputable def preimageFinset {n u : ℕ} (ι : Fin u ↪o Fin n) (s : Finset (Fin n))
    (hs : ∀ x ∈ s, x ∈ Finset.univ.image ι) : Finset (Fin u) :=
  Finset.univ.filter (fun j => ι j ∈ s)

theorem card_preimageFinset {n u : ℕ} (ι : Fin u ↪o Fin n) (s : Finset (Fin n))
    (hs : ∀ x ∈ s, x ∈ Finset.univ.image ι) :
    (preimageFinset ι s hs).card = s.card := by
  classical
  apply Finset.card_bij (fun x hx => ι x)
  · intro x hx
    simp only [preimageFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx
  · intro x _ y _ h
    exact ι.injective h
  · intro y hy
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hs y hy)
    refine ⟨j, ?_, hj⟩
    simp only [preimageFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hj]
    exact hy

theorem mem_preimageFinset {n u : ℕ} (ι : Fin u ↪o Fin n) (s : Finset (Fin n))
    (hs : ∀ x ∈ s, x ∈ Finset.univ.image ι) (j : Fin u) :
    j ∈ preimageFinset ι s hs ↔ ι j ∈ s := by
  simp [preimageFinset]

/-- Restrict a configuration on `Fin n` along an order embedding `ι`. -/
noncomputable def cfgRestrict {n u ρ : ℕ} (a b : Fin ρ → ℕ) {σ : Equiv.Perm (Fin n)}
    (ι : Fin u ↪o Fin n) {α : Equiv.Perm (Fin u)}
    (hα : α = LehmerHomomesy.stdPerm ι.toEmbedding σ)
    (c : CfgSeq a b σ) (hc : cfgSupport c ⊆ Finset.univ.image ι) : CfgSeq a b α where
  p := fun i => ⟨rankOfEmb ι (c.p i), rankOfEmb_lt ι (hc (by
    simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      Finset.mem_biUnion, true_and]
    exact Or.inl ⟨i, rfl⟩))⟩
  hp := by
    intro i j hij
    have hlt : c.p i < c.p j := c.hp hij
    have hmem : ∀ k, c.p k ∈ Finset.univ.image ι := fun k => hc (by
      simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        Finset.mem_biUnion, true_and]
      exact Or.inl ⟨k, rfl⟩)
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (hmem i)
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp (hmem j)
    have hxy : x < y := by
      rw [← ι.lt_iff_lt, hx, hy]
      exact hlt
    have hri : rankOfEmb ι (c.p i) = x.1 := by rw [← hx]; exact rankOfEmb_apply ι x
    have hrj : rankOfEmb ι (c.p j) = y.1 := by rw [← hy]; exact rankOfEmb_apply ι y
    show rankOfEmb ι (c.p i) < rankOfEmb ι (c.p j)
    rw [hri, hrj]
    exact hxy
  A := fun i => preimageFinset ι (c.A i) (fun x hx => hc (by
    simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      Finset.mem_biUnion, true_and]
    exact Or.inr (Or.inl ⟨i, hx⟩)))
  B := fun i => preimageFinset ι (c.B i) (fun x hx => hc (by
    simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      Finset.mem_biUnion, true_and]
    exact Or.inr (Or.inr ⟨i, hx⟩)))
  hAcard := fun i => by
    rw [card_preimageFinset]
    exact c.hAcard i
  hBcard := fun i => by
    rw [card_preimageFinset]
    exact c.hBcard i
  hAleft := by
    intro i x hx
    rw [mem_preimageFinset] at hx
    have h1 : (ι x).1 < (c.p i).1 := c.hAleft i (ι x) hx
    have hmem : c.p i ∈ Finset.univ.image ι := hc (by
      simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        Finset.mem_biUnion, true_and]
      exact Or.inl ⟨i, rfl⟩)
    have h2 : ι x < c.p i := h1
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hmem
    have hxy : x < y := by
      rw [← ι.lt_iff_lt, hy]
      exact h2
    have hry : rankOfEmb ι (c.p i) = y.1 := by rw [← hy]; exact rankOfEmb_apply ι y
    show x.1 < rankOfEmb ι (c.p i)
    rw [hry]
    exact hxy
  hBright := by
    intro i x hx
    rw [mem_preimageFinset] at hx
    have h1 := c.hBright i (ι x) hx
    have hmem : c.p i ∈ Finset.univ.image ι := hc (by
      simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        Finset.mem_biUnion, true_and]
      exact Or.inl ⟨i, rfl⟩)
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hmem
    constructor
    · show rankOfEmb ι (c.p i) < x.1
      have hry : rankOfEmb ι (c.p i) = y.1 := by rw [← hy]; exact rankOfEmb_apply ι y
      rw [hry]
      have hlt : c.p i < ι x := h1.1
      rw [← hy] at hlt
      have hxy : y < x := (ι.lt_iff_lt).mp hlt
      exact hxy
    · have hlt : σ (ι x) < σ (c.p i) := h1.2
      have hmem : c.p i ∈ Finset.univ.image ι := hc (by
        simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          Finset.mem_biUnion, true_and]
        exact Or.inl ⟨i, rfl⟩)
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hmem
      have hr : (⟨rankOfEmb ι (c.p i), rankOfEmb_lt ι (hc (by
          simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            Finset.mem_biUnion, true_and]
          exact Or.inl ⟨i, rfl⟩))⟩ : Fin u) = y := by
        have h1y : rankOfEmb ι (c.p i) = y.1 := by rw [← hy]; exact rankOfEmb_apply ι y
        exact Fin.ext h1y
      rw [hα, hr]
      have hstd := (LehmerHomomesy.stdPerm_lt_iff ι.toEmbedding σ x y).symm
      have h2 : σ (ι.toEmbedding x) < σ (ι.toEmbedding y) := by
        show σ (ι x) < σ (ι y)
        rw [hy]
        exact hlt
      exact hstd.mp h2

theorem cfgSupport_card_le {n ρ : ℕ} {a b : Fin ρ → ℕ} {σ : Equiv.Perm (Fin n)}
    (c : CfgSeq a b σ) : (cfgSupport c).card ≤ ρ + ∑ i, a i + ∑ i, b i := by
  classical
  calc (cfgSupport c).card
      ≤ (Finset.univ.image c.p).card +
          (Finset.univ.biUnion (fun i => c.A i) ∪ Finset.univ.biUnion (fun i => c.B i)).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ.image c.p).card +
          ((Finset.univ.biUnion (fun i => c.A i)).card +
            (Finset.univ.biUnion (fun i => c.B i)).card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ (Finset.univ : Finset (Fin ρ)).card +
          ((∑ i, (c.A i).card) + (∑ i, (c.B i).card)) :=
        Nat.add_le_add Finset.card_image_le
          (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
    _ = ρ + ∑ i, a i + ∑ i, b i := by
        simp only [Finset.card_univ, Fintype.card_fin, c.hAcard, c.hBcard]
        omega

/-- Lift a configuration along an order embedding `ι`. -/
noncomputable def cfgLift {n u ρ : ℕ} (a b : Fin ρ → ℕ) {σ : Equiv.Perm (Fin n)}
    (ι : Fin u ↪o Fin n) {α : Equiv.Perm (Fin u)}
    (hα : α = LehmerHomomesy.stdPerm ι.toEmbedding σ)
    (c : CfgSeq a b α) : CfgSeq a b σ where
  p := fun i => ι (c.p i)
  hp := ι.strictMono.comp c.hp
  A := fun i => (c.A i).image ι
  B := fun i => (c.B i).image ι
  hAcard := fun i => by rw [Finset.card_image_of_injective _ ι.injective, c.hAcard]
  hBcard := fun i => by rw [Finset.card_image_of_injective _ ι.injective, c.hBcard]
  hAleft := by
    intro i x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ι.lt_iff_lt.mpr (c.hAleft i y hy)
  hBright := by
    intro i x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpos, hval⟩ := c.hBright i y hy
    refine ⟨ι.lt_iff_lt.mpr hpos, ?_⟩
    have hval' : LehmerHomomesy.stdPerm ι.toEmbedding σ y <
        LehmerHomomesy.stdPerm ι.toEmbedding σ (c.p i) := by
      rwa [← hα]
    exact (LehmerHomomesy.stdPerm_lt_iff ι.toEmbedding σ y (c.p i)).mp hval'

theorem cfgSupport_cfgLift {n u ρ : ℕ} (a b : Fin ρ → ℕ) {σ : Equiv.Perm (Fin n)}
    (ι : Fin u ↪o Fin n) {α : Equiv.Perm (Fin u)}
    (hα : α = LehmerHomomesy.stdPerm ι.toEmbedding σ) (c : CfgSeq a b α) :
    cfgSupport (cfgLift a b ι hα c) = (cfgSupport c).image ι := by
  ext z
  simp only [cfgSupport, cfgLift, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    Finset.mem_biUnion, true_and]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, y, hy, rfl⟩ | ⟨i, y, hy, rfl⟩)
    · exact ⟨c.p i, Or.inl ⟨i, rfl⟩, rfl⟩
    · exact ⟨y, Or.inr (Or.inl ⟨i, hy⟩), rfl⟩
    · exact ⟨y, Or.inr (Or.inr ⟨i, hy⟩), rfl⟩
  · rintro ⟨y, ⟨i, rfl⟩ | ⟨i, hy⟩ | ⟨i, hy⟩, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, y, hy, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, y, hy, rfl⟩)

theorem cfgSupport_cfgRestrict {n u ρ : ℕ} (a b : Fin ρ → ℕ) {σ : Equiv.Perm (Fin n)}
    (ι : Fin u ↪o Fin n) {α : Equiv.Perm (Fin u)}
    (hα : α = LehmerHomomesy.stdPerm ι.toEmbedding σ)
    (c : CfgSeq a b σ) (hc : cfgSupport c = Finset.univ.image ι) :
    cfgSupport (cfgRestrict a b ι hα c hc.le) = Finset.univ := by
  ext j
  simp only [Finset.mem_univ, iff_true]
  have hmem : ι j ∈ cfgSupport c := hc ▸ Finset.mem_image_of_mem ι (Finset.mem_univ j)
  simp only [cfgSupport, cfgRestrict, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    Finset.mem_biUnion, true_and, mem_preimageFinset] at hmem ⊢
  rcases hmem with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨i, Fin.ext (by change rankOfEmb ι (c.p i) = j.1; rw [hi, rankOfEmb_apply])⟩
  · exact Or.inr (Or.inl ⟨i, hi⟩)
  · exact Or.inr (Or.inr ⟨i, hi⟩)

theorem cfgLift_cfgRestrict {n u ρ : ℕ} (a b : Fin ρ → ℕ) {σ : Equiv.Perm (Fin n)}
    (ι : Fin u ↪o Fin n) {α : Equiv.Perm (Fin u)}
    (hα : α = LehmerHomomesy.stdPerm ι.toEmbedding σ)
    (c : CfgSeq a b σ) (hc : cfgSupport c ⊆ Finset.univ.image ι) :
    cfgLift a b ι hα (cfgRestrict a b ι hα c hc) = c := by
  have hp : (fun i => ι ⟨rankOfEmb ι (c.p i), rankOfEmb_lt ι (hc (by
      simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        Finset.mem_biUnion, true_and]
      exact Or.inl ⟨i, rfl⟩))⟩) = c.p := by
    funext i
    exact ι_eq_of_rankOfEmb ι (hc (by
      simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        Finset.mem_biUnion, true_and]
      exact Or.inl ⟨i, rfl⟩)) _ rfl
  have hset : ∀ (s : Finset (Fin n)) (hs : ∀ x ∈ s, x ∈ Finset.univ.image ι),
      (preimageFinset ι s hs).image ι = s := by
    intro s hs; ext z
    simp only [Finset.mem_image, mem_preimageFinset, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hs z hz); exact ⟨j, hz, rfl⟩
  have hA : (fun i => (preimageFinset ι (c.A i) (fun x hx => hc (by
      simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        Finset.mem_biUnion, true_and]
      exact Or.inr (Or.inl ⟨i, hx⟩)))).image ι) = c.A :=
    funext fun i => hset (c.A i) _
  have hB : (fun i => (preimageFinset ι (c.B i) (fun x hx => hc (by
      simp only [cfgSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        Finset.mem_biUnion, true_and]
      exact Or.inr (Or.inr ⟨i, hx⟩)))).image ι) = c.B :=
    funext fun i => hset (c.B i) _
  cases c
  simp only [cfgLift, cfgRestrict, CfgSeq.mk.injEq] at hp hA hB ⊢
  exact ⟨hp, hA, hB⟩

theorem card_cfgSupport_eq {n u ρ : ℕ} (a b : Fin ρ → ℕ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (hS : S.card = u) :
    (Finset.univ.filter (fun c : CfgSeq a b σ => cfgSupport c = S)).card =
      suppCfg a b (LehmerHomomesy.stdPerm (S.orderEmbOfFin hS).toEmbedding σ) := by
  classical
  set ι : Fin u ↪o Fin n := S.orderEmbOfFin hS
  have himg : Finset.univ.image ι = S := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]
  unfold suppCfg
  symm
  refine Finset.card_bij (fun c' _ => cfgLift a b ι rfl c') ?_ ?_ ?_
  · intro c' hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
    rw [cfgSupport_cfgLift, hc', himg]
  · intro c₁ _ c₂ _ h
    have hA : ∀ i, c₁.A i = c₂.A i := fun i =>
      Finset.image_injective ι.injective (congrFun (congrArg CfgSeq.A h) i)
    have hB : ∀ i, c₁.B i = c₂.B i := fun i =>
      Finset.image_injective ι.injective (congrFun (congrArg CfgSeq.B h) i)
    have hp : ∀ i, c₁.p i = c₂.p i := fun i =>
      ι.injective (congrFun (congrArg CfgSeq.p h) i)
    cases c₁; cases c₂
    simp only [CfgSeq.mk.injEq]
    exact ⟨funext hp, funext hA, funext hB⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hc' : cfgSupport c = Finset.univ.image ι := hc.trans himg.symm
    refine ⟨cfgRestrict a b ι rfl c hc'.le, ?_, cfgLift_cfgRestrict a b ι rfl c hc'.le⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact cfgSupport_cfgRestrict a b ι rfl c hc'

theorem looseCfg_eq_sum_supp {n ρ : ℕ} (a b : Fin ρ → ℕ) (σ : Equiv.Perm (Fin n)) :
    (looseCfg a b σ : ℂ) =
      ∑ u ∈ Finset.range (ρ + ∑ i, a i + ∑ i, b i + 1),
        ∑ α : Equiv.Perm (Fin u),
          (suppCfg a b α : ℂ) * (LehmerHomomesy.occClassical α σ : ℂ) := by
  classical
  norm_cast
  rw [looseCfg_eq_card, Finset.filter_true_of_mem (fun _ _ => trivial)]
  set N := ρ + ∑ i, a i + ∑ i, b i
  have hnat : (Finset.univ : Finset (CfgSeq a b σ)).card =
      ∑ u ∈ Finset.range (N + 1), ∑ S ∈ Finset.powersetCard u (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun c : CfgSeq a b σ => cfgSupport c = S)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c : CfgSeq a b σ => (cfgSupport c).card)
      (t := Finset.range (N + 1)) (fun c _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (cfgSupport_card_le c)))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c : CfgSeq a b σ => cfgSupport c)
      (t := Finset.powersetCard u Finset.univ) (fun c hc => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩))]
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h; rw [h]; exact (Finset.mem_powersetCard.mp hS).2
  rw [hnat]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hocc : ∀ α : Equiv.Perm (Fin u), suppCfg a b α * LehmerHomomesy.occClassical α σ =
      ∑ idx ∈ (Finset.univ : Finset (Fin u → Fin n)),
        if LehmerHomomesy.isOccGen α (fun _ => false) σ idx then suppCfg a b α else 0 := by
    intro α
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  simp_rw [hocc]
  rw [Finset.sum_comm]
  have hfilt : (∑ idx : Fin u → Fin n, ∑ α : Equiv.Perm (Fin u),
        if LehmerHomomesy.isOccGen α (fun _ => false) σ idx then suppCfg a b α else 0) =
      ∑ idx ∈ (Finset.univ : Finset (Fin u → Fin n)).filter StrictMono,
        ∑ α : Equiv.Perm (Fin u),
          if LehmerHomomesy.isOccGen α (fun _ => false) σ idx then suppCfg a b α else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact Finset.sum_eq_zero fun α _ => if_neg fun ho => hnot ho.1
  rw [hfilt]
  refine Finset.sum_bij (fun S (hS : S ∈ Finset.powersetCard u Finset.univ) =>
      (S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2 : Fin u → Fin n)) ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2).strictMono⟩
  · intro S₁ hS₁ S₂ hS₂ h
    have e1 : Finset.univ.image (S₁.orderEmbOfFin (Finset.mem_powersetCard.mp hS₁).2) = S₁ := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]
    have e2 : Finset.univ.image (S₂.orderEmbOfFin (Finset.mem_powersetCard.mp hS₂).2) = S₂ := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]
    rw [← e1, ← e2, h]
  · intro idx hidx
    have hm : StrictMono idx := (Finset.mem_filter.mp hidx).2
    have hc : (Finset.univ.image idx).card = u := by
      rw [Finset.card_image_of_injective _ hm.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨Finset.univ.image idx, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, ?_⟩
    exact (Finset.orderEmbOfFin_unique hc (fun x => Finset.mem_image_of_mem idx (Finset.mem_univ x)) hm).symm
  · intro S hS
    rw [card_cfgSupport_eq a b σ S (Finset.mem_powersetCard.mp hS).2]
    have hmono := (S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2).strictMono
    simp only [LehmerHomomesy.isOccGen_classical_iff σ _ hmono, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl

private lemma card_biUnion_eq_sum_iff {n ρ : ℕ} (s : Fin ρ → Finset (Fin n)) :
    (Finset.univ.biUnion s).card = ∑ i, (s i).card ↔
      ∀ i j, i ≠ j → Disjoint (s i) (s j) := by
  classical
  constructor
  · intro heq i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hsub : (s i ∪ s j).card < (s i).card + (s j).card := by
      have hle := Finset.card_union_add_card_inter (s i) (s j)
      have hpos : 0 < (s i ∩ s j).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩
      omega
    have hrest : Finset.univ.biUnion s =
        (s i ∪ s j) ∪ ((Finset.univ.erase i).erase j).biUnion s := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_union, Finset.mem_erase,
        true_and]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hki : k = i
        · exact Or.inl (Or.inl (hki ▸ hk))
        · by_cases hkj : k = j
          · exact Or.inl (Or.inr (hkj ▸ hk))
          · exact Or.inr ⟨k, ⟨hkj, hki, trivial⟩, hk⟩
      · rintro ((hy | hy) | ⟨k, -, hy⟩)
        · exact ⟨i, hy⟩
        · exact ⟨j, hy⟩
        · exact ⟨k, hy⟩
    have hsum : ∑ k : Fin ρ, (s k).card =
        (s i).card + (s j).card + ∑ k ∈ (Finset.univ.erase i).erase j, (s k).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      omega
    have hlt : (Finset.univ.biUnion s).card < ∑ k, (s k).card := by
      rw [hrest, hsum]
      calc ((s i ∪ s j) ∪ ((Finset.univ.erase i).erase j).biUnion s).card
          ≤ (s i ∪ s j).card + (((Finset.univ.erase i).erase j).biUnion s).card :=
            Finset.card_union_le _ _
        _ ≤ (s i ∪ s j).card + ∑ k ∈ (Finset.univ.erase i).erase j, (s k).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ < (s i).card + (s j).card + ∑ k ∈ (Finset.univ.erase i).erase j, (s k).card :=
            Nat.add_lt_add_right hsub _
    omega
  · intro hd
    exact Finset.card_biUnion (fun i _ j _ hij => hd i j hij)

/-- Disjointness of a `CfgSeq` is equivalent to maximal support cardinality `N`. -/
theorem cfgSupport_card_eq_iff {n ρ : ℕ} {a b : Fin ρ → ℕ} {σ : Equiv.Perm (Fin n)}
    (c : CfgSeq a b σ) :
    (cfgSupport c).card = ρ + ∑ i, a i + ∑ i, b i ↔
      (∀ i j, i ≠ j → Disjoint (c.A i) (c.A j)) ∧
      (∀ i j, i ≠ j → Disjoint (c.B i) (c.B j)) ∧
      (∀ i j, Disjoint (c.A i) (c.B j)) ∧
      (∀ i j, c.p i ∉ c.A j) ∧
      (∀ i j, c.p i ∉ c.B j) := by
  classical
  have hsumA : (Finset.univ.biUnion (fun i => c.A i)).card ≤ ∑ i, a i :=
    Finset.card_biUnion_le.trans_eq (by simp [c.hAcard])
  have hsumB : (Finset.univ.biUnion (fun i => c.B i)).card ≤ ∑ i, b i :=
    Finset.card_biUnion_le.trans_eq (by simp [c.hBcard])
  have hP : (Finset.univ.image c.p).card = ρ := by
    rw [Finset.card_image_of_injective _ c.hp.injective, Finset.card_univ, Fintype.card_fin]
  have hu1 : (cfgSupport c).card ≤ (Finset.univ.image c.p).card +
      (Finset.univ.biUnion (fun i => c.A i) ∪ Finset.univ.biUnion (fun i => c.B i)).card :=
    Finset.card_union_le _ _
  have hu2 : (Finset.univ.biUnion (fun i => c.A i) ∪ Finset.univ.biUnion (fun i => c.B i)).card ≤
      (Finset.univ.biUnion (fun i => c.A i)).card + (Finset.univ.biUnion (fun i => c.B i)).card :=
    Finset.card_union_le _ _
  constructor
  · intro heq
    have hAeq : (Finset.univ.biUnion (fun i => c.A i)).card = ∑ i, (c.A i).card := by
      simp only [c.hAcard]; omega
    have hBeq : (Finset.univ.biUnion (fun i => c.B i)).card = ∑ i, (c.B i).card := by
      simp only [c.hBcard]; omega
    have hdAB : Disjoint (Finset.univ.biUnion (fun i => c.A i))
        (Finset.univ.biUnion (fun i => c.B i)) :=
      Finset.card_union_eq_card_add_card.mp (by simp only [c.hAcard, c.hBcard] at hAeq hBeq; omega)
    have hdP : Disjoint (Finset.univ.image c.p)
        (Finset.univ.biUnion (fun i => c.A i) ∪ Finset.univ.biUnion (fun i => c.B i)) :=
      Finset.card_union_eq_card_add_card.mp (by
        have hAB := Finset.card_union_of_disjoint hdAB
        simp only [c.hAcard, c.hBcard] at hAeq hBeq
        unfold cfgSupport at heq
        omega)
    refine ⟨(card_biUnion_eq_sum_iff c.A).mp hAeq, (card_biUnion_eq_sum_iff c.B).mp hBeq, ?_, ?_, ?_⟩
    · intro i j
      exact hdAB.mono (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i))
        (Finset.subset_biUnion_of_mem _ (Finset.mem_univ j))
    · intro i j hmem
      exact Finset.disjoint_left.mp hdP (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩))
    · intro i j hmem
      exact Finset.disjoint_left.mp hdP (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩))
  · rintro ⟨hdA, hdB, hdAB, hPA, hPB⟩
    have hAeq : (Finset.univ.biUnion (fun i => c.A i)).card = ∑ i, a i := by
      rw [(card_biUnion_eq_sum_iff c.A).mpr hdA]; simp [c.hAcard]
    have hBeq : (Finset.univ.biUnion (fun i => c.B i)).card = ∑ i, b i := by
      rw [(card_biUnion_eq_sum_iff c.B).mpr hdB]; simp [c.hBcard]
    have hdAB' : Disjoint (Finset.univ.biUnion (fun i => c.A i))
        (Finset.univ.biUnion (fun i => c.B i)) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hxA
      obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hxB
      exact Finset.disjoint_left.mp (hdAB i j) hxi hxj
    have hdP' : Disjoint (Finset.univ.image c.p)
        (Finset.univ.biUnion (fun i => c.A i) ∪ Finset.univ.biUnion (fun i => c.B i)) := by
      rw [Finset.disjoint_left]
      intro x hxP hxAB
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxP
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hxA; exact hPA i j hxj
      · obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hxB; exact hPB i j hxj
    unfold cfgSupport
    rw [Finset.card_union_of_disjoint hdP', Finset.card_union_of_disjoint hdAB', hP, hAeq, hBeq]
    omega

private noncomputable def cfgToLab {n ρ : ℕ} {a b : Fin ρ → ℕ} {σ : Equiv.Perm (Fin n)}
    (c : CfgSeq a b σ) (x : Fin n) : LehmerSwap.Lab ρ :=
  if hP : ∃ i, c.p i = x then LehmerSwap.labP hP.choose
  else if hA : ∃ i, x ∈ c.A i then LehmerSwap.labA hA.choose
  else if hB : ∃ i, x ∈ c.B i then LehmerSwap.labB hB.choose
  else none

private lemma cfgToLab_iff {n ρ : ℕ} {a b : Fin ρ → ℕ} {σ : Equiv.Perm (Fin n)}
    {c : CfgSeq a b σ} (hc : (cfgSupport c).card = ρ + ∑ i, a i + ∑ i, b i)
    (i : Fin ρ) (x : Fin n) :
    (cfgToLab c x = LehmerSwap.labP i ↔ c.p i = x) ∧
    (cfgToLab c x = LehmerSwap.labA i ↔ x ∈ c.A i) ∧
    (cfgToLab c x = LehmerSwap.labB i ↔ x ∈ c.B i) := by
  classical
  obtain ⟨hdA, hdB, hdAB, hPA, hPB⟩ := (cfgSupport_card_eq_iff c).mp hc
  unfold cfgToLab
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hx
    by_cases hP : ∃ j, c.p j = x
    · rw [dif_pos hP] at hx
      have hij : hP.choose = i := by
        simp only [LehmerSwap.labP, Option.some.injEq, Prod.mk.injEq, and_true] at hx; exact hx
      rw [← hij]; exact hP.choose_spec
    · rw [dif_neg hP] at hx
      by_cases hA : ∃ j, x ∈ c.A j
      · rw [dif_pos hA] at hx; simp [LehmerSwap.labA, LehmerSwap.labP] at hx
      · rw [dif_neg hA] at hx
        by_cases hB : ∃ j, x ∈ c.B j
        · rw [dif_pos hB] at hx; simp [LehmerSwap.labB, LehmerSwap.labP] at hx
        · rw [dif_neg hB] at hx; simp [LehmerSwap.labP] at hx
  · intro hx
    have hP : ∃ j, c.p j = x := ⟨i, hx⟩
    rw [dif_pos hP, c.hp.injective (hP.choose_spec.trans hx.symm)]
  · intro hx
    by_cases hP : ∃ j, c.p j = x
    · rw [dif_pos hP] at hx; simp [LehmerSwap.labP, LehmerSwap.labA] at hx
    · rw [dif_neg hP] at hx
      by_cases hA : ∃ j, x ∈ c.A j
      · rw [dif_pos hA] at hx
        have hij : hA.choose = i := by
          simp only [LehmerSwap.labA, Option.some.injEq, Prod.mk.injEq, and_true] at hx; exact hx
        rw [← hij]; exact hA.choose_spec
      · rw [dif_neg hA] at hx
        by_cases hB : ∃ j, x ∈ c.B j
        · rw [dif_pos hB] at hx; simp [LehmerSwap.labB, LehmerSwap.labA] at hx
        · rw [dif_neg hB] at hx; simp [LehmerSwap.labA] at hx
  · intro hx
    have hP : ¬∃ j, c.p j = x := fun ⟨j, hj⟩ => hPA j i (hj.symm ▸ hx)
    have hA : ∃ j, x ∈ c.A j := ⟨i, hx⟩
    rw [dif_neg hP, dif_pos hA]
    have hij : hA.choose = i := by_contra fun hne =>
      Finset.disjoint_left.mp (hdA _ _ hne) hA.choose_spec hx
    rw [hij]
  · intro hx
    by_cases hP : ∃ j, c.p j = x
    · rw [dif_pos hP] at hx; simp [LehmerSwap.labP, LehmerSwap.labB] at hx
    · rw [dif_neg hP] at hx
      by_cases hA : ∃ j, x ∈ c.A j
      · rw [dif_pos hA] at hx; simp [LehmerSwap.labA, LehmerSwap.labB] at hx
      · rw [dif_neg hA] at hx
        by_cases hB : ∃ j, x ∈ c.B j
        · rw [dif_pos hB] at hx
          have hij : hB.choose = i := by
            simp only [LehmerSwap.labB, Option.some.injEq, Prod.mk.injEq, and_true] at hx; exact hx
          rw [← hij]; exact hB.choose_spec
        · rw [dif_neg hB] at hx; simp [LehmerSwap.labB] at hx
  · intro hx
    have hP : ¬∃ j, c.p j = x := fun ⟨j, hj⟩ => hPB j i (hj.symm ▸ hx)
    have hA : ¬∃ j, x ∈ c.A j := fun ⟨j, hj⟩ => Finset.disjoint_left.mp (hdAB j i) hj hx
    have hB : ∃ j, x ∈ c.B j := ⟨i, hx⟩
    rw [dif_neg hP, dif_neg hA, dif_pos hB]
    have hij : hB.choose = i := by_contra fun hne =>
      Finset.disjoint_left.mp (hdB _ _ hne) hB.choose_spec hx
    rw [hij]

/-- `countCfg` counts `CfgSeq` configurations of maximal support cardinality `N`. -/
theorem countCfg_eq_card_disj {k' ρ : ℕ} (a b : Fin ρ → ℕ) (α : Equiv.Perm (Fin (k' + 1))) :
    LehmerSwap.countCfg ρ a b α =
      (Finset.univ.filter (fun c : CfgSeq a b α =>
        (cfgSupport c).card = ρ + ∑ i, a i + ∑ i, b i)).card := by
  classical
  unfold LehmerSwap.countCfg
  symm
  refine Finset.card_bij (fun c _ => cfgToLab c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i x hx y hy => ?_,
      fun i x y hx hy => ?_, fun i j x y hij hx hy => ?_⟩
    · simp_rw [(cfgToLab_iff hc i _).2.1]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, c.hAcard]
    · simp_rw [(cfgToLab_iff hc i _).2.2]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, c.hBcard]
    · simp_rw [(cfgToLab_iff hc i _).1]
      have : Finset.univ.filter (fun x => c.p i = x) = {c.p i} := by ext x; simp [eq_comm]
      rw [this, Finset.card_singleton]
    · rw [← (cfgToLab_iff hc i y).1.mp hy]
      exact c.hAleft i x ((cfgToLab_iff hc i x).2.1.mp hx)
    · rw [← (cfgToLab_iff hc i y).1.mp hy]
      exact c.hBright i x ((cfgToLab_iff hc i x).2.2.mp hx)
    · rw [← (cfgToLab_iff hc i x).1.mp hx, ← (cfgToLab_iff hc j y).1.mp hy]
      exact c.hp hij
  · intro c₁ hc₁ c₂ hc₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    have hp : c₁.p = c₂.p := funext fun i =>
      ((cfgToLab_iff hc₂ i (c₁.p i)).1.mp
        (congrFun h (c₁.p i) ▸ (cfgToLab_iff hc₁ i (c₁.p i)).1.mpr rfl)).symm
    have hA : c₁.A = c₂.A := funext fun i => Finset.ext fun x =>
      (cfgToLab_iff hc₁ i x).2.1.symm.trans
        ((Iff.of_eq (congrArg (· = LehmerSwap.labA i) (congrFun h x))).trans
          (cfgToLab_iff hc₂ i x).2.1)
    have hB : c₁.B = c₂.B := funext fun i => Finset.ext fun x =>
      (cfgToLab_iff hc₁ i x).2.2.symm.trans
        ((Iff.of_eq (congrArg (· = LehmerSwap.labB i) (congrFun h x))).trans
          (cfgToLab_iff hc₂ i x).2.2)
    cases c₁; cases c₂; simp only [CfgSeq.mk.injEq]; exact ⟨hp, hA, hB⟩
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨hAc, hBc, hPc, hAl, hBr, hPm⟩ := hf
    have hexP : ∀ i, ∃! x, f x = LehmerSwap.labP i := fun i => by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hPc i)
      have hmem : x ∈ Finset.univ.filter (fun z => f z = LehmerSwap.labP i) := by
        rw [hx]; exact Finset.mem_singleton_self x
      refine ⟨x, (Finset.mem_filter.mp hmem).2, fun y hy => ?_⟩
      exact Finset.mem_singleton.mp (hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
    let c : CfgSeq a b α :=
      { p := fun i => (hexP i).choose
        hp := fun i j hij => hPm i j _ _ hij (hexP i).choose_spec.1 (hexP j).choose_spec.1
        A := fun i => Finset.univ.filter (fun x => f x = LehmerSwap.labA i)
        B := fun i => Finset.univ.filter (fun x => f x = LehmerSwap.labB i)
        hAcard := hAc
        hBcard := hBc
        hAleft := fun i x hx => hAl i x (Finset.mem_filter.mp hx).2 _ (hexP i).choose_spec.1
        hBright := fun i x hx => hBr i x _ (Finset.mem_filter.mp hx).2 (hexP i).choose_spec.1 }
    have hc_disj : (cfgSupport c).card = ρ + ∑ i, a i + ∑ i, b i := by
      refine (cfgSupport_card_eq_iff c).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij; rw [Finset.disjoint_left]; intro x hi hj
        have : LehmerSwap.labA i = LehmerSwap.labA j :=
          (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
        simp [LehmerSwap.labA] at this; exact hij this
      · intro i j hij; rw [Finset.disjoint_left]; intro x hi hj
        have : LehmerSwap.labB i = LehmerSwap.labB j :=
          (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
        simp [LehmerSwap.labB] at this; exact hij this
      · intro i j; rw [Finset.disjoint_left]; intro x hi hj
        have : LehmerSwap.labA i = LehmerSwap.labB j :=
          (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
        simp [LehmerSwap.labA, LehmerSwap.labB] at this
      · intro i j hm
        have : LehmerSwap.labP i = LehmerSwap.labA j :=
          (hexP i).choose_spec.1.symm.trans (Finset.mem_filter.mp hm).2
        simp [LehmerSwap.labP, LehmerSwap.labA] at this
      · intro i j hm
        have : LehmerSwap.labP i = LehmerSwap.labB j :=
          (hexP i).choose_spec.1.symm.trans (Finset.mem_filter.mp hm).2
        simp [LehmerSwap.labP, LehmerSwap.labB] at this
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_disj⟩, funext fun x => ?_⟩
    unfold cfgToLab
    by_cases hP : ∃ i, c.p i = x
    · rw [dif_pos hP]
      have hp_eq : f (c.p hP.choose) = LehmerSwap.labP hP.choose := (hexP hP.choose).choose_spec.1
      exact hp_eq.symm.trans (congrArg f hP.choose_spec)
    · rw [dif_neg hP]
      by_cases hA : ∃ i, x ∈ c.A i
      · rw [dif_pos hA]; exact (Finset.mem_filter.mp hA.choose_spec).2.symm
      · rw [dif_neg hA]
        by_cases hB : ∃ i, x ∈ c.B i
        · rw [dif_pos hB]; exact (Finset.mem_filter.mp hB.choose_spec).2.symm
        · rw [dif_neg hB]
          cases hfx : f x with
          | none => rfl
          | some p =>
            obtain ⟨i, t⟩ := p
            fin_cases t
            · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩ hA
            · exact absurd ⟨i, ((hexP i).choose_spec.2 x hfx).symm⟩ hP
            · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩ hB

private lemma sum_mul_occClassical_eq {n u : ℕ} (g : Equiv.Perm (Fin u) → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ α : Equiv.Perm (Fin u), g α * LehmerHomomesy.occClassical α σ =
      ∑ T ∈ Finset.powersetCard u (Finset.univ : Finset (Fin n)),
        if hT : T.card = u then g (LehmerHomomesy.stdPerm (T.orderEmbOfFin hT).toEmbedding σ)
        else 0 := by
  classical
  have hocc : ∀ α : Equiv.Perm (Fin u), g α * LehmerHomomesy.occClassical α σ =
      ∑ idx : Fin u → Fin n,
        if LehmerHomomesy.isOccGen α (fun _ => false) σ idx then g α else 0 := fun α => by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  simp_rw [hocc]; rw [Finset.sum_comm]
  have hfilt : (∑ idx : Fin u → Fin n, ∑ α : Equiv.Perm (Fin u),
        if LehmerHomomesy.isOccGen α (fun _ => false) σ idx then g α else 0) =
      ∑ idx ∈ (Finset.univ : Finset (Fin u → Fin n)).filter StrictMono,
        ∑ α : Equiv.Perm (Fin u),
          if LehmerHomomesy.isOccGen α (fun _ => false) σ idx then g α else 0 := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact Finset.sum_eq_zero fun α _ => if_neg fun ho => hnot ho.1
  rw [hfilt]; symm
  refine Finset.sum_bij (fun T (hT : T ∈ Finset.powersetCard u Finset.univ) =>
      (T.orderEmbOfFin (Finset.mem_powersetCard.mp hT).2 : Fin u → Fin n)) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (T.orderEmbOfFin (Finset.mem_powersetCard.mp hT).2).strictMono⟩
  · intro T₁ hT₁ T₂ hT₂ h
    have e1 : Finset.univ.image (T₁.orderEmbOfFin (Finset.mem_powersetCard.mp hT₁).2) = T₁ := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]
    have e2 : Finset.univ.image (T₂.orderEmbOfFin (Finset.mem_powersetCard.mp hT₂).2) = T₂ := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]
    rw [← e1, ← e2, h]
  · intro idx hidx
    have hm : StrictMono idx := (Finset.mem_filter.mp hidx).2
    have hc : (Finset.univ.image idx).card = u := by
      rw [Finset.card_image_of_injective _ hm.injective, Finset.card_univ, Fintype.card_fin]
    exact ⟨Finset.univ.image idx, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩,
      (Finset.orderEmbOfFin_unique hc
        (fun x => Finset.mem_image_of_mem idx (Finset.mem_univ x)) hm).symm⟩
  · intro T hT
    have hc : T.card = u := (Finset.mem_powersetCard.mp hT).2
    have hmono := (T.orderEmbOfFin hc).strictMono
    rw [dif_pos hc]
    simp only [LehmerHomomesy.isOccGen_classical_iff σ _ hmono, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rfl

/-- Step 3: summing `countCfg` over `k`-patterns equals `C(n - N, k - N)` times
the sum of `suppCfg` over `N`-patterns. -/
theorem sum_cntFun_eq_choose_mul_supp {n ρ k' : ℕ} (a b : Fin ρ → ℕ)
    (hN : ρ + ∑ i, a i + ∑ i, b i ≤ k' + 1) (σ : Equiv.Perm (Fin n)) :
    ∑ α : Equiv.Perm (Fin (k' + 1)),
      LehmerSwap.cntFun (K := ℂ) (m := k') ρ a b α * (LehmerHomomesy.occClassical α σ : ℂ) =
    ((n - (ρ + ∑ i, a i + ∑ i, b i)).choose (k' + 1 - (ρ + ∑ i, a i + ∑ i, b i)) : ℂ) *
      ∑ α : Equiv.Perm (Fin (ρ + ∑ i, a i + ∑ i, b i)),
        (suppCfg a b α : ℂ) * (LehmerHomomesy.occClassical α σ : ℂ) := by
  classical
  set N := ρ + ∑ i, a i + ∑ i, b i
  set k := k' + 1
  change ∑ α : Equiv.Perm (Fin k), (LehmerSwap.countCfg ρ a b α : ℂ) *
      (LehmerHomomesy.occClassical α σ : ℂ) =
    ((n - N).choose (k - N) : ℂ) * ∑ α : Equiv.Perm (Fin N),
      (suppCfg a b α : ℂ) * (LehmerHomomesy.occClassical α σ : ℂ)
  norm_cast
  have hT_card : ∀ (T : Finset (Fin n)) (hT : T.card = k),
      LehmerSwap.countCfg ρ a b (LehmerHomomesy.stdPerm (T.orderEmbOfFin hT).toEmbedding σ) =
        (Finset.univ.filter (fun c : CfgSeq a b σ =>
          (cfgSupport c).card = N ∧ cfgSupport c ⊆ T)).card := by
    intro T hT
    set ι : Fin k ↪o Fin n := T.orderEmbOfFin hT
    have himg : Finset.univ.image ι = T := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]
    rw [countCfg_eq_card_disj]
    refine Finset.card_bij (fun c' _ => cfgLift a b ι rfl c') ?_ ?_ ?_
    · intro c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
      rw [cfgSupport_cfgLift, Finset.card_image_of_injective _ ι.injective, hc']
      exact ⟨rfl, (Finset.image_subset_image (Finset.subset_univ _)).trans himg.le⟩
    · intro c₁ _ c₂ _ h
      have hA : ∀ i, c₁.A i = c₂.A i := fun i =>
        Finset.image_injective ι.injective (congrFun (congrArg CfgSeq.A h) i)
      have hB : ∀ i, c₁.B i = c₂.B i := fun i =>
        Finset.image_injective ι.injective (congrFun (congrArg CfgSeq.B h) i)
      have hp : ∀ i, c₁.p i = c₂.p i := fun i =>
        ι.injective (congrFun (congrArg CfgSeq.p h) i)
      cases c₁; cases c₂; simp only [CfgSeq.mk.injEq]
      exact ⟨funext hp, funext hA, funext hB⟩
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hsub : cfgSupport c ⊆ Finset.univ.image ι := hc.2.trans himg.symm.le
      refine ⟨cfgRestrict a b ι rfl c hsub, ?_, cfgLift_cfgRestrict a b ι rfl c hsub⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq := cfgSupport_cfgLift a b ι rfl (cfgRestrict a b ι rfl c hsub)
      rw [cfgLift_cfgRestrict] at heq
      rw [← Finset.card_image_of_injective _ ι.injective, ← heq, hc.1]
  calc ∑ α : Equiv.Perm (Fin k), LehmerSwap.countCfg ρ a b α * LehmerHomomesy.occClassical α σ
      = ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (Finset.univ.filter (fun c : CfgSeq a b σ =>
            (cfgSupport c).card = N ∧ cfgSupport c ⊆ T)).card := by
        rw [sum_mul_occClassical_eq]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hc : T.card = k := (Finset.mem_powersetCard.mp hT).2
        rw [dif_pos hc, hT_card T hc]
    _ = ∑ c ∈ Finset.univ.filter (fun c : CfgSeq a b σ => (cfgSupport c).card = N),
          ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
            (fun T => cfgSupport c ⊆ T)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hcN : (cfgSupport c).card = N <;> simp [hcN]
    _ = (n - N).choose (k - N) *
          (Finset.univ.filter (fun c : CfgSeq a b σ => (cfgSupport c).card = N)).card := by
        have hconst : ∀ c ∈ Finset.univ.filter (fun c : CfgSeq a b σ => (cfgSupport c).card = N),
            ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
              (fun T => cfgSupport c ⊆ T)).card = (n - N).choose (k - N) := by
          intro c hc
          have hcN : (cfgSupport c).card = N := (Finset.mem_filter.mp hc).2
          rw [Finset.card_filter_powersetCard_subset (cfgSupport c) Finset.univ k
            (Finset.subset_univ _) (by omega), Finset.card_univ, Fintype.card_fin, hcN]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (n - N).choose (k - N) * ∑ α : Equiv.Perm (Fin N),
          suppCfg a b α * LehmerHomomesy.occClassical α σ := by
        congr 1
        rw [Finset.card_eq_sum_card_fiberwise (f := fun c : CfgSeq a b σ => cfgSupport c)
          (t := Finset.powersetCard N Finset.univ) (fun c hc => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩))]
        rw [sum_mul_occClassical_eq]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hc : S.card = N := (Finset.mem_powersetCard.mp hS).2
        rw [dif_pos hc, ← card_cfgSupport_eq a b σ S hc]
        congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro h; rw [h]; exact hc

private lemma zeta_pow_self {ξ : ℤ} {m : ℕ} (hm : 0 < m) : zeta ξ m ^ m = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Complex.exp_eq_one_iff]
  exact ⟨-ξ, by field_simp [hm']; push_cast; ring⟩

private lemma zeta_ne_one {ξ : ℤ} {m : ℕ} (hξ : ξ ≠ 0) (hm : ξ.natAbs < m) : zeta ξ m ≠ 1 := by
  unfold zeta
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨t, ht⟩ := h
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have h1 : (-(ξ : ℂ)) = (t : ℂ) * (m : ℂ) := by
    have := congrArg (· * (m : ℂ)) ht
    field_simp [hm', hpi] at this
    linear_combination this
  have hZ : -ξ = t * (m : ℤ) := by exact_mod_cast h1
  have hdvd : (m : ℤ) ∣ ξ := ⟨-t, by linear_combination -hZ⟩
  have hle : m ≤ ξ.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hξ) (Int.natCast_dvd_natCast.mp (by
    rw [← Int.natAbs_natCast m]; exact Int.dvd_natAbs.mpr hdvd))
  omega

private lemma sum_zeta_pow_eq_zero {ξ : ℤ} {m : ℕ} (hξ : ξ ≠ 0) (hm : ξ.natAbs < m) :
    ∑ ℓ ∈ Finset.range m, zeta ξ m ^ ℓ = 0 := by
  have hne : zeta ξ m ≠ 1 := zeta_ne_one hξ hm
  rw [geom_sum_eq hne, zeta_pow_self (by omega), sub_self, zero_div]

private lemma prod_sub_eq_factorial (n : ℕ) :
    ∏ q : Fin n, ((n - q.1 : ℕ) : ℂ) = (n.factorial : ℂ) := by
  have h : ∏ q : Fin n, (n - q.1) = n.factorial := by
    have hc := LehmerHomomesy.card_lehmerCode n
    rw [Fintype.card_pi] at hc
    simpa only [Fintype.card_fin] using hc
  exact_mod_cast h

private lemma avg_prod_lehmerCode {n : ℕ} (f : (q : Fin n) → Fin (n - q.1) → ℂ) :
    ((n.factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∏ q : Fin n, f q (LehmerHomomesy.lehmerCodeOf σ q) =
      ∏ q : Fin n, ((n - q.1 : ℕ) : ℂ)⁻¹ * ∑ d : Fin (n - q.1), f q d := by
  have hsum : ∑ σ : Equiv.Perm (Fin n), ∏ q : Fin n, f q (LehmerHomomesy.lehmerCodeOf σ q) =
      ∏ q : Fin n, ∑ d : Fin (n - q.1), f q d := by
    rw [show (∑ σ : Equiv.Perm (Fin n), ∏ q : Fin n, f q (LehmerHomomesy.lehmerCodeOf σ q)) =
        ∑ c : LehmerHomomesy.LehmerCode n, ∏ q : Fin n, f q (c q) from
      Equiv.sum_comp (LehmerHomomesy.lehmerEquiv n) (fun c => ∏ q : Fin n, f q (c q))]
    rw [Fintype.prod_sum]
  rw [hsum, Finset.prod_mul_distrib, Finset.prod_inv_distrib, prod_sub_eq_factorial]

/-- Step 4: exact expectation of `looseCfg * charP` when all frequencies are non-trivial. -/
private theorem exp_looseCfg_mul_charP {n ρ r : ℕ} (a b : Fin ρ → ℕ) (hr : ρ ≤ r)
    (m : Fin r → ℕ) (ξ : Fin r → ℤ) (hξ : ∀ j, ξ j ≠ 0)
    (hanti : StrictAnti m) (hpos : ∀ j, 1 ≤ m j) (hlt : ∀ j, m j < n)
    (hbig : ∀ j, (ξ j).natAbs < m j) :
    ((n.factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        (looseCfg a b σ : ℂ) * charP m ξ σ =
      if h : ρ = r then
        ∏ i : Fin ρ, ((n - m (Fin.cast h i)).choose (a i) : ℂ) *
          (((m (Fin.cast h i) : ℕ) : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range (m (Fin.cast h i)),
            (ℓ.choose (b i) : ℂ) * zeta (ξ (Fin.cast h i)) (m (Fin.cast h i)) ^ ℓ)
      else 0 := by
  classical
  let P : Fin r → Fin n := fun j => ⟨n - m j, by have := hpos j; have := hlt j; omega⟩
  have hPmono : StrictMono P := fun j₁ j₂ h => by
    have := hanti h; have := hlt j₁; have := hlt j₂
    change n - m j₁ < n - m j₂; omega
  have hdig : ∀ (σ : Equiv.Perm (Fin n)) (q : Fin n),
      digit σ q.1 = (LehmerHomomesy.lehmerCodeOf σ q).1 := fun σ q => by
    unfold digit; rw [dif_pos q.2]
  have hchar : ∀ σ : Equiv.Perm (Fin n),
      charP m ξ σ = ∏ j : Fin r, zeta (ξ j) (m j) ^ (LehmerHomomesy.lehmerCodeOf σ (P j)).1 := fun σ => by
    unfold charP
    exact Finset.prod_congr rfl fun j _ => by rw [show n - m j = (P j).1 from rfl, hdig]
  have hloose : ∀ σ : Equiv.Perm (Fin n),
      (looseCfg a b σ : ℂ) = ∑ p ∈ (Finset.univ : Finset (Fin ρ → Fin n)).filter StrictMono,
        ∏ i : Fin ρ, ((p i).1.choose (a i) : ℂ) *
          ((LehmerHomomesy.lehmerCodeOf σ (p i)).1.choose (b i) : ℂ) := fun σ => by
    unfold looseCfg; push_cast
    refine Finset.sum_congr rfl fun p _ => Finset.prod_congr rfl fun i _ => ?_
    rw [hdig]
  have hterm : ∀ (p : Fin ρ → Fin n) (hp : StrictMono p),
      ((n.factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        (∏ i : Fin ρ, ((p i).1.choose (a i) : ℂ) *
          ((LehmerHomomesy.lehmerCodeOf σ (p i)).1.choose (b i) : ℂ)) * charP m ξ σ =
      if hsub : ∀ j : Fin r, ∃ i : Fin ρ, p i = P j then
        ∏ j : Fin r,
          let i := (hsub j).choose
          ((n - m j).choose (a i) : ℂ) *
            (((m j : ℕ) : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range (m j),
              (ℓ.choose (b i) : ℂ) * zeta (ξ j) (m j) ^ ℓ)
      else 0 := by
    intro p hp
    let f : (q : Fin n) → Fin (n - q.1) → ℂ := fun q d =>
      (if h : ∃ i : Fin ρ, p i = q then (q.1.choose (a h.choose) : ℂ) * (d.1.choose (b h.choose) : ℂ) else 1) *
      (if h : ∃ j : Fin r, P j = q then zeta (ξ h.choose) (m h.choose) ^ d.1 else 1)
    have hprod_eq : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin ρ, ((p i).1.choose (a i) : ℂ) *
          ((LehmerHomomesy.lehmerCodeOf σ (p i)).1.choose (b i) : ℂ)) * charP m ξ σ =
        ∏ q : Fin n, f q (LehmerHomomesy.lehmerCodeOf σ q) := fun σ => by
      rw [hchar σ]
      have h1 : (∏ q : Fin n, if h : ∃ i : Fin ρ, p i = q then
            (q.1.choose (a h.choose) : ℂ) * ((LehmerHomomesy.lehmerCodeOf σ q).1.choose (b h.choose) : ℂ)
            else 1) =
          ∏ i : Fin ρ, ((p i).1.choose (a i) : ℂ) *
            ((LehmerHomomesy.lehmerCodeOf σ (p i)).1.choose (b i) : ℂ) := by
        rw [show (∏ q : Fin n, if h : ∃ i : Fin ρ, p i = q then
              (q.1.choose (a h.choose) : ℂ) * ((LehmerHomomesy.lehmerCodeOf σ q).1.choose (b h.choose) : ℂ)
              else 1) =
            ∏ q ∈ Finset.univ.filter (fun q : Fin n => ∃ i : Fin ρ, p i = q),
              if h : ∃ i : Fin ρ, p i = q then
                (q.1.choose (a h.choose) : ℂ) * ((LehmerHomomesy.lehmerCodeOf σ q).1.choose (b h.choose) : ℂ)
              else 1 from by
          symm
          refine Finset.prod_subset (Finset.filter_subset _ _) fun q _ hnot => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            exact dif_neg hnot]
        symm
        refine Finset.prod_bij (fun i _ => p i)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩)
          (fun _ _ _ _ h => hp.injective h)
          (fun q hq => by
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hq).2
            exact ⟨i, Finset.mem_univ _, hi⟩)
          (fun i _ => by
            have hex : ∃ i', p i' = p i := ⟨i, rfl⟩
            rw [dif_pos hex, hp.injective hex.choose_spec])
      have h2 : (∏ q : Fin n, if h : ∃ j : Fin r, P j = q then
            zeta (ξ h.choose) (m h.choose) ^ (LehmerHomomesy.lehmerCodeOf σ q).1 else 1) =
          ∏ j : Fin r, zeta (ξ j) (m j) ^ (LehmerHomomesy.lehmerCodeOf σ (P j)).1 := by
        rw [show (∏ q : Fin n, if h : ∃ j : Fin r, P j = q then
              zeta (ξ h.choose) (m h.choose) ^ (LehmerHomomesy.lehmerCodeOf σ q).1 else 1) =
            ∏ q ∈ Finset.univ.filter (fun q : Fin n => ∃ j : Fin r, P j = q),
              if h : ∃ j : Fin r, P j = q then
                zeta (ξ h.choose) (m h.choose) ^ (LehmerHomomesy.lehmerCodeOf σ q).1 else 1 from by
          symm
          refine Finset.prod_subset (Finset.filter_subset _ _) fun q _ hnot => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            exact dif_neg hnot]
        symm
        refine Finset.prod_bij (fun j _ => P j)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩)
          (fun _ _ _ _ h => hPmono.injective h)
          (fun q hq => by
            obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hq).2
            exact ⟨j, Finset.mem_univ _, hj⟩)
          (fun j _ => by
            have hex : ∃ j', P j' = P j := ⟨j, rfl⟩
            rw [dif_pos hex, hPmono.injective hex.choose_spec])
      simp only [f, Finset.prod_mul_distrib, h1, h2]
    simp_rw [hprod_eq]
    rw [avg_prod_lehmerCode]
    by_cases hsub : ∀ j : Fin r, ∃ i : Fin ρ, p i = P j
    · rw [dif_pos hsub]
      have hsub' : ∀ q : Fin n, (∃ i : Fin ρ, p i = q) → (∃ j : Fin r, P j = q) → True := fun _ _ _ => trivial
      have hnon : ∀ q : Fin n, (¬∃ j : Fin r, P j = q) → (¬∃ i : Fin ρ, p i = q) →
          ((n - q.1 : ℕ) : ℂ)⁻¹ * ∑ d : Fin (n - q.1), f q d = 1 := fun q hj hi => by
        simp only [f, dif_neg hi, dif_neg hj, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hne : ((n - q.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := q.2; omega)
        exact inv_mul_cancel₀ hne
      by_cases heq_img : ∀ i : Fin ρ, ∃ j : Fin r, P j = p i
      · rw [show (∏ q : Fin n, ((n - q.1 : ℕ) : ℂ)⁻¹ * ∑ d : Fin (n - q.1), f q d) =
            ∏ q ∈ Finset.univ.filter (fun q : Fin n => ∃ j : Fin r, P j = q),
              ((n - q.1 : ℕ) : ℂ)⁻¹ * ∑ d : Fin (n - q.1), f q d from by
          symm
          refine Finset.prod_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          exact hnon q hnot (fun ⟨i, hi⟩ => hnot (hi ▸ heq_img i))]
        symm
        refine Finset.prod_bij (fun j _ => P j)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩)
          (fun _ _ _ _ h => hPmono.injective h)
          (fun q hq => by
            obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hq).2
            exact ⟨j, Finset.mem_univ _, hj⟩)
          (fun j _ => ?_)
        have hPj : ∃ j', P j' = P j := ⟨j, rfl⟩
        have hpi : ∃ i, p i = P j := hsub j
        have hqsub : n - (P j).1 = m j := by change n - (n - m j) = m j; have := hlt j; omega
        have hPval : (P j).1 = n - m j := rfl
        simp only [f, dif_pos hpi, dif_pos hPj, hPmono.injective hPj.choose_spec]
        rw [hPval]
        have hsum_eq : ∑ d : Fin (n - (n - m j)),
              (((n - m j).choose (a hpi.choose) : ℂ) * (d.1.choose (b hpi.choose) : ℂ)) *
                zeta (ξ j) (m j) ^ d.1 =
            ((n - m j).choose (a hpi.choose) : ℂ) *
              ∑ ℓ ∈ Finset.range (m j), (ℓ.choose (b hpi.choose) : ℂ) * zeta (ξ j) (m j) ^ ℓ := by
          rw [show (∑ d : Fin (n - (n - m j)),
              (((n - m j).choose (a hpi.choose) : ℂ) * (d.1.choose (b hpi.choose) : ℂ)) *
                zeta (ξ j) (m j) ^ d.1) =
            ∑ d : Fin (m j),
              (((n - m j).choose (a hpi.choose) : ℂ) * (d.1.choose (b hpi.choose) : ℂ)) *
                zeta (ξ j) (m j) ^ d.1 from
            Fintype.sum_equiv (finCongr hqsub) _ _ fun _ => rfl]
          rw [Fin.sum_univ_eq_sum_range (fun ℓ =>
            (((n - m j).choose (a hpi.choose) : ℂ) * (ℓ.choose (b hpi.choose) : ℂ)) *
              zeta (ξ j) (m j) ^ ℓ) (m j), Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsum_eq, show n - (n - m j) = m j from hqsub]
        ring
      · -- Unreachable: `∀ j, ∃ i, p i = P j` is used under `ρ ≤ r` so actually `card (image P) ≤ card (image p)`.
        -- This branch has `∃ i, p i ∉ range P`, which cannot happen when `ρ ≤ r`.
        exfalso
        obtain ⟨i₀, hi₀⟩ := not_forall.mp heq_img
        have hsub_img : Finset.univ.image P ⊂ Finset.univ.image p := by
          refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
          · intro q hq; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
            obtain ⟨i, hi⟩ := hsub j; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
          · exact ⟨p i₀, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun hmem => by
              obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem; exact hi₀ ⟨j, hj⟩⟩
        have := Finset.card_lt_card hsub_img
        rw [Finset.card_image_of_injective _ hPmono.injective,
            Finset.card_image_of_injective _ hp.injective,
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at this
        exact absurd this (by omega)
    · rw [dif_neg hsub]
      push_neg at hsub
      obtain ⟨j₀, hj₀⟩ := hsub
      refine Finset.prod_eq_zero (Finset.mem_univ (P j₀)) ?_
      have hPj : ∃ j, P j = P j₀ := ⟨j₀, rfl⟩
      have hnp : ¬∃ i : Fin ρ, p i = P j₀ := fun ⟨i, hi⟩ => hj₀ i hi
      simp only [f, dif_neg hnp, dif_pos hPj, hPmono.injective hPj.choose_spec, one_mul]
      have hqsub : n - (P j₀).1 = m j₀ := by change n - (n - m j₀) = m j₀; have := hlt j₀; omega
      rw [show ∑ d : Fin (n - (P j₀).1), zeta (ξ j₀) (m j₀) ^ d.1 =
          ∑ ℓ ∈ Finset.range (m j₀), zeta (ξ j₀) (m j₀) ^ ℓ by
        rw [← Fin.sum_univ_eq_sum_range (fun ℓ => zeta (ξ j₀) (m j₀) ^ ℓ) (m j₀)]
        exact Fintype.sum_equiv (finCongr hqsub) _ _ fun _ => rfl]
      rw [sum_zeta_pow_eq_zero (hξ j₀) (hbig j₀), mul_zero]
  -- Wait: the `exfalso` above needs `hr : ρ ≤ r`! Add `(hr : ρ ≤ r)` as parameter.
  simp_rw [hloose, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hsum_eq : ∑ p ∈ (Finset.univ : Finset (Fin ρ → Fin n)).filter StrictMono,
      ((n.factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        (∏ i : Fin ρ, ((p i).1.choose (a i) : ℂ) *
          ((LehmerHomomesy.lehmerCodeOf σ (p i)).1.choose (b i) : ℂ)) * charP m ξ σ =
      ∑ p ∈ (Finset.univ : Finset (Fin ρ → Fin n)).filter StrictMono,
        if hsub : ∀ j : Fin r, ∃ i : Fin ρ, p i = P j then
          ∏ j : Fin r,
            let i := (hsub j).choose
            ((n - m j).choose (a i) : ℂ) *
              (((m j : ℕ) : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range (m j),
                (ℓ.choose (b i) : ℂ) * zeta (ξ j) (m j) ^ ℓ)
        else 0 :=
    Finset.sum_congr rfl fun p hp => hterm p (Finset.mem_filter.mp hp).2
  rw [hsum_eq]
  by_cases hρr : ρ = r
  · rw [dif_pos hρr]
    subst hρr
    rw [Finset.sum_eq_single P]
    · have hsubP : ∀ j : Fin ρ, ∃ i : Fin ρ, P i = P j := fun j => ⟨j, rfl⟩
      rw [dif_pos hsubP]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hPmono.injective (hsubP i).choose_spec, Fin.cast_refl, id_eq]
    · intro p hp hne
      have hpm : StrictMono p := (Finset.mem_filter.mp hp).2
      by_cases hsub : ∀ j : Fin ρ, ∃ i : Fin ρ, p i = P j
      · exfalso; apply hne
        have hsub_img : Finset.univ.image P ⊆ Finset.univ.image p := fun q hq => by
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
          obtain ⟨i, hi⟩ := hsub j; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
        have heq : Finset.univ.image P = Finset.univ.image p :=
          Finset.eq_of_subset_of_card_le hsub_img (by
            rw [Finset.card_image_of_injective _ hpm.injective,
                Finset.card_image_of_injective _ hPmono.injective])
        have hc : (Finset.univ.image p).card = ρ := by
          rw [Finset.card_image_of_injective _ hpm.injective, Finset.card_univ, Fintype.card_fin]
        exact (Finset.orderEmbOfFin_unique hc (fun x => Finset.mem_image_of_mem p (Finset.mem_univ x)) hpm).trans
          (Finset.orderEmbOfFin_unique hc (fun x => heq ▸ Finset.mem_image_of_mem P (Finset.mem_univ x)) hPmono).symm
      · exact dif_neg hsub
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPmono⟩) hnot
  · rw [dif_neg hρr]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpm : StrictMono p := (Finset.mem_filter.mp hp).2
    have hns : ¬∀ j : Fin r, ∃ i : Fin ρ, p i = P j := fun hsub => by
      have hsub_img : Finset.univ.image P ⊆ Finset.univ.image p := fun q hq => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨i, hi⟩ := hsub j; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
      have := Finset.card_le_card hsub_img
      rw [Finset.card_image_of_injective _ hPmono.injective,
          Finset.card_image_of_injective _ hpm.injective,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at this
      omega
    exact dif_neg hns

private lemma tendsto_choose_sub_div_pow (a : ℕ) (y : ℝ) (hy1 : y < 1) (m : ℕ → ℕ)
    (hlim : Tendsto (fun n => (m n : ℝ) / n) atTop (nhds y)) :
    Tendsto (fun n : ℕ => ((n - m n).choose a : ℂ) / (n : ℂ) ^ a) atTop
      (nhds ((1 - (y : ℂ)) ^ a / (a.factorial : ℂ))) := by
  have hdesc : Tendsto (fun n : ℕ => ((n - m n).descFactorial a : ℂ) / (n : ℂ) ^ a) atTop
      (nhds ((1 - (y : ℂ)) ^ a)) := by
    have hev : (fun n : ℕ => ((n - m n).descFactorial a : ℂ) / (n : ℂ) ^ a) =ᶠ[atTop]
        (fun n : ℕ => ∏ j ∈ Finset.range a,
          (((n - m n - j : ℕ) : ℂ) / (n : ℂ))) := by
      filter_upwards with n
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_range]
    rw [tendsto_congr' hev]
    have hfac : ∀ j ∈ Finset.range a,
        Tendsto (fun n : ℕ => ((n - m n - j : ℕ) : ℂ) / (n : ℂ)) atTop (nhds (1 - (y : ℂ))) := by
      intro j _
      have hlimC : Tendsto (fun n : ℕ => ((m n : ℝ) / n : ℂ)) atTop (nhds (y : ℂ)) := by
        have h := (Complex.continuous_ofReal.tendsto y).comp hlim
        simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using h
      have hj0 : Tendsto (fun n : ℕ => (j : ℂ) / (n : ℂ)) atTop (nhds 0) := by
        have hr : Tendsto (fun n : ℕ => (j : ℝ) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h := (Complex.continuous_ofReal.tendsto 0).comp hr
        simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast,
          Complex.ofReal_zero] using h
      have htarget : Tendsto (fun n : ℕ => (1 : ℂ) - ((m n : ℝ) / n : ℂ) - (j : ℂ) / (n : ℂ))
          atTop (nhds (1 - (y : ℂ))) := by
        simpa using (tendsto_const_nhds.sub hlimC).sub hj0
      have hsub_ev : ∀ᶠ n in atTop, m n + j ≤ n := by
        have hlt1 : ∀ᶠ n in atTop, (m n : ℝ) / n < (1 + y) / 2 :=
          hlim.eventually (gt_mem_nhds (by linarith))
        have hbig : ∀ᶠ n : ℕ in atTop, (2 * j : ℝ) / (1 - y) ≤ (n : ℝ) :=
          tendsto_natCast_atTop_atTop.eventually_ge_atTop _
        filter_upwards [hlt1, hbig, Filter.eventually_ge_atTop 1] with n hn1 hnb hn0
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
        have h1 : (m n : ℝ) < (1 + y) / 2 * n := (div_lt_iff₀ hnpos).mp hn1
        have h2 : (2 * j : ℝ) ≤ (1 - y) * n := by
          have := (div_le_iff₀ (show (0 : ℝ) < 1 - y by linarith)).mp hnb
          linarith
        have : (m n + j : ℝ) ≤ n := by linarith
        exact_mod_cast this
      refine htarget.congr' ?_
      filter_upwards [hsub_ev, Filter.eventually_ge_atTop 1] with n hnj hn0
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((n - m n - j : ℕ) : ℂ) = (n : ℂ) - (m n : ℂ) - (j : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      rw [hcast]
      push_cast
      field_simp [hn_ne]
    simpa only [Finset.prod_const, Finset.card_range] using tendsto_finsetProd _ hfac
  have hfac_ne : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos a).ne'
  refine (hdesc.div_const (a.factorial : ℂ)).congr' ?_
  filter_upwards with n
  have hch : ((n - m n).descFactorial a : ℂ) = (a.factorial : ℂ) * ((n - m n).choose a : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n - m n) a
  rw [hch]
  field_simp [hfac_ne]

private lemma pow_sub_descFactorial_le (ℓ b : ℕ) :
    ℓ.descFactorial b ≤ ℓ ^ b ∧ ℓ ^ b - ℓ.descFactorial b ≤ b ^ 2 * ℓ ^ (b - 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · have hle : ℓ.descFactorial (b + 1) ≤ ℓ ^ (b + 1) := by
        rw [Nat.descFactorial_succ, pow_succ']
        exact Nat.mul_le_mul (Nat.sub_le _ _) ih.1
      refine ⟨hle, ?_⟩
      by_cases hℓ : ℓ < b
      · have hz : ℓ.descFactorial (b + 1) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [hz, Nat.sub_zero, Nat.add_sub_cancel, pow_succ']
        have h1 : ℓ ≤ (b + 1) ^ 2 := by nlinarith
        exact Nat.mul_le_mul_right _ h1
      · rw [Nat.descFactorial_succ, Nat.add_sub_cancel, pow_succ']
        have hstep : ℓ * ℓ ^ b - (ℓ - b) * ℓ.descFactorial b ≤
            ℓ * (ℓ ^ b - ℓ.descFactorial b) + b * ℓ.descFactorial b := by
          have h1 : ℓ * ℓ.descFactorial b =
              (ℓ - b) * ℓ.descFactorial b + b * ℓ.descFactorial b := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          have h2 : ℓ * ℓ ^ b =
              ℓ * (ℓ ^ b - ℓ.descFactorial b) + ℓ * ℓ.descFactorial b := by
            rw [← mul_add, Nat.sub_add_cancel ih.1]
          omega
        have hpow : ℓ * ℓ ^ (b - 1) = ℓ ^ b := by
          cases b with
          | zero => contradiction
          | succ k => simp [pow_succ']
        calc ℓ * ℓ ^ b - (ℓ - b) * ℓ.descFactorial b
            ≤ ℓ * (ℓ ^ b - ℓ.descFactorial b) + b * ℓ.descFactorial b := hstep
          _ ≤ ℓ * (b ^ 2 * ℓ ^ (b - 1)) + b * ℓ ^ b :=
              Nat.add_le_add (Nat.mul_le_mul_left _ ih.2) (Nat.mul_le_mul_left _ ih.1)
          _ = (b ^ 2 + b) * ℓ ^ b := by
              rw [show ℓ * (b ^ 2 * ℓ ^ (b - 1)) = b ^ 2 * (ℓ * ℓ ^ (b - 1)) by ring,
                hpow, add_mul]
          _ ≤ (b + 1) ^ 2 * ℓ ^ b := Nat.mul_le_mul_right _ (by nlinarith)

private lemma pow_sub_pow_le_mul {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (b : ℕ) :
    v ^ b - u ^ b ≤ b * (v - u) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hub : u ^ b ≤ 1 := pow_le_one₀ hu (huv.trans hv)
    have hvb : v ^ b ≤ 1 := pow_le_one₀ (hu.trans huv) hv
    have h1 : v ^ (b + 1) - u ^ (b + 1) = v * (v ^ b - u ^ b) + (v - u) * u ^ b := by
      ring
    have h2 : v * (v ^ b - u ^ b) ≤ 1 * ((b : ℝ) * (v - u)) := by
      have hnn : 0 ≤ v ^ b - u ^ b := sub_nonneg.mpr (pow_le_pow_left₀ hu huv b)
      exact mul_le_mul hv ih hnn (by norm_num)
    have h3 : (v - u) * u ^ b ≤ (v - u) * 1 :=
      mul_le_mul_of_nonneg_left hub (sub_nonneg.mpr huv)
    push_cast
    linarith

private lemma norm_exp_neg_two_pi_I_mul (ξ : ℤ) (x : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ)) * (x : ℂ))‖ = 1 := by
  rw [show -(2 * Real.pi * Complex.I * (ξ : ℂ)) * (x : ℂ) =
      ((-2 * Real.pi * (ξ : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma zeta_pow_eq_exp (ξ : ℤ) {M : ℕ} (hM : 0 < M) (ℓ : ℕ) :
    zeta ξ M ^ ℓ = Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ)) * (((ℓ : ℝ) / M : ℝ) : ℂ)) := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM']

private lemma riemann_sum_bound (b : ℕ) (hb : 1 ≤ b) (ξ : ℤ) {M : ℕ} (hM : 0 < M) :
    ‖(M : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M, ((ℓ.choose b : ℂ) / (M : ℂ) ^ b) * zeta ξ M ^ ℓ -
        (b.factorial : ℂ)⁻¹ * ∫ x in (0:ℝ)..1,
          (x : ℂ) ^ b * Complex.exp (-(2 * Real.pi * Complex.I * ξ) * x)‖ ≤
      ((b : ℝ) ^ 2 + b + 2 * Real.pi * |(ξ : ℝ)|) / M := by
  let g : ℝ → ℂ := fun x => (x : ℂ) ^ b * Complex.exp (-(2 * Real.pi * Complex.I * ξ) * x)
  have hg_cont : Continuous g := by fun_prop
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hfac_ne : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos b).ne'
  have hinv_le : (b.factorial : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos b)
  have hpart1 : ‖(M : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M,
        (((ℓ.choose b : ℂ) / (M : ℂ) ^ b) -
          (b.factorial : ℂ)⁻¹ * (((ℓ : ℝ) / M : ℝ) : ℂ) ^ b) * zeta ξ M ^ ℓ‖ ≤
      (b : ℝ) ^ 2 / M := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (M : ℝ)⁻¹ * ‖∑ ℓ ∈ Finset.range M, _‖
        ≤ (M : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range M,
            ‖(((ℓ.choose b : ℂ) / (M : ℂ) ^ b) -
              (b.factorial : ℂ)⁻¹ * (((ℓ : ℝ) / M : ℝ) : ℂ) ^ b) * zeta ξ M ^ ℓ‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hMpos.le)
      _ ≤ (M : ℝ)⁻¹ * ∑ _ℓ ∈ Finset.range M, ((b : ℝ) ^ 2 / M) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ hℓ => ?_) (inv_nonneg.mpr hMpos.le)
          have hℓM : ℓ ≤ M := (Finset.mem_range.mp hℓ).le
          rw [norm_mul, zeta_pow_eq_exp ξ hM ℓ, norm_exp_neg_two_pi_I_mul, mul_one]
          have hch : (ℓ.choose b : ℂ) = (b.factorial : ℂ)⁻¹ * (ℓ.descFactorial b : ℂ) := by
            have hnat : (ℓ.descFactorial b : ℂ) = (b.factorial : ℂ) * (ℓ.choose b : ℂ) := by
              exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose ℓ b
            field_simp [hfac_ne]
            linear_combination -hnat
          have hdiff : ((ℓ.choose b : ℂ) / (M : ℂ) ^ b) -
              (b.factorial : ℂ)⁻¹ * (((ℓ : ℝ) / M : ℝ) : ℂ) ^ b =
              -(b.factorial : ℂ)⁻¹ * ((((ℓ ^ b - ℓ.descFactorial b : ℕ) : ℝ) : ℂ) / (M : ℂ) ^ b) := by
            rw [hch, Nat.cast_sub (pow_sub_descFactorial_le ℓ b).1]
            push_cast
            rw [div_pow]
            field_simp
            ring
          rw [hdiff, norm_mul, norm_neg, norm_inv, Complex.norm_natCast, norm_div,
            Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_pow, Complex.norm_natCast]
          have hbound : ((ℓ ^ b - ℓ.descFactorial b : ℕ) : ℝ) ≤ (b : ℝ) ^ 2 * (M : ℝ) ^ (b - 1) := by
            calc ((ℓ ^ b - ℓ.descFactorial b : ℕ) : ℝ)
                ≤ ((b ^ 2 * ℓ ^ (b - 1) : ℕ) : ℝ) := by exact_mod_cast (pow_sub_descFactorial_le ℓ b).2
              _ = (b : ℝ) ^ 2 * (ℓ : ℝ) ^ (b - 1) := by push_cast; ring
              _ ≤ (b : ℝ) ^ 2 * (M : ℝ) ^ (b - 1) :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hℓM) _) (sq_nonneg _)
          have hpowM : (M : ℝ) ^ b = (M : ℝ) ^ (b - 1) * M := by
            cases b with
            | zero => omega
            | succ k => simp [pow_succ]
          calc (b.factorial : ℝ)⁻¹ * (((ℓ ^ b - ℓ.descFactorial b : ℕ) : ℝ) / (M : ℝ) ^ b)
              ≤ 1 * ((b : ℝ) ^ 2 * (M : ℝ) ^ (b - 1) / (M : ℝ) ^ b) :=
                mul_le_mul hinv_le (div_le_div_of_nonneg_right hbound (pow_nonneg hMpos.le _))
                  (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hMpos.le _)) (by norm_num)
            _ = (b : ℝ) ^ 2 / M := by
                rw [one_mul, hpowM]
                field_simp [hMpos.ne', (pow_pos hMpos (b - 1)).ne']
      _ = (b : ℝ) ^ 2 / M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hMpos.ne']
  have hpart2 : ‖(M : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M, g ((ℓ : ℝ) / M) -
        ∫ x in (0 : ℝ)..1, g x‖ ≤ ((b : ℝ) + 2 * Real.pi * |(ξ : ℝ)|) / M := by
    have hsplit : ∫ x in (0 : ℝ)..1, g x =
        ∑ ℓ ∈ Finset.range M, ∫ x in ((ℓ : ℝ) / M)..(((ℓ + 1 : ℕ) : ℝ) / M), g x := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := MeasureTheory.volume)
        (a := fun k : ℕ => (k : ℝ) / M) (n := M)
        (fun _ _ => hg_cont.continuousOn.intervalIntegrable)
      simpa [div_self hMpos.ne'] using h.symm
    have hconst : ∀ ℓ : ℕ, (M : ℂ)⁻¹ * g ((ℓ : ℝ) / M) =
        ∫ _x in ((ℓ : ℝ) / M)..(((ℓ + 1 : ℕ) : ℝ) / M), g ((ℓ : ℝ) / M) := fun ℓ => by
      rw [intervalIntegral.integral_const, Complex.real_smul]
      congr 1
      push_cast
      field_simp [hMne]
      ring
    rw [hsplit, Finset.mul_sum]
    simp_rw [hconst]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ ℓ ∈ Finset.range M, ((∫ _x in ((ℓ : ℝ) / M)..(((ℓ + 1 : ℕ) : ℝ) / M), g ((ℓ : ℝ) / M)) -
            ∫ x in ((ℓ : ℝ) / M)..(((ℓ + 1 : ℕ) : ℝ) / M), g x)‖
        ≤ ∑ ℓ ∈ Finset.range M, ‖∫ x in ((ℓ : ℝ) / M)..(((ℓ + 1 : ℕ) : ℝ) / M),
            (g ((ℓ : ℝ) / M) - g x)‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ℓ _ => ?_)
          rw [← intervalIntegral.integral_sub continuousOn_const.intervalIntegrable
            hg_cont.continuousOn.intervalIntegrable]
      _ ≤ ∑ _ℓ ∈ Finset.range M, (((b : ℝ) + 2 * Real.pi * |(ξ : ℝ)|) / M * (M : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hℓlt : ℓ < M := Finset.mem_range.mp hℓ
          have hle_ab : (ℓ : ℝ) / M ≤ ((ℓ + 1 : ℕ) : ℝ) / M :=
            div_le_div_of_nonneg_right (by push_cast; linarith) hMpos.le
          have hlen : |((ℓ + 1 : ℕ) : ℝ) / M - (ℓ : ℝ) / M| = (M : ℝ)⁻¹ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hle_ab)]
            push_cast
            field_simp [hMpos.ne']
            ring
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := ((b : ℝ) + 2 * Real.pi * |(ξ : ℝ)|) / M) fun x hx => ?_).trans_eq (by rw [hlen])
          rw [Set.uIoc_of_le hle_ab] at hx
          have hu0 : 0 ≤ (ℓ : ℝ) / M := div_nonneg (Nat.cast_nonneg _) hMpos.le
          have hux : (ℓ : ℝ) / M ≤ x := hx.1.le
          have hx1 : x ≤ 1 := hx.2.trans ((div_le_one hMpos).mpr (by exact_mod_cast hℓlt))
          have hdx : x - (ℓ : ℝ) / M ≤ (M : ℝ)⁻¹ := by
            have : ((ℓ + 1 : ℕ) : ℝ) / M - (ℓ : ℝ) / M = (M : ℝ)⁻¹ := by
              push_cast; field_simp [hMpos.ne']; ring
            linarith [hx.2]
          have hdx0 : 0 ≤ x - (ℓ : ℝ) / M := sub_nonneg.mpr hux
          set c : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
          have hdecomp : g ((ℓ : ℝ) / M) - g x =
              ((((ℓ : ℝ) / M : ℝ) : ℂ) ^ b - (x : ℂ) ^ b) * Complex.exp (c * ((ℓ : ℝ) / M : ℝ)) +
              (x : ℂ) ^ b * (Complex.exp (c * ((ℓ : ℝ) / M : ℝ)) - Complex.exp (c * x)) := by
            dsimp only [g, c]; ring
          have hterm1 : ‖((((ℓ : ℝ) / M : ℝ) : ℂ) ^ b - (x : ℂ) ^ b) *
              Complex.exp (c * ((ℓ : ℝ) / M : ℝ))‖ ≤ (b : ℝ) / M := by
            rw [norm_mul, norm_exp_neg_two_pi_I_mul, mul_one]
            rw [show (((ℓ : ℝ) / M : ℝ) : ℂ) ^ b - (x : ℂ) ^ b =
                -(((x ^ b - ((ℓ : ℝ) / M) ^ b : ℝ) : ℂ)) by push_cast; ring,
              norm_neg, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu0 hux b))]
            calc x ^ b - ((ℓ : ℝ) / M) ^ b
                ≤ b * (x - (ℓ : ℝ) / M) := pow_sub_pow_le_mul hu0 hux hx1 b
              _ ≤ b * (M : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hdx (Nat.cast_nonneg _)
              _ = (b : ℝ) / M := by rw [div_eq_mul_inv]
          have hterm2 : ‖(x : ℂ) ^ b *
              (Complex.exp (c * ((ℓ : ℝ) / M : ℝ)) - Complex.exp (c * x))‖ ≤
              2 * Real.pi * |(ξ : ℝ)| / M := by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hu0.trans hux)]
            have hxb : x ^ b ≤ 1 := pow_le_one₀ (hu0.trans hux) hx1
            have hexp_diff : ‖Complex.exp (c * ((ℓ : ℝ) / M : ℝ)) - Complex.exp (c * x)‖ ≤
                2 * Real.pi * |(ξ : ℝ)| / M := by
              rw [show Complex.exp (c * ((ℓ : ℝ) / M : ℝ)) - Complex.exp (c * x) =
                  -Complex.exp (c * ((ℓ : ℝ) / M : ℝ)) *
                    (Complex.exp (c * ((x - (ℓ : ℝ) / M : ℝ) : ℂ)) - 1) by
                have : Complex.exp (c * x) = Complex.exp (c * ((ℓ : ℝ) / M : ℝ)) *
                    Complex.exp (c * ((x - (ℓ : ℝ) / M : ℝ) : ℂ)) := by
                  rw [← Complex.exp_add]; congr 1; push_cast; ring
                rw [this]; ring]
              rw [norm_mul, norm_neg, norm_exp_neg_two_pi_I_mul, one_mul]
              have harg : c * ((x - (ℓ : ℝ) / M : ℝ) : ℂ) =
                  Complex.I * ((-2 * Real.pi * (ξ : ℝ) * (x - (ℓ : ℝ) / M) : ℝ) : ℂ) := by
                dsimp only [c]; push_cast; ring
              rw [harg]
              calc ‖Complex.exp (Complex.I * ((-2 * Real.pi * (ξ : ℝ) * (x - (ℓ : ℝ) / M) : ℝ) : ℂ)) - 1‖
                  ≤ ‖(-2 * Real.pi * (ξ : ℝ) * (x - (ℓ : ℝ) / M) : ℝ)‖ :=
                    Real.norm_exp_I_mul_ofReal_sub_one_le
                _ = 2 * Real.pi * |(ξ : ℝ)| * (x - (ℓ : ℝ) / M) := by
                    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
                      abs_of_neg (by norm_num : (-2 : ℝ) < 0),
                      abs_of_pos Real.pi_pos, abs_of_nonneg hdx0]
                    ring
                _ ≤ 2 * Real.pi * |(ξ : ℝ)| * (M : ℝ)⁻¹ :=
                    mul_le_mul_of_nonneg_left hdx (by positivity)
                _ = 2 * Real.pi * |(ξ : ℝ)| / M := by rw [div_eq_mul_inv]
            calc x ^ b * ‖Complex.exp (c * ((ℓ : ℝ) / M : ℝ)) - Complex.exp (c * x)‖
                ≤ 1 * (2 * Real.pi * |(ξ : ℝ)| / M) :=
                  mul_le_mul hxb hexp_diff (norm_nonneg _) (by norm_num)
              _ = 2 * Real.pi * |(ξ : ℝ)| / M := one_mul _
          rw [hdecomp]
          calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
            _ ≤ (b : ℝ) / M + 2 * Real.pi * |(ξ : ℝ)| / M := add_le_add hterm1 hterm2
            _ = ((b : ℝ) + 2 * Real.pi * |(ξ : ℝ)|) / M := by rw [add_div]
      _ = ((b : ℝ) + 2 * Real.pi * |(ξ : ℝ)|) / M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hMpos.ne']
  have htotal_eq : (M : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M, ((ℓ.choose b : ℂ) / (M : ℂ) ^ b) * zeta ξ M ^ ℓ -
        (b.factorial : ℂ)⁻¹ * ∫ x in (0 : ℝ)..1, g x =
      (M : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M,
          (((ℓ.choose b : ℂ) / (M : ℂ) ^ b) -
            (b.factorial : ℂ)⁻¹ * (((ℓ : ℝ) / M : ℝ) : ℂ) ^ b) * zeta ξ M ^ ℓ +
      (b.factorial : ℂ)⁻¹ * ((M : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M, g ((ℓ : ℝ) / M) -
          ∫ x in (0 : ℝ)..1, g x) := by
    have hsg : ∑ ℓ ∈ Finset.range M, g ((ℓ : ℝ) / M) =
        ∑ ℓ ∈ Finset.range M, (((ℓ : ℝ) / M : ℝ) : ℂ) ^ b * zeta ξ M ^ ℓ :=
      Finset.sum_congr rfl fun ℓ _ => by dsimp only [g]; rw [zeta_pow_eq_exp ξ hM ℓ]
    rw [hsg]
    have hsub : ∑ ℓ ∈ Finset.range M,
          (((ℓ.choose b : ℂ) / (M : ℂ) ^ b) -
            (b.factorial : ℂ)⁻¹ * (((ℓ : ℝ) / M : ℝ) : ℂ) ^ b) * zeta ξ M ^ ℓ =
        (∑ ℓ ∈ Finset.range M, ((ℓ.choose b : ℂ) / (M : ℂ) ^ b) * zeta ξ M ^ ℓ) -
        (b.factorial : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M, (((ℓ : ℝ) / M : ℝ) : ℂ) ^ b * zeta ξ M ^ ℓ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hsub]; ring
  calc ‖(M : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M, ((ℓ.choose b : ℂ) / (M : ℂ) ^ b) * zeta ξ M ^ ℓ -
          (b.factorial : ℂ)⁻¹ * ∫ x in (0 : ℝ)..1, g x‖
      ≤ ‖(M : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M,
            (((ℓ.choose b : ℂ) / (M : ℂ) ^ b) -
              (b.factorial : ℂ)⁻¹ * (((ℓ : ℝ) / M : ℝ) : ℂ) ^ b) * zeta ξ M ^ ℓ‖ +
        ‖(b.factorial : ℂ)⁻¹ * ((M : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M, g ((ℓ : ℝ) / M) -
            ∫ x in (0 : ℝ)..1, g x)‖ := by rw [htotal_eq]; exact norm_add_le _ _
    _ ≤ (b : ℝ) ^ 2 / M + 1 * (((b : ℝ) + 2 * Real.pi * |(ξ : ℝ)|) / M) := by
        refine add_le_add hpart1 ?_
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul hinv_le hpart2 (norm_nonneg _) (by norm_num)
    _ = ((b : ℝ) ^ 2 + b + 2 * Real.pi * |(ξ : ℝ)|) / M := by ring

private lemma tendsto_digit_fourier (b : ℕ) (hb : 1 ≤ b) (ξ : ℤ) (y : ℝ) (m : ℕ → ℕ)
    (hm_top : Tendsto m atTop atTop)
    (hlim : Tendsto (fun n => (m n : ℝ) / n) atTop (nhds y)) :
    Tendsto (fun n : ℕ => (((m n : ℕ) : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range (m n),
        (ℓ.choose b : ℂ) * zeta ξ (m n) ^ ℓ) / (n : ℂ) ^ b) atTop
      (nhds ((y : ℂ) ^ b / (b.factorial : ℂ) * ∫ x in (0 : ℝ)..1,
        (x : ℂ) ^ b * Complex.exp (-(2 * Real.pi * Complex.I * ξ) * x))) := by
  have hR : Tendsto (fun M : ℕ => (M : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M,
        ((ℓ.choose b : ℂ) / (M : ℂ) ^ b) * zeta ξ M ^ ℓ) atTop
      (nhds ((b.factorial : ℂ)⁻¹ * ∫ x in (0 : ℝ)..1,
        (x : ℂ) ^ b * Complex.exp (-(2 * Real.pi * Complex.I * ξ) * x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (b : ℝ) ^ 2 + b + 2 * Real.pi * |(ξ : ℝ)|)).div_atTop
        tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using riemann_sum_bound b hb ξ hM
  have hRc := hR.comp hm_top
  have hpow : Tendsto (fun n : ℕ => (((m n : ℝ) / n : ℝ) : ℂ) ^ b) atTop (nhds ((y : ℂ) ^ b)) :=
    ((Complex.continuous_ofReal.tendsto y).comp hlim).pow b
  have hprod := hpow.mul hRc
  rw [show (y : ℂ) ^ b * ((b.factorial : ℂ)⁻¹ * ∫ x in (0 : ℝ)..1,
        (x : ℂ) ^ b * Complex.exp (-(2 * Real.pi * Complex.I * ξ) * x)) =
      (y : ℂ) ^ b / (b.factorial : ℂ) * ∫ x in (0 : ℝ)..1,
        (x : ℂ) ^ b * Complex.exp (-(2 * Real.pi * Complex.I * ξ) * x) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1] with n hmn hn
  have hm_ne : (m n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ ℓ ∈ Finset.range (m n), ((ℓ.choose b : ℂ) / (m n : ℂ) ^ b) * zeta ξ (m n) ^ ℓ =
      (∑ ℓ ∈ Finset.range (m n), (ℓ.choose b : ℂ) * zeta ξ (m n) ^ ℓ) / (m n : ℂ) ^ b := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ℓ _ => by ring
  rw [Function.comp_apply, hsum]
  push_cast
  rw [div_pow]
  field_simp

theorem hasLim_cntFun {ρ r k' : ℕ} (a b : Fin ρ → ℕ) (hb : ∀ i, 1 ≤ b i)
    (hN : ρ + ∑ i, a i + ∑ i, b i ≤ k' + 1) (hr : ρ ≤ r)
    (y : Fin r → ℝ) (hy : StrictAnti y) (h0 : ∀ i, 0 < y i) (h1 : ∀ i, y i < 1)
    (ξ : Fin r → ℤ) (hξ : ∀ i, ξ i ≠ 0)
    (m : ℕ → Fin r → ℕ) (hm : PosSeq y m)
    (hlim : ∀ (u : ℕ) (c : Equiv.Perm (Fin u) → ℂ), ∃ v, HasLim c m ξ v) :
    HasLim (LehmerSwap.cntFun (K := ℂ) (m := k') ρ a b) m ξ
      (if h : ρ = r then ((k' + 1 - (ρ + ∑ i, a i + ∑ i, b i)).factorial : ℂ)⁻¹ *
        ∏ i : Fin ρ, ((1 - (y (Fin.cast h i) : ℂ)) ^ a i / (a i).factorial) *
          ((y (Fin.cast h i) : ℂ) ^ b i / (b i).factorial *
            ∫ x in (0:ℝ)..1, (x:ℂ) ^ b i *
              Complex.exp (-(2 * Real.pi * Complex.I * ξ (Fin.cast h i)) * x))
       else 0) := by
  classical
  set N := ρ + ∑ i, a i + ∑ i, b i with hNdef
  let S : (u : ℕ) → Equiv.Perm (Fin u) → ℂ := fun u α => (suppCfg a b α : ℂ)
  let E : ℕ → ℂ := fun n => ((n.factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
    (looseCfg a b σ : ℂ) * charP (m n) ξ σ
  let V : ℂ := if h : ρ = r then ∏ i : Fin ρ, ((1 - (y (Fin.cast h i) : ℂ)) ^ a i / (a i).factorial) *
      ((y (Fin.cast h i) : ℂ) ^ b i / (b i).factorial * ∫ x in (0:ℝ)..1, (x:ℂ) ^ b i *
        Complex.exp (-(2 * Real.pi * Complex.I * ξ (Fin.cast h i)) * x)) else 0
  have htop : ∀ j, Tendsto (fun n => m n j) atTop atTop := by
    intro j
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine ((hm.lim j).pos_mul_atTop (h0 j) tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hbig : ∀ᶠ n in atTop, ∀ j, (ξ j).natAbs < m n j :=
    eventually_all.mpr fun j => (htop j).eventually_gt_atTop _
  have hE : Tendsto (fun n : ℕ => (n : ℂ) ^ ((r : ℤ) - N) * E n) atTop (nhds V) := by
    have hev : ∀ᶠ n in atTop, E n = if h : ρ = r then
        ∏ i : Fin ρ, ((n - m n (Fin.cast h i)).choose (a i) : ℂ) *
          (((m n (Fin.cast h i) : ℕ) : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range (m n (Fin.cast h i)),
            (ℓ.choose (b i) : ℂ) * zeta (ξ (Fin.cast h i)) (m n (Fin.cast h i)) ^ ℓ)
        else 0 := by
      filter_upwards [hm.anti, hm.pos, hm.lt, hbig] with n g1 g2 g3 g4
      exact exp_looseCfg_mul_charP a b hr (m n) ξ hξ g1 g2 g3 g4
    by_cases h : ρ = r
    · subst h
      have hP := tendsto_finsetProd (univ : Finset (Fin ρ)) fun i _ =>
        (tendsto_choose_sub_div_pow (a i) (y i) (h1 i) (fun n => m n i) (hm.lim i)).mul
          (tendsto_digit_fourier (b i) (hb i) (ξ i) (y i) (fun n => m n i) (htop i) (hm.lim i))
      have hV : V = ∏ i : Fin ρ, ((1 - (y i : ℂ)) ^ a i / (a i).factorial) *
          ((y i : ℂ) ^ b i / (b i).factorial * ∫ x in (0:ℝ)..1, (x:ℂ) ^ b i *
            Complex.exp (-(2 * Real.pi * Complex.I * ξ i) * x)) := dif_pos rfl
      rw [hV]
      refine hP.congr' ?_
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [hn, dif_pos rfl]
      have hexp : (ρ : ℤ) - (N : ℕ) = -((∑ i, a i + ∑ i, b i : ℕ) : ℤ) := by
        rw [hNdef]; push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast, pow_add, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum]
      simp only [prod_mul_distrib, prod_div_distrib, Fin.cast_eq_self]
      rw [mul_inv]
      ring
    · have hV : V = 0 := dif_neg h
      rw [hV]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      rw [hn, dif_neg h, mul_zero]
  have hlow : ∀ u ∈ range N, Tendsto (fun n : ℕ => (n : ℂ) ^ ((r : ℤ) - N) *
      Fhat n (S u) (m n) ξ) atTop (nhds 0) := by
    intro u hu
    obtain ⟨v, hv⟩ := hlim u (S u)
    have hu' := mem_range.mp hu
    have h2 : Tendsto (fun n : ℕ => ((n : ℂ) ^ (N - u))⁻¹) atTop (nhds 0) := by
      have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow (N - u)
      rw [zero_pow (by omega)] at this
      simpa only [inv_pow] using this
    have h3 := h2.mul hv
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hn0]
    congr 2
    push_cast [Nat.cast_sub hu'.le]; ring
  have hEsum : ∀ n, E n = ∑ u ∈ range N, Fhat n (S u) (m n) ξ + Fhat n (S N) (m n) ξ := by
    intro n
    rw [← sum_range_succ (fun u => Fhat n (S u) (m n) ξ)]
    simp only [E, Fhat, looseCfg_eq_sum_supp, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_mul]
  have hSN : Tendsto (fun n : ℕ => (n : ℂ) ^ ((r : ℤ) - N) * Fhat n (S N) (m n) ξ) atTop (nhds V) := by
    have h4 := hE.sub (tendsto_finsetSum _ hlow)
    rw [sum_const_zero, sub_zero] at h4
    refine h4.congr fun n => ?_
    rw [hEsum, ← mul_sum]; ring
  have hch := tendsto_choose_sub_div_pow (k' + 1 - N) 0 one_pos (fun _ => N)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hfin := hch.mul hSN
  have hval : (1 - ((0 : ℝ) : ℂ)) ^ (k' + 1 - N) / ((k' + 1 - N).factorial : ℂ) * V =
      if h : ρ = r then ((k' + 1 - N).factorial : ℂ)⁻¹ *
        ∏ i : Fin ρ, ((1 - (y (Fin.cast h i) : ℂ)) ^ a i / (a i).factorial) *
          ((y (Fin.cast h i) : ℂ) ^ b i / (b i).factorial *
            ∫ x in (0:ℝ)..1, (x:ℂ) ^ b i *
              Complex.exp (-(2 * Real.pi * Complex.I * ξ (Fin.cast h i)) * x))
       else 0 := by
    simp only [V, Complex.ofReal_zero, sub_zero, one_pow, one_div]
    split_ifs <;> simp
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hF : Fhat n (LehmerSwap.cntFun (K := ℂ) (m := k') ρ a b) (m n) ξ =
      ((n - N).choose (k' + 1 - N) : ℂ) * Fhat n (S N) (m n) ξ := by
    unfold Fhat
    simp only [sum_cntFun_eq_choose_mul_supp a b hN, mul_assoc, ← mul_sum]
    ring
  rw [hF]
  have hz : (n : ℂ) ^ ((r : ℤ) - N) = (n : ℂ) ^ ((r : ℤ) - ((k' + 1 : ℕ) : ℤ)) *
      (n : ℂ) ^ (k' + 1 - N) := by
    rw [← zpow_natCast, ← zpow_add₀ hn0]
    congr 1
    rw [Nat.cast_sub hN]; ring
  rw [hz]
  field_simp

end LehmerLim
