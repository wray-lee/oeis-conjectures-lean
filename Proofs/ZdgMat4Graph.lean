import Proofs.ZdgMat4Main

/-!
# The clique number of the compressed zero-divisor graph of `M₄(F_q)`

The compressed zero-divisor graph of Đurić, Jevđenić and Stopar (associatedness classes of all
matrices) has clique number `3 q ^ 2 + 2 q + 7` for `4 × 4` matrices over the field with `q`
elements. This answers the case `n = 4` of Question 3.8 of arXiv:1810.02776.
-/

namespace ZdgMat4

open Matrix Finset Module Submodule ZdgInc
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedSimpArgs false

variable {F : Type*} [Field F] [Fintype F]

local notation "V" => (Fin 4 → F)
local notation "W" => Submodule F (Fin 4 → F)
local notation "d" => Module.finrank F
local notation "q" => Fintype.card F
local notation "Mt" => Matrix (Fin 4) (Fin 4) F

/-- Associatedness: `x = y u = v y` with units `u`, `v`. -/
def Assoc (x y : Mt) : Prop := (∃ u : Mtˣ, x = y * u) ∧ ∃ v : Mtˣ, x = v * y

instance assocSetoid (F : Type*) [Field F] [Fintype F] :
    Setoid (Matrix (Fin 4) (Fin 4) F) where
  r := Assoc
  iseqv := by
    refine ⟨fun x => ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩, ?_, ?_⟩
    · rintro x y ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      exact ⟨⟨u⁻¹, by rw [hu, Units.mul_inv_cancel_right]⟩,
        ⟨v⁻¹, by rw [hv, Units.inv_mul_cancel_left]⟩⟩
    · rintro x y z ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩
      exact ⟨⟨u' * u, by rw [hu, hu', Units.val_mul, mul_assoc]⟩,
        ⟨v * v', by rw [hv, hv', Units.val_mul, mul_assoc]⟩⟩

/-- The compressed zero-divisor graph `Θ̄(M₄(F))`. -/
def czdg (F : Type*) [Field F] [Fintype F] : SimpleGraph (Quotient (assocSetoid F)) :=
  SimpleGraph.fromRel fun a b => ∃ x y, Quotient.mk _ x = a ∧ Quotient.mk _ y = b ∧ x * y = 0

theorem mul_eq_zero_of_assoc {x x' y y' : Mt} (hx : Assoc x' x) (hy : Assoc y' y)
    (h : x * y = 0) : x' * y' = 0 := by
  obtain ⟨v, hv⟩ := hx.2
  obtain ⟨u, hu⟩ := hy.1
  rw [hv, hu, mul_assoc, ← mul_assoc x, h, zero_mul, mul_zero]

theorem czdg_out {a b : Quotient (assocSetoid F)} (h : (czdg F).Adj a b) :
    a.out * b.out = 0 ∨ b.out * a.out = 0 := by
  have out : ∀ (x : Mt) (a : Quotient (assocSetoid F)), Quotient.mk _ x = a → Assoc a.out x :=
    fun x a e => Quotient.exact ((Quotient.out_eq a).trans e.symm)
  rcases h.2 with ⟨x, y, hx, hy, e⟩ | ⟨x, y, hx, hy, e⟩
  · exact .inl (mul_eq_zero_of_assoc (out x a hx) (out y b hy) e)
  · exact .inr (mul_eq_zero_of_assoc (out x b hx) (out y a hy) e)

/-- Image and kernel of a matrix. -/
noncomputable def pr (x : Mt) : W × W := (LinearMap.range x.mulVecLin, LinearMap.ker x.mulVecLin)

theorem mul_iff (x y : Mt) : x * y = 0 ↔ (pr y).1 ≤ (pr x).2 := by
  show _ ↔ LinearMap.range y.mulVecLin ≤ LinearMap.ker x.mulVecLin
  rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ← Matrix.toLin'_apply',
    LinearEquiv.map_eq_zero_iff]

theorem valid_pr {x : Mt} (hx : x ≠ 0) (hd : x.det = 0) : Valid (pr x) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker x.mulVecLin
  rw [finrank_fin_fun] at h1
  have h2 : d (LinearMap.range x.mulVecLin) ≠ 0 := fun e => by
    rw [finrank_eq_zero, LinearMap.range_eq_bot, ← Matrix.toLin'_apply',
      LinearEquiv.map_eq_zero_iff] at e
    exact hx e
  have h3 : d (LinearMap.ker x.mulVecLin) ≠ 0 := fun e => by
    obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 hd
    rw [finrank_eq_zero] at e
    have : v ∈ LinearMap.ker x.mulVecLin := h
    rw [e, mem_bot] at this
    exact hv this
  refine ⟨?_, ?_, ?_⟩
  · exact h1
  · show 1 ≤ d (LinearMap.range x.mulVecLin)
    omega
  · show d (LinearMap.range x.mulVecLin) ≤ 3
    omega

theorem right_equiv (f g : V →ₗ[F] V) (hk : LinearMap.ker f = LinearMap.ker g)
    (hr : LinearMap.range f = LinearMap.range g) : ∃ e : V ≃ₗ[F] V, ∀ z, g (e z) = f z := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  set K := LinearMap.ker g with hK
  have key : ∀ h : V →ₗ[F] V, LinearMap.ker h = K → ∃ a : C ≃ₗ[F] LinearMap.range h,
      ∀ c : C, ((a c : LinearMap.range h) : V) = h c := by
    intro h e
    refine ⟨((quotientEquivOfIsCompl K C hC).symm.trans (quotEquivOfEq K _ e.symm)).trans
      h.quotKerEquivRange, fun c => ?_⟩
    simp
  obtain ⟨af, hf⟩ := key f hk
  obtain ⟨ag, hg⟩ := key g rfl
  set φ : C ≃ₗ[F] C := (af.trans (LinearEquiv.ofEq _ _ hr)).trans ag.symm with hφ
  have hgφ : ∀ c : C, g (φ c) = f c := fun c => by
    rw [← hg (φ c), hφ]
    simp [hf]
  set P := prodEquivOfIsCompl K C hC with hP
  refine ⟨(P.symm.trans ((LinearEquiv.refl F K).prodCongr φ)).trans P, fun z => ?_⟩
  obtain ⟨⟨k, c⟩, rfl⟩ := P.surjective z
  have g0 : g k = 0 := LinearMap.mem_ker.1 k.2
  have f0 : f k = 0 := LinearMap.mem_ker.1 (hk.ge k.2)
  simp [hP, g0, f0, hgφ]

theorem left_equiv (f g : V →ₗ[F] V) (hk : LinearMap.ker f = LinearMap.ker g)
    (hr : LinearMap.range f = LinearMap.range g) : ∃ e : V ≃ₗ[F] V, ∀ z, e (g z) = f z := by
  set R := LinearMap.range g with hR
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl R
  set φ : R ≃ₗ[F] R := (g.quotKerEquivRange.symm.trans (quotEquivOfEq _ _ hk.symm)).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr)) with hφ
  have hgφ : ∀ z, ((φ ⟨g z, LinearMap.mem_range_self g z⟩ : R) : V) = f z := fun z => by
    have : g.quotKerEquivRange.symm ⟨g z, LinearMap.mem_range_self g z⟩
        = Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (by simp)
    simp [hφ, this]
  set P := prodEquivOfIsCompl R C hC with hP
  refine ⟨(P.symm.trans (φ.prodCongr (LinearEquiv.refl F C))).trans P, fun z => ?_⟩
  have e : P.symm (g z) = (⟨g z, LinearMap.mem_range_self g z⟩, 0) := by
    rw [LinearEquiv.symm_apply_eq, hP]
    simp
  simp only [LinearEquiv.trans_apply, e]
  rw [hP]
  simp [hgφ]

theorem unit_of (e : V ≃ₗ[F] V) : ∃ u : Mtˣ, Matrix.toLin' (u : Mt) = e.toLinearMap := by
  refine ⟨⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩,
    Matrix.toLin'_toMatrix' _⟩
  · rw [← LinearMap.toMatrix'_comp, show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun z => by simp, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id from
      LinearMap.ext fun z => by simp, LinearMap.toMatrix'_id]

theorem assoc_of_pr {x y : Mt} (h : pr x = pr y) : Assoc x y := by
  have hr : LinearMap.range (Matrix.toLin' x) = LinearMap.range (Matrix.toLin' y) :=
    congrArg Prod.fst h
  have hk : LinearMap.ker (Matrix.toLin' x) = LinearMap.ker (Matrix.toLin' y) :=
    congrArg Prod.snd h
  obtain ⟨e, he⟩ := right_equiv _ _ hk hr
  obtain ⟨e', he'⟩ := left_equiv _ _ hk hr
  obtain ⟨u, hu⟩ := unit_of e
  obtain ⟨v, hv⟩ := unit_of e'
  refine ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, hu]
    exact LinearMap.ext fun z => (he z).symm
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, hv]
    exact LinearMap.ext fun z => (he' z).symm

theorem eq_zero_of_det {x y : Mt} (hx : x.det ≠ 0) (h : x * y = 0 ∨ y * x = 0) : y = 0 := by
  have u : IsUnit x := (isUnit_iff_isUnit_det x).2 (isUnit_iff_ne_zero.2 hx)
  rcases h with h | h
  · exact u.mul_left_cancel (h.trans (mul_zero x).symm)
  · exact u.mul_right_cancel (h.trans (zero_mul x).symm)

theorem upper : (czdg F).cliqueNum ≤ 3 * q ^ 2 + 2 * q + 7 := by
  have h2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨s, hs⟩ := (czdg F).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  set R := s.image Quotient.out with hR
  have hcard : R.card = s.card := card_image_of_injective _ Quotient.out_injective
  rw [← hcard]
  have hadj : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → x * y = 0 ∨ y * x = 0 := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    exact czdg_out (hs.isClique ha hb fun h => hxy (h ▸ rfl))
  have inj : ∀ x ∈ R, ∀ y ∈ R, Assoc x y → x = y := by
    intro x hx y hy h
    obtain ⟨a, _, rfl⟩ := mem_image.1 hx
    obtain ⟨b, _, rfl⟩ := mem_image.1 hy
    have : a = b := by
      rw [← Quotient.out_eq a, ← Quotient.out_eq b]
      exact Quotient.sound h
    rw [this]
  by_cases hu : ∃ x ∈ R, x.det ≠ 0
  · obtain ⟨x, hx, hd⟩ := hu
    have sub : R ⊆ {x, 0} := by
      intro y hy
      rw [mem_insert, mem_singleton]
      by_cases h : y = x
      · exact .inl h
      exact .inr (eq_zero_of_det hd (hadj x hx y hy (Ne.symm h)))
    have := le_trans (card_le_card sub) card_le_two
    omega
  push Not at hu
  set S := R.erase 0 with hS
  have hRS : R.card ≤ S.card + 1 := by
    rw [hS]
    have := pred_card_le_card_erase (s := R) (a := 0)
    omega
  have h0 : ∀ x ∈ S, x ≠ 0 := fun x hx => (mem_erase.1 hx).1
  have hSR : ∀ x ∈ S, x ∈ R := fun x hx => (mem_erase.1 hx).2
  have cl : IsCl (S.image pr) := by
    refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      exact valid_pr (h0 x hx) (hu x (hSR x hx))
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      rcases hadj x (hSR x hx) y (hSR y hy) (fun h => hab (h ▸ rfl)) with h | h
      · exact .inr ((mul_iff x y).1 h)
      · exact .inl ((mul_iff y x).1 h)
  have ci : (S.image pr).card = S.card := card_image_of_injOn fun x hx y hy h =>
    inj x (hSR x hx) y (hSR y hy) (assoc_of_pr h)
  have := model _ cl
  omega

/-! ### The extremal family -/

theorem vmv_ne {u h : V} (hu : u ≠ 0) (hh : h ≠ 0) : vecMulVec u h ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hh
  intro e
  exact mul_ne_zero hi hj (congrFun (congrFun e i) j)

theorem vmv_mul (u h u' h' : V) :
    vecMulVec u h * vecMulVec u' h' = (h ⬝ᵥ u') • vecMulVec u h' := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, dotProduct, Fin.sum_univ_four, Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem vmv_zero {u h u' h' : V} (e : h ⬝ᵥ u' = 0) : vecMulVec u h * vecMulVec u' h' = 0 := by
  rw [vmv_mul, e, zero_smul]

theorem assoc_smul {x y : Mt} {c : F} (hc : c ≠ 0) (h : x = c • y) : Assoc x y := by
  let u : Mtˣ :=
    ⟨c • 1, c⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, mul_one],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, mul_one]⟩
  exact ⟨⟨u, by simp [u, h]⟩, ⟨u, by simp [u, h]⟩⟩

theorem assoc_r1 {a b c e : V} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Assoc (vecMulVec a b) (vecMulVec c e)) :
    ∃ l : F, l ≠ 0 ∧ vecMulVec a b = l • vecMulVec c e := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  have l1 : vecMulVec c e * (u : Mt) = vecMulVec c (e ᵥ* (u : Mt)) := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Fin.sum_univ_four]
    ring
  have l2 : (v : Mt) * vecMulVec c e = vecMulVec ((v : Mt) *ᵥ c) e := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [l1] at hu
  rw [l2] at hv
  have ea : a = ((e ᵥ* (u : Mt)) j / b j) • c := by
    funext k
    have := congrFun (congrFun hu k) j
    rw [vecMulVec_apply, vecMulVec_apply] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, this, mul_comm]
  have eb : b = (((v : Mt) *ᵥ c) i / a i) • e := by
    funext k
    have := congrFun (congrFun hv i) k
    rw [vecMulVec_apply, vecMulVec_apply] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, this]
  set s := (e ᵥ* (u : Mt)) j / b j with hs
  set t := ((v : Mt) *ᵥ c) i / a i with ht
  have key : vecMulVec a b = (s * t) • vecMulVec c e := by
    conv_lhs => rw [ea, eb]
    ext k l
    simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨s * t, fun h0 => ?_, key⟩
  rw [h0, zero_smul] at key
  exact vmv_ne ha hb key

/-- The unit vectors. -/
def un (i : Fin 4) : V := Pi.single i 1

theorem un_ne (i : Fin 4) : (un i : V) ≠ 0 := fun h => by
  have := congrFun h i
  simp [un] at this

/-- The rank-two matrix of the clique. -/
def Z0 : Mt := vecMulVec (un 2) (un 0) + vecMulVec (un 3) (un 1)

theorem Z0_mul {u h : V} (h0 : u 0 = 0) (h1 : u 1 = 0) : (Z0 : Mt) * vecMulVec u h = 0 := by
  ext i j
  simp [Z0, un, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_four, Matrix.add_apply,
    Pi.single_apply, h0, h1]

theorem mul_Z0 {u h : V} (h2 : h 2 = 0) (h3 : h 3 = 0) : vecMulVec u h * (Z0 : Mt) = 0 := by
  ext i j
  simp [Z0, un, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_four, Matrix.add_apply,
    Pi.single_apply, h2, h3]

theorem Z0_sq : (Z0 : Mt) * Z0 = 0 := by
  conv_lhs => arg 2; rw [Z0]
  rw [mul_add, Z0_mul (by simp [un]) (by simp [un]), Z0_mul (by simp [un]) (by simp [un]),
    add_zero]

theorem Z0_not (c e : V) : ¬Assoc (Z0 : Mt) (vecMulVec c e) := by
  rintro ⟨⟨u, hu⟩, _⟩
  have l1 : vecMulVec c e * (u : Mt) = vecMulVec c (e ᵥ* (u : Mt)) := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Fin.sum_univ_four]
    ring
  rw [l1] at hu
  set w := e ᵥ* (u : Mt)
  have a : (1 : F) = c 2 * w 0 := by
    have := congrFun (congrFun hu 2) 0
    simpa [Z0, un, vecMulVec_apply, Matrix.add_apply, Pi.single_apply] using this
  have b : (1 : F) = c 3 * w 1 := by
    have := congrFun (congrFun hu 3) 1
    simpa [Z0, un, vecMulVec_apply, Matrix.add_apply, Pi.single_apply] using this
  have z : (0 : F) = c 2 * w 1 := by
    have := congrFun (congrFun hu 2) 1
    simpa [Z0, un, vecMulVec_apply, Matrix.add_apply, Pi.single_apply] using this
  rcases mul_eq_zero.1 z.symm with h | h
  · rw [h, zero_mul] at a
    exact one_ne_zero a
  · rw [h, mul_zero] at b
    exact one_ne_zero b

/-- The four antiflags of the clique. -/
def nu : Fin 4 → V := ![un 0, un 3, un 2, un 1]

/-- Their kernel covectors. -/
def nh : Fin 4 → V := ![un 0, fun _ => 1, un 2, un 1]

theorem nu_ne (i : Fin 4) : (nu i : V) ≠ 0 := by
  fin_cases i <;> exact un_ne _

theorem nh_ne (i : Fin 4) : (nh i : V) ≠ 0 := by
  fin_cases i
  · exact un_ne _
  · exact fun h => one_ne_zero (congrFun h 0)
  · exact un_ne _
  · exact un_ne _

theorem N_entry (i j : Fin 4) : vecMulVec (nu i : V) (nh i) (![0, 3, 2, 1] j) (![0, 0, 2, 1] j)
    = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [nu, nh, un, vecMulVec_apply]

theorem N_sq (i : Fin 4) : vecMulVec (nu i : V) (nh i) * vecMulVec (nu i) (nh i) ≠ 0 := by
  have e : (nh i : V) ⬝ᵥ nu i = 1 := by
    fin_cases i <;> simp [nu, nh, un, dotProduct, Fin.sum_univ_four, Pi.single_apply]
  rw [vmv_mul, e, one_smul]
  exact vmv_ne (nu_ne i) (nh_ne i)

/-- A rank-one member of the clique: it annihilates or is annihilated by `Z0`. -/
def Good (x : Mt) : Prop := ∃ u h : V, u ≠ 0 ∧ h ≠ 0 ∧ x = vecMulVec u h ∧
  ((u 0 = 0 ∧ u 1 = 0) ∨ (h 2 = 0 ∧ h 3 = 0))

theorem good_Z0 {x : Mt} (h : Good x) : x * Z0 = 0 ∨ (Z0 : Mt) * x = 0 := by
  obtain ⟨u, h, _, _, rfl, ⟨a, b⟩ | ⟨a, b⟩⟩ := h
  · exact .inr (Z0_mul a b)
  · exact .inl (mul_Z0 a b)

theorem good_N (i : Fin 4) : Good (vecMulVec (nu i : V) (nh i)) := by
  refine ⟨_, _, nu_ne i, nh_ne i, rfl, ?_⟩
  fin_cases i <;> simp [nu, nh, un]

/-- The point-hyperplane flags of the clique, as matrices. -/
noncomputable def TA : Finset Mt :=
  ((Fintype.piFinset (![univ, univ, univ, {0}] : Fin 4 → Finset F)).erase 0).image
    fun a => vecMulVec (un 3) a

noncomputable def TB : Finset Mt :=
  ((univ : Finset F) ×ˢ
    ((Fintype.piFinset (![univ, univ, {0}, {0}] : Fin 4 → Finset F)).erase 0)).image
    fun p => vecMulVec ![0, 0, 1, p.1] p.2

noncomputable def TC : Finset Mt :=
  (Fintype.piFinset (![{0}, univ.erase 0, univ, univ] : Fin 4 → Finset F)).image
    fun w => vecMulVec w (un 0)

theorem mem_TA {x : Mt} (hx : x ∈ (TA : Finset Mt)) :
    ∃ a : V, a ≠ 0 ∧ a 3 = 0 ∧ x = vecMulVec (un 3) a := by
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
  rw [mem_erase, Fintype.mem_piFinset] at ha
  exact ⟨a, ha.1, by simpa using ha.2 3, rfl⟩

theorem mem_TB {x : Mt} (hx : x ∈ (TB : Finset Mt)) : ∃ (s : F) (a : V), a ≠ 0 ∧ a 2 = 0 ∧
    a 3 = 0 ∧ x = vecMulVec ![0, 0, 1, s] a := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
  rw [mem_product, mem_erase, Fintype.mem_piFinset] at hp
  exact ⟨p.1, p.2, hp.2.1, by simpa using hp.2.2 2, by simpa using hp.2.2 3, rfl⟩

theorem mem_TC {x : Mt} (hx : x ∈ (TC : Finset Mt)) :
    ∃ w : V, w 0 = 0 ∧ w 1 ≠ 0 ∧ x = vecMulVec w (un 0) := by
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
  rw [Fintype.mem_piFinset] at hw
  exact ⟨w, by simpa using hw 0, by simpa using hw 1, rfl⟩

theorem vB_ne (s : F) : (![0, 0, 1, s] : V) ≠ 0 := fun h => by
  have := congrFun h 2
  simp at this

theorem flags_card : (TA ∪ TB ∪ TC : Finset Mt).card = (q - 1) * (3 * q ^ 2 + 2 * q + 1) := by
  have h2 : 2 ≤ q := Fintype.one_lt_card
  have cA : (TA : Finset Mt).card = q ^ 3 - 1 := by
    rw [TA, card_image_of_injective, card_erase_of_mem, Fintype.card_piFinset]
    · simp [Fin.prod_univ_four, pow_succ]
    · rw [Fintype.mem_piFinset]
      intro i
      fin_cases i <;> simp
    · intro a b e
      funext j
      have := congrFun (congrFun e 3) j
      simpa [vecMulVec_apply, un] using this
  have cB : (TB : Finset Mt).card = q * (q ^ 2 - 1) := by
    rw [TB, card_image_of_injOn, card_product, card_erase_of_mem, Fintype.card_piFinset,
      card_univ]
    · simp [Fin.prod_univ_four, pow_succ]
    · rw [Fintype.mem_piFinset]
      intro i
      fin_cases i <;> simp
    · intro x hx y _ e
      rw [mem_coe, mem_product, mem_erase] at hx
      have ea : x.2 = y.2 := by
        funext j
        have := congrFun (congrFun e 2) j
        simpa [vecMulVec_apply] using this
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx.2.1
      have := congrFun (congrFun e 3) j
      simp [vecMulVec_apply] at this
      rw [← ea] at this
      exact Prod.ext (mul_right_cancel₀ hj this) ea
  have cC : (TC : Finset Mt).card = (q - 1) * q ^ 2 := by
    rw [TC, card_image_of_injective, Fintype.card_piFinset]
    · simp [Fin.prod_univ_four, pow_succ, mul_assoc]
    · intro a b e
      funext j
      have := congrFun (congrFun e j) 0
      simpa [vecMulVec_apply, un] using this
  have dAB : Disjoint (TA : Finset Mt) TB := by
    refine disjoint_left.2 fun x hx hy => ?_
    obtain ⟨a, _, _, rfl⟩ := mem_TA hx
    obtain ⟨s, b, hb, _, _, e⟩ := mem_TB hy
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
    have := congrFun (congrFun e 2) j
    simp [vecMulVec_apply, un] at this
    exact hj this.symm
  have dC : Disjoint (TA ∪ TB : Finset Mt) TC := by
    refine disjoint_left.2 fun x hx hy => ?_
    obtain ⟨w, _, h1, e⟩ := mem_TC hy
    have row : ∀ j, x 1 j = 0 := by
      intro j
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨a, _, _, rfl⟩ := mem_TA hx
        simp [vecMulVec_apply, un]
      · obtain ⟨s, b, _, _, _, rfl⟩ := mem_TB hx
        simp [vecMulVec_apply]
    have := row 0
    rw [e] at this
    exact h1 (by simpa [vecMulVec_apply, un] using this)
  rw [card_union_of_disjoint dC, card_union_of_disjoint dAB, cA, cB, cC]
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [hr]
  have e1 : (r + 1) ^ 3 - 1 = r ^ 3 + 3 * r ^ 2 + 3 * r := by
    have : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
    omega
  have e2 : (r + 1) ^ 2 - 1 = r ^ 2 + 2 * r := by
    have : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    omega
  rw [e1, e2, Nat.add_sub_cancel]
  ring

theorem flags_good {x : Mt} (hx : x ∈ (TA ∪ TB ∪ TC : Finset Mt)) : Good x := by
  simp only [mem_union] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨a, ha, _, rfl⟩ := mem_TA hx
    exact ⟨_, _, un_ne 3, ha, rfl, .inl ⟨by simp [un], by simp [un]⟩⟩
  · obtain ⟨s, a, ha, _, _, rfl⟩ := mem_TB hx
    exact ⟨_, _, vB_ne s, ha, rfl, .inl ⟨by simp, by simp⟩⟩
  · obtain ⟨w, _, h1, rfl⟩ := mem_TC hx
    exact ⟨_, _, fun h => h1 (by rw [h]; rfl), un_ne 0, rfl, .inr ⟨by simp [un], by simp [un]⟩⟩

theorem flags_adj {x y : Mt} (hx : x ∈ (TA ∪ TB ∪ TC : Finset Mt))
    (hy : y ∈ (TA ∪ TB ∪ TC : Finset Mt)) : x * y = 0 ∨ y * x = 0 := by
  simp only [mem_union] at hx hy
  rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
  · obtain ⟨a, _, ha, rfl⟩ := mem_TA hx
    obtain ⟨b, _, _, rfl⟩ := mem_TA hy
    exact .inl (vmv_zero (by simp [un, ha]))
  · obtain ⟨a, _, _, rfl⟩ := mem_TA hx
    obtain ⟨s, b, _, _, hb, rfl⟩ := mem_TB hy
    exact .inr (vmv_zero (by simp [un, hb]))
  · obtain ⟨a, _, _, rfl⟩ := mem_TA hx
    obtain ⟨w, _, _, rfl⟩ := mem_TC hy
    exact .inr (vmv_zero (by simp [un]))
  · obtain ⟨s, a, _, _, ha, rfl⟩ := mem_TB hx
    obtain ⟨b, _, _, rfl⟩ := mem_TA hy
    exact .inl (vmv_zero (by simp [un, ha]))
  · obtain ⟨s, a, _, ha2, ha3, rfl⟩ := mem_TB hx
    obtain ⟨t, b, _, _, _, rfl⟩ := mem_TB hy
    exact .inl (vmv_zero (by simp [dotProduct, Fin.sum_univ_four, ha2, ha3]))
  · obtain ⟨s, a, _, _, _, rfl⟩ := mem_TB hx
    obtain ⟨w, _, _, rfl⟩ := mem_TC hy
    exact .inr (vmv_zero (by simp [un]))
  · obtain ⟨w, _, _, rfl⟩ := mem_TC hx
    obtain ⟨b, _, _, rfl⟩ := mem_TA hy
    exact .inl (vmv_zero (by simp [un]))
  · obtain ⟨w, _, _, rfl⟩ := mem_TC hx
    obtain ⟨s, b, _, _, _, rfl⟩ := mem_TB hy
    exact .inl (vmv_zero (by simp [un]))
  · obtain ⟨w, _, _, rfl⟩ := mem_TC hx
    obtain ⟨v, hv, _, rfl⟩ := mem_TC hy
    exact .inl (vmv_zero (by simp [un, hv]))

theorem flags_sq {x : Mt} (hx : x ∈ (TA ∪ TB ∪ TC : Finset Mt)) : x * x = 0 :=
  (flags_adj hx hx).elim id id

theorem flags_N (i : Fin 4) {x : Mt} (hx : x ∈ (TA ∪ TB ∪ TC : Finset Mt)) :
    x * vecMulVec (nu i) (nh i) = 0 ∨ vecMulVec (nu i : V) (nh i) * x = 0 := by
  simp only [mem_union] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨a, _, ha, rfl⟩ := mem_TA hx
    fin_cases i
    · exact .inr (vmv_zero (by simp [nh, un]))
    · exact .inl (vmv_zero (by simp [nu, un, ha]))
    · exact .inr (vmv_zero (by simp [nh, un]))
    · exact .inr (vmv_zero (by simp [nh, un]))
  · obtain ⟨s, a, _, ha2, ha3, rfl⟩ := mem_TB hx
    fin_cases i
    · exact .inr (vmv_zero (by simp [nh, un]))
    · exact .inl (vmv_zero (by simp [nu, un, ha3]))
    · exact .inl (vmv_zero (by simp [nu, un, ha2]))
    · exact .inr (vmv_zero (by simp [nh, un]))
  · obtain ⟨w, hw, _, rfl⟩ := mem_TC hx
    fin_cases i
    · exact .inr (vmv_zero (by simp [nh, un, hw]))
    · exact .inl (vmv_zero (by simp [nu, un]))
    · exact .inl (vmv_zero (by simp [nu, un]))
    · exact .inl (vmv_zero (by simp [nu, un]))

theorem N_adj (i j : Fin 4) (h : i ≠ j) :
    vecMulVec (nu i : V) (nh i) * vecMulVec (nu j) (nh j) = 0 ∨
      vecMulVec (nu j : V) (nh j) * vecMulVec (nu i) (nh i) = 0 := by
  have key : (nh i : V) ⬝ᵥ nu j = 0 ∨ (nh j : V) ⬝ᵥ nu i = 0 := by
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl h
        | (left; simp [nu, nh, un, dotProduct, Fin.sum_univ_four, Pi.single_apply]; done)
        | (right; simp [nu, nh, un, dotProduct, Fin.sum_univ_four, Pi.single_apply]; done)
  exact key.imp vmv_zero vmv_zero

/-- The six further members: four antiflags, the rank-two matrix and zero. -/
def ex : Fin 6 → Mt :=
  ![vecMulVec (nu 0) (nh 0), vecMulVec (nu 1) (nh 1), vecMulVec (nu 2) (nh 2),
    vecMulVec (nu 3) (nh 3), Z0, 0]

theorem ex_cases (i : Fin 6) : (∃ k : Fin 4, (ex i : Mt) = vecMulVec (nu k) (nh k) ∧
    i.val = k.val) ∨ ((ex i : Mt) = Z0 ∧ i = 4) ∨ ((ex i : Mt) = 0 ∧ i = 5) := by
  fin_cases i
  · exact .inl ⟨0, rfl, rfl⟩
  · exact .inl ⟨1, rfl, rfl⟩
  · exact .inl ⟨2, rfl, rfl⟩
  · exact .inl ⟨3, rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)

theorem Z0_ne : (Z0 : Mt) ≠ 0 := fun h => by
  have := congrFun (congrFun h 2) 0
  simp [Z0, un, vecMulVec_apply, Matrix.add_apply, Pi.single_apply] at this

theorem assoc_zero {x y : Mt} (h : Assoc x y) (hy : y = 0) : x = 0 := by
  obtain ⟨u, hu⟩ := h.1
  rw [hu, hy, zero_mul]

theorem ex_adj (i j : Fin 6) (h : i ≠ j) : (ex i : Mt) * ex j = 0 ∨ (ex j : Mt) * ex i = 0 := by
  rcases ex_cases (F := F) i with ⟨k, e, ik⟩ | ⟨e, ik⟩ | ⟨e, ik⟩ <;>
    rcases ex_cases (F := F) j with ⟨l, e', jl⟩ | ⟨e', jl⟩ | ⟨e', jl⟩
  · rw [e, e']
    exact N_adj k l fun kl => h (Fin.ext (by rw [ik, jl, kl]))
  · rw [e, e']
    exact good_Z0 (good_N k)
  · exact .inl (by rw [e', mul_zero])
  · rw [e, e']
    exact (good_Z0 (good_N l)).symm
  · exact absurd (ik.trans jl.symm) h
  · exact .inl (by rw [e', mul_zero])
  · exact .inl (by rw [e, zero_mul])
  · exact .inl (by rw [e, zero_mul])
  · exact .inl (by rw [e, zero_mul])

theorem ex_inj (i j : Fin 6) (h : Assoc (ex i : Mt) (ex j)) : i = j := by
  have h' : Assoc (ex j : Mt) (ex i) := (assocSetoid F).iseqv.symm h
  have Nne : ∀ k : Fin 4, vecMulVec (nu k : V) (nh k) ≠ 0 := fun k => vmv_ne (nu_ne k) (nh_ne k)
  rcases ex_cases (F := F) i with ⟨k, e, ik⟩ | ⟨e, ik⟩ | ⟨e, ik⟩ <;>
    rcases ex_cases (F := F) j with ⟨l, e', jl⟩ | ⟨e', jl⟩ | ⟨e', jl⟩
  · rw [e, e'] at h
    obtain ⟨c, _, ec⟩ := assoc_r1 (nu_ne k) (nh_ne k) h
    have := congrFun (congrFun ec (![0, 3, 2, 1] k)) (![0, 0, 2, 1] k)
    rw [Matrix.smul_apply, N_entry, N_entry, if_pos rfl] at this
    by_cases kl : l = k
    · exact Fin.ext (by rw [ik, jl, kl])
    · rw [if_neg kl, smul_zero] at this
      exact absurd this one_ne_zero
  · rw [e, e'] at h'
    exact absurd h' (Z0_not _ _)
  · rw [e, e'] at h
    exact absurd (assoc_zero h rfl) (Nne k)
  · rw [e, e'] at h
    exact absurd h (Z0_not _ _)
  · exact ik.trans jl.symm
  · rw [e, e'] at h
    exact absurd (assoc_zero h rfl) Z0_ne
  · rw [e, e'] at h'
    exact absurd (assoc_zero h' rfl) (Nne l)
  · rw [e, e'] at h'
    exact absurd (assoc_zero h' rfl) Z0_ne
  · exact ik.trans jl.symm

theorem lower : 3 * q ^ 2 + 2 * q + 7 ≤ (czdg F).cliqueNum := by
  have h2 : 2 ≤ q := Fintype.one_lt_card
  set f : Mt → Quotient (assocSetoid F) := Quotient.mk _ with hf
  set T : Finset Mt := TA ∪ TB ∪ TC with hT
  have exact' : ∀ x y, f x = f y → Assoc x y := fun x y h => Quotient.exact h
  have cT : 3 * q ^ 2 + 2 * q + 1 ≤ (T.image f).card := by
    have h : T.card ≤ (q - 1) * (T.image f).card := by
      refine card_le_mul_card_image T (q - 1) fun a ha => ?_
      obtain ⟨x0, hx0, e0⟩ := mem_image.1 ha
      have sub : T.filter (fun x => f x = a) ⊆ (univ : Finset Fˣ).image
          fun c : Fˣ => (c : F) • x0 := by
        intro x hx
        rw [mem_filter] at hx
        obtain ⟨u, v, hu, hv, ex, _⟩ := flags_good hx.1
        obtain ⟨u', v', _, _, ey, _⟩ := flags_good hx0
        have as := exact' _ _ (hx.2.trans e0.symm)
        rw [ex, ey] at as
        obtain ⟨l, hl, el⟩ := assoc_r1 hu hv as
        refine mem_image.2 ⟨Units.mk0 l hl, mem_univ _, ?_⟩
        rw [ex, el, ey]
        rfl
      refine le_trans (card_le_card sub) (le_trans card_image_le ?_)
      rw [card_univ, Fintype.card_units]
    rw [hT, flags_card] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have cE : ((univ : Finset (Fin 6)).image fun i => f (ex i)).card = 6 := by
    rw [card_image_of_injective _ (fun i j h => ex_inj i j (exact' _ _ h)), card_univ,
      Fintype.card_fin]
  have dis : Disjoint (T.image f) ((univ : Finset (Fin 6)).image fun i => f (ex i)) := by
    refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨i, _, e⟩ := mem_image.1 hb
    have as := exact' _ _ e
    obtain ⟨u, v, hu, hv, ex', _⟩ := flags_good hx
    rcases ex_cases (F := F) i with ⟨k, ei, _⟩ | ⟨ei, _⟩ | ⟨ei, _⟩
    · rw [ei] at as
      exact N_sq k (mul_eq_zero_of_assoc as as (flags_sq hx))
    · rw [ei, ex'] at as
      exact Z0_not _ _ as
    · rw [ei] at as
      have := assoc_zero ((assocSetoid F).iseqv.symm as) rfl
      rw [ex'] at this
      exact vmv_ne hu hv this
  have rep : ∀ a ∈ T.image f ∪ (univ : Finset (Fin 6)).image (fun i => f (ex i)),
      ∃ x, f x = a ∧ (x ∈ T ∨ ∃ i, x = ex i) := by
    intro a ha
    rcases mem_union.1 ha with ha | ha
    · obtain ⟨x, hx, e⟩ := mem_image.1 ha
      exact ⟨x, e, .inl hx⟩
    · obtain ⟨i, _, e⟩ := mem_image.1 ha
      exact ⟨_, e, .inr ⟨i, rfl⟩⟩
  have mixed : ∀ x ∈ T, ∀ i, x * ex i = 0 ∨ (ex i : Mt) * x = 0 := by
    intro x hx i
    rcases ex_cases (F := F) i with ⟨k, ei, _⟩ | ⟨ei, _⟩ | ⟨ei, _⟩
    · rw [ei]
      exact flags_N k hx
    · rw [ei]
      exact good_Z0 (flags_good hx)
    · exact .inl (by rw [ei, mul_zero])
  have hcl : (czdg F).IsClique
      (T.image f ∪ (univ : Finset (Fin 6)).image (fun i => f (ex i)) : Finset _) := by
    intro a ha b hb hab
    obtain ⟨x, ex1, hx⟩ := rep a ha
    obtain ⟨y, ey1, hy⟩ := rep b hb
    have h : x * y = 0 ∨ y * x = 0 := by
      rcases hx with hx | ⟨i, rfl⟩ <;> rcases hy with hy | ⟨j, rfl⟩
      · exact flags_adj hx hy
      · exact mixed x hx j
      · exact (mixed y hy i).symm
      · exact ex_adj i j fun h => hab (by rw [← ex1, ← ey1, h])
    refine ⟨hab, ?_⟩
    rcases h with h | h
    · exact .inl ⟨x, y, ex1, ey1, h⟩
    · exact .inr ⟨y, x, ey1, ex1, h⟩
  have := hcl.card_le_cliqueNum
  rw [card_union_of_disjoint dis, cE] at this
  omega

/-- The clique number of the compressed zero-divisor graph of `M₄(F_q)`. -/
theorem cliqueNum_czdg : (czdg F).cliqueNum = 3 * Fintype.card F ^ 2 + 2 * Fintype.card F + 7 :=
  le_antisymm upper lower

end ZdgMat4
