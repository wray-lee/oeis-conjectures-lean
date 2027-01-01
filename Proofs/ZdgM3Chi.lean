import Proofs.ZdgMat3
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Nat.Sqrt

/-!
# The chromatic number of the zero-divisor graph of `M₃(F_q)` is not bounded by its clique number

An independent set of square-zero rank-one matrices has at most `q√q + 1` pairwise
non-proportional members, so the chromatic number is at least
`(q² - 1)(q² + q + 1) / (q√q + 1)`, while the clique number is `2q² - q + 2`.
-/

namespace ZdgM3Chi

open Matrix Finset ZdgMat3
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

local notation "q" => Fintype.card F

theorem card_ker {H : Type*} [AddCommGroup H] [Fintype H] (f : (Fin 3 → F) →+ H)
    (hf : Function.Surjective f) :
    (univ.filter fun w => w ≠ 0 ∧ f w = 0).card * Fintype.card H + Fintype.card H = q ^ 3 := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin] at h1
  have h2 : Fintype.card f.ker = (univ.filter fun w => f w = 0).card :=
    Fintype.card_of_subtype _ fun w => by simp [AddMonoidHom.mem_ker]
  have h3 : (univ.filter fun w => w ≠ 0 ∧ f w = 0) = (univ.filter fun w => f w = 0).erase 0 := by
    ext w; simp
  have h4 : (0 : Fin 3 → F) ∈ univ.filter fun w => f w = 0 := by simp
  rw [h3, h1, h2, ← card_erase_add_one h4]
  ring

/-- `w ↦ w ⬝ᵥ u`. -/
def dot (u : Fin 3 → F) : (Fin 3 → F) →+ F where
  toFun w := w ⬝ᵥ u
  map_zero' := zero_dotProduct u
  map_add' a b := add_dotProduct a b u

theorem card_one {u : Fin 3 → F} (hu : u ≠ 0) :
    (univ.filter fun w : Fin 3 → F => w ≠ 0 ∧ w ⬝ᵥ u = 0).card * q + q = q ^ 3 := by
  refine card_ker (dot u) fun a => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  refine ⟨Pi.single i (a / u i), ?_⟩
  change Pi.single i (a / u i) ⬝ᵥ u = a
  rw [single_dotProduct, div_mul_cancel₀ a hi]

theorem card_two {u u' : Fin 3 → F} (h : cr u u' ≠ 0) :
    (univ.filter fun w : Fin 3 → F => w ≠ 0 ∧ w ⬝ᵥ u = 0 ∧ w ⬝ᵥ u' = 0).card * q ^ 2 + q ^ 2
      = q ^ 3 := by
  have := card_ker ((dot u).prod (dot u')) fun ⟨a, b⟩ => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    set n : Fin 3 → F := Pi.single i 1 with hn
    have d : n ⬝ᵥ cr u u' ≠ 0 := by rw [hn, single_dotProduct, one_mul]; exact hi
    have e1 : cr u' n ⬝ᵥ u = n ⬝ᵥ cr u u' := by
      simp [cr, dotProduct, Fin.sum_univ_three]; ring
    have e2 : cr u' n ⬝ᵥ u' = 0 := by simp [cr, dotProduct, Fin.sum_univ_three]; ring
    have e3 : cr n u ⬝ᵥ u = 0 := by simp [cr, dotProduct, Fin.sum_univ_three]; ring
    have e4 : cr n u ⬝ᵥ u' = n ⬝ᵥ cr u u' := by
      simp [cr, dotProduct, Fin.sum_univ_three]; ring
    refine ⟨(a / (n ⬝ᵥ cr u u')) • cr u' n + (b / (n ⬝ᵥ cr u u')) • cr n u, Prod.ext ?_ ?_⟩
    · change _ ⬝ᵥ u = a
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, e1, e3, smul_zero, add_zero,
        smul_eq_mul, div_mul_cancel₀ a d]
    · change _ ⬝ᵥ u' = b
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, e2, e4, smul_zero, zero_add,
        smul_eq_mul, div_mul_cancel₀ b d]
  rw [Fintype.card_prod, ← pow_two] at this
  simpa [dot, Prod.ext_iff] using this

/-- Square-zero matrices of rank one. -/
def Sq (M : Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∃ u v : Fin 3 → F, u ≠ 0 ∧ v ≠ 0 ∧ v ⬝ᵥ u = 0 ∧ M = vecMulVec u v

theorem vmv_ne {u v : Fin 3 → F} (hu : u ≠ 0) (hv : v ≠ 0) : vecMulVec u v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  intro c
  have := congrFun (congrFun c i) j
  rw [vecMulVec_apply] at this
  exact mul_ne_zero hi hj this

theorem vmv_mul (u v u' v' : Fin 3 → F) :
    vecMulVec u v * vecMulVec u' v' = (v ⬝ᵥ u') • vecMulVec u v' := by
  ext i j
  rw [Matrix.smul_apply, Matrix.mul_apply]
  simp only [vecMulVec_apply, dotProduct, Fin.sum_univ_three, smul_eq_mul]
  ring

theorem indep_card (I : Finset (Matrix (Fin 3) (Fin 3) F)) (hI : ∀ M ∈ I, Sq M)
    (ind : ∀ M ∈ I, ∀ M' ∈ I, M ≠ M' → M * M' ≠ 0) : I.card ≤ Nat.sqrt (q ^ 3) + 1 := by
  suffices h : ((I.card : ℤ) - 1) ^ 2 ≤ (q : ℤ) ^ 3 by
    rcases Nat.eq_zero_or_pos I.card with h0 | h0
    · omega
    have : (I.card - 1) ^ 2 ≤ q ^ 3 := by
      have e : ((I.card - 1 : ℕ) : ℤ) = (I.card : ℤ) - 1 := by omega
      rw [← e] at h
      exact_mod_cast h
    have := Nat.le_sqrt'.2 this
    omega
  have hq : 2 ≤ q := Fintype.one_lt_card
  have ch : ∀ M : I, ∃ u v : Fin 3 → F, u ≠ 0 ∧ v ≠ 0 ∧ v ⬝ᵥ u = 0 ∧ M.1 = vecMulVec u v :=
    fun M => hI M.1 M.2
  choose u v hu hv h0 hM using ch
  have opp : ∀ a b : I, v a ⬝ᵥ u b = 0 → a = b := fun a b e => by
    by_contra ne
    refine ind a.1 a.2 b.1 b.2 (fun c => ne (Subtype.ext c)) ?_
    rw [hM a, hM b, vmv_mul, e, zero_smul]
  have indp : ∀ a b : I, a ≠ b → cr (u a) (u b) ≠ 0 := fun a b ne c => by
    obtain ⟨t, ht⟩ := par (hu a) c
    exact ne (opp a b (by rw [ht, dotProduct_smul, h0, smul_zero]))
  set L : Finset (Fin 3 → F) := univ.filter fun w => w ≠ 0 with hL
  set x : (Fin 3 → F) → ℤ := fun w => ∑ a : I, if w ⬝ᵥ u a = 0 then 1 else 0 with hx
  have cnt : ∀ (P : (Fin 3 → F) → Prop) [DecidablePred P], (∑ w ∈ L, if P w then (1 : ℤ) else 0)
      = (univ.filter fun w => w ≠ 0 ∧ P w).card := fun P _ => by
    rw [sum_boole, hL, filter_filter]
  have one : ∀ a : I, ((univ.filter fun w : Fin 3 → F => w ≠ 0 ∧ w ⬝ᵥ u a = 0).card : ℤ)
      = (q : ℤ) ^ 2 - 1 := fun a => by
    have h := card_one (hu a)
    have h' : ((univ.filter fun w : Fin 3 → F => w ≠ 0 ∧ w ⬝ᵥ u a = 0).card : ℤ) * q + q
        = (q : ℤ) ^ 3 := by exact_mod_cast h
    have q0 : (q : ℤ) ≠ 0 := by omega
    exact mul_right_cancel₀ q0 (by linear_combination h')
  have two : ∀ a b : I, a ≠ b → ((univ.filter fun w : Fin 3 → F =>
      w ≠ 0 ∧ w ⬝ᵥ u a = 0 ∧ w ⬝ᵥ u b = 0).card : ℤ) = (q : ℤ) - 1 := fun a b ne => by
    have h := card_two (indp a b ne)
    have h' : ((univ.filter fun w : Fin 3 → F => w ≠ 0 ∧ w ⬝ᵥ u a = 0 ∧ w ⬝ᵥ u b = 0).card : ℤ)
        * (q : ℤ) ^ 2 + (q : ℤ) ^ 2 = (q : ℤ) ^ 3 := by exact_mod_cast h
    have q0 : (q : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by omega)
    exact mul_right_cancel₀ q0 (by linear_combination h')
  have card_I : (univ : Finset I).card = I.card := by rw [card_univ, Fintype.card_coe]
  have s1 : ∑ w ∈ L, x w = I.card * ((q : ℤ) ^ 2 - 1) := by
    simp only [hx]
    rw [sum_comm, sum_congr rfl fun a _ => (cnt _).trans (one a), sum_const, card_I,
      nsmul_eq_mul]
  have s2 : ∑ w ∈ L, x w ^ 2
      = I.card * (((q : ℤ) ^ 2 - 1) + (I.card - 1) * ((q : ℤ) - 1)) := by
    have e : ∀ w, x w ^ 2
        = ∑ a : I, ∑ b : I, if w ⬝ᵥ u a = 0 ∧ w ⬝ᵥ u b = 0 then (1 : ℤ) else 0 := fun w => by
      simp only [hx, sq, sum_mul_sum, ite_and]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    have inner : ∀ a : I, (∑ w ∈ L, ∑ b : I, if w ⬝ᵥ u a = 0 ∧ w ⬝ᵥ u b = 0 then (1 : ℤ) else 0)
        = ((q : ℤ) ^ 2 - 1) + (I.card - 1) * ((q : ℤ) - 1) := fun a => by
      rw [sum_comm, ← add_sum_erase _ _ (mem_univ a)]
      congr 1
      · rw [cnt fun w => w ⬝ᵥ u a = 0 ∧ w ⬝ᵥ u a = 0]
        simp only [and_self]
        exact one a
      · rw [sum_congr rfl fun b hb => (cnt fun w => w ⬝ᵥ u a = 0 ∧ w ⬝ᵥ u b = 0).trans (two a b (mem_erase.1 hb).1.symm), sum_const,
          card_erase_of_mem (mem_univ a), card_I, nsmul_eq_mul,
          Nat.cast_sub (card_pos.2 ⟨a.1, a.2⟩), Nat.cast_one]
    simp only [e]
    rw [sum_comm, sum_congr rfl fun a _ => inner a, sum_const, card_I, nsmul_eq_mul]
  -- the multiples of the `v a` meet exactly one point
  set T : Finset (Fin 3 → F) :=
    ((univ : Finset I) ×ˢ (univ : Finset Fˣ)).image fun p => p.2.1 • v p.1 with hT
  have TL : T ⊆ L := fun w hw => by
    obtain ⟨p, -, rfl⟩ := mem_image.1 hw
    exact mem_filter.2 ⟨mem_univ _, smul_ne_zero p.2.ne_zero (hv p.1)⟩
  have zero_iff : ∀ (a b : I) (c : Fˣ), (c.1 • v a) ⬝ᵥ u b = 0 ↔ a = b := fun a b c => by
    rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right c.ne_zero]
    exact ⟨opp a b, fun h => h ▸ h0 a⟩
  have Tc : T.card = I.card * (q - 1) := by
    rw [hT, card_image_of_injective, card_product, card_I, card_univ, Fintype.card_units]
    rintro ⟨a, c⟩ ⟨b, d⟩ e
    dsimp only at e
    have : a = b := (zero_iff a b c).1 (by rw [e]; exact (zero_iff b b d).2 rfl)
    subst this
    have : c = d := Units.ext (smul_left_injective F (hv a) e)
    rw [this]
  have xT : ∀ w ∈ T, x w = 1 := fun w hw => by
    obtain ⟨⟨a, c⟩, -, rfl⟩ := mem_image.1 hw
    simp only [hx, zero_iff]
    rw [sum_ite_eq univ a, if_pos (mem_univ _)]
  have TcZ : (T.card : ℤ) = I.card * ((q : ℤ) - 1) := by
    rw [Tc, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have Lc : (L.card : ℤ) = (q : ℤ) ^ 3 - 1 := by
    have e : L = univ.erase 0 := by ext w; simp [hL]
    rw [e, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one]
  have Rc : ((L \ T).card : ℤ) = (q : ℤ) ^ 3 - 1 - I.card * ((q : ℤ) - 1) := by
    have := card_sdiff_add_card_eq_card TL
    rw [← Lc, ← TcZ, ← this, Nat.cast_add]
    ring
  have r1 : ∑ w ∈ L \ T, x w = I.card * ((q : ℤ) - 1) * q := by
    have := sum_sdiff TL (f := x)
    rw [s1, sum_congr (s₂ := T) rfl xT, sum_const, nsmul_one, TcZ] at this
    linear_combination this
  have r2 : ∑ w ∈ L \ T, x w ^ 2 = I.card * ((q : ℤ) - 1) * (q + I.card - 1) := by
    have := sum_sdiff TL (f := fun w => x w ^ 2)
    rw [s2, sum_congr (s₂ := T) (g := fun _ => (1 : ℤ)) rfl fun w hw => by rw [xT w hw, one_pow],
      sum_const, nsmul_one, TcZ] at this
    linear_combination this
  have cs := sq_sum_le_card_mul_sum_sq (s := L \ T) (f := x)
  rw [r1, r2, Rc] at cs
  rcases Nat.eq_zero_or_pos I.card with h0' | h0'
  · rw [h0']
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    have := pow_le_pow_left₀ (by norm_num) this 3
    norm_num
    linarith
  have m0 : (0 : ℤ) < I.card := by exact_mod_cast h0'
  have q1 : (0 : ℤ) < (q : ℤ) - 1 := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    omega
  have pos : (0 : ℤ) < I.card * ((q : ℤ) - 1) ^ 2 := mul_pos m0 (pow_pos q1 2)
  have key : (I.card : ℤ) * q ^ 2 ≤ (q ^ 2 + q + 1 - I.card) * (q + I.card - 1) :=
    le_of_mul_le_mul_left (by linear_combination cs) pos
  nlinarith [key]

/-- The set of square-zero rank-one matrices. -/
noncomputable def S (F : Type*) [Field F] [Fintype F] : Finset (Matrix (Fin 3) (Fin 3) F) :=
  univ.filter Sq

theorem card_S : (S F).card = (q ^ 2 - 1) * (q ^ 2 + q + 1) := by
  have hq : 2 ≤ q := Fintype.one_lt_card
  set L : Finset (Fin 3 → F) := univ.filter fun w => w ≠ 0 with hL
  set P : Finset ((Fin 3 → F) × (Fin 3 → F)) :=
    (L ×ˢ L).filter fun p => p.2 ⬝ᵥ p.1 = 0 with hP
  have Lc : L.card = q ^ 3 - 1 := by
    have e : L = univ.erase 0 := by ext w; simp [hL]
    rw [e, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin]
  have Pc : P.card = (q ^ 3 - 1) * (q ^ 2 - 1) := by
    have fib : ∀ u ∈ L, (P.filter fun p => p.1 = u).card = q ^ 2 - 1 := fun u hu => by
      have hu' : u ≠ 0 := (mem_filter.1 hu).2
      have e : (P.filter fun p => p.1 = u)
          = (univ.filter fun w : Fin 3 → F => w ≠ 0 ∧ w ⬝ᵥ u = 0).image (Prod.mk u) := by
        ext ⟨a, b⟩
        simp only [hP, hL, mem_filter, mem_product, mem_univ, true_and, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨-, hb⟩, h⟩, rfl⟩
          exact ⟨b, ⟨hb, h⟩, rfl, rfl⟩
        · rintro ⟨w, ⟨hw, h⟩, rfl, rfl⟩
          exact ⟨⟨⟨hu', hw⟩, h⟩, rfl⟩
      rw [e, card_image_of_injective _ (Prod.mk_right_injective u)]
      have h := card_one hu'
      have : ((univ.filter fun w : Fin 3 → F => w ≠ 0 ∧ w ⬝ᵥ u = 0).card + 1) * q = q ^ 2 * q := by
        rw [add_one_mul, h]; ring
      have := Nat.eq_of_mul_eq_mul_right (by omega) this
      omega
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := L) fun p hp =>
      (mem_product.1 (mem_filter.1 hp).1).1, sum_congr rfl fib, sum_const, Lc, smul_eq_mul]
  have img : P.image (fun p => vecMulVec p.1 p.2) = S F := by
    ext M
    simp only [S, Sq, hP, hL, mem_image, mem_filter, mem_product, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, h⟩, rfl⟩
      exact ⟨a, b, ha, hb, h, rfl⟩
    · rintro ⟨a, b, ha, hb, h, rfl⟩
      exact ⟨a, b, ⟨⟨ha, hb⟩, h⟩, rfl⟩
  have fib : ∀ M ∈ S F, (P.filter fun p => vecMulVec p.1 p.2 = M).card = q - 1 := fun M hM => by
    obtain ⟨u, v, hu, hv, h, rfl⟩ := (mem_filter.1 hM).2
    have e : (P.filter fun p => vecMulVec p.1 p.2 = vecMulVec u v)
        = (univ : Finset Fˣ).image fun c => (c.1 • u, (c⁻¹).1 • v) := by
      ext ⟨a, b⟩
      simp only [hP, hL, mem_filter, mem_product, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, -⟩, e⟩
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
        have E : ∀ k l, a k * b l = u k * v l := fun k l => by
          simpa [vecMulVec_apply] using congrFun (congrFun e k) l
        have bj : b j ≠ 0 := fun c => by
          have := E i j
          rw [c, mul_zero] at this
          exact mul_ne_zero hi hj this.symm
        have c0 : v j / b j ≠ 0 := div_ne_zero hj bj
        refine ⟨Units.mk0 _ c0, ?_, ?_⟩
        · funext k
          change v j / b j * u k = a k
          rw [div_mul_eq_mul_div, div_eq_iff bj, E k j, mul_comm]
        · funext l
          change (v j / b j)⁻¹ * v l = b l
          have ai : a i ≠ 0 := fun c => by
            have := E i j
            rw [c, zero_mul] at this
            exact mul_ne_zero hi hj this.symm
          rw [inv_div, div_mul_eq_mul_div, div_eq_iff hj]
          refine mul_left_cancel₀ ai ?_
          linear_combination v l * E i j - v j * E i l
      · rintro ⟨c, rfl, rfl⟩
        refine ⟨⟨⟨smul_ne_zero c.ne_zero hu, smul_ne_zero (c⁻¹).ne_zero hv⟩, ?_⟩, ?_⟩
        · rw [smul_dotProduct, dotProduct_smul, h, smul_zero, smul_zero]
        · ext k l
          simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val]
          field_simp
    rw [e, card_image_of_injective, card_univ, Fintype.card_units]
    intro c d hcd
    exact Units.ext (smul_left_injective F hu (congrArg Prod.fst hcd))
  have tot : P.card = (S F).card * (q - 1) := by
    rw [card_eq_sum_card_image (fun p => vecMulVec p.1 p.2), img, sum_congr rfl fib, sum_const,
      smul_eq_mul]
  rw [Pc] at tot
  have e3 : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [e3] at tot
  refine Nat.eq_of_mul_eq_mul_right (show 0 < q - 1 by omega) (tot.symm.trans ?_)
  ring

theorem card_le_of_colorable {k : ℕ} (h : (mzdg F).Colorable k) :
    (q ^ 2 - 1) * (q ^ 2 + q + 1) ≤ k * (Nat.sqrt (q ^ 3) + 1) := by
  obtain ⟨c⟩ := h
  have vert : ∀ M : S F, IsVertex M.1 := fun ⟨M, hM⟩ => by
    obtain ⟨u, v, hu, hv, h, rfl⟩ := (mem_filter.1 hM).2
    exact ⟨vmv_ne hu hv, _, vmv_ne hu hv, Or.inl (by rw [vmv_mul, h, zero_smul])⟩
  set col : S F → Fin k := fun M => c ⟨M.1, vert M⟩ with hcol
  have cls : ∀ i, (univ.filter fun M => col M = i).card ≤ Nat.sqrt (q ^ 3) + 1 := fun i => by
    rw [← card_image_of_injective _ Subtype.val_injective]
    refine indep_card _ (fun M hM => ?_) fun M hM M' hM' ne e => ?_
    · obtain ⟨N, -, rfl⟩ := mem_image.1 hM
      exact (mem_filter.1 N.2).2
    · obtain ⟨N, hN, rfl⟩ := mem_image.1 hM
      obtain ⟨N', hN', rfl⟩ := mem_image.1 hM'
      have adj : (mzdg F).Adj ⟨N.1, vert N⟩ ⟨N'.1, vert N'⟩ :=
        ⟨fun h => ne (congrArg (fun z : {x // IsVertex x} => z.1) h), Or.inl e⟩
      exact c.valid adj ((mem_filter.1 hN).2.trans (mem_filter.1 hN').2.symm)
  have := card_le_mul_card_image (f := col) (univ : Finset (S F)) (Nat.sqrt (q ^ 3) + 1)
    fun i _ => cls i
  rw [card_univ, Fintype.card_coe, card_S] at this
  refine this.trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (Fintype.card_fin k).le)

/-- A lower bound for the chromatic number of the zero-divisor graph of `M₃(F_q)`. -/
theorem le_chromaticNumber :
    (((q ^ 2 - 1) * (q ^ 2 + q + 1) : ℕ) : ℕ∞)
      ≤ (mzdg F).chromaticNumber * ((Nat.sqrt (q ^ 3) + 1 : ℕ) : ℕ∞) := by
  have : Fintype {x : Matrix (Fin 3) (Fin 3) F // IsVertex x} := Fintype.ofFinite _
  have col := (mzdg F).colorable_of_fintype
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (mzdg F).chromaticNumber = k :=
    ENat.ne_top_iff_exists.1 (SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, col⟩)
      |>.imp fun _ h => h.symm
  have := card_le_of_colorable (F := F) (k := k)
    (SimpleGraph.chromaticNumber_le_iff_colorable.1 hk.le)
  rw [hk]
  exact_mod_cast this

/-- The chromatic number is not bounded by any multiple of the clique number. -/
theorem mul_cliqueNum_lt_chromaticNumber (C : ℕ) (hC : 16 * C ^ 2 < q) :
    ((C * (mzdg F).cliqueNum : ℕ) : ℕ∞) < (mzdg F).chromaticNumber := by
  have hq : 2 ≤ q := Fintype.one_lt_card
  have : Fintype {x : Matrix (Fin 3) (Fin 3) F // IsVertex x} := Fintype.ofFinite _
  rw [← not_le, SimpleGraph.chromaticNumber_le_iff_colorable, cliqueNum_mzdg]
  intro col
  have h := card_le_of_colorable col
  set s := Nat.sqrt (q ^ 3) with hs
  have s1 : 1 ≤ s := Nat.le_sqrt'.2 (by
    have := Nat.one_le_pow 3 q (by omega)
    simpa using this)
  have s2 : s ^ 2 ≤ q ^ 3 := Nat.sqrt_le' _
  have big : 2 * C * (s + 1) < q ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) ?_
    calc (2 * C * (s + 1)) ^ 2 ≤ (2 * C * (2 * s)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) 2
      _ = 16 * C ^ 2 * s ^ 2 := by ring
      _ ≤ 16 * C ^ 2 * q ^ 3 := Nat.mul_le_mul_left _ s2
      _ < q * q ^ 3 := Nat.mul_lt_mul_of_pos_right hC (pow_pos (by omega) 3)
      _ = (q ^ 2) ^ 2 := by ring
  have om : 2 * q ^ 2 - q + 2 ≤ 2 * q ^ 2 := by
    have : q * 2 ≤ q * q := Nat.mul_le_mul_left _ hq
    have : q ^ 2 = q * q := sq _
    omega
  have low : q ^ 2 * q ^ 2 ≤ (q ^ 2 - 1) * (q ^ 2 + q + 1) := by
    obtain ⟨r, hr⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
    have e : q ^ 2 - 1 = r ^ 2 + 4 * r + 3 := by
      rw [hr]; exact Nat.sub_eq_of_eq_add (by ring)
    rw [e, hr]
    exact Nat.le.intro (k := r ^ 3 + 6 * r ^ 2 + 11 * r + 5) (by ring)
  have up : C * (2 * q ^ 2 - q + 2) * (s + 1) < q ^ 2 * q ^ 2 :=
    calc C * (2 * q ^ 2 - q + 2) * (s + 1) ≤ C * (2 * q ^ 2) * (s + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ om)
      _ = q ^ 2 * (2 * C * (s + 1)) := by ring
      _ < q ^ 2 * q ^ 2 := Nat.mul_lt_mul_of_pos_left big (pow_pos (by omega) 2)
  omega

end ZdgM3Chi
