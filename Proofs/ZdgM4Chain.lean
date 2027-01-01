import Proofs.ZdgM3Chain
import Proofs.ZdgMat4Gamma

/-!
# Clique numbers of zero-divisor graphs of `4 × 4` matrices over finite chain rings

For a finite commutative chain ring `R` with residue field of size `q` and nilpotency index `t`,
the zero-divisor graph of `M₄(R)` has clique number `q ^ (8 t) - 1` if `t` is even and
`(q⁴ + 2 q³ - 2 q²) q ^ (8 (t - 1)) + 3` if `t` is odd.
-/

namespace ZdgM4Chain

open Matrix Finset Module Submodule ZdgChain
open scoped Classical

universe u

/-- A clique in the sense of the zero-divisor graph, with `0` added. -/
def Cl {R : Type*} [CommRing R] (D : Finset (Matrix (Fin 4) (Fin 4) R)) : Prop :=
  0 ∈ D ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x * y = 0 ∨ y * x = 0

/-- The weighted size: square-zero elements count `W` times. -/
def wt {R : Type*} [CommRing R] [DecidableEq R] (W : ℕ) (D : Finset (Matrix (Fin 4) (Fin 4) R)) : ℕ :=
  W * (D.filter fun x => x * x = 0).card + (D.filter fun x => ¬x * x = 0).card

/-- The size of the largest clique of square-zero matrices over the field with `q` elements. -/
def S (q : ℕ) : ℕ := q ^ 4 + 2 * q ^ 3 - 2 * q ^ 2

/-- The bound for the weighted size. -/
def bnd (W q t : ℕ) : ℕ :=
  if Even t then W * q ^ (16 * (t / 2)) else W * (S q * q ^ (16 * (t / 2))) + 4

theorem wt_le_mul {R : Type*} [CommRing R] [DecidableEq R] {W : ℕ} (hW : 1 ≤ W)
    (D : Finset (Matrix (Fin 4) (Fin 4) R)) : wt W D ≤ W * D.card := by
  unfold wt
  rw [← card_filter_add_card_filter_not (s := D) (fun x => x * x = 0), mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hW) _

theorem S_add {q : ℕ} (hq : 2 ≤ q) : S q + 2 * q ^ 2 = q ^ 4 + 2 * q ^ 3 := by
  have : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold S
  omega

/-! ### The field case -/

section Field

open ZdgMat4 (IsCl Adj pr Valid)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "V" => (Fin 4 → F)
local notation "W" => Submodule F (Fin 4 → F)
local notation "d" => Module.finrank F
local notation "q" => Fintype.card F

/-- The weighted bound for square-zero configurations of image-kernel pairs. -/
theorem wsq (T : Finset (W × W)) (hT : IsCl T) (sq : ∀ x ∈ T, x.1 ≤ x.2) :
    ∑ x ∈ T, ZdgMat4.wt x + 2 * q ^ 2 + 1 ≤ q ^ 4 + 2 * q ^ 3 := by
  have h2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have val : ∀ x ∈ T, d x.1 + d x.2 = 4 ∧ 1 ≤ d x.1 ∧ d x.1 ≤ 3 := fun x hx => hT.1 x hx
  have dims : ∀ x ∈ T, d x.1 = 1 ∨ (d x.1 = 2 ∧ x.1 = x.2) := by
    intro x hx
    have v := val x hx
    have := finrank_mono (R := F) (sq x hx)
    rcases (show d x.1 = 1 ∨ d x.1 = 2 by omega) with h | h
    · exact .inl h
    exact .inr ⟨h, ZdgMat4.eqf (sq x hx) (by omega)⟩
  have w1 : ∀ x ∈ T, d x.1 = 1 → ZdgMat4.wt x = r := fun x hx h => by
    rw [ZdgMat4.wt1 h (sq x hx)]
    omega
  by_cases diag : ∃ x ∈ T, d x.1 = 2
  swap
  · have all : ∑ x ∈ T, ZdgMat4.wt x = T.card * r := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => w1 x hx ((dims x hx).resolve_right fun h => diag ⟨x, hx, h.1⟩)
    have m := Nat.mul_le_mul_right r (ZdgMat4.model T hT)
    rw [all]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right m _) _) ?_
    obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [hr, hs]
    nlinarith [Nat.zero_le (s ^ 3), Nat.zero_le (s ^ 4), Nat.zero_le (s ^ 2)]
  obtain ⟨z, hz, hL⟩ := diag
  have ez : z.1 = z.2 := by
    rcases dims z hz with h | h
    · omega
    · exact h.2
  set L0 := z.1 with hL0
  set T1 := T.erase z with hT1
  have m1 : ∀ x ∈ T1, x ∈ T ∧ d x.1 = 1 ∧ d x.2 = 3 := by
    intro x hx
    obtain ⟨ne, hx⟩ := mem_erase.1 hx
    have v := val x hx
    rcases dims x hx with h | ⟨h, e⟩
    · exact ⟨hx, h, by omega⟩
    refine absurd ?_ ne
    have eq : x.1 = L0 := by
      rcases hT.2 x hx z hz ne with k | k
      · exact ZdgMat4.eqf (k.trans ez.ge) (by omega)
      · exact (ZdgMat4.eqf (k.trans e.ge) (h.trans hL.symm).le).symm
    exact Prod.ext eq (e.symm.trans (eq.trans ez))
  have total : ∑ x ∈ T, ZdgMat4.wt x = (q ^ 2 - 1) * (q ^ 2 - q) + T1.card * r := by
    rw [← add_sum_erase _ _ hz, ← hT1, ZdgMat4.wt2 hL ez.le, ← smul_eq_mul (a := T1.card),
      ← sum_const]
    exact congrArg _ (sum_congr rfl fun x hx => w1 x (m1 x hx).1 (m1 x hx).2.1)
  set X := T1.filter fun x => x.1 ≤ L0 ∧ L0 ≤ x.2 with hX
  set U := T1.filter fun x => x.1 ≤ L0 ∧ ¬L0 ≤ x.2 with hU
  set Y := T1.filter fun x => ¬x.1 ≤ L0 ∧ L0 ≤ x.2 with hY
  have cover : T1 ⊆ (X ∪ U) ∪ Y := by
    intro x hx
    have adj : x.1 ≤ L0 ∨ L0 ≤ x.2 := by
      rcases hT.2 x (m1 x hx).1 z hz (mem_erase.1 hx).1 with k | k
      · exact .inl (k.trans ez.ge)
      · exact .inr k
    by_cases a : x.1 ≤ L0
    · by_cases b : L0 ≤ x.2
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, a, b⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hx, a, adj.resolve_left a⟩)
  have cX : X.card ≤ (q + 1) * (q + 1) := by
    have sub : X ⊆ (X.image Prod.fst) ×ˢ (X.image Prod.snd) := fun x hx =>
      mem_product.2 ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
    have a : (X.image Prod.fst).card ≤ q + 1 := by
      refine ZdgMat4.mid2 (bot_le : ⊥ ≤ L0) (by rw [finrank_bot, hL]) _ fun C hC => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
      rw [hX, mem_filter] at hx
      exact ⟨bot_le, hx.2.1, by rw [finrank_bot, (m1 x hx.1).2.1]⟩
    have b : (X.image Prod.snd).card ≤ q + 1 := by
      refine ZdgMat4.planes2 hL _ fun C hC => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
      rw [hX, mem_filter] at hx
      exact ⟨(m1 x hx.1).2.2, hx.2.2⟩
    have h1 := card_le_card sub
    rw [card_product] at h1
    exact le_trans h1 (Nat.mul_le_mul a b)
  have cU : U.card ≤ q ^ 2 := by
    have mU : ∀ x ∈ U, x ∈ T ∧ d x.1 = 1 ∧ d x.2 = 3 ∧ x.1 ≤ L0 ∧ ¬L0 ≤ x.2 := fun x hx => by
      rw [hU, mem_filter] at hx
      exact ⟨(m1 x hx.1).1, (m1 x hx.1).2.1, (m1 x hx.1).2.2, hx.2⟩
    have cut : ∀ x ∈ U, d (x.2 ⊓ L0 : W) = 1 := fun x hx => by
      rw [inf_comm]
      exact ZdgMat4.inf_line_plane hL (mU x hx).2.2.1 (mU x hx).2.2.2.2
    have self : ∀ x ∈ U, x.1 = x.2 ⊓ L0 := fun x hx =>
      ZdgMat4.inf_pt (mU x hx).2.1 (cut x hx).le (sq x (mU x hx).1) (mU x hx).2.2.2.1
    have same : ∀ x ∈ U, ∀ y ∈ U, x.1 = y.1 := by
      intro x hx y hy
      by_cases e : x = y
      · rw [e]
      have a := mU x hx
      have b := mU y hy
      rcases hT.2 x a.1 y b.1 e with h | h
      · exact (ZdgMat4.inf_pt a.2.1 (cut y hy).le h a.2.2.2.1).trans (self y hy).symm
      · exact ((ZdgMat4.inf_pt b.2.1 (cut x hx).le h b.2.2.2.1).trans (self x hx).symm).symm
    rcases U.eq_empty_or_nonempty with he | ⟨a0, ha0⟩
    · rw [he]; simp
    rw [← ZdgMat4.card_snd _ same]
    refine ZdgMat4.planes3 (mU a0 ha0).2.1 hL (mU a0 ha0).2.2.2.1 _ fun C hC => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
    have a := mU x hx
    exact ⟨a.2.2.1, (same a0 ha0 x hx).le.trans (sq x a.1), a.2.2.2.2⟩
  have cY : Y.card ≤ q ^ 2 := by
    have mY : ∀ x ∈ Y, x ∈ T ∧ d x.1 = 1 ∧ d x.2 = 3 ∧ ¬x.1 ≤ L0 ∧ L0 ≤ x.2 := fun x hx => by
      rw [hY, mem_filter] at hx
      exact ⟨(m1 x hx.1).1, (m1 x hx.1).2.1, (m1 x hx.1).2.2, hx.2⟩
    have join : ∀ x ∈ Y, d (L0 ⊔ x.1 : W) = 3 := fun x hx =>
      ZdgMat4.sup_line_pt hL (mY x hx).2.1 (mY x hx).2.2.2.1
    have up : ∀ x ∈ Y, ∀ K : W, d K = 3 → L0 ≤ K → x.1 ≤ K → L0 ⊔ x.1 = K := fun x hx K hK a b =>
      ZdgMat4.eqf (sup_le a b) (by rw [join x hx, hK])
    have self : ∀ x ∈ Y, L0 ⊔ x.1 = x.2 := fun x hx =>
      up x hx x.2 (mY x hx).2.2.1 (mY x hx).2.2.2.2 (sq x (mY x hx).1)
    have same : ∀ x ∈ Y, ∀ y ∈ Y, x.2 = y.2 := by
      intro x hx y hy
      by_cases e : x = y
      · rw [e]
      have a := mY x hx
      have b := mY y hy
      rcases hT.2 x a.1 y b.1 e with h | h
      · exact (self x hx).symm.trans (up x hx y.2 b.2.2.1 b.2.2.2.2 h)
      · exact ((self y hy).symm.trans (up y hy x.2 a.2.2.1 a.2.2.2.2 h)).symm
    rcases Y.eq_empty_or_nonempty with he | ⟨b0, hb0⟩
    · rw [he]; simp
    rw [← ZdgMat4.card_fst _ same]
    have hb := mY b0 hb0
    refine ZdgMat4.off (U := L0) (B := b0.2) hb.2.2.2.2 hL hb.2.2.1 _ fun C hC => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
    have a := mY x hx
    exact ⟨(sq x a.1).trans (same x hx b0 hb0).le, a.2.1, a.2.2.2.1⟩
  have c1 : T1.card ≤ (q + 1) * (q + 1) + q ^ 2 + q ^ 2 := by
    have h1 := (card_le_card cover).trans (card_union_le _ _)
    have h3 := card_union_le X U
    omega
  have m := Nat.mul_le_mul_right r c1
  have id : (q ^ 2 - 1) * (q ^ 2 - q) + ((q + 1) * (q + 1) + q ^ 2 + q ^ 2) * r + 2 * q ^ 2 + 1
      = q ^ 4 + 2 * q ^ 3 := by
    have gv : (q ^ 2 - 1) * (q ^ 2 - q) = (r ^ 2 + 2 * r) * (r ^ 2 + r) := by
      have a : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
      rw [hr]
      congr 1 <;> omega
    rw [gv, hr]
    ring
  omega

theorem field_base (D : Finset (Matrix (Fin 4) (Fin 4) F)) (hD : Cl D) :
    (D.filter fun x => x * x = 0).card ≤ S q ∧ D.card ≤ S q + 4 := by
  have h2 : 2 ≤ q := Fintype.one_lt_card
  have hS := S_add h2
  have h23 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left h2 4
  constructor
  · set R := (D.filter fun x => x * x = 0).erase 0 with hR
    have mR : ∀ x ∈ R, x ≠ 0 ∧ x ∈ D ∧ x * x = 0 := fun x hx =>
      ⟨(mem_erase.1 hx).1, mem_filter.1 (mem_erase.1 hx).2⟩
    have hdet : ∀ x ∈ R, x.det = 0 := fun x hx => by
      by_contra hd
      exact (mR x hx).1 (ZdgMat4.eq_zero_of_det hd (.inl (mR x hx).2.2))
    have sqR : ∀ x ∈ R, (pr x).1 ≤ (pr x).2 := fun x hx => (ZdgMat4.mul_iff x x).1 (mR x hx).2.2
    set T := R.image pr with hT
    have cl : IsCl T := by
      refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
        exact ZdgMat4.valid_pr (mR x hx).1 (hdet x hx)
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
        rcases hD.2 x (mR x hx).2.1 y (mR y hy).2.1 (fun h => hab (h ▸ rfl)) with h | h
        · exact .inr ((ZdgMat4.mul_iff x y).1 h)
        · exact .inl ((ZdgMat4.mul_iff y x).1 h)
    have sqT : ∀ a ∈ T, a.1 ≤ a.2 := fun a ha => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      exact sqR x hx
    have fib : R.card ≤ ∑ a ∈ T, ZdgMat4.wt a := by
      rw [card_eq_sum_card_image pr R]
      refine sum_le_sum fun a ha => ?_
      rw [ZdgMat4.wt, if_pos (sqT a ha)]
      exact ZdgMat4.fiber_le a _ (fun x hx => (mem_filter.1 hx).2) (sqT a ha) (cl.1 a ha).1
    have := wsq T cl sqT
    have h3 : (D.filter fun x => x * x = 0).card ≤ R.card + 1 := by
      rw [hR]
      have := pred_card_le_card_erase (s := D.filter fun x => x * x = 0) (a := 0)
      omega
    omega
  · by_cases hu : ∃ x ∈ D, x.det ≠ 0
    · obtain ⟨x, hx, hd⟩ := hu
      have sub : D ⊆ {x, 0} := by
        intro y hy
        rw [mem_insert, mem_singleton]
        by_cases h : y = x
        · exact .inl h
        exact .inr (ZdgMat4.eq_zero_of_det hd (hD.2 x hx y hy (Ne.symm h)))
      have := le_trans (card_le_card sub) card_le_two
      omega
    push Not at hu
    set E := D.erase 0 with hE
    have vert : ∀ x ∈ E, ZdgMat4.IsVertex x := by
      intro x hx
      obtain ⟨x0, xD⟩ := mem_erase.1 hx
      obtain ⟨k, hk, e⟩ := exists_mulVec_eq_zero_iff.2 (hu x xD)
      refine ⟨x0, vecMulVec k k, ZdgMat4.vmv_ne hk hk, .inl ?_⟩
      rw [mul_vecMulVec, e, zero_vecMulVec]
    have : Fintype {x : Matrix (Fin 4) (Fin 4) F // ZdgMat4.IsVertex x} := Fintype.ofFinite _
    have hcl : (ZdgMat4.mzdg F).IsClique (E.subtype ZdgMat4.IsVertex : Set _) := by
      intro v hv w hw ne
      rw [mem_coe, mem_subtype] at hv hw
      exact ⟨ne, hD.2 _ (mem_erase.1 hv).2 _ (mem_erase.1 hw).2 fun c => ne (Subtype.ext c)⟩
    have := hcl.card_le_cliqueNum
    rw [card_subtype, filter_true_of_mem vert, ZdgMat4.cliqueNum_mzdg, hE,
      card_erase_of_mem hD.1] at this
    unfold S
    omega

end Field

/-! ### A primitive element -/

section Ring

variable {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] {π : R} {t q : ℕ}

/-- The kernel of a `3 × 3` matrix with an entry not divisible by `π ^ j`. -/
theorem card_ker_le (h : Chain π t q) {j : ℕ} (hj : j ≤ t) {m : Matrix (Fin 3) (Fin 3) R}
    {r s : Fin 3} (hrs : ¬π ^ j ∣ m r s) :
    (univ.filter fun c : Fin 3 → R => m *ᵥ c = 0).card ≤ q ^ (2 * t + (j - 1)) := by
  have hm : m r s ≠ 0 := fun e => hrs (e ▸ dvd_zero _)
  obtain ⟨v, hv, u, hu⟩ := h.eq_unit_mul hm
  have vj : v < j := by
    by_contra c
    exact hrs (hu ▸ (pow_dvd_pow π (by omega)).mul_left _)
  have ann : (univ.filter fun x : R => m r s * x = 0).card ≤ q ^ (j - 1) := by
    have sub : (univ.filter fun x : R => m r s * x = 0) ⊆ dv (π ^ (t - v)) := by
      intro x hx
      rw [mem_filter, hu, mul_assoc, u.isUnit.mul_right_eq_zero] at hx
      simp only [dv, mem_filter, mem_univ, true_and]
      exact (h.pow_mul_eq_zero (by omega) _).1 hx.2
    refine (card_le_card sub).trans ?_
    rw [h.card_dv (by omega), show t - (t - v) = v by omega]
    exact Nat.pow_le_pow_right (by have := h.two_le; omega) (by omega)
  set K := univ.filter fun c : Fin 3 → R => m *ᵥ c = 0 with hK
  set f : (Fin 3 → R) → (Fin 3 → R) := fun c => Function.update c s 0 with hf
  have other : ∀ c c' : Fin 3 → R, f c = f c' → ∀ i, i ≠ s → c i = c' i := by
    intro c c' e i hi
    have := congrFun e i
    simpa [hf, Function.update_of_ne hi] using this
  have himg : (K.image f).card ≤ q ^ (2 * t) := by
    have sub : K.image f ⊆ Fintype.piFinset (Function.update (fun _ => (univ : Finset R)) s {0}) := by
      intro c hc
      obtain ⟨a, _, rfl⟩ := mem_image.1 hc
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i = s
      · subst hi; simp [hf]
      · simp [Function.update_of_ne hi]
    refine (card_le_card sub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ s), Function.update_self,
      card_singleton, one_mul, prod_congr rfl (g := fun _ => q ^ t) fun i hi => by
        rw [Function.update_of_ne (ne_of_mem_erase hi), card_univ, ← Nat.card_eq_fintype_card,
          h.card],
      prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  have := card_le_mul_card_image (f := f) K (q ^ (j - 1)) (fun a _ => by
    rcases (K.filter fun c => f c = a).eq_empty_or_nonempty with he | ⟨c0, hc0⟩
    · rw [he]; simp
    refine le_trans (card_le_card_of_injOn (fun c => c s - c0 s) (fun c hc => ?_) ?_) ann
    · rw [mem_coe, mem_filter] at hc
      rw [mem_filter] at hc0
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have e1 := congrFun (mem_filter.1 hc.1).2 r
      have e2 := congrFun (mem_filter.1 hc0.1).2 r
      rw [mulVec, dotProduct, Pi.zero_apply] at e1 e2
      have : ∑ i, m r i * (c i - c0 i) = m r s * (c s - c0 s) := by
        refine sum_eq_single s (fun i _ hi => ?_) (fun c => absurd (mem_univ _) c)
        rw [other c c0 (hc.2.trans hc0.2.symm) i hi, sub_self, mul_zero]
      simp only [mul_sub, sum_sub_distrib, e1, e2, sub_self] at this
      rw [mul_sub]
      exact this.symm
    · intro c hc c' hc' e
      rw [mem_coe, mem_filter] at hc hc'
      funext i
      by_cases hi : i = s
      · subst hi; exact sub_left_injective e
      · exact other c c' (hc.2.trans hc'.2.symm) i hi)
  refine this.trans ((Nat.mul_le_mul_left _ himg).trans (le_of_eq ?_))
  rw [← pow_add]
  congr 1
  omega

/-- A clique annihilated on the left by a unimodular row projects to a clique of `M₃(R)`. -/
theorem card_le_of_row (h : Chain π t q) (A : Finset (Matrix (Fin 4) (Fin 4) R))
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x * y = 0 ∨ y * x = 0)
    (v : Fin 4 → R) (j : Fin 4) (hv : IsUnit (v j)) (hrow : ∀ y ∈ A, v ᵥ* y = 0) :
    A.card ≤ q ^ (3 * t) + ZdgM3Chain.bnd 1 q t * (q ^ (2 * t + (t - 2)) + 1)
      + q ^ 9 * q ^ (2 * t + (t - 1)) := by
  obtain ⟨w, hw⟩ := hv.exists_left_inv
  have ht := h.one_le
  have hq := h.two_le
  set σ : Fin 3 → Fin 4 := j.succAbove with hσ
  set M : Matrix (Fin 4) (Fin 4) R → Matrix (Fin 3) (Fin 3) R := fun y =>
    Matrix.of fun r s => y (σ r) (σ s) - y (σ r) j * (w * v (σ s)) with hM
  set c : Matrix (Fin 4) (Fin 4) R → Fin 3 → R := fun y r => y (σ r) j with hc
  have rowj : ∀ y ∈ A, ∀ k, y j k = -w * ∑ s, v (σ s) * y (σ s) k := by
    intro y hy k
    have := congrFun (hrow y hy) k
    rw [vecMul, dotProduct, Fin.sum_univ_succAbove _ j, Pi.zero_apply] at this
    linear_combination w * this - y j k * hw
  have prod : ∀ y ∈ A, ∀ z ∈ A, ∀ r k, (y * z) (σ r) k = ∑ s, M y r s * z (σ s) k := by
    intro y _ z hz r k
    rw [Matrix.mul_apply, Fin.sum_univ_succAbove _ j, rowj z hz k]
    simp only [hM, Matrix.of_apply, Fin.sum_univ_three, ← hσ]
    ring
  have mmul : ∀ y ∈ A, ∀ z ∈ A, y * z = 0 → M y * M z = 0 ∧ M y *ᵥ c z = 0 := by
    intro y hy z hz e
    have p : ∀ r k, ∑ s, M y r s * z (σ s) k = 0 := fun r k => by
      rw [← prod y hy z hz, e, Matrix.zero_apply]
    constructor
    · ext r s'
      have e1 := p r (σ s')
      have e2 := p r j
      rw [Fin.sum_univ_three] at e1 e2
      rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply]
      have m0 : M z 0 s' = z (σ 0) (σ s') - z (σ 0) j * (w * v (σ s')) := rfl
      have m1 : M z 1 s' = z (σ 1) (σ s') - z (σ 1) j * (w * v (σ s')) := rfl
      have m2 : M z 2 s' = z (σ 2) (σ s') - z (σ 2) j * (w * v (σ s')) := rfl
      rw [m0, m1, m2]
      linear_combination e1 - w * v (σ s') * e2
    · funext r
      exact p r j
  have inj : ∀ y ∈ A, ∀ z ∈ A, M y = M z → c y = c z → y = z := by
    intro y hy z hz eM ec
    have hj : ∀ r, y (σ r) j = z (σ r) j := fun r => congrFun ec r
    have hs : ∀ r k, y (σ r) k = z (σ r) k := by
      intro r k
      rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨s, rfl⟩
      · exact hj r
      have := congrFun (congrFun eM r) s
      simp only [hM, Matrix.of_apply, ← hσ] at this
      rw [hj r] at this
      exact sub_left_injective this
    ext i k
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨r, rfl⟩
    · rw [rowj y hy, rowj z hz]
      simp only [hs]
    · exact hs r k
  set P := A.image M with hP
  have hPcard : P.card ≤ ZdgM3Chain.bnd 1 q t := by
    have hCl : ZdgM3Chain.Cl (insert 0 P) := by
      refine ⟨mem_insert_self _ _, fun a ha b hb ne => ?_⟩
      rcases mem_insert.1 ha with rfl | ha
      · exact .inl (zero_mul _)
      rcases mem_insert.1 hb with rfl | hb
      · exact .inl (mul_zero _)
      obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
      rcases hA y hy z hz (fun e => ne (e ▸ rfl)) with e | e
      · exact .inl (mmul y hy z hz e).1
      · exact .inr (mmul z hz y hy e).1
    have := ZdgM3Chain.wt_le_bnd t R π q h (insert 0 P) hCl 1 le_rfl
    unfold ZdgM3Chain.wt at this
    rw [one_mul, card_filter_add_card_filter_not] at this
    exact (card_le_card (subset_insert _ _)).trans this
  have fib0 : ∀ m, (A.filter fun y => M y = m).card ≤ q ^ (3 * t) := by
    intro m
    refine le_trans (card_le_card_of_injOn c (t := univ) (fun _ _ => mem_univ _) ?_) (le_of_eq ?_)
    · intro y hy z hz e
      rw [mem_coe, mem_filter] at hy hz
      exact inj y hy.1 z hz.1 (hy.2.trans hz.2.symm) e
    · rw [card_univ, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, h.card,
        ← pow_mul, mul_comm]
  have fib : ∀ m (k : ℕ), k ≤ t → (∃ r s, ¬π ^ k ∣ m r s) →
      (A.filter fun y => M y = m).card ≤ q ^ (2 * t + (k - 1)) + 1 := by
    rintro m k hk ⟨r, s, hrs⟩
    rw [← card_filter_add_card_filter_not (s := A.filter fun y => M y = m) (fun y => m *ᵥ c y = 0)]
    refine Nat.add_le_add ?_ (card_le_one.2 fun y hy z hz => ?_)
    · refine le_trans (card_le_card_of_injOn c (fun y hy => ?_) ?_) (card_ker_le h hk hrs)
      · rw [mem_coe, mem_filter] at hy
        exact mem_filter.2 ⟨mem_univ _, hy.2⟩
      · intro y hy z hz e
        rw [mem_coe, mem_filter, mem_filter] at hy hz
        exact inj y hy.1.1 z hz.1.1 (hy.1.2.trans hz.1.2.symm) e
    · rw [mem_filter, mem_filter] at hy hz
      by_contra ne
      rcases hA y hy.1.1 z hz.1.1 ne with e | e
      · have := (mmul y hy.1.1 z hz.1.1 e).2
        rw [hy.1.2] at this
        exact hz.2 this
      · have := (mmul z hz.1.1 y hy.1.1 e).2
        rw [hz.1.2] at this
        exact hy.2 this
  -- images with all entries in the minimal ideal have larger fibres but there are few of them
  set small : Matrix (Fin 3) (Fin 3) R → Prop := fun m => ∀ r s, π ^ (t - 1) ∣ m r s with hsm
  have few : (P.filter small).card ≤ q ^ 9 := by
    have : (P.filter small).card ≤ (Fintype.piFinset fun _ : Fin 3 =>
        Fintype.piFinset fun _ : Fin 3 => dv (π ^ (t - 1))).card := by
      refine card_le_card_of_injOn (fun m a b => m a b) (fun m hm => ?_) fun m _ m' _ e => ?_
      · simp only [mem_coe, Fintype.mem_piFinset, dv, mem_filter, mem_univ, true_and]
        exact fun a b => (mem_filter.1 hm).2 a b
      · ext a b
        exact congrFun (congrFun e a) b
    simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      h.card_dv (Nat.sub_le t 1), show t - (t - 1) = 1 by omega, pow_one] at this
    rwa [← pow_mul] at this
  have key : ∀ m ∈ P, (A.filter fun y => M y = m).card
      ≤ (if m = 0 then q ^ (3 * t) else 0) + (q ^ (2 * t + (t - 2)) + 1)
        + (if small m then q ^ (2 * t + (t - 1)) else 0) := by
    intro m _
    by_cases hm : m = 0
    · rw [if_pos hm]
      exact (fib0 m).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    rw [if_neg hm, Nat.zero_add]
    by_cases hs : small m
    · have ex : ∃ r s, ¬π ^ t ∣ m r s := by
        by_contra c
        push Not at c
        refine hm (Matrix.ext fun a b => ?_)
        have := c a b
        rwa [h.pow, zero_dvd_iff] at this
      rw [if_pos hs]
      have := fib m t le_rfl ex
      omega
    · have ex : ∃ r s, ¬π ^ (t - 1) ∣ m r s := by
        by_contra c
        push Not at c
        exact hs c
      rw [if_neg hs, Nat.add_zero]
      have := fib m (t - 1) (Nat.sub_le t 1) ex
      rwa [show t - 1 - 1 = t - 2 by omega] at this
  rw [card_eq_sum_card_image M A, ← hP]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_const, smul_eq_mul, sum_ite, sum_const,
    sum_const_zero, add_zero, smul_eq_mul]
  refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hPcard))
    (Nat.mul_le_mul_right _ few)
  split_ifs
  exacts [le_rfl, Nat.zero_le _]

theorem arith (ht : 2 ≤ t) (hq : 2 ≤ q) :
    1 + 2 * (q ^ (3 * t) + ZdgM3Chain.bnd 1 q t * (q ^ (2 * t + (t - 2)) + 1)
        + q ^ 9 * q ^ (2 * t + (t - 1)))
      ≤ if Even t then q ^ (16 * (t / 2)) else S q * q ^ (16 * (t / 2)) := by
  have two : ∀ a b, a + 1 ≤ b → 2 * q ^ a ≤ q ^ b := fun a b hab => by
    refine le_trans (Nat.mul_le_mul_right _ hq) ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) hab
  have mono : ∀ a b, a ≤ b → q ^ a ≤ q ^ b := fun a b hab => Nat.pow_le_pow_right (by omega) hab
  have one : ∀ a, 1 ≤ q ^ a := fun a => Nat.one_le_pow _ _ (by omega)
  unfold ZdgM3Chain.bnd
  split_ifs with he
  · obtain ⟨m, hm⟩ : ∃ m, t = 2 * m + 2 := by
      rcases he with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    subst hm
    rw [one_mul, show 3 * (2 * m + 2) = 6 * m + 6 by omega,
      show 2 * (2 * m + 2) + (2 * m + 2 - 2) = 6 * m + 4 by omega,
      show 2 * (2 * m + 2) + (2 * m + 2 - 1) = 6 * m + 5 by omega,
      show 9 * ((2 * m + 2) / 2) = 9 * m + 9 by omega,
      show 16 * ((2 * m + 2) / 2) = 16 * m + 16 by omega]
    have e : 1 + 2 * (q ^ (6 * m + 6) + q ^ (9 * m + 9) * (q ^ (6 * m + 4) + 1)
          + q ^ 9 * q ^ (6 * m + 5))
        = 1 + 2 * q ^ (6 * m + 6) + 2 * q ^ (15 * m + 13) + 2 * q ^ (9 * m + 9)
          + 2 * q ^ (6 * m + 14) := by
      rw [show 15 * m + 13 = (9 * m + 9) + (6 * m + 4) by omega,
        show 6 * m + 14 = 9 + (6 * m + 5) by omega, pow_add q (9 * m + 9), pow_add q 9]
      ring
    rw [e]
    have a1 := two (6 * m + 14) (16 * m + 15) (by omega)
    have a2 := two (15 * m + 13) (16 * m + 14) (by omega)
    have a3 := two (9 * m + 9) (9 * m + 10) (by omega)
    have a4 := two (6 * m + 6) (9 * m + 10) (by omega)
    have a5 := one (9 * m + 10)
    have a6 := two (9 * m + 10) (9 * m + 11) (by omega)
    have a7 := two (9 * m + 11) (16 * m + 14) (by omega)
    have a8 := two (16 * m + 14) (16 * m + 15) (by omega)
    have a9 := two (16 * m + 15) (16 * m + 16) (by omega)
    omega
  · obtain ⟨m, hm⟩ : ∃ m, t = 2 * m + 3 := by
      rcases Nat.not_even_iff_odd.1 he with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    subst hm
    rw [one_mul, show 3 * (2 * m + 3) = 6 * m + 9 by omega,
      show 2 * (2 * m + 3) + (2 * m + 3 - 2) = 6 * m + 7 by omega,
      show 2 * (2 * m + 3) + (2 * m + 3 - 1) = 6 * m + 8 by omega,
      show 9 * ((2 * m + 3) / 2) = 9 * m + 9 by omega,
      show 16 * ((2 * m + 3) / 2) = 16 * m + 16 by omega]
    set a := 2 * q ^ 2 - q with ha
    have a0 : a ≤ q ^ 3 := by
      have := two 2 3 (by omega)
      omega
    have aS : 4 * a ≤ S q := by
      have hS := S_add hq
      obtain ⟨s, hs⟩ : ∃ s, q = s + 2 := ⟨q - 2, by omega⟩
      have h1 : q ≤ 2 * q ^ 2 := by
        have := Nat.le_self_pow two_ne_zero q
        omega
      have h2 : 10 * q ^ 2 ≤ q ^ 4 + 2 * q ^ 3 + 4 * q := by
        rw [hs]
        nlinarith [Nat.zero_le (s ^ 2), Nat.zero_le (s ^ 3), Nat.zero_le (s ^ 4)]
      omega
    have S3 : 2 * q ^ 3 ≤ S q := by
      have hS := S_add hq
      have h1 := two 2 3 (by omega)
      have h2 : q ^ 4 = q * q ^ 3 := by rw [← pow_succ']
      have h3 : 2 * q ^ 3 ≤ q ^ 4 := h2 ▸ Nat.mul_le_mul_right _ hq
      omega
    have main : 2 * (a * q ^ (9 * m + 9) * q ^ (6 * m + 7)) * 2 ≤ S q * q ^ (16 * m + 16) := by
      have e : 2 * (a * q ^ (9 * m + 9) * q ^ (6 * m + 7)) * 2 = 4 * a * q ^ (15 * m + 16) := by
        rw [show 15 * m + 16 = (9 * m + 9) + (6 * m + 7) by omega, pow_add q (9 * m + 9)]
        ring
      rw [e]
      exact Nat.mul_le_mul aS (mono _ _ (by omega))
    have rest : (1 + 2 * q ^ (6 * m + 9) + 6 * q ^ (6 * m + 7) + 2 * a * q ^ (9 * m + 9) + 6
        + 2 * q ^ (6 * m + 17)) ≤ q ^ (16 * m + 19) := by
      have b1 := two (6 * m + 17) (16 * m + 18) (by omega)
      have b2 := two (6 * m + 9) (9 * m + 13) (by omega)
      have b3 : 6 * q ^ (6 * m + 7) ≤ q ^ (9 * m + 13) := by
        have c1 := two (6 * m + 7) (6 * m + 8) (by omega)
        have c2 := two (6 * m + 8) (6 * m + 9) (by omega)
        have c3 := two (6 * m + 9) (9 * m + 13) (by omega)
        omega
      have b4 : 2 * a * q ^ (9 * m + 9) ≤ q ^ (9 * m + 13) := by
        have c1 : 2 * a * q ^ (9 * m + 9) ≤ 2 * q ^ (9 * m + 12) := by
          rw [show 9 * m + 12 = 3 + (9 * m + 9) by omega, pow_add q 3, mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a0)
        exact c1.trans (two _ _ (by omega))
      have b5 : 7 ≤ q ^ (9 * m + 13) :=
        le_trans (le_trans (by norm_num) (Nat.pow_le_pow_left hq 3)) (mono 3 _ (by omega))
      have b6 := two (9 * m + 13) (9 * m + 14) (by omega)
      have b7 := two (9 * m + 14) (16 * m + 18) (by omega)
      have b8 := two (16 * m + 18) (16 * m + 19) (by omega)
      omega
    have rest2 : q ^ (16 * m + 19) * 2 ≤ S q * q ^ (16 * m + 16) := by
      have e : q ^ (16 * m + 19) * 2 = 2 * q ^ 3 * q ^ (16 * m + 16) := by
        rw [show 16 * m + 19 = 3 + (16 * m + 16) by omega, pow_add]
        ring
      rw [e]
      exact Nat.mul_le_mul_right _ S3
    have e : 1 + 2 * (q ^ (6 * m + 9) + (a * q ^ (9 * m + 9) + 3) * (q ^ (6 * m + 7) + 1)
          + q ^ 9 * q ^ (6 * m + 8))
        = 2 * (a * q ^ (9 * m + 9) * q ^ (6 * m + 7)) + (1 + 2 * q ^ (6 * m + 9)
          + 6 * q ^ (6 * m + 7) + 2 * a * q ^ (9 * m + 9) + 6 + 2 * q ^ (6 * m + 17)) := by
      rw [show 6 * m + 17 = 9 + (6 * m + 8) by omega, pow_add q 9]
      ring
    rw [e]
    omega

/-- A clique containing a matrix with a unit entry is small. -/
theorem card_le_of_unit_entry (h : Chain π t q) {D : Finset (Matrix (Fin 4) (Fin 4) R)} (hD : Cl D)
    {x0 : Matrix (Fin 4) (Fin 4) R} (hx0 : x0 ∈ D) {i j : Fin 4} (hu : IsUnit (x0 i j)) :
    D.card ≤ 1 + 2 * (q ^ (3 * t) + ZdgM3Chain.bnd 1 q t * (q ^ (2 * t + (t - 2)) + 1)
        + q ^ 9 * q ^ (2 * t + (t - 1))) := by
  set A := (D.erase x0).filter fun y => x0 * y = 0 with hA
  set B := (D.erase x0).filter fun y => y * x0 = 0 with hB
  have mA : ∀ y ∈ A, y ∈ D ∧ x0 * y = 0 := fun y hy => by
    rw [hA, mem_filter] at hy
    exact ⟨(mem_erase.1 hy.1).2, hy.2⟩
  have mB : ∀ y ∈ B, y ∈ D ∧ y * x0 = 0 := fun y hy => by
    rw [hB, mem_filter] at hy
    exact ⟨(mem_erase.1 hy.1).2, hy.2⟩
  have cA := card_le_of_row h A (fun x hx y hy ne => hD.2 x (mA x hx).1 y (mA y hy).1 ne) (x0 i) j hu
    (fun y hy => by
      funext k
      have := congrFun (congrFun (mA y hy).2 i) k
      rwa [Matrix.mul_apply] at this)
  have cB := card_le_of_row h (B.image transpose) (fun a ha b hb ne => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      rw [← transpose_mul, ← transpose_mul, transpose_eq_zero, transpose_eq_zero]
      exact (hD.2 x (mB x hx).1 y (mB y hy).1 fun e => ne (e ▸ rfl)).symm)
    (fun m => x0 m j) i hu
    (fun a ha => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
      funext k
      have := congrFun (congrFun (mB y hy).2 k) j
      rw [Matrix.mul_apply, Matrix.zero_apply] at this
      rw [vecMul, dotProduct, Pi.zero_apply, ← this]
      exact sum_congr rfl fun m _ => mul_comm _ _)
  rw [card_image_of_injective _ transpose_injective] at cB
  have sub : D ⊆ insert x0 (A ∪ B) := by
    intro y hy
    rw [mem_insert, mem_union]
    by_cases e : y = x0
    · exact .inl e
    refine .inr ?_
    rcases hD.2 x0 hx0 y hy (Ne.symm e) with m | m
    · exact .inl (mem_filter.2 ⟨mem_erase.2 ⟨e, hy⟩, m⟩)
    · exact .inr (mem_filter.2 ⟨mem_erase.2 ⟨e, hy⟩, m⟩)
  have := (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) 1))
  omega

end Ring

/-! ### Reduction modulo `π ^ (t - 2)` and induction -/

theorem wt_le_bnd : ∀ (t : ℕ) (R : Type u) [CommRing R] [Fintype R] [DecidableEq R] (π : R)
    (q : ℕ), Chain π t q → ∀ D : Finset (Matrix (Fin 4) (Fin 4) R), Cl D → ∀ W, 1 ≤ W →
    wt W D ≤ bnd W q t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t IH =>
    intro R _ _ _ π q h D hD W hW
    classical
    have hq := h.two_le
    have ht := h.one_le
    by_cases t1 : t = 1
    · subst t1
      have hπ : π = 0 := by simpa using h.pow
      have := h.nontrivial
      have hF : IsField R := ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => by
        have : IsUnit a := by
          by_contra c
          have := (h.nonunit a).1 c
          rw [hπ, zero_dvd_iff] at this
          exact ha this
        exact this.exists_right_inv⟩
      let _ : Field R := hF.toField
      have hc : Fintype.card R = q := by
        rw [← Nat.card_eq_fintype_card, h.card, pow_one]
      obtain ⟨a, b⟩ := field_base D hD
      rw [hc] at a b
      unfold bnd
      rw [if_neg (by decide), show 16 * (1 / 2) = 0 by norm_num, pow_zero, mul_one]
      have e : wt W D + (D.filter fun x => x * x = 0).card
          = W * (D.filter fun x => x * x = 0).card + D.card := by
        unfold wt
        rw [← card_filter_add_card_filter_not (s := D) (fun x => x * x = 0)]
        ring
      obtain ⟨w, rfl⟩ : ∃ w, W = w + 1 := ⟨W - 1, by omega⟩
      have m := Nat.mul_le_mul_left w a
      rw [add_one_mul] at e
      rw [add_one_mul]
      omega
    have ht2 : 2 ≤ t := by omega
    by_cases hp : ∃ x ∈ D, ∃ i j, ¬π ∣ x i j
    · obtain ⟨x0, hx0, i, j, nd⟩ := hp
      have hu : IsUnit (x0 i j) := by
        by_contra c
        exact nd ((h.nonunit _).1 c)
      have h1 := (card_le_of_unit_entry h hD hx0 hu).trans (arith ht2 hq)
      refine (wt_le_mul hW D).trans ?_
      unfold bnd
      split_ifs at h1 ⊢
      · exact Nat.mul_le_mul_left W h1
      · exact (Nat.mul_le_mul_left W h1).trans (Nat.le_add_right _ _)
    · have rad : ∀ x ∈ D, ∀ i j, π ∣ x i j := fun x hx i j =>
        not_not.1 fun c => hp ⟨x, hx, i, j, c⟩
      -- the number of matrices with all entries in a given ideal
      have box : ∀ (i : ℕ), i ≤ t → ∀ S : Finset (Matrix (Fin 4) (Fin 4) R),
          ∀ y₀ : Matrix (Fin 4) (Fin 4) R, (∀ y ∈ S, ∀ a b, π ^ i ∣ y a b - y₀ a b) →
            S.card ≤ (q ^ (t - i)) ^ 16 := by
        intro i hi S y₀ hS
        have hc := h.card_dv hi
        have : S.card ≤ (Fintype.piFinset fun _ : Fin 4 =>
            Fintype.piFinset fun _ : Fin 4 => dv (π ^ i)).card := by
          refine card_le_card_of_injOn (fun y a b => y a b - y₀ a b) (fun y hy => ?_)
            fun y _ y' _ e => ?_
          · simp only [mem_coe, Fintype.mem_piFinset, dv, mem_filter, mem_univ, true_and]
            exact fun a b => hS y hy a b
          · ext a b
            have := congrFun (congrFun e a) b
            exact sub_left_injective this
        simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hc] at this
        rwa [← pow_mul] at this
      rcases (show t = 2 ∨ 3 ≤ t by omega) with t2 | t3
      · have h1 : D.card ≤ (q ^ (t - 1)) ^ 16 := by
          refine box 1 ht D 0 fun y hy a b => ?_
          rw [Matrix.zero_apply, sub_zero, pow_one]
          exact rad y hy a b
        refine (wt_le_mul hW D).trans ?_
        unfold bnd
        rw [if_pos (by rw [t2]; decide)]
        refine Nat.mul_le_mul_left W (h1.trans (le_of_eq ?_))
        rw [t2, ← pow_mul]
      · set J := Ideal.span {π ^ (t - 2)} with hJ
        have : Fintype (R ⧸ J) := Fintype.ofFinite _
        set mk := Ideal.Quotient.mk J with hmk
        have eq0 : ∀ x : R, mk x = 0 ↔ π ^ (t - 2) ∣ x := fun x => by
          rw [hmk, Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton]
        have h' : Chain (mk π) (t - 2) q := h.quotient t3
        -- `y = π • div y` for the elements of `D`
        let dvd' : Matrix (Fin 4) (Fin 4) R → Matrix (Fin 4) (Fin 4) R := fun y =>
          Matrix.of fun a b => if c : π ∣ y a b then c.choose else 0
        have hdv : ∀ y ∈ D, y = π • dvd' y := by
          intro y hy
          ext a b
          simp only [dvd', Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, dif_pos (rad y hy a b)]
          exact (rad y hy a b).choose_spec
        let r : Matrix (Fin 4) (Fin 4) R → Matrix (Fin 4) (Fin 4) (R ⧸ J) := fun y =>
          mk.mapMatrix (dvd' y)
        have mul_iff : ∀ y ∈ D, ∀ z ∈ D, (y * z = 0 ↔ r y * r z = 0) := by
          intro y hy z hz
          have e : y * z = π ^ 2 • (dvd' y * dvd' z) := by
            conv_lhs => rw [hdv y hy, hdv z hz]
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
          have key : ∀ c : R, π ^ 2 * c = 0 ↔ mk c = 0 := fun c => by
            rw [eq0, h.pow_mul_eq_zero (by omega)]
          simp only [r, ← map_mul]
          rw [e]
          constructor
          · intro c
            ext a b
            exact (key _).1 (congrFun (congrFun c a) b)
          · intro c
            ext a b
            exact (key _).2 (congrFun (congrFun c a) b)
        have r0 : r 0 = 0 := by
          have := (hdv 0 hD.1).symm
          ext a b
          change mk (dvd' 0 a b) = 0
          rw [eq0]
          have h1 : π ^ 1 * dvd' 0 a b = 0 := by
            rw [pow_one]
            exact congrFun (congrFun this a) b
          exact (pow_dvd_pow π (by omega)).trans ((h.pow_mul_eq_zero ht _).1 h1)
        set D' := D.image r with hD'
        have hCl : Cl D' := by
          refine ⟨mem_image.2 ⟨0, hD.1, r0⟩, ?_⟩
          rintro _ hu _ hv ne
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
          rcases hD.2 y hy z hz (fun c => ne (c ▸ rfl)) with e | e
          · exact Or.inl ((mul_iff y hy z hz).1 e)
          · exact Or.inr ((mul_iff z hz y hy).1 e)
        have sq : (D.filter fun x => x * x = 0).card
            ≤ q ^ 16 * (D'.filter fun x => x * x = 0).card := by
          refine card_le_mul_card_image_of_maps_to (f := r) (fun y hy => ?_) _ fun e _ => ?_
          · obtain ⟨hy, e⟩ := mem_filter.1 hy
            exact mem_filter.2 ⟨mem_image_of_mem _ hy, (mul_iff y hy y hy).1 e⟩
          rcases ((D.filter fun x => x * x = 0).filter fun y => r y = e).eq_empty_or_nonempty with
            h0 | ⟨y₀, hy₀⟩
          · simp [h0]
          have hb := box (t - 1) (by omega)
            ((D.filter fun x => x * x = 0).filter fun y => r y = e) y₀ ?_
          · rwa [show t - (t - 1) = 1 by omega, pow_one] at hb
          intro y hy a b
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          obtain ⟨hz1, hz2⟩ := mem_filter.1 hy₀
          have hyD := (mem_filter.1 hy1).1
          have hzD := (mem_filter.1 hz1).1
          have h1 : mk (dvd' y a b - dvd' y₀ a b) = 0 := by
            rw [map_sub, sub_eq_zero]
            exact congrFun (congrFun (hy2.trans hz2.symm) a) b
          rw [eq0] at h1
          have h2 := mul_dvd_mul_left π h1
          rw [← pow_succ', show t - 2 + 1 = t - 1 by omega, mul_sub] at h2
          have ea := congrFun (congrFun (hdv y hyD) a) b
          have eb := congrFun (congrFun (hdv y₀ hzD) a) b
          rw [Matrix.smul_apply, smul_eq_mul] at ea eb
          rwa [ea, eb]
        have nsq : (D.filter fun x => ¬x * x = 0).card ≤ (D'.filter fun x => ¬x * x = 0).card := by
          refine card_le_card_of_injOn r (fun y hy => ?_) fun y hy z hz e => ?_
          · obtain ⟨hy, ne⟩ := mem_filter.1 hy
            exact mem_filter.2 ⟨mem_image_of_mem _ hy, fun c => ne ((mul_iff y hy y hy).2 c)⟩
          · obtain ⟨hy, ne⟩ := mem_filter.1 hy
            obtain ⟨hz, -⟩ := mem_filter.1 hz
            by_contra c
            refine ne ((mul_iff y hy y hy).2 ?_)
            rcases hD.2 y hy z hz c with m | m
            · have := (mul_iff y hy z hz).1 m
              rwa [← e] at this
            · have := (mul_iff z hz y hy).1 m
              rwa [← e] at this
        have hW' : 1 ≤ W * q ^ 16 := Nat.mul_pos hW (Nat.pow_pos (by omega))
        have ih := IH (t - 2) (by omega) (R ⧸ J) (mk π) q h' D' hCl (W * q ^ 16) hW'
        have step : wt W D ≤ wt (W * q ^ 16) D' := by
          unfold wt
          rw [mul_assoc]
          exact Nat.add_le_add (Nat.mul_le_mul_left W sq) nsq
        refine step.trans (ih.trans (le_of_eq ?_))
        have ev : Even (t - 2) ↔ Even t := by
          rw [Nat.even_sub (by omega)]
          simp
        have half : 16 * (t / 2) = 16 + 16 * ((t - 2) / 2) := by omega
        unfold bnd
        simp only [ev, half, pow_add]
        split_ifs <;> ring

/-! ### Cliques of the required size -/

section Lower

variable {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] {π : R} {t q : ℕ}

/-- The matrices whose entries lie in prescribed sets. -/
def boxM (S : Fin 4 → Fin 4 → Finset R) : Finset (Matrix (Fin 4) (Fin 4) R) :=
  (Fintype.piFinset fun i => Fintype.piFinset fun j => S i j : Finset (Fin 4 → Fin 4 → R)).map
    Matrix.of.toEmbedding

theorem mem_boxM {S : Fin 4 → Fin 4 → Finset R} {x : Matrix (Fin 4) (Fin 4) R} :
    x ∈ boxM S ↔ ∀ i j, x i j ∈ S i j := by
  simp only [boxM, mem_map, Fintype.mem_piFinset, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf
  · exact fun h => ⟨Matrix.of.symm x, h, rfl⟩

theorem card_box (h : Chain π t q) {i : ℕ} (hi : i ≤ t) :
    (boxM fun _ _ => dv (π ^ i)).card = q ^ (16 * (t - i)) := by
  simp only [boxM, card_map, Fintype.card_piFinset, h.card_dv hi, prod_const, card_univ,
    Fintype.card_fin, ← pow_mul]
  congr 1
  omega

theorem Chain.exists_clique (h : Chain π t q) :
    ∃ D : Finset (Matrix (Fin 4) (Fin 4) R), Cl D ∧
      D.card = (if Even t then q ^ (16 * (t / 2)) else S q * q ^ (16 * (t / 2)) + 4) ∧
      (D.filter fun x => x * x = 0).card =
        (if Even t then q ^ (16 * (t / 2)) else S q * q ^ (16 * (t / 2))) ∧
      (Even t → ∀ x ∈ D, ∀ y ∈ D, x * y = 0) := by
  have mem : ∀ (i : ℕ) (x : R), x ∈ dv (π ^ i) ↔ π ^ i ∣ x := fun i x => by simp [dv]
  have ht := h.one_le
  have hq := h.two_le
  split_ifs with he
  · obtain ⟨k, hk⟩ := he
    rw [show t / 2 = k by omega]
    have two : ∀ x ∈ boxM (fun _ _ => dv (π ^ k)), ∀ y ∈ boxM (fun _ _ => dv (π ^ k)),
        x * y = 0 := by
      intro x hx y hy
      ext i j
      rw [mem_boxM] at hx hy
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact sum_eq_zero fun m _ =>
        h.zprod ((mem _ _).1 (hx _ _)) ((mem _ _).1 (hy _ _)) (by omega)
    have hc : (boxM fun _ _ : Fin 4 => dv (π ^ k)).card = q ^ (16 * k) := by
      rw [card_box h (by omega), show t - k = k by omega]
    refine ⟨boxM fun _ _ => dv (π ^ k), ⟨mem_boxM.2 fun i j => (mem _ _).2 (dvd_zero _),
      fun x hx y hy _ => Or.inl (two x hx y hy)⟩, hc, ?_, fun _ => two⟩
    rw [filter_true_of_mem fun x hx => two x hx x hx]
    exact hc
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
  rw [show t / 2 = k by omega]
  -- the residue field
  set I : Ideal R := Ideal.span {π} with hI
  have memI : ∀ x : R, Ideal.Quotient.mk I x = 0 ↔ π ∣ x := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton]
  have : Fintype (R ⧸ I) := Fintype.ofFinite _
  have nt : Nontrivial (R ⧸ I) := by
    refine ⟨1, 0, fun c => ?_⟩
    rw [← map_one (Ideal.Quotient.mk I), memI] at c
    exact (h.nonunit π).2 dvd_rfl (isUnit_of_dvd_one c)
  have hF : IsField (R ⧸ I) := ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have ux : IsUnit x := by
      by_contra c
      exact ha ((memI x).2 ((h.nonunit x).1 c))
    obtain ⟨y, hy⟩ := ux.exists_right_inv
    exact ⟨Ideal.Quotient.mk I y, by rw [← map_mul, hy, map_one]⟩⟩
  let _ : Field (R ⧸ I) := hF.toField
  have cF : Fintype.card (R ⧸ I) = q := by
    have e := Submodule.card_eq_card_quotient_mul_card I
    have cI : Nat.card I = q ^ (t - 1) := by
      rw [← h.card_dv_self, ← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      simp [dv, hI, Ideal.mem_span_singleton]
    rw [h.card, cI, Nat.card_eq_fintype_card] at e
    have e' : q ^ (t - 1) * q = q ^ (t - 1) * Fintype.card (R ⧸ I) := by
      rw [← pow_succ, show t - 1 + 1 = t by omega]
      exact e
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) e').symm
  -- a section of the reduction map with `s 0 = 0`
  set s : R ⧸ I → R := Function.update (Function.surjInv Ideal.Quotient.mk_surjective) 0 0 with hs
  have mks : ∀ a, Ideal.Quotient.mk I (s a) = a := by
    intro a
    by_cases a0 : a = 0
    · subst a0; simp [hs]
    · rw [hs, Function.update_of_ne a0]
      exact Function.surjInv_eq Ideal.Quotient.mk_surjective a
  -- the extremal clique over the residue field
  set L : Finset (Matrix (Fin 4) (Fin 4) (R ⧸ I)) := ZdgMat4.L with hLdef
  set E := insert 0 L with hE
  have L0 : (0 : Matrix (Fin 4) (Fin 4) (R ⧸ I)) ∉ L := fun c => ZdgMat4.L_ne c rfl
  have cE : Cl E := by
    refine ⟨mem_insert_self _ _, fun x hx y hy ne => ?_⟩
    rcases mem_insert.1 hx with rfl | hx
    · exact Or.inl (zero_mul _)
    rcases mem_insert.1 hy with rfl | hy
    · exact Or.inl (mul_zero _)
    exact ZdgMat4.L_adj hx hy ne
  have Ecard : E.card = S q + 4 := by
    have l := ZdgMat4.L_card (F := R ⧸ I)
    rw [← hLdef, cF] at l
    have := S_add hq
    rw [hE, card_insert_of_notMem L0]
    omega
  set Q := E.filter fun a => a * a = 0 with hQ
  set N := E.filter fun a => ¬a * a = 0 with hN
  have QN : Q.card + N.card = E.card := card_filter_add_card_filter_not _
  have Qle : Q.card ≤ S q := by
    have := (field_base E cE).1
    rwa [cF] at this
  have Nle : N.card ≤ 4 := by
    have sub : N ⊆ ZdgMat4.TN := by
      intro a ha
      obtain ⟨ha, nsq⟩ := mem_filter.1 ha
      rcases mem_insert.1 ha with rfl | ha
      · exact absurd (mul_zero _) nsq
      simp only [hLdef, ZdgMat4.L, mem_union] at ha
      rcases ha with ((ha | ha) | ha) | ha
      · obtain ⟨m, _, rfl⟩ := mem_image.1 ha
        exact absurd (ZdgMat4.bl_bl _ _) nsq
      · exact absurd (ZdgMat4.flags_sq (ZdgMat4.TA'_sub ha)) nsq
      · exact absurd (ZdgMat4.flags_sq (ZdgMat4.TC_sub ha)) nsq
      · exact ha
    refine (card_le_card sub).trans ?_
    exact card_image_le.trans (by simp)
  have Qc : Q.card = S q := by omega
  have Nc : N.card = 4 := by omega
  -- lifting
  set lift : Matrix (Fin 4) (Fin 4) (R ⧸ I) → Matrix (Fin 4) (Fin 4) R := fun a => π ^ k • a.map s
    with hlift
  set B : Finset (Matrix (Fin 4) (Fin 4) R) := boxM fun _ _ => dv (π ^ (k + 1)) with hB
  set Φ := fun a => B.image (fun z => lift a + z) with hΦ
  set P : Matrix (Fin 4) (Fin 4) (R ⧸ I) → Matrix (Fin 4) (Fin 4) R → Prop := fun a x =>
    ∃ y : Matrix (Fin 4) (Fin 4) R, x = π ^ k • y ∧ y.map (Ideal.Quotient.mk I) = a with hP
  have mkπ : Ideal.Quotient.mk I π = 0 := (memI π).2 dvd_rfl
  have PΦ : ∀ a, ∀ x ∈ Φ a, P a x := by
    intro a x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    have hz' : ∀ i j, ∃ w, z i j = π ^ (k + 1) * w := fun i j =>
      (mem _ _).1 (mem_boxM.1 hz i j)
    choose w hw using hz'
    refine ⟨a.map s + π • Matrix.of w, ?_, ?_⟩
    · ext i j
      simp only [hlift, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hw,
        pow_succ]
      ring
    · ext i j
      simp [mks, mkπ]
  have Plift : ∀ a, P a (lift a) := fun a => ⟨a.map s, rfl, by ext i j; simp [mks]⟩
  have uniq : ∀ a a' x, P a x → P a' x → a = a' := by
    rintro a a' x ⟨y, e, rfl⟩ ⟨y', e', rfl⟩
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub, memI]
    have c := congrFun (congrFun (e.symm.trans e') i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at c
    have z : π ^ k * (y i j - y' i j) = 0 := by rw [mul_sub, c, sub_self]
    have := (h.pow_mul_eq_zero (by omega) _).1 z
    exact (dvd_pow_self π (by omega)).trans this
  have prod : ∀ a a' x x', P a x → P a' x' → a * a' = 0 → x * x' = 0 := by
    rintro a a' x x' ⟨y, rfl, rfl⟩ ⟨y', rfl, rfl⟩ z
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    have d : π ∣ (y * y') i j := by
      rw [← memI]
      have := congrFun (congrFun z i) j
      rwa [← Matrix.map_mul] at this
    exact h.zprod (a := k + k) (by rw [pow_add]) (b := 1) (by rwa [pow_one]) (by omega)
  have zΦ : (0 : Matrix (Fin 4) (Fin 4) R) ∈ Φ 0 := by
    refine mem_image.2 ⟨0, mem_boxM.2 fun i j => (mem _ _).2 (dvd_zero _), ?_⟩
    have s0 : s 0 = 0 := by simp [hs]
    rw [add_zero]
    ext i j
    simp [hlift, s0]
  set D := Q.biUnion Φ ∪ N.image lift with hD
  have label : ∀ x ∈ D, ∃ a ∈ E, P a x ∧ (a * a = 0 ∨ x = lift a) := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨a, ha, hx⟩ := mem_biUnion.1 hx
      obtain ⟨aE, sq⟩ := mem_filter.1 ha
      exact ⟨a, aE, PΦ a x hx, .inl sq⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      exact ⟨a, (mem_filter.1 ha).1, Plift a, .inr rfl⟩
  have sqf : D.filter (fun x => x * x = 0) = Q.biUnion Φ := by
    have h1 : ∀ x ∈ Q.biUnion Φ, x * x = 0 := fun x hx => by
      obtain ⟨a, ha, hx⟩ := mem_biUnion.1 hx
      exact prod a a x x (PΦ a x hx) (PΦ a x hx) (mem_filter.1 ha).2
    have h2 : ∀ x ∈ N.image lift, ¬x * x = 0 := fun x hx c => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      refine (mem_filter.1 ha).2 ?_
      ext i j
      have e := congrFun (congrFun c i) j
      simp only [hlift, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply] at e
      rw [← mul_assoc, ← pow_add, h.pow_mul_eq_zero (by omega), show t - (k + k) = 1 by omega,
        pow_one, ← memI] at e
      have ms : (Ideal.Quotient.mk I).mapMatrix (a.map s) = a := by
        ext i j
        simp [mks]
      change (Ideal.Quotient.mk I).mapMatrix (a.map s * a.map s) i j = 0 at e
      rwa [map_mul, ms] at e
    rw [hD, filter_union, filter_true_of_mem h1, filter_false_of_mem h2, union_empty]
  refine ⟨D, ⟨?_, ?_⟩, ?_, ?_, fun he' => absurd he' he⟩
  rotate_left 3
  · have cΦ' : ∀ a, (Φ a).card = q ^ (16 * k) := by
      intro a
      rw [hΦ]
      simp only
      rw [card_image_of_injective _ (add_right_injective _), hB, card_box h (by omega),
        show t - (k + 1) = k by omega]
    have d1' : (Q : Set _).PairwiseDisjoint Φ := fun a _ a' _ ne =>
      disjoint_left.2 fun x hx hx' => ne (uniq a a' x (PΦ a x hx) (PΦ a' x hx'))
    rw [sqf, card_biUnion d1', sum_congr rfl fun a _ => cΦ' a, sum_const, smul_eq_mul, Qc]
  · exact mem_union_left _ (mem_biUnion.2 ⟨0, mem_filter.2 ⟨cE.1, mul_zero _⟩, zΦ⟩)
  · intro x hx x' hx' ne
    obtain ⟨a, aE, pa, la⟩ := label x hx
    obtain ⟨a', aE', pa', la'⟩ := label x' hx'
    by_cases e : a = a'
    · subst e
      by_cases sq : a * a = 0
      · exact .inl (prod a a x x' pa pa' sq)
      · exact absurd ((la.resolve_left sq).trans (la'.resolve_left sq).symm) ne
    rcases cE.2 a aE a' aE' e with z | z
    · exact .inl (prod a a' x x' pa pa' z)
    · exact .inr (prod a' a x' x pa' pa z)
  have cΦ : ∀ a, (Φ a).card = q ^ (16 * k) := by
    intro a
    rw [hΦ]
    simp only
    rw [card_image_of_injective _ (add_right_injective _), hB, card_box h (by omega),
      show t - (k + 1) = k by omega]
  have d1 : (Q : Set _).PairwiseDisjoint Φ := fun a _ a' _ ne =>
    disjoint_left.2 fun x hx hx' => ne (uniq a a' x (PΦ a x hx) (PΦ a' x hx'))
  have d2 : Disjoint (Q.biUnion Φ) (N.image lift) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, ha, hx⟩ := mem_biUnion.1 hx
    obtain ⟨a', ha', e⟩ := mem_image.1 hx'
    have := uniq a a' x (PΦ a x hx) (e ▸ Plift a')
    subst this
    exact (mem_filter.1 ha').2 (mem_filter.1 ha).2
  have inj : Function.Injective lift := fun a a' e => uniq a a' _ (Plift a) (e ▸ Plift a')
  rw [hD, card_union_of_disjoint d2, card_biUnion d1, card_image_of_injective _ inj, Nc,
    sum_congr rfl fun a _ => cΦ a, sum_const, smul_eq_mul, Qc]

end Lower

/-! ### The zero-divisor graph -/

section Graph

variable {R : Type u} [CommRing R]

/-- The nonzero zero divisors of `M₄(R)`. -/
def IsVertex (x : Matrix (Fin 4) (Fin 4) R) : Prop := x ≠ 0 ∧ ∃ y ≠ 0, x * y = 0 ∨ y * x = 0

variable (R) in
/-- The undirected zero-divisor graph of `M₄(R)`. -/
def mzdg : SimpleGraph {x : Matrix (Fin 4) (Fin 4) R // IsVertex x} where
  Adj x y := x ≠ y ∧ (x.1 * y.1 = 0 ∨ y.1 * x.1 = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The clique number of the zero-divisor graph of `4 × 4` matrices over a finite chain ring. -/
theorem cliqueNum_matrix [Fintype R] [DecidableEq R] {π : R} {t q : ℕ} (h : Chain π t q) :
    (mzdg R).cliqueNum = if Even t then q ^ (16 * (t / 2)) - 1
      else (q ^ 4 + 2 * q ^ 3 - 2 * q ^ 2) * q ^ (16 * (t / 2)) + 3 := by
  change _ = if Even t then q ^ (16 * (t / 2)) - 1 else S q * q ^ (16 * (t / 2)) + 3
  classical
  have hq := h.two_le
  have ht := h.one_le
  have : Fintype {x : Matrix (Fin 4) (Fin 4) R // IsVertex x} := Fintype.ofFinite _
  obtain ⟨D, hD, hc, -⟩ := Chain.exists_clique h
  have big : 3 ≤ D.card := by
    rw [hc]
    split_ifs with he
    · have h2 : 2 ≤ t := by
        rcases he with ⟨k, hk⟩
        omega
      have : q ^ 2 ≤ q ^ (16 * (t / 2)) := Nat.pow_le_pow_right (by omega) (by omega)
      have : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
      omega
    · omega
  have low : D.card - 1 ≤ (mzdg R).cliqueNum := by
    have hv : ∀ x ∈ D.erase 0, IsVertex x := by
      intro x hx
      obtain ⟨x0, xD⟩ := mem_erase.1 hx
      have : 0 < ((D.erase 0).erase x).card := by
        rw [card_erase_of_mem hx, card_erase_of_mem hD.1]
        omega
      obtain ⟨y, hy⟩ := card_pos.1 this
      obtain ⟨yx, hy⟩ := mem_erase.1 hy
      obtain ⟨y0, yD⟩ := mem_erase.1 hy
      exact ⟨x0, y, y0, hD.2 x xD y yD (Ne.symm yx)⟩
    have hcl : (mzdg R).IsClique ((D.erase 0).subtype IsVertex : Set _) := by
      intro v hv' w hw' ne
      have m : ∀ z : {x : Matrix (Fin 4) (Fin 4) R // IsVertex x},
          z ∈ (((D.erase 0).subtype IsVertex : Finset _) : Set _) → z.1 ∈ D := fun z hz =>
        (mem_erase.1 (mem_subtype.1 hz)).2
      exact ⟨ne, hD.2 _ (m v hv') _ (m w hw') fun c => ne (Subtype.ext c)⟩
    have := hcl.card_le_cliqueNum
    rwa [card_subtype, filter_true_of_mem hv, card_erase_of_mem hD.1] at this
  have up : (mzdg R).cliqueNum + 1 ≤ bnd 1 q t := by
    obtain ⟨s, hs⟩ := (mzdg R).exists_isNClique_cliqueNum
    set C := s.image Subtype.val with hC
    have h0 : (0 : Matrix (Fin 4) (Fin 4) R) ∉ C := by
      intro c
      obtain ⟨v, -, hv⟩ := mem_image.1 c
      exact v.2.1 hv
    have hCl : Cl (insert 0 C) := by
      refine ⟨mem_insert_self _ _, fun x hx y hy ne => ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact Or.inl (zero_mul _)
      rcases mem_insert.1 hy with rfl | hy
      · exact Or.inl (mul_zero _)
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
      exact (hs.isClique hv hw fun c => ne (c ▸ rfl)).2
    have := wt_le_bnd t R π q h (insert 0 C) hCl 1 le_rfl
    unfold wt at this
    rw [one_mul, card_filter_add_card_filter_not, card_insert_of_notMem h0, hC,
      card_image_of_injective _ Subtype.val_injective, hs.card_eq] at this
    exact this
  rw [hc] at low big
  unfold bnd at up
  split_ifs at low up big ⊢ <;> omega

end Graph

/-- The case `R = ℤ / p ^ t`. -/
theorem cliqueNum_zmod (p t : ℕ) [Fact p.Prime] (ht : 1 ≤ t) :
    (mzdg (ZMod (p ^ t))).cliqueNum = if Even t then p ^ (16 * (t / 2)) - 1
      else (p ^ 4 + 2 * p ^ 3 - 2 * p ^ 2) * p ^ (16 * (t / 2)) + 3 := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact cliqueNum_matrix (chain_zmod p t ht)

end ZdgM4Chain
