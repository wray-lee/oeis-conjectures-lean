import Proofs.ZdgChain
import Proofs.ZdgMat3

/-!
# Clique numbers of zero-divisor graphs of `3 × 3` matrices over finite chain rings

For a finite commutative chain ring `R` with residue field of size `q` and nilpotency index `t`,
the zero-divisor graph of `M₃(R)` has clique number `q ^ (9 t / 2) - 1` if `t` is even and
`(2 q² - q) q ^ (9 (t - 1) / 2) + 2` if `t` is odd.
-/

namespace ZdgM3Chain

open Matrix Finset ZdgChain
open scoped Classical

universe u

/-- A clique in the sense of the zero-divisor graph, with `0` added. -/
def Cl {R : Type*} [CommRing R] (D : Finset (Matrix (Fin 3) (Fin 3) R)) : Prop :=
  0 ∈ D ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x * y = 0 ∨ y * x = 0

/-- The weighted size: square-zero elements count `W` times. -/
def wt {R : Type*} [CommRing R] [DecidableEq R] (W : ℕ) (D : Finset (Matrix (Fin 3) (Fin 3) R)) : ℕ :=
  W * (D.filter fun x => x * x = 0).card + (D.filter fun x => ¬x * x = 0).card

/-- The bound for the weighted size. -/
def bnd (W q t : ℕ) : ℕ :=
  if Even t then W * q ^ (9 * (t / 2)) else W * ((2 * q ^ 2 - q) * q ^ (9 * (t / 2))) + 3

theorem wt_le_mul {R : Type*} [CommRing R] [DecidableEq R] {W : ℕ} (hW : 1 ≤ W)
    (D : Finset (Matrix (Fin 3) (Fin 3) R)) : wt W D ≤ W * D.card := by
  unfold wt
  rw [← card_filter_add_card_filter_not (s := D) (fun x => x * x = 0), mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hW) _

/-! ### The field case -/

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem field_base (D : Finset (Matrix (Fin 3) (Fin 3) F)) (hD : Cl D) :
    (D.filter fun x => x * x = 0).card ≤ 2 * Fintype.card F ^ 2 - Fintype.card F ∧
      D.card ≤ 2 * Fintype.card F ^ 2 - Fintype.card F + 3 := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have big : 2 * Fintype.card F + 1 ≤ 2 * Fintype.card F ^ 2 - Fintype.card F ∧
      (2 * Fintype.card F + 1) * (Fintype.card F - 1) + 1
        = 2 * Fintype.card F ^ 2 - Fintype.card F := by
    obtain ⟨r, hr⟩ : ∃ r, Fintype.card F = r + 2 := ⟨Fintype.card F - 2, by omega⟩
    rw [hr]
    have e1 : r + 2 - 1 = r + 1 := by omega
    have e2 : 2 * (r + 2) ^ 2 = (2 * (r + 2) + 1) * (r + 1) + 1 + (r + 2) := by ring
    have e3 : (2 * (r + 2) + 1) * 1 ≤ (2 * (r + 2) + 1) * (r + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [e1]
    omega
  constructor
  · set S := (D.filter fun x => x * x = 0).erase 0 with hS
    have mS : ∀ x ∈ S, x ≠ 0 ∧ x ∈ D ∧ x * x = 0 := fun x hx =>
      ⟨(mem_erase.1 hx).1, mem_filter.1 (mem_erase.1 hx).2⟩
    have h0 : ∀ x ∈ S, x ≠ 0 := fun x hx => (mS x hx).1
    have r1 : ∀ x ∈ S, ZdgMat3.R1 x := fun x hx => by
      by_contra h
      exact ZdgMat3.no22 (h0 x hx) (h0 x hx) h h (mS x hx).2.2
    have hdet : ∀ x ∈ S, x.det = 0 := fun x hx => by
      by_contra hd
      exact h0 x hx (ZdgMat3.eq_zero_of_det hd (.inl (mS x hx).2.2))
    obtain ⟨A, B, Z, c, hm, _, _⟩ := ZdgMat3.config S h0 hdet
      (fun x hx y hy hxy => hD.2 x (mS x hx).2.1 y (mS y hy).2.1 hxy)
    have hA : S.card ≤ (Fintype.card F - 1) * A.card := by
      refine card_le_mul_card_image_of_maps_to (f := ZdgMat3.cls) (fun x hx => ?_) _ fun a _ => ?_
      · have hf := (ZdgMat3.mul_iff (r1 x hx) (r1 x hx)).1 (mS x hx).2.2
        rcases mem_union.1 (hm x (mem_filter.2 ⟨hx, r1 x hx⟩)) with h | h
        · exact h
        · exact absurd hf (c.anti _ h)
      rcases (S.filter fun x => ZdgMat3.cls x = a).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
      · rw [he]; simp
      have sub : (S.filter fun x => ZdgMat3.cls x = a)
          ⊆ (univ : Finset Fˣ).image fun c : Fˣ => (c : F) • x0 := by
        intro x hx
        rw [mem_filter] at hx hx0
        obtain ⟨c, hc, e⟩ := ZdgMat3.cls_eq (r1 x hx.1) (r1 x0 hx0.1) (hx.2.trans hx0.2.symm)
        exact mem_image.2 ⟨Units.mk0 c hc, mem_univ _, e.symm⟩
      refine le_trans (card_le_card sub) (le_trans card_image_le ?_)
      rw [card_univ, Fintype.card_units]
    have hb := (ZdgInc.bound ZdgMat3.plane c h2 1 le_rfl).1
    have h1 := hA.trans (Nat.mul_le_mul_left _ hb)
    have h3 : (D.filter fun x => x * x = 0).card ≤ S.card + 1 := by
      rw [hS]
      have := pred_card_le_card_erase (s := D.filter fun x => x * x = 0) (a := 0)
      omega
    rw [mul_comm] at h1
    omega
  · by_cases hu : ∃ x ∈ D, x.det ≠ 0
    · obtain ⟨x, hx, hd⟩ := hu
      have sub : D ⊆ {x, 0} := by
        intro y hy
        rw [mem_insert, mem_singleton]
        by_cases h : y = x
        · exact .inl h
        exact .inr (ZdgMat3.eq_zero_of_det hd (hD.2 x hx y hy (Ne.symm h)))
      have := le_trans (card_le_card sub) card_le_two
      omega
    push Not at hu
    set S := D.erase 0 with hS
    have vert : ∀ x ∈ S, ZdgMat3.IsVertex x := by
      intro x hx
      obtain ⟨x0, xD⟩ := mem_erase.1 hx
      obtain ⟨k, hk, e⟩ := exists_mulVec_eq_zero_iff.2 (hu x xD)
      refine ⟨x0, vecMulVec k k, ZdgMat3.vmv_ne hk hk, .inl ?_⟩
      rw [mul_vecMulVec, e, zero_vecMulVec]
    have : Fintype {x : Matrix (Fin 3) (Fin 3) F // ZdgMat3.IsVertex x} := Fintype.ofFinite _
    have hcl : (ZdgMat3.mzdg F).IsClique (S.subtype ZdgMat3.IsVertex : Set _) := by
      intro v hv w hw ne
      rw [mem_coe, mem_subtype] at hv hw
      exact ⟨ne, hD.2 _ (mem_erase.1 hv).2 _ (mem_erase.1 hw).2 fun c => ne (Subtype.ext c)⟩
    have := hcl.card_le_cliqueNum
    rw [card_subtype, filter_true_of_mem vert, ZdgMat3.cliqueNum_mzdg, hS,
      card_erase_of_mem hD.1] at this
    omega

end Field

/-! ### A primitive element -/

section Ring

variable {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] {π : R} {t q : ℕ}

theorem card_ker_le (h : Chain π t q) {m : Matrix (Fin 2) (Fin 2) R} (hm : m ≠ 0) :
    (univ.filter fun c : Fin 2 → R => m *ᵥ c = 0).card ≤ q ^ (2 * t - 1) := by
  obtain ⟨r, s, hrs⟩ : ∃ r s, m r s ≠ 0 := by
    by_contra c
    push Not at c
    exact hm (Matrix.ext c)
  have ann : (univ.filter fun x : R => m r s * x = 0).card ≤ q ^ (t - 1) := by
    rw [← h.card_dv_self]
    refine card_le_card fun x hx => ?_
    rw [mem_filter] at hx
    have : ¬IsUnit x := fun u => hrs (u.mul_left_eq_zero.1 hx.2)
    simpa [dv] using (h.nonunit x).1 this
  have split : ∀ c : Fin 2 → R, m *ᵥ c = 0 → m r s * c s + m r s.rev * c s.rev = 0 := by
    intro c hc
    have := congrFun hc r
    rw [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at this
    fin_cases s
    · exact this
    · rw [add_comm]; exact this
  have ext2 : ∀ c c' : Fin 2 → R, c s = c' s → c s.rev = c' s.rev → c = c' := by
    intro c c' e1 e2
    funext i
    have : i = s ∨ i = s.rev := by fin_cases s <;> fin_cases i <;> simp
    rcases this with rfl | rfl
    exacts [e1, e2]
  have := card_le_mul_card_image (f := fun c : Fin 2 → R => c s.rev)
    (univ.filter fun c : Fin 2 → R => m *ᵥ c = 0) (q ^ (t - 1)) (fun a _ => by
      rcases ((univ.filter fun c : Fin 2 → R => m *ᵥ c = 0).filter fun c => c s.rev = a)
        |>.eq_empty_or_nonempty with he | ⟨c0, hc0⟩
      · rw [he]; simp
      refine le_trans (card_le_card_of_injOn (fun c => c s - c0 s) (fun c hc => ?_) ?_) ann
      · rw [mem_coe, mem_filter, mem_filter] at hc
        rw [mem_filter, mem_filter] at hc0
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have e1 := split c hc.1.2
        have e2 := split c0 hc0.1.2
        rw [hc.2] at e1
        rw [hc0.2] at e2
        linear_combination e1 - e2
      · intro c hc c' hc' e
        rw [mem_coe, mem_filter] at hc hc'
        exact ext2 c c' (sub_left_injective e) (hc.2.trans hc'.2.symm))
  refine this.trans (le_trans (Nat.mul_le_mul_left _ (card_le_univ _)) (le_of_eq ?_))
  rw [← Nat.card_eq_fintype_card, h.card, ← pow_add]
  have := h.one_le
  congr 1
  omega

/-- A clique annihilated on the left by a unimodular row projects to a clique of `M₂(R)`. -/
theorem card_le_of_row (h : Chain π t q) (A : Finset (Matrix (Fin 3) (Fin 3) R))
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x * y = 0 ∨ y * x = 0)
    (v : Fin 3 → R) (j : Fin 3) (hv : IsUnit (v j)) (hrow : ∀ y ∈ A, v ᵥ* y = 0) :
    A.card ≤ q ^ (2 * t) + ZdgChain.bnd 1 q t * (q ^ (2 * t - 1) + 1) := by
  obtain ⟨w, hw⟩ := hv.exists_left_inv
  set σ : Fin 2 → Fin 3 := j.succAbove with hσ
  set M : Matrix (Fin 3) (Fin 3) R → Matrix (Fin 2) (Fin 2) R := fun y =>
    Matrix.of fun r s => y (σ r) (σ s) - y (σ r) j * (w * v (σ s)) with hM
  set c : Matrix (Fin 3) (Fin 3) R → Fin 2 → R := fun y r => y (σ r) j with hc
  have rowj : ∀ y ∈ A, ∀ k, y j k = -w * ∑ s, v (σ s) * y (σ s) k := by
    intro y hy k
    have := congrFun (hrow y hy) k
    rw [vecMul, dotProduct, Fin.sum_univ_succAbove _ j, Pi.zero_apply] at this
    linear_combination w * this - y j k * hw
  have prod : ∀ y ∈ A, ∀ z ∈ A, ∀ r k, (y * z) (σ r) k = ∑ s, M y r s * z (σ s) k := by
    intro y _ z hz r k
    rw [Matrix.mul_apply, Fin.sum_univ_succAbove _ j, rowj z hz k]
    simp only [hM, Matrix.of_apply, Fin.sum_univ_two, ← hσ]
    ring
  have mmul : ∀ y ∈ A, ∀ z ∈ A, y * z = 0 → M y * M z = 0 ∧ M y *ᵥ c z = 0 := by
    intro y hy z hz e
    have p : ∀ r k, ∑ s, M y r s * z (σ s) k = 0 := fun r k => by
      rw [← prod y hy z hz, e, Matrix.zero_apply]
    constructor
    · ext r s'
      have e1 := p r (σ s')
      have e2 := p r j
      rw [Fin.sum_univ_two] at e1 e2
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
      have m0 : M z 0 s' = z (σ 0) (σ s') - z (σ 0) j * (w * v (σ s')) := rfl
      have m1 : M z 1 s' = z (σ 1) (σ s') - z (σ 1) j * (w * v (σ s')) := rfl
      rw [m0, m1]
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
  have hPcard : P.card ≤ ZdgChain.bnd 1 q t := by
    have hCl : ZdgChain.Cl (insert 0 P) := by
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
    have := ZdgChain.wt_le_bnd t R π q h (insert 0 P) hCl 1 le_rfl
    unfold ZdgChain.wt at this
    rw [one_mul, card_filter_add_card_filter_not] at this
    exact (card_le_card (subset_insert _ _)).trans this
  have fib0 : ∀ m, (A.filter fun y => M y = m).card ≤ q ^ (2 * t) := by
    intro m
    refine le_trans (card_le_card_of_injOn c (t := univ) (fun _ _ => mem_univ _) ?_) (le_of_eq ?_)
    · intro y hy z hz e
      rw [mem_coe, mem_filter] at hy hz
      exact inj y hy.1 z hz.1 (hy.2.trans hz.2.symm) e
    · rw [card_univ, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, h.card,
        ← pow_mul, mul_comm]
  have fib : ∀ m, m ≠ 0 → (A.filter fun y => M y = m).card ≤ q ^ (2 * t - 1) + 1 := by
    intro m hm
    rw [← card_filter_add_card_filter_not (s := A.filter fun y => M y = m) (fun y => m *ᵥ c y = 0)]
    refine Nat.add_le_add ?_ (card_le_one.2 fun y hy z hz => ?_)
    · refine le_trans (card_le_card_of_injOn c (fun y hy => ?_) ?_) (card_ker_le h hm)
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
  have key : ∀ m ∈ P, (A.filter fun y => M y = m).card
      ≤ (if m = 0 then q ^ (2 * t) else 0) + (q ^ (2 * t - 1) + 1) := by
    intro m _
    split_ifs with hm
    · exact (fib0 m).trans (Nat.le_add_right _ _)
    · rw [Nat.zero_add]
      exact fib m hm
  rw [card_eq_sum_card_image M A, ← hP]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_ite_eq', sum_const, smul_eq_mul]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hPcard)
  split_ifs
  exacts [le_rfl, Nat.zero_le _]

theorem arith (ht : 2 ≤ t) (hq : 2 ≤ q) :
    1 + 2 * (q ^ (2 * t) + ZdgChain.bnd 1 q t * (q ^ (2 * t - 1) + 1))
      ≤ if Even t then q ^ (9 * (t / 2)) else (2 * q ^ 2 - q) * q ^ (9 * (t / 2)) := by
  unfold ZdgChain.bnd
  split_ifs with he
  · obtain ⟨m, hm⟩ : ∃ m, t = 2 * m + 2 := by
      rcases he with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    subst hm
    rw [one_mul, show 2 * (2 * m + 2) - 1 = 4 * m + 3 by omega,
      show 2 * (2 * m + 2) = 4 * m + 4 by omega, show (2 * m + 2) / 2 = m + 1 by omega]
    set x := q ^ m with hx
    have x1 : 1 ≤ x := Nat.one_le_pow _ _ (by omega)
    have e1 : q ^ (4 * m + 4) = x ^ 4 * q ^ 4 := by rw [hx, ← pow_mul, ← pow_add]; ring_nf
    have e2 : q ^ (4 * m + 3) = x ^ 4 * q ^ 3 := by rw [hx, ← pow_mul, ← pow_add]; ring_nf
    have e3 : q ^ (9 * (m + 1)) = x ^ 9 * q ^ 9 := by rw [hx, ← pow_mul, ← pow_add]; ring_nf
    rw [e1, e2, e3]
    have a1 : x ^ 8 * q ^ 7 * 4 ≤ x ^ 9 * q ^ 9 := by
      have : x ^ 9 * q ^ 9 = x ^ 8 * q ^ 7 * (x * q ^ 2) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hq 2) (Nat.le_mul_of_pos_left _ x1))
    have a2 : x ^ 4 * q ^ 4 * 8 ≤ x ^ 8 * q ^ 7 := by
      have : x ^ 8 * q ^ 7 = x ^ 4 * q ^ 4 * (x ^ 4 * q ^ 3) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hq 3)
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos x1)))
    have a3 : 1 ≤ x ^ 4 * q ^ 4 := Nat.mul_pos (Nat.pow_pos x1) (Nat.pow_pos (by omega))
    have a4 : 2 * (x ^ 4 * q ^ 4 + x ^ 4 * q ^ 4 * (x ^ 4 * q ^ 3 + 1))
        = 4 * (x ^ 4 * q ^ 4) + 2 * (x ^ 8 * q ^ 7) := by ring
    rw [a4]
    omega
  · obtain ⟨m, hm⟩ : ∃ m, t = 2 * m + 3 := by
      rcases Nat.not_even_iff_odd.1 he with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    subst hm
    rw [one_mul, show 2 * (2 * m + 3) - 1 = 4 * m + 5 by omega,
      show 2 * (2 * m + 3) = 4 * m + 6 by omega, show (2 * m + 3) / 2 = m + 1 by omega]
    set x := q ^ m with hx
    have x1 : 1 ≤ x := Nat.one_le_pow _ _ (by omega)
    have e1 : q ^ (4 * m + 6) = x ^ 4 * q ^ 5 * q := by
      rw [hx, ← pow_mul, ← pow_add, ← pow_succ]; ring_nf
    have e2 : q ^ (4 * m + 5) = x ^ 4 * q ^ 5 := by rw [hx, ← pow_mul, ← pow_add]; ring_nf
    have e3 : q ^ (9 * (m + 1)) = x ^ 9 * q ^ 9 := by rw [hx, ← pow_mul, ← pow_add]; ring_nf
    rw [e1, e2, e3]
    set y := x ^ 4 * q ^ 5 with hy
    have y1 : q ^ 5 ≤ y := Nat.le_mul_of_pos_left _ (Nat.pow_pos x1)
    have q5 : 2 * q + 11 ≤ q ^ 5 := by
      have : 2 ^ 4 * q ≤ q ^ 5 := by
        rw [pow_succ q 4]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 4)
      omega
    have a1 : y * (2 * q + 11) ≤ y * y := Nat.mul_le_mul_left _ (q5.trans y1)
    have a2 : 3 * (y * y) ≤ (2 * q ^ 2 - q) * (x ^ 9 * q ^ 9) := by
      have b1 : 3 * q ≤ 2 * q ^ 2 - q := by
        have : 2 * (2 * q) ≤ 2 * q ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
        omega
      have b2 : y * y ≤ x ^ 9 * q ^ 10 := by
        have : x ^ 9 * q ^ 10 = y * y * x := by rw [hy]; ring
        rw [this]
        exact Nat.le_mul_of_pos_right _ x1
      have b3 : (3 * q) * (x ^ 9 * q ^ 9) = 3 * (x ^ 9 * q ^ 10) := by ring
      exact (Nat.mul_le_mul_left 3 b2).trans (b3 ▸ Nat.mul_le_mul_right _ b1)
    have y32 : 32 ≤ y := le_trans (Nat.pow_le_pow_left hq 5) y1
    have a3 : y * (2 * q + 11) = 2 * (y * q) + 11 * y := by ring
    have a4 : 2 * (y * q + (y + 2) * (y + 1)) = 2 * (y * q) + 2 * (y * y) + 6 * y + 4 := by ring
    rw [a4]
    omega

/-- A clique containing a matrix with a unit entry is small. -/
theorem card_le_of_unit_entry (h : Chain π t q) {D : Finset (Matrix (Fin 3) (Fin 3) R)} (hD : Cl D)
    {x0 : Matrix (Fin 3) (Fin 3) R} (hx0 : x0 ∈ D) {i j : Fin 3} (hu : IsUnit (x0 i j)) :
    D.card ≤ 1 + 2 * (q ^ (2 * t) + ZdgChain.bnd 1 q t * (q ^ (2 * t - 1) + 1)) := by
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
    (q : ℕ), Chain π t q → ∀ D : Finset (Matrix (Fin 3) (Fin 3) R), Cl D → ∀ W, 1 ≤ W →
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
      rw [if_neg (by decide), show 9 * (1 / 2) = 0 by norm_num, pow_zero, mul_one]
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
      have box : ∀ (i : ℕ), i ≤ t → ∀ S : Finset (Matrix (Fin 3) (Fin 3) R),
          ∀ y₀ : Matrix (Fin 3) (Fin 3) R, (∀ y ∈ S, ∀ a b, π ^ i ∣ y a b - y₀ a b) →
            S.card ≤ (q ^ (t - i)) ^ 9 := by
        intro i hi S y₀ hS
        have hc := h.card_dv hi
        have : S.card ≤ (Fintype.piFinset fun _ : Fin 3 =>
            Fintype.piFinset fun _ : Fin 3 => dv (π ^ i)).card := by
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
      · have h1 : D.card ≤ (q ^ (t - 1)) ^ 9 := by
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
        let dvd' : Matrix (Fin 3) (Fin 3) R → Matrix (Fin 3) (Fin 3) R := fun y =>
          Matrix.of fun a b => if c : π ∣ y a b then c.choose else 0
        have hdv : ∀ y ∈ D, y = π • dvd' y := by
          intro y hy
          ext a b
          simp only [dvd', Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, dif_pos (rad y hy a b)]
          exact (rad y hy a b).choose_spec
        let r : Matrix (Fin 3) (Fin 3) R → Matrix (Fin 3) (Fin 3) (R ⧸ J) := fun y =>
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
            ≤ q ^ 9 * (D'.filter fun x => x * x = 0).card := by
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
        have hW' : 1 ≤ W * q ^ 9 := Nat.mul_pos hW (Nat.pow_pos (by omega))
        have ih := IH (t - 2) (by omega) (R ⧸ J) (mk π) q h' D' hCl (W * q ^ 9) hW'
        have step : wt W D ≤ wt (W * q ^ 9) D' := by
          unfold wt
          rw [mul_assoc]
          exact Nat.add_le_add (Nat.mul_le_mul_left W sq) nsq
        refine step.trans (ih.trans (le_of_eq ?_))
        have ev : Even (t - 2) ↔ Even t := by
          rw [Nat.even_sub (by omega)]
          simp
        have half : 9 * (t / 2) = 9 + 9 * ((t - 2) / 2) := by omega
        unfold bnd
        simp only [ev, half, pow_add]
        split_ifs <;> ring

/-! ### Cliques of the required size -/

section Lower

variable {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] {π : R} {t q : ℕ}

/-- The matrices whose entries lie in prescribed sets. -/
def boxM (S : Fin 3 → Fin 3 → Finset R) : Finset (Matrix (Fin 3) (Fin 3) R) :=
  (Fintype.piFinset fun i => Fintype.piFinset fun j => S i j : Finset (Fin 3 → Fin 3 → R)).map
    Matrix.of.toEmbedding

theorem mem_boxM {S : Fin 3 → Fin 3 → Finset R} {x : Matrix (Fin 3) (Fin 3) R} :
    x ∈ boxM S ↔ ∀ i j, x i j ∈ S i j := by
  simp only [boxM, mem_map, Fintype.mem_piFinset, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf
  · exact fun h => ⟨Matrix.of.symm x, h, rfl⟩

theorem card_boxM (S : Fin 3 → Fin 3 → Finset R) :
    (boxM S).card = ∏ i, ∏ j, (S i j).card := by
  simp [boxM, Fintype.card_piFinset]

theorem Chain.exists_clique (h : Chain π t q) :
    ∃ D : Finset (Matrix (Fin 3) (Fin 3) R), Cl D ∧
      D.card = (if Even t then q ^ (9 * (t / 2))
        else (2 * q ^ 2 - q) * q ^ (9 * (t / 2)) + 3) ∧
      (D.filter fun x => x * x = 0).card = (if Even t then q ^ (9 * (t / 2))
        else (2 * q ^ 2 - q) * q ^ (9 * (t / 2))) ∧
      (Even t → ∀ x ∈ D, ∀ y ∈ D, x * y = 0) := by
  have mem : ∀ (i : ℕ) (x : R), x ∈ dv (π ^ i) ↔ π ^ i ∣ x := fun i x => by simp [dv]
  have ht := h.one_le
  have hq := h.two_le
  split_ifs with he
  · obtain ⟨k, hk⟩ := he
    have h2 : t / 2 = k := by omega
    rw [h2]
    have two : ∀ x ∈ boxM (fun _ _ => dv (π ^ k)), ∀ y ∈ boxM (fun _ _ => dv (π ^ k)),
        x * y = 0 := by
      intro x hx y hy
      ext i j
      rw [mem_boxM] at hx hy
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact sum_eq_zero fun m _ =>
        h.zprod ((mem _ _).1 (hx _ _)) ((mem _ _).1 (hy _ _)) (by omega)
    have hc : (boxM fun _ _ : Fin 3 => dv (π ^ k)).card = q ^ (9 * k) := by
      rw [card_boxM]
      simp only [h.card_dv (show k ≤ t by omega), prod_const, card_univ, Fintype.card_fin,
        ← pow_mul]
      congr 1
      omega
    refine ⟨boxM fun _ _ => dv (π ^ k), ⟨mem_boxM.2 fun i j => (mem _ _).2 (dvd_zero _),
      fun x hx y hy _ => Or.inl (two x hx y hy)⟩, hc, ?_, fun _ => two⟩
    rw [filter_true_of_mem fun x hx => two x hx x hx]
    exact hc
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
    have h2 : t / 2 = k := by omega
    rw [h2]
    -- the positions where the entries only need to be divisible by `π ^ k`
    set L : Fin 2 → Fin 3 → Fin 3 → Prop := fun n i j =>
      if n = 0 then i = 0 ∧ j ≠ 0 else j = 2 ∧ i ≠ 2 with hL
    have c1 : ∀ n n' : Fin 2, n' ≤ n → ∀ i m j, ¬(L n i m ∧ L n' m j) := by
      simp only [hL]; decide
    have c2 : ∀ (n : Fin 2) (l : Fin 3), (∀ r, ¬L n r l) ∨ (∀ s, ¬L n l s) := by
      simp only [hL]; decide
    set S : Fin 2 → Fin 3 → Fin 3 → Finset R := fun n i j =>
      if L n i j then dv (π ^ k) else dv (π ^ (k + 1)) with hS
    have low : ∀ n, ∀ z ∈ boxM (S n), ∀ i j, π ^ k ∣ z i j := by
      intro n z hz i j
      have := mem_boxM.1 hz i j
      simp only [hS] at this
      split_ifs at this
      · exact (mem _ _).1 this
      · exact (pow_dvd_pow π (Nat.le_succ k)).trans ((mem _ _).1 this)
    have high : ∀ n, ∀ z ∈ boxM (S n), ∀ i j, ¬L n i j → π ^ (k + 1) ∣ z i j := by
      intro n z hz i j nl
      have := mem_boxM.1 hz i j
      simp only [hS, if_neg nl] at this
      exact (mem _ _).1 this
    have mem0 : ∀ n, (0 : Matrix (Fin 3) (Fin 3) R) ∈ boxM (S n) := by
      intro n
      refine mem_boxM.2 fun i j => ?_
      simp only [hS]
      split_ifs <;> exact (mem _ _).2 (dvd_zero _)
    have nz : π ^ k ≠ 0 := fun c => h.ne (by
      rw [show t - 1 = k + k by omega, pow_add, c, zero_mul])
    have np : ¬π ^ (k + 1) ∣ π ^ k := by
      rintro ⟨c, hc⟩
      refine h.ne ?_
      rw [show t - 1 = k + k by omega, pow_add]
      conv_lhs => arg 1; rw [hc]
      rw [mul_right_comm, ← pow_add, show k + 1 + k = t by omega, h.pow, zero_mul]
    have zz : ∀ n n' : Fin 2, n' ≤ n → ∀ z ∈ boxM (S n), ∀ w ∈ boxM (S n'), z * w = 0 := by
      intro n n' le z hz w hw
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine sum_eq_zero fun m _ => ?_
      by_cases a : L n i m
      · exact h.zprod (low n z hz i m) (high n' w hw m j fun b => c1 n n' le i m j ⟨a, b⟩)
          (by omega)
      · exact h.zprod (high n z hz i m a) (low n' w hw m j) (by omega)
    set E : Fin 3 → Matrix (Fin 3) (Fin 3) R := fun l => Matrix.single l l (π ^ k) with hE
    have Esq : ∀ n, ∀ l, ∀ z ∈ boxM (S n), z * E l = 0 ∨ E l * z = 0 := by
      intro n l z hz
      rcases c2 n l with a | a
      · left
        ext i j
        rw [Matrix.zero_apply]
        by_cases e : j = l
        · subst e
          rw [hE, mul_single_apply_same]
          exact h.zprod (high n z hz i j (a i)) (dvd_refl _) (by omega)
        · rw [hE, mul_single_apply_of_ne _ _ _ _ _ e]
      · right
        ext i j
        rw [Matrix.zero_apply]
        by_cases e : i = l
        · subst e
          rw [hE, single_mul_apply_same]
          exact h.zprod (dvd_refl _) (high n z hz i j (a j)) (by omega)
        · rw [hE, single_mul_apply_of_ne _ _ _ _ _ e]
    have Ent : ∀ l, E l l l = π ^ k := fun l => by simp [hE]
    have EnS : ∀ l n, E l ∉ boxM (S n) := by
      intro l n c
      have nl : ¬L n l l := by
        have : ∀ (n : Fin 2) (l : Fin 3), ¬L n l l := by simp only [hL]; decide
        exact this n l
      have := high n (E l) c l l nl
      rw [Ent] at this
      exact np this
    have Einj : Function.Injective E := by
      intro a b e
      by_contra ne
      have := congrFun (congrFun e a) a
      rw [Ent] at this
      simp [hE, Matrix.single_apply, Ne.symm ne] at this
      exact nz this
    set U := boxM (S 0) ∪ boxM (S 1) with hU
    have Ucard : U.card = (2 * q ^ 2 - q) * q ^ (9 * k) := by
      have inter : boxM (S 0) ∩ boxM (S 1)
          = boxM fun i j => if i = 0 ∧ j = 2 then dv (π ^ k) else dv (π ^ (k + 1)) := by
        have sub : dv (π ^ (k + 1)) ⊆ dv (π ^ k) := fun x hx =>
          (mem _ _).2 ((pow_dvd_pow π (Nat.le_succ k)).trans ((mem _ _).1 hx))
        have e : ∀ i j, S 0 i j ∩ S 1 i j
            = if i = 0 ∧ j = 2 then dv (π ^ k) else dv (π ^ (k + 1)) := by
          intro i j
          have key : ∀ i j : Fin 3, (L 0 i j ∧ L 1 i j) ↔ (i = 0 ∧ j = 2) := by
            simp only [hL]; decide
          simp only [hS, ← key i j]
          by_cases a : L 0 i j <;> by_cases b : L 1 i j <;>
            simp [a, b, inter_eq_right.2 sub, inter_eq_left.2 sub]
        ext z
        simp only [mem_inter, mem_boxM, ← e, forall_and]
      have d1 := h.card_dv (show k ≤ t by omega)
      have d2 := h.card_dv (show k + 1 ≤ t by omega)
      rw [show t - k = k + 1 by omega] at d1
      rw [show t - (k + 1) = k by omega] at d2
      have e0 : (boxM (S 0)).card = q ^ (9 * k + 2) := by
        rw [card_boxM]
        simp [hS, hL, Fin.prod_univ_three, d1, d2]
        ring
      have e1 : (boxM (S 1)).card = q ^ (9 * k + 2) := by
        rw [card_boxM]
        simp [hS, hL, Fin.prod_univ_three, d1, d2]
        ring
      have e2 : (boxM (S 0) ∩ boxM (S 1)).card = q ^ (9 * k + 1) := by
        rw [inter, card_boxM]
        simp [Fin.prod_univ_three, d1, d2]
        ring
      have := card_union_add_card_inter (boxM (S 0)) (boxM (S 1))
      rw [← hU, e0, e1, e2] at this
      have f : (2 * q ^ 2 - q) * q ^ (9 * k) + q ^ (9 * k + 1)
          = q ^ (9 * k + 2) + q ^ (9 * k + 2) := by
        have le : q ≤ 2 * q ^ 2 := by
          have := Nat.le_self_pow (two_ne_zero) q
          omega
        rw [pow_succ' q (9 * k), ← add_mul, Nat.sub_add_cancel le, pow_add]
        ring
      omega
    have memU : ∀ z ∈ U, ∃ n, z ∈ boxM (S n) := fun z hz => by
      rcases mem_union.1 hz with a | a
      exacts [⟨0, a⟩, ⟨1, a⟩]
    have dis : Disjoint U (univ.image E) := by
      refine disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨l, -, rfl⟩ := mem_image.1 hz'
      obtain ⟨n, c⟩ := memU _ hz
      exact EnS l n c
    have sqf : (U ∪ univ.image E).filter (fun x => x * x = 0) = U := by
      have h1 : ∀ z ∈ U, z * z = 0 := fun z hz => by
        obtain ⟨n, a⟩ := memU _ hz
        exact zz n n le_rfl _ a _ a
      have h2 : ∀ x ∈ univ.image E, ¬x * x = 0 := fun x hx c => by
        obtain ⟨l, -, rfl⟩ := mem_image.1 hx
        have e := congrFun (congrFun c l) l
        rw [hE] at e
        simp only [single_mul_single_same, single_apply_same, Matrix.zero_apply] at e
        rw [← pow_add, show k + k = t - 1 by omega] at e
        exact h.ne e
      rw [filter_union, filter_true_of_mem h1, filter_false_of_mem h2, union_empty]
    refine ⟨U ∪ univ.image E, ⟨mem_union_left _ (mem_union_left _ (mem0 0)), ?_⟩, ?_,
      by rw [sqf, Ucard], fun he' => absurd he' he⟩
    · intro x hx y hy ne
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · obtain ⟨n, a⟩ := memU _ hx
        obtain ⟨n', b⟩ := memU _ hy
        rcases le_total n' n with le | le
        · exact .inl (zz n n' le _ a _ b)
        · exact .inr (zz n' n le _ b _ a)
      · obtain ⟨n, a⟩ := memU _ hx
        obtain ⟨l, -, rfl⟩ := mem_image.1 hy
        exact Esq n l _ a
      · obtain ⟨n, b⟩ := memU _ hy
        obtain ⟨l, -, rfl⟩ := mem_image.1 hx
        exact (Esq n l _ b).symm
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hx
        obtain ⟨b, -, rfl⟩ := mem_image.1 hy
        refine .inl ?_
        rw [hE]
        exact single_mul_single_of_ne _ _ _ _ (fun e => ne (congrArg E e)) _
    · rw [card_union_of_disjoint dis, Ucard, card_image_of_injective _ Einj, card_univ,
        Fintype.card_fin]

end Lower

/-! ### The zero-divisor graph -/

section Graph

variable {R : Type u} [CommRing R]

/-- The nonzero zero divisors of `M₃(R)`. -/
def IsVertex (x : Matrix (Fin 3) (Fin 3) R) : Prop := x ≠ 0 ∧ ∃ y ≠ 0, x * y = 0 ∨ y * x = 0

variable (R) in
/-- The undirected zero-divisor graph of `M₃(R)`. -/
def mzdg : SimpleGraph {x : Matrix (Fin 3) (Fin 3) R // IsVertex x} where
  Adj x y := x ≠ y ∧ (x.1 * y.1 = 0 ∨ y.1 * x.1 = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The clique number of the zero-divisor graph of `3 × 3` matrices over a finite chain ring. -/
theorem cliqueNum_matrix [Fintype R] [DecidableEq R] {π : R} {t q : ℕ} (h : Chain π t q) :
    (mzdg R).cliqueNum = if Even t then q ^ (9 * (t / 2)) - 1
      else (2 * q ^ 2 - q) * q ^ (9 * (t / 2)) + 2 := by
  classical
  have hq := h.two_le
  have ht := h.one_le
  have : Fintype {x : Matrix (Fin 3) (Fin 3) R // IsVertex x} := Fintype.ofFinite _
  obtain ⟨D, hD, hc, -⟩ := Chain.exists_clique h
  have big : 3 ≤ D.card := by
    rw [hc]
    split_ifs with he
    · have h2 : 2 ≤ t := by
        rcases he with ⟨k, hk⟩
        omega
      have : q ^ 2 ≤ q ^ (9 * (t / 2)) := Nat.pow_le_pow_right (by omega) (by omega)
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
      have m : ∀ z : {x : Matrix (Fin 3) (Fin 3) R // IsVertex x},
          z ∈ (((D.erase 0).subtype IsVertex : Finset _) : Set _) → z.1 ∈ D := fun z hz =>
        (mem_erase.1 (mem_subtype.1 hz)).2
      exact ⟨ne, hD.2 _ (m v hv') _ (m w hw') fun c => ne (Subtype.ext c)⟩
    have := hcl.card_le_cliqueNum
    rwa [card_subtype, filter_true_of_mem hv, card_erase_of_mem hD.1] at this
  have up : (mzdg R).cliqueNum + 1 ≤ bnd 1 q t := by
    obtain ⟨s, hs⟩ := (mzdg R).exists_isNClique_cliqueNum
    set C := s.image Subtype.val with hC
    have h0 : (0 : Matrix (Fin 3) (Fin 3) R) ∉ C := by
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
    (mzdg (ZMod (p ^ t))).cliqueNum = if Even t then p ^ (9 * (t / 2)) - 1
      else (2 * p ^ 2 - p) * p ^ (9 * (t / 2)) + 2 := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact cliqueNum_matrix (chain_zmod p t ht)

end ZdgM3Chain
