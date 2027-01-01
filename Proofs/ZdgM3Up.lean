import Proofs.ZdgM3Chi
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.FieldTheory.Perfect
import Mathlib.Data.Nat.Log

/-!
# An upper bound of matching order for the chromatic number of `Γ(M₃(F_q))`, `q` a square

Square-zero rank-one matrices form a single conjugacy class, and the Hermitian unital gives an
independent set of size `r³ - r` in it, where `q = r²`. Covering the class by conjugates of that set
gives `χ ≤ O(q^{5/2} log q)`.
-/

namespace ZdgM3Up

open Matrix Finset ZdgMat3 ZdgM3Chi Projectivization
open scoped Classical Pointwise

/-! ### Covering a transitive action by translates -/

section Cover

variable {V G : Type*} [Fintype V] [Group G] [Fintype G] [MulAction G V]

theorem exists_translate (trans : ∀ x y : V, ∃ g : G, g • x = y) (I U : Finset V) :
    ∃ g : G, U.card * I.card ≤ (U.filter fun x => g⁻¹ • x ∈ I).card * Fintype.card V := by
  rcases isEmpty_or_nonempty V with h | ⟨⟨x0⟩⟩
  · exact ⟨1, by simp [U.eq_empty_of_isEmpty]⟩
  set c := (univ.filter fun g : G => g • x0 = x0).card with hc
  have le : ∀ x y x' y' : V, (univ.filter fun g : G => g • y = x).card
      ≤ (univ.filter fun g : G => g • y' = x').card := fun x y x' y' => by
    obtain ⟨k, hk⟩ := trans x x'
    obtain ⟨h, hh⟩ := trans y' y
    refine card_le_card_of_injOn (fun g => k * g * h) (fun g hg => ?_) fun a _ b _ e => ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
      rw [mul_smul, mul_smul, hh, hg, hk]
    · exact mul_left_cancel (mul_right_cancel e)
  have all : ∀ x y : V, (univ.filter fun g : G => g • y = x).card = c := fun x y =>
    le_antisymm (le x y x0 x0) (le x0 x0 x y)
  have flip : ∀ x y : V, (univ.filter fun g : G => g⁻¹ • x = y).card = c := fun x y => by
    rw [← all x y]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
    rw [inv_smul_eq_iff, eq_comm]
  have tot : ∑ g : G, (U.filter fun x => g⁻¹ • x ∈ I).card = U.card * I.card * c := by
    have e : ∀ x : V, (univ.filter fun g : G => g⁻¹ • x ∈ I).card = I.card * c := fun x => by
      rw [← sum_card_fiberwise_eq_card_filter univ I (fun g : G => g⁻¹ • x),
        sum_const_nat (m := c)]
      intro y hy
      exact flip x y
    calc ∑ g : G, (U.filter fun x => g⁻¹ • x ∈ I).card
        = ∑ x ∈ U, (univ.filter fun g : G => g⁻¹ • x ∈ I).card := by
          simp only [card_filter]; rw [sum_comm]
      _ = U.card * I.card * c := by
          rw [sum_congr rfl fun x _ => e x, sum_const, smul_eq_mul, mul_assoc]
  have gtot : Fintype.card G = Fintype.card V * c := by
    have h := sum_card_fiberwise_eq_card_filter (univ : Finset G) (univ : Finset V)
      fun g => g • x0
    simp only [mem_univ, filter_true] at h
    rw [← card_univ, ← h, sum_const_nat (m := c) fun y _ => all y x0, card_univ]
  have c0 : 0 < c := card_pos.2 ⟨1, by simp⟩
  by_contra no
  push Not at no
  have : ∑ g : G, (U.filter fun x => g⁻¹ • x ∈ I).card * Fintype.card V
      < ∑ _g : G, U.card * I.card :=
    sum_lt_sum_of_nonempty univ_nonempty fun g _ => no g
  rw [← sum_mul, tot, sum_const, card_univ, gtot, smul_eq_mul] at this
  exact lt_irrefl _ (this.trans_eq (by ring))

theorem exists_cover (trans : ∀ x y : V, ∃ g : G, g • x = y) (I : Finset V) (k : ℕ) :
    ∃ T : Fin k → G, (univ.filter fun x : V => ∀ i, (T i)⁻¹ • x ∉ I).card * Fintype.card V ^ k
      ≤ Fintype.card V * (Fintype.card V - I.card) ^ k := by
  induction k with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨T, hT⟩ := ih
    set U := univ.filter fun x : V => ∀ i, (T i)⁻¹ • x ∉ I with hU
    obtain ⟨g, hg⟩ := exists_translate trans I U
    refine ⟨Fin.cons g T, ?_⟩
    have e : (univ.filter fun x : V => ∀ i, ((Fin.cons g T : Fin (k + 1) → G) i)⁻¹ • x ∉ I)
        = U.filter fun x => g⁻¹ • x ∉ I := by
      ext x
      simp [hU, Fin.forall_fin_succ, and_comm]
    rw [e]
    have step : (U.filter fun x => g⁻¹ • x ∉ I).card * Fintype.card V
        ≤ U.card * (Fintype.card V - I.card) := by
      have h := card_filter_add_card_filter_not (s := U) (fun x => g⁻¹ • x ∈ I)
      have h' : U.card * Fintype.card V = (U.filter fun x => g⁻¹ • x ∈ I).card * Fintype.card V
          + (U.filter fun x => g⁻¹ • x ∉ I).card * Fintype.card V := by rw [← h, add_mul]
      rw [Nat.mul_sub]
      omega
    calc (U.filter fun x => g⁻¹ • x ∉ I).card * Fintype.card V ^ (k + 1)
        = (U.filter fun x => g⁻¹ • x ∉ I).card * Fintype.card V * Fintype.card V ^ k := by ring
      _ ≤ U.card * (Fintype.card V - I.card) * Fintype.card V ^ k := Nat.mul_le_mul_right _ step
      _ = U.card * Fintype.card V ^ k * (Fintype.card V - I.card) := by ring
      _ ≤ Fintype.card V * (Fintype.card V - I.card) ^ k * (Fintype.card V - I.card) :=
          Nat.mul_le_mul_right _ hT
      _ = Fintype.card V * (Fintype.card V - I.card) ^ (k + 1) := by ring

theorem bern (a b : ℕ) : ∀ m, b ^ (m + 1) + (m + 1) * a * b ^ m ≤ (b + a) ^ (m + 1)
  | 0 => by simp
  | m + 1 =>
    calc b ^ (m + 2) + (m + 2) * a * b ^ (m + 1)
        ≤ b ^ (m + 2) + (m + 2) * a * b ^ (m + 1) + (m + 1) * a ^ 2 * b ^ m := Nat.le_add_right _ _
      _ = (b ^ (m + 1) + (m + 1) * a * b ^ m) * (b + a) := by ring
      _ ≤ (b + a) ^ (m + 1) * (b + a) := Nat.mul_le_mul_right _ (bern a b m)
      _ = (b + a) ^ (m + 2) := by ring

/-- `(n/a + 1)(log₂ n + 1)` translates of `I` cover. -/
theorem cover_all (trans : ∀ x y : V, ∃ g : G, g • x = y) (I : Finset V) (hI : I.Nonempty) :
    ∃ T : Fin ((Fintype.card V / I.card + 1) * (Nat.log 2 (Fintype.card V) + 1)) → G,
      ∀ x : V, ∃ i, (T i)⁻¹ • x ∈ I := by
  set n := Fintype.card V with hn
  set a := I.card with ha
  have a0 : 0 < a := hI.card_pos
  have an : a ≤ n := card_le_univ _
  set m := n / a with hm
  set j := Nat.log 2 n + 1 with hj
  obtain ⟨T, hT⟩ := exists_cover trans I ((m + 1) * j)
  refine ⟨T, fun x => ?_⟩
  by_contra no
  push Not at no
  have one : 1 ≤ (univ.filter fun x : V => ∀ i, (T i)⁻¹ • x ∉ I).card :=
    card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, no⟩⟩
  have half : 2 * (n - a) ^ (m + 1) ≤ n ^ (m + 1) := by
    have h := bern a (n - a) m
    rw [Nat.sub_add_cancel an] at h
    have big : n - a ≤ (m + 1) * a := by
      have := Nat.lt_div_mul_add (a := n) a0
      rw [add_one_mul, hm]
      omega
    have : (n - a) ^ (m + 1) ≤ (m + 1) * a * (n - a) ^ m := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ big
    omega
  have p := Nat.pow_le_pow_left half j
  rw [mul_pow, ← pow_mul, ← pow_mul] at p
  have nj : n < 2 ^ j := Nat.lt_pow_succ_log_self one_lt_two n
  have n0 : 0 < n := a0.trans_le an
  have low : n ^ ((m + 1) * j) ≤ n * (n - a) ^ ((m + 1) * j) :=
    (Nat.le_mul_of_pos_left _ one).trans hT
  rcases Nat.eq_zero_or_pos ((n - a) ^ ((m + 1) * j)) with z | z
  · rw [z, mul_zero] at low
    exact absurd low (not_le.2 (pow_pos n0 _))
  exact absurd (p.trans low) (not_le.2 (Nat.mul_lt_mul_of_pos_right nj z))

end Cover

variable {F : Type*} [Field F] [Fintype F]

local notation "q" => Fintype.card F

/-! ### Conjugacy of square-zero rank-one matrices -/

abbrev Nil (F : Type*) [Field F] := {M : Matrix (Fin 3) (Fin 3) F // Sq M}

theorem conj_vmv (g : (Matrix (Fin 3) (Fin 3) F)ˣ) (u v : Fin 3 → F) :
    g.val * vecMulVec u v * (g⁻¹).val = vecMulVec (g.val *ᵥ u) (v ᵥ* (g⁻¹).val) := by
  rw [vmv_right, vmv_left]

theorem sq_conj (g : (Matrix (Fin 3) (Fin 3) F)ˣ) {M : Matrix (Fin 3) (Fin 3) F} (h : Sq M) :
    Sq (g.val * M * (g⁻¹).val) := by
  obtain ⟨u, v, hu, hv, h0, rfl⟩ := h
  have gu : g.val *ᵥ u ≠ 0 := fun c => hu (by
    have := congrArg ((g⁻¹).val *ᵥ ·) c
    simpa [mulVec_mulVec] using this)
  have gv : v ᵥ* (g⁻¹).val ≠ 0 := fun c => hv (by
    have := congrArg (· ᵥ* g.val) c
    simpa [vecMul_vecMul] using this)
  refine ⟨_, _, gu, gv, ?_, conj_vmv g u v⟩
  rw [← dotProduct_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, h0]

instance : MulAction (Matrix (Fin 3) (Fin 3) F)ˣ (Nil F) where
  smul g M := ⟨g.val * M.1 * (g⁻¹).val, sq_conj g M.2⟩
  one_smul M := Subtype.ext (show (1 : Matrix (Fin 3) (Fin 3) F) * M.1 * _ = M.1 by simp)
  mul_smul g h M := Subtype.ext (show (g * h).val * M.1 * ((g * h)⁻¹).val
      = g.val * (h.val * M.1 * (h⁻¹).val) * (g⁻¹).val by
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc])

theorem smul_val (g : (Matrix (Fin 3) (Fin 3) F)ˣ) (M : Nil F) :
    (g • M).1 = g.val * M.1 * (g⁻¹).val := rfl

/-- The standard square-zero matrix `E₁₃`. -/
def E : Nil F := ⟨vecMulVec (Pi.single 0 1) (Pi.single 2 1), Pi.single 0 1, Pi.single 2 1,
  by simp, by simp, by simp, rfl⟩

theorem exists_conj (M : Nil F) : ∃ g : (Matrix (Fin 3) (Fin 3) F)ˣ, g • (E : Nil F) = M := by
  obtain ⟨u, v, hu, hv, h0, e⟩ := M.2
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨w, hw, wv, wu⟩ : ∃ w : Fin 3 → F, w ≠ 0 ∧ w ⬝ᵥ v = 0 ∧ ∀ c : F, w ≠ c • u := by
    by_contra no
    push Not at no
    have sub : (univ.filter fun w : Fin 3 → F => w ≠ 0 ∧ w ⬝ᵥ v = 0)
        ⊆ (univ.erase 0).image fun c : F => c • u := fun w hw => by
      obtain ⟨-, hw, wv⟩ := mem_filter.1 hw
      obtain ⟨c, hc⟩ := no w hw wv
      refine mem_image.2 ⟨c, mem_erase.2 ⟨?_, mem_univ _⟩, hc.symm⟩
      rintro rfl
      exact hw (by rw [hc, zero_smul])
    have le := (card_le_card sub).trans card_image_le
    rw [card_erase_of_mem (mem_univ _), card_univ] at le
    have h := card_one hv
    have : (univ.filter fun w : Fin 3 → F => w ≠ 0 ∧ w ⬝ᵥ v = 0).card * q + q
        ≤ (q - 1) * q + q := Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _
    rw [h, ← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ q), ← pow_two] at this
    exact absurd this (not_le.2 (Nat.pow_lt_pow_right hq (by omega)))
  obtain ⟨z, zv⟩ : ∃ z : Fin 3 → F, z ⬝ᵥ v = 1 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact ⟨Pi.single i (v i)⁻¹, by rw [single_dotProduct, inv_mul_cancel₀ hi]⟩
  set A : Matrix (Fin 3) (Fin 3) F := (Matrix.of ![u, w, z])ᵀ with hA
  have Av : ∀ c : Fin 3 → F, A *ᵥ c = c 0 • u + c 1 • w + c 2 • z := fun c => by
    funext i
    simp [hA, mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  have uv : u ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact h0
  have inj : Function.Injective A.mulVec := by
    intro c d h
    have key : ∀ c : Fin 3 → F, A *ᵥ c = 0 → c = 0 := fun c hc => by
      rw [Av] at hc
      have c2 : c 2 = 0 := by
        have := congrArg (· ⬝ᵥ v) hc
        simpa [add_dotProduct, smul_dotProduct, uv, wv, zv] using this
      rw [c2, zero_smul, add_zero] at hc
      have c1 : c 1 = 0 := by
        by_contra c1
        refine wu (-(c 0) / c 1) ?_
        have : c 1 • w = -(c 0) • u := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hc
        rw [div_eq_inv_mul, mul_smul, ← this, inv_smul_smul₀ c1]
      rw [c1, zero_smul, add_zero, smul_eq_zero, or_iff_left hu] at hc
      funext i
      fin_cases i <;> assumption
    exact sub_eq_zero.1 (key (c - d) (by rw [mulVec_sub, h, sub_self]))
  obtain ⟨g, hg⟩ := mulVec_injective_iff_isUnit.1 inj
  refine ⟨g, Subtype.ext ?_⟩
  have gu : g.val *ᵥ Pi.single 0 1 = u := by rw [hg, Av]; simp
  have gv : v ᵥ* g.val = Pi.single 2 1 := by
    rw [hg]
    funext i
    have : (v ᵥ* A) i = ![u, w, z] i ⬝ᵥ v := by
      rw [dotProduct_comm]
      rfl
    rw [this]
    fin_cases i <;> simp [uv, wv, zv]
  have gv' : Pi.single 2 1 ᵥ* (g⁻¹).val = v := by
    rw [← gv, vecMul_vecMul, Units.mul_inv, vecMul_one]
  rw [smul_val, e]
  exact (conj_vmv g _ _).trans (by rw [gu, gv'])

theorem trans (x y : Nil F) : ∃ g : (Matrix (Fin 3) (Fin 3) F)ˣ, g • x = y := by
  obtain ⟨a, rfl⟩ := exists_conj x
  obtain ⟨b, rfl⟩ := exists_conj y
  exact ⟨b * a⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-! ### The Hermitian unital -/

theorem card_root {n : ℕ} (hn : 0 < n) (c : F) (s : Finset F) (hs : ∀ x ∈ s, x ^ n = c) :
    s.card ≤ n := by
  refine le_trans (card_le_card fun x hx => ?_)
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n c))
  rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
  exact hs x hx

/-- The norm `x ↦ x ^ (r + 1)` takes every nonzero value fixed by `x ↦ x ^ r` exactly `r + 1` times. -/
theorem card_norm {r : ℕ} (hr : 2 ≤ r) (hq : q = r ^ 2) {c : F} (c0 : c ≠ 0)
    (hc : c ^ (r - 1) = 1) : r + 1 ≤ (univ.filter fun x : F => x ^ (r + 1) = c).card := by
  have rr : (r + 1) * (r - 1) = q - 1 := by
    rw [hq]
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    rw [show s + 2 - 1 = s + 1 by omega]
    exact (Nat.sub_eq_of_eq_add (by ring)).symm
  set N := (univ : Finset F).erase 0 with hN
  set C := N.filter fun y => y ^ (r - 1) = 1 with hC
  have Nc : N.card = q - 1 := by rw [hN, card_erase_of_mem (mem_univ _), card_univ]
  have maps : ∀ x ∈ N, x ^ (r + 1) ∈ C := fun x hx => by
    have x0 := (mem_erase.1 hx).1
    refine mem_filter.2 ⟨mem_erase.2 ⟨pow_ne_zero _ x0, mem_univ _⟩, ?_⟩
    rw [← pow_mul, rr]
    exact FiniteField.pow_card_sub_one_eq_one x x0
  have Cc : C.card ≤ r - 1 := card_root (by omega) 1 _ fun y hy => (mem_filter.1 hy).2
  have fib : ∀ y, (N.filter fun x => x ^ (r + 1) = y).card ≤ r + 1 := fun y =>
    card_root (by omega) y _ fun x hx => (mem_filter.1 hx).2
  have cC : c ∈ C := mem_filter.2 ⟨mem_erase.2 ⟨c0, mem_univ _⟩, hc⟩
  have tot := card_eq_sum_card_fiberwise (f := fun x : F => x ^ (r + 1)) (s := N) (t := C) maps
  rw [Nc, ← rr, ← add_sum_erase _ _ cC] at tot
  have rest : ∑ y ∈ C.erase c, (N.filter fun x => x ^ (r + 1) = y).card
      ≤ (r - 2) * (r + 1) := by
    refine (sum_le_card_nsmul _ _ (r + 1) fun y _ => fib y).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    rw [card_erase_of_mem cC]
    omega
  have split : (r + 1) * (r - 1) = (r - 2) * (r + 1) + (r + 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    rw [show s + 2 - 1 = s + 1 by omega, show s + 2 - 2 = s by omega]
    ring
  refine le_trans ?_ (card_le_card (filter_subset_filter _ (erase_subset 0 univ)))
  rw [← hN]
  omega

/-- The affine points of the Hermitian unital. -/
noncomputable def unital (r : ℕ) : Finset (F × F) :=
  univ.filter fun p => p.1 ^ (r + 1) + p.2 ^ (r + 1) + 1 = 0

variable {r : ℕ} (σ : F →+* F)

theorem card_unital (hr : 2 ≤ r) (hq : q = r ^ 2) (hσ : ∀ x, σ x = x ^ r) :
    r ^ 3 - r ≤ (unital (F := F) r).card := by
  have σσ : ∀ x, σ (σ x) = x := fun x => by
    rw [hσ, hσ, ← pow_mul, ← pow_two, ← hq, FiniteField.pow_card]
  set B := univ.filter fun b : F => ¬b ^ (r + 1) = -1 with hB
  have Bc : r ^ 2 - (r + 1) ≤ B.card := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset F))
      (fun b : F => b ^ (r + 1) = -1)
    have le : (univ.filter fun b : F => b ^ (r + 1) = -1).card ≤ r + 1 :=
      card_root (by omega) (-1) _ fun x hx => (mem_filter.1 hx).2
    rw [card_univ, hq] at h
    rw [hB]
    omega
  have fib : ∀ b ∈ B, r + 1 ≤ ((unital (F := F) r).filter fun p => p.2 = b).card := fun b hb => by
    have hb := (mem_filter.1 hb).2
    set c := -1 - b ^ (r + 1) with hc
    have c0 : c ≠ 0 := fun h => hb (by linear_combination -h)
    have σc : σ c = c := by
      have : σ (b ^ (r + 1)) = b ^ (r + 1) := by
        rw [pow_succ, ← hσ, map_mul, σσ, mul_comm]
      rw [hc, map_sub, map_neg, map_one, this]
    have c1 : c ^ (r - 1) = 1 := by
      have : c ^ (r - 1) * c = 1 * c := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), one_mul, ← hσ, σc]
      exact mul_right_cancel₀ c0 this
    refine (card_norm hr hq c0 c1).trans
      (card_le_card_of_injOn (fun a => (a, b)) (fun a ha => ?_) fun x _ y _ e => ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, unital, mem_filter] at ha ⊢
      exact ⟨by rw [ha, hc]; ring, trivial⟩
    · exact congrArg Prod.fst e
  have one : ∀ b : F, 1 + (if b ∈ B then r else 0)
      ≤ ((unital (F := F) r).filter fun p => p.2 = b).card := fun b => by
    split_ifs with h
    · rw [add_comm]
      exact fib b h
    refine card_pos.2 ⟨(0, b), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩⟩
    have : b ^ (r + 1) = -1 := by
      by_contra c
      exact h (mem_filter.2 ⟨mem_univ _, c⟩)
    change (0 : F) ^ (r + 1) + b ^ (r + 1) + 1 = 0
    rw [this, zero_pow (by omega : r + 1 ≠ 0)]
    ring
  have low : r ^ 2 + B.card * r ≤ (unital (F := F) r).card := by
    have h := sum_card_fiberwise_eq_card_filter (unital (F := F) r) (univ : Finset F) Prod.snd
    simp only [mem_univ, filter_true] at h
    refine le_trans (le_of_eq ?_) ((sum_le_sum fun b _ => one b).trans_eq h)
    rw [sum_add_distrib, sum_const, card_univ, hq, sum_ite_mem, univ_inter, sum_const]
    simp
  refine le_trans (le_of_eq ?_) ((Nat.add_le_add_left (Nat.mul_le_mul_right _ Bc) _).trans low)
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have a : (s + 2) ^ 2 - (s + 2 + 1) = s ^ 2 + 3 * s + 1 := Nat.sub_eq_of_eq_add (by ring)
  rw [a]
  exact Nat.sub_eq_of_eq_add (by ring)

/-- The point `(a, b, 1)`. -/
def pnt (p : F × F) : Fin 3 → F := ![p.1, p.2, 1]

theorem pnt_ne (p : F × F) : pnt p ≠ 0 := fun h => one_ne_zero (congrFun h 2)

theorem star_ne (p : F × F) : σ ∘ pnt p ≠ 0 := fun h => by
  have := congrFun h 2
  simp [pnt] at this

theorem iso (hσ : ∀ x, σ x = x ^ r) {p : F × F} (hp : p ∈ unital (F := F) r) :
    (σ ∘ pnt p) ⬝ᵥ pnt p = 0 := by
  have h := (mem_filter.1 hp).2
  simp only [dotProduct, Fin.sum_univ_three, Function.comp, pnt, hσ]
  simpa [← pow_succ] using h

/-- Two points of the unital which are orthogonal coincide. -/
theorem orth (hr : 2 ≤ r) (hq : q = r ^ 2) (hσ : ∀ x, σ x = x ^ r) {a b : F × F}
    (ha : a ∈ unital (F := F) r) (hb : b ∈ unital (F := F) r)
    (h : (σ ∘ pnt a) ⬝ᵥ pnt b = 0) : a = b := by
  have σσ : ∀ x, σ (σ x) = x := fun x => by
    rw [hσ, hσ, ← pow_mul, ← pow_two, ← hq, FiniteField.pow_card]
  have h' : (σ ∘ pnt b) ⬝ᵥ pnt a = 0 := by
    have := congrArg σ h
    rw [map_zero] at this
    rw [← this, dotProduct_comm]
    simp only [dotProduct, map_sum, map_mul, Function.comp, σσ]
  have fin : pnt a = pnt b → a = b := fun e =>
    Prod.ext (congrFun e 0) (congrFun e 1)
  have ia := iso σ hσ ha
  have ib := iso σ hσ hb
  by_cases c : cr (pnt a) (pnt b) = 0
  · obtain ⟨t, ht⟩ := par (pnt_ne a) c
    have t1 : t = 1 := by
      have := congrFun ht 2
      simpa [pnt, eq_comm] using this
    exact fin (by rw [ht, t1, one_smul])
  have bac : ∀ x : Fin 3 → F, x ⬝ᵥ pnt a = 0 → x ⬝ᵥ pnt b = 0 →
      ∃ d : F, x = d • cr (pnt a) (pnt b) := fun x xa xb => by
    refine par c ?_
    simp only [dotProduct, Fin.sum_univ_three] at xa xb
    funext j
    fin_cases j
    · simp [cr]; linear_combination pnt b 0 * xa - pnt a 0 * xb
    · simp [cr]; linear_combination pnt b 1 * xa - pnt a 1 * xb
    · simp [cr]; linear_combination pnt b 2 * xa - pnt a 2 * xb
  obtain ⟨d, hd⟩ := bac _ ia h
  obtain ⟨d', hd'⟩ := bac _ h' ib
  have two : ∀ p : F × F, (σ ∘ pnt p) 2 = 1 := fun p => by simp [pnt]
  have k : d * cr (pnt a) (pnt b) 2 = 1 := by
    rw [← two a, hd]; rfl
  have k' : d' * cr (pnt a) (pnt b) 2 = 1 := by
    rw [← two b, hd']; rfl
  have dd : d = d' :=
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one k) (k.trans k'.symm)
  have e : σ ∘ pnt a = σ ∘ pnt b := by rw [hd, hd', dd]
  exact fin (funext fun i => σ.injective (congrFun e i))

/-- The square-zero matrix of a point of the unital. -/
noncomputable def mat (hσ : ∀ x, σ x = x ^ r) (p : unital (F := F) r) : Nil F :=
  ⟨vecMulVec (pnt p.1) (σ ∘ pnt p.1), _, _, pnt_ne p.1, star_ne σ p.1, iso σ hσ p.2, rfl⟩

theorem exists_indep (hr : 2 ≤ r) (hq : q = r ^ 2) (hσ : ∀ x, σ x = x ^ r) :
    ∃ I : Finset (Nil F), r ^ 3 - r ≤ I.card ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → x.1 * y.1 ≠ 0 := by
  have mz : ∀ a b : unital (F := F) r, (mat σ hσ a).1 * (mat σ hσ b).1 = 0 → a = b :=
    fun a b h => Subtype.ext (orth σ hr hq hσ a.2 b.2
      ((vmv_mul_eq_zero (pnt_ne a.1) (star_ne σ b.1)).1 h))
  have inj : Function.Injective (mat σ hσ) := fun a b h => mz a b (by
    rw [← h]
    exact (vmv_mul_eq_zero (pnt_ne a.1) (star_ne σ a.1)).2 (iso σ hσ a.2))
  refine ⟨univ.image (mat σ hσ), ?_, fun x hx y hy ne h => ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe]
    exact card_unital σ hr hq hσ
  obtain ⟨a, -, rfl⟩ := mem_image.1 hx
  obtain ⟨b, -, rfl⟩ := mem_image.1 hy
  exact ne (congrArg _ (mz a b h))

/-! ### The upper bound -/

theorem card_nil : Fintype.card (Nil F) = (q ^ 2 - 1) * (q ^ 2 + q + 1) := by
  rw [← card_S]
  exact Fintype.card_of_subtype _ fun M => by simp [S]

theorem colorable (hr : 2 ≤ r) (hq : q = r ^ 2) (hσ : ∀ x, σ x = x ^ r) :
    (mzdg F).Colorable
      (((q ^ 2 - 1) * (q ^ 2 + q + 1) / (r ^ 3 - r) + 1)
        * (Nat.log 2 ((q ^ 2 - 1) * (q ^ 2 + q + 1)) + 1) + (q ^ 2 + q + 1) + 1) := by
  obtain ⟨I, Ic, ind⟩ := exists_indep σ hr hq hσ
  have r0 : 0 < r ^ 3 - r := by
    have : r < r ^ 3 := lt_self_pow₀ (by omega) (by omega)
    omega
  have Ine : I.Nonempty := card_pos.1 (r0.trans_le Ic)
  obtain ⟨k, hk, T, hT⟩ : ∃ k, k = (Fintype.card (Nil F) / I.card + 1)
        * (Nat.log 2 (Fintype.card (Nil F)) + 1) ∧
      ∃ T : Fin k → (Matrix (Fin 3) (Fin 3) F)ˣ, ∀ x : Nil F, ∃ i, (T i)⁻¹ • x ∈ I :=
    ⟨_, rfl, cover_all (trans (F := F)) I Ine⟩
  choose ix hix using hT
  have : Fintype (ZdgMat3.Pt F) := Fintype.ofFinite _
  have ptc : Fintype.card (ZdgMat3.Pt F) = q ^ 2 + q + 1 := by
    rw [← Nat.card_eq_fintype_card, card_of_finrank F (Fin 3 → F) (Module.finrank_fin_fun F),
      Nat.card_eq_fintype_card]
    simp [sum_range_succ]
    ring
  have nsq : ∀ x : Matrix (Fin 3) (Fin 3) F, Sq x → R1 x := fun x ⟨u, v, hu, hv, _, e⟩ =>
    ⟨u, v, hu, hv, e⟩
  have dec : ∀ x : Matrix (Fin 3) (Fin 3) F, R1 x → ∃ u v : Fin 3 → F,
      u ≠ 0 ∧ v ≠ 0 ∧ x = vecMulVec u v := fun x h => h
  choose U V hU hV hx using dec
  let col : {x : Matrix (Fin 3) (Fin 3) F // ZdgMat3.IsVertex x} → Fin k ⊕ ZdgMat3.Pt F ⊕ Unit :=
    fun x => if s : Sq x.1 then .inl (ix ⟨x.1, s⟩)
      else if h : R1 x.1 then .inr (.inl (pt (V x.1 h))) else .inr (.inr ())
  have proper : ∀ x y, x.1 ≠ y.1 → x.1 * y.1 = 0 → col x ≠ col y := by
    intro x y ne m e
    have cs : ∀ z, Sq z.1 → ∀ w, col z = col w → ∃ sw : Sq w.1, ∀ sz : Sq z.1,
        ix ⟨z.1, sz⟩ = ix ⟨w.1, sw⟩ := fun z sz w h => by
      by_cases sw : Sq w.1
      · refine ⟨sw, fun _ => ?_⟩
        simpa only [col, dif_pos sz, dif_pos sw, Sum.inl.injEq] using h
      simp only [col, dif_pos sz, dif_neg sw] at h
      split_ifs at h
    by_cases sx : Sq x.1
    · obtain ⟨sy, k⟩ := cs x sx y e
      set g := T (ix ⟨x.1, sx⟩) with hg
      have a := hix ⟨x.1, sx⟩
      have b := hix ⟨y.1, sy⟩
      rw [← k sx, ← hg] at b
      refine ind _ a _ b (fun c => ne (by
        have h : (⟨x.1, sx⟩ : Nil F) = ⟨y.1, sy⟩ := MulAction.injective g⁻¹ c
        exact congrArg (fun z : Nil F => z.1) h)) ?_
      rw [smul_val, smul_val, inv_inv]
      calc g⁻¹.val * x.1 * g.val * (g⁻¹.val * y.1 * g.val)
          = g⁻¹.val * x.1 * (g.val * g⁻¹.val) * y.1 * g.val := by simp only [mul_assoc]
        _ = g⁻¹.val * (x.1 * y.1) * g.val := by rw [Units.mul_inv, mul_one]; simp only [mul_assoc]
        _ = 0 := by rw [m, mul_zero, zero_mul]
    have sy : ¬Sq y.1 := fun sy => sx (cs y sy x e.symm).1
    simp only [col, dif_neg sx, dif_neg sy] at e
    by_cases rx : R1 x.1 <;> by_cases ry : R1 y.1
    · rw [dif_pos rx, dif_pos ry] at e
      simp only [Sum.inr.injEq, Sum.inl.injEq] at e
      obtain ⟨c, hc⟩ := pt_eq (hV _ rx) (hV _ ry) e
      have ex := hx x.1 rx
      have ey := hx y.1 ry
      have z : V x.1 rx ⬝ᵥ U y.1 ry = 0 := by
        have m' := m
        rw [ex, ey] at m'
        exact (vmv_mul_eq_zero (hU _ rx) (hV _ ry)).1 m'
      rw [← hc, smul_dotProduct, smul_eq_mul, mul_eq_zero] at z
      rcases z with c0 | z
      · exact hV _ rx (by rw [← hc, c0, zero_smul])
      exact sy ⟨_, _, hU _ ry, hV _ ry, z, ey⟩
    · rw [dif_pos rx, dif_neg ry] at e
      simp at e
    · rw [dif_neg rx, dif_pos ry] at e
      simp at e
    · exact no22 x.2.1 y.2.1 rx ry m
  have valid : ∀ x y, (mzdg F).Adj x y → col x ≠ col y := by
    rintro x y ⟨ne, h | h⟩
    · exact proper x y (fun c => ne (Subtype.ext c)) h
    · exact (proper y x (fun c => ne (Subtype.ext c.symm)) h).symm
  have := (SimpleGraph.Coloring.mk col fun {x y} a => valid x y a).colorable
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, ptc, Fintype.card_unit] at this
  refine this.mono ?_
  rw [← add_assoc]
  refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
  rw [hk, card_nil]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_left Ic r0) _)

/-- The upper bound for every finite field of square order. -/
theorem colorable_of_card_sq (hr : 2 ≤ r) (hq : q = r ^ 2) :
    (mzdg F).Colorable
      (((q ^ 2 - 1) * (q ^ 2 + q + 1) / (r ^ 3 - r) + 1)
        * (Nat.log 2 ((q ^ 2 - 1) * (q ^ 2 + q + 1)) + 1) + (q ^ 2 + q + 1) + 1) := by
  obtain ⟨p, cp⟩ := CharP.exists F
  obtain ⟨n, hp, hn⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, -, rk⟩ := (Nat.dvd_prime_pow hp).1
    (show r ∣ p ^ (n : ℕ) by rw [← hn, hq]; exact dvd_pow_self _ two_ne_zero)
  have : ExpChar F p := ExpChar.prime hp
  exact colorable (iterateFrobenius F p k) hr hq fun x => by rw [iterateFrobenius_def, rk]

end ZdgM3Up
