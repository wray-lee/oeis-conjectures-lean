import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The algebra of insertions and motions

`N` inserts a letter with constant density, `I ξ` a letter with frequency `ξ`, and `M ξ` is the total
motion with frequency `ξ`. A functional that vanishes on all words of elements also vanishes on all
words of insertions (`vanish_words`).
-/

open Finset Module

namespace LehmerLim

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The relations between insertions and motions. -/
structure Ops (N : End ℂ V) (I M : ℤ → End ℂ V) : Prop where
  zero : I 0 = N
  comm : ∀ ξ : ℤ, ξ ≠ 0 → ∀ η : ℤ, M ξ * I η - I η * M ξ =
    (ξ : ℂ)⁻¹ • (((η + ξ : ℤ) : ℂ) • I (η + ξ) - (η : ℂ) • I η)

/-- The commutator with `N`. -/
noncomputable def adN (N : End ℂ V) : End ℂ (End ℂ V) := LinearMap.mulLeft ℂ N - LinearMap.mulRight ℂ N

lemma adN_apply (N X : End ℂ V) : adN N X = N * X - X * N := rfl

/-- The iterated commutators of `N` with an insertion. -/
noncomputable def cI (N : End ℂ V) (I : ℤ → End ℂ V) (i : ℕ) (ξ : ℤ) : End ℂ V := (adN N ^ i) (I ξ)

variable {N : End ℂ V} {I M : ℤ → End ℂ V}

lemma cI_zero (ξ : ℤ) : cI N I 0 ξ = I ξ := by simp [cI]

lemma cI_succ (i : ℕ) (ξ : ℤ) : cI N I (i + 1) ξ = N * cI N I i ξ - cI N I i ξ * N := by
  rw [cI, pow_succ', Module.End.mul_apply, adN_apply]; rfl

namespace Ops

variable (h : Ops N I M)
include h

lemma comm_N {ξ : ℤ} (hξ : ξ ≠ 0) : M ξ * N - N * M ξ = I ξ := by
  have h1 := h.comm ξ hξ 0
  have hx : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  rw [h.zero, zero_add, Int.cast_zero, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hx,
    one_smul] at h1
  exact h1

/-- The coefficient of `y⁻¹` for two low elements. -/
lemma second_order {l m : ℤ} (hl : l ≠ 0) (hm : m ≠ 0) (s r : ℂ) :
    (s - 1) • (N * M l * M m) + (r - s) • (M l * N * M m) - r • (M l * M m * N) +
      s • (I l * M m) + r • (M l * I m) = -(N * M l * M m) := by
  have h1 : M l * N = N * M l + I l := by rw [← h.comm_N hl]; abel
  have h2 : M m * N = N * M m + I m := by rw [← h.comm_N hm]; abel
  rw [mul_assoc (M l) (M m) N, h2, mul_add, ← mul_assoc (M l) N (M m), h1, add_mul]
  module

end Ops

/-! ### Words of iterated commutators -/

/-- The span of single commutators of degree `i`. -/
def W1 (N : End ℂ V) (I : ℤ → End ℂ V) (i : ℕ) : Submodule ℂ (End ℂ V) :=
  Submodule.span ℂ {x | ∃ η : ℤ, η ≠ 0 ∧ x = cI N I i η}

/-- The span of products of two commutators of total degree `e - 1`. -/
def W2 (N : End ℂ V) (I : ℤ → End ℂ V) (e : ℕ) : Submodule ℂ (End ℂ V) :=
  Submodule.span ℂ {x | ∃ (a b : ℕ) (ξ η : ℤ), ξ ≠ 0 ∧ η ≠ 0 ∧ a + b + 1 = e ∧
    x = cI N I a ξ * cI N I b η}

lemma adN_W1 {i : ℕ} {x : End ℂ V} (hx : x ∈ W1 N I i) : adN N x ∈ W1 N I (i + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨η, hη, rfl⟩ := hx
    exact Submodule.subset_span ⟨η, hη, by rw [adN_apply, cI_succ]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

lemma adN_W2 {i : ℕ} {x : End ℂ V} (hx : x ∈ W2 N I i) : adN N x ∈ W2 N I (i + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, ξ, η, hξ, hη, hab, rfl⟩ := hx
    have : adN N (cI N I a ξ * cI N I b η) =
        cI N I (a + 1) ξ * cI N I b η + cI N I a ξ * cI N I (b + 1) η := by
      rw [adN_apply, cI_succ, cI_succ]; noncomm_ring
    rw [this]
    exact add_mem (Submodule.subset_span ⟨a + 1, b, ξ, η, hξ, hη, by omega, rfl⟩)
      (Submodule.subset_span ⟨a, b + 1, ξ, η, hξ, hη, by omega, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- The commutator of a motion with an iterated commutator. -/
lemma Ops.br (h : Ops N I M) {ξ η : ℤ} (hξ : ξ ≠ 0) (hη : η ≠ 0) (i : ℕ) :
    M ξ * cI N I i η - cI N I i η * M ξ ∈ W1 N I i ⊔ W2 N I i := by
  induction i with
  | zero =>
    refine Submodule.mem_sup_left ?_
    rw [cI_zero, h.comm ξ hξ η]
    refine Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨η, hη, (cI_zero η).symm⟩)))
    by_cases h0 : η + ξ = 0
    · rw [h0, Int.cast_zero, zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨η + ξ, h0, (cI_zero _).symm⟩)
  | succ i ih =>
    have h1 : M ξ * N = N * M ξ + I ξ := by rw [← h.comm_N hξ]; abel
    have h2 : M ξ * cI N I (i + 1) η - cI N I (i + 1) η * M ξ =
        adN N (M ξ * cI N I i η - cI N I i η * M ξ) +
          (cI N I 0 ξ * cI N I i η - cI N I i η * cI N I 0 ξ) := by
      have e1 : M ξ * (N * cI N I i η) = N * (M ξ * cI N I i η) + I ξ * cI N I i η := by
        rw [← mul_assoc, h1, add_mul, mul_assoc]
      have e2 : cI N I i η * N * M ξ = cI N I i η * (M ξ * N) - cI N I i η * I ξ := by
        rw [h1, mul_add, mul_assoc]; abel
      rw [adN_apply, cI_succ, cI_zero, mul_sub, sub_mul, e1, e2]
      noncomm_ring
    rw [h2]
    refine add_mem ?_ (Submodule.mem_sup_right (sub_mem
      (Submodule.subset_span ⟨0, i, ξ, η, hξ, hη, by omega, rfl⟩)
      (Submodule.subset_span ⟨i, 0, η, ξ, hη, hξ, by omega, rfl⟩)))
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ih
    rw [← hab, map_add]
    exact add_mem (Submodule.mem_sup_left (adN_W1 ha)) (Submodule.mem_sup_right (adN_W2 hb))

/-- A word of commutators applied to `w`. -/
noncomputable def cAct (N : End ℂ V) (I : ℤ → End ℂ V) (w : V) : List (ℕ × ℤ) → V
  | [] => w
  | q :: l => cI N I q.1 q.2 (cAct N I w l)

/-- The total degree of a word. -/
def cDeg : List (ℕ × ℤ) → ℕ
  | [] => 0
  | q :: l => q.1 + cDeg l

/-- The span of the words of length `j` and degree `d`, with `e = d + a`. -/
def Wd (N : End ℂ V) (I : ℤ → End ℂ V) (w : V) (j a e : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {v | ∃ l : List (ℕ × ℤ), (∀ q ∈ l, q.2 ≠ 0) ∧ l.length = j ∧ cDeg l + a = e ∧
    v = cAct N I w l}

lemma cI_Wd {w : V} {j a e i : ℕ} {η : ℤ} (hη : η ≠ 0) {v : V} (hv : v ∈ Wd N I w j a e) :
    cI N I i η v ∈ Wd N I w (j + 1) a (i + e) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, h1, h2, h3, rfl⟩ := hv
    refine Submodule.subset_span ⟨(i, η) :: l, ?_, by simp [h2], ?_, rfl⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hη
      · exact h1 q hq
    · simp only [cDeg]; omega
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

lemma W1_apply {w : V} {j a e i : ℕ} {x : End ℂ V} (hx : x ∈ W1 N I i) {v : V}
    (hv : v ∈ Wd N I w j a e) : x v ∈ Wd N I w (j + 1) a (i + e) := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨η, hη, rfl⟩ := hx; exact cI_Wd hη hv
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

lemma Wd_shift {w : V} {j e : ℕ} : Wd N I w j 0 e = Wd N I w j 1 (e + 1) := by
  unfold Wd
  congr 1
  ext v
  constructor <;> rintro ⟨l, h1, h2, h3, h4⟩ <;> exact ⟨l, h1, h2, by omega, h4⟩

lemma W2_apply {w : V} {j e i : ℕ} {x : End ℂ V} (hx : x ∈ W2 N I i) {v : V}
    (hv : v ∈ Wd N I w j 0 e) : x v ∈ Wd N I w (j + 1 + 1) 1 (i + e) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, ξ, η, hξ, hη, hab, rfl⟩ := hx
    have h1 := cI_Wd (N := N) (I := I) (i := a) hξ (cI_Wd (i := b) hη (Wd_shift (N := N) ▸ hv))
    rwa [show a + (b + (e + 1)) = i + e by omega] at h1
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

/-- A motion maps a word to words of the same type and longer words of smaller degree. -/
lemma Ops.motion_word (h : Ops N I M) {w : V} (hw : ∀ ξ : ℤ, ξ ≠ 0 → M ξ w = 0) {ξ : ℤ} (hξ : ξ ≠ 0) :
    ∀ l : List (ℕ × ℤ), (∀ q ∈ l, q.2 ≠ 0) →
      M ξ (cAct N I w l) ∈ Wd N I w l.length 0 (cDeg l) ⊔ Wd N I w (l.length + 1) 1 (cDeg l)
  | [], _ => by rw [cAct, hw ξ hξ]; exact zero_mem _
  | q :: l, hl => by
    have hq : q.2 ≠ 0 := hl q List.mem_cons_self
    have hl' : ∀ p ∈ l, p.2 ≠ 0 := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have hv : cAct N I w l ∈ Wd N I w l.length 0 (cDeg l) :=
      Submodule.subset_span ⟨l, hl', rfl, rfl, rfl⟩
    have h1 : M ξ (cAct N I w (q :: l)) = cI N I q.1 q.2 (M ξ (cAct N I w l)) +
        (M ξ * cI N I q.1 q.2 - cI N I q.1 q.2 * M ξ) (cAct N I w l) := by
      simp only [cAct, LinearMap.sub_apply, Module.End.mul_apply]; abel
    rw [h1, List.length_cons, cDeg]
    refine add_mem ?_ ?_
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (Ops.motion_word h hw hξ l hl')
      rw [← hab, map_add]
      exact add_mem (Submodule.mem_sup_left (cI_Wd hq ha)) (Submodule.mem_sup_right (cI_Wd hq hb))
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h.br hξ hq q.1)
      rw [← hab, LinearMap.add_apply]
      exact add_mem (Submodule.mem_sup_left (W1_apply ha hv)) (Submodule.mem_sup_right (W2_apply hb hv))

/-- A subspace with the given closure properties contains all words. -/
theorem Ops.words_mem (h : Ops N I M) {w : V} (hw : ∀ ξ : ℤ, ξ ≠ 0 → M ξ w = 0) (S : Submodule ℂ V)
    (h0 : w ∈ S) (h1 : ∀ v ∈ S, ∀ ξ : ℤ, ξ ≠ 0 → I ξ v + M ξ v ∈ S)
    (h2 : ∀ v ∈ S, ∀ (i : ℕ) (ξ : ℤ), ξ ≠ 0 → cI N I (i + 1) ξ v ∈ S) :
    ∀ l : List (ℕ × ℤ), (∀ q ∈ l, q.2 ≠ 0) → cAct N I w l ∈ S := by
  suffices H : ∀ j d : ℕ, ∀ l : List (ℕ × ℤ), (∀ q ∈ l, q.2 ≠ 0) → l.length = j → cDeg l = d →
      cAct N I w l ∈ S from fun l hl => H _ _ l hl rfl rfl
  intro j
  induction j with
  | zero =>
    intro d l _ h3 _
    rw [List.length_eq_zero_iff.mp h3]; exact h0
  | succ j ihj =>
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro l hl hj hd
      match l, hl, hj, hd with
      | q :: l, hl, hj, hd =>
        have hq : q.2 ≠ 0 := hl q List.mem_cons_self
        have hl' : ∀ p ∈ l, p.2 ≠ 0 := fun p hp => hl p (List.mem_cons_of_mem _ hp)
        have hj' : l.length = j := by simpa using hj
        have hv : cAct N I w l ∈ S := ihj _ l hl' hj' rfl
        obtain ⟨i, ξ⟩ := q
        cases i with
        | succ i => exact h2 _ hv i ξ hq
        | zero =>
          have hd' : cDeg l = d := by simpa [cDeg] using hd
          have h3 : M ξ (cAct N I w l) ∈ S := by
            refine (sup_le ?_ ?_ : Wd N I w l.length 0 (cDeg l) ⊔ Wd N I w (l.length + 1) 1 (cDeg l) ≤ S)
              (h.motion_word hw hq l hl')
            · refine Submodule.span_le.mpr ?_
              rintro v ⟨l', h4, h5, _, rfl⟩
              exact ihj _ l' h4 (h5.trans hj') rfl
            · refine Submodule.span_le.mpr ?_
              rintro v ⟨l', h4, h5, h6, rfl⟩
              exact ihd (cDeg l') (by omega) l' h4 (by omega) rfl
          have h4 : cAct N I w ((0, ξ) :: l) =
              (I ξ (cAct N I w l) + M ξ (cAct N I w l)) - M ξ (cAct N I w l) := by
            simp only [cAct, cI_zero]; abel
          rw [h4]
          exact sub_mem (h1 _ hv ξ hq) h3

/-! ### Exponentials -/

variable [Module ℚ V]

/-- The exponential of `z N`. -/
noncomputable def ex (N : End ℂ V) (z : ℂ) : End ℂ V := IsNilpotent.exp (z • N)

lemma ex_eq_sum {K : ℕ} (hN : N ^ K = 0) (z : ℂ) :
    ex N z = ∑ i ∈ range K, (z ^ i / (i.factorial : ℂ)) • N ^ i := by
  rw [ex, IsNilpotent.exp_eq_sum (k := K) (by rw [smul_pow, hN, smul_zero])]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_pow, ← Rat.cast_smul_eq_qsmul ℂ, smul_smul]
  congr 1
  push_cast
  ring

lemma ex_zero : ex N 0 = 1 := by rw [ex, zero_smul, IsNilpotent.exp_zero]

lemma ex_add (hN : IsNilpotent N) (a b : ℂ) : ex N (a + b) = ex N a * ex N b := by
  rw [ex, add_smul]
  exact IsNilpotent.exp_add_of_commute ((Commute.refl N).smul_left a |>.smul_right b)
    (hN.smul a) (hN.smul b)

lemma adN_nilpotent (hN : IsNilpotent N) : IsNilpotent (adN N) := by
  obtain ⟨K, hK⟩ := hN
  refine Commute.isNilpotent_sub (LinearMap.commute_mulLeft_right N N) ⟨K, ?_⟩ ⟨K, ?_⟩
  · rw [LinearMap.pow_mulLeft, hK, LinearMap.mulLeft_zero_eq_zero]
  · rw [LinearMap.pow_mulRight, hK, LinearMap.mulRight_zero_eq_zero]

/-- Moving an operator through an exponential. -/
lemma ex_conj (hN : IsNilpotent N) {m : ℕ} (hm : adN N ^ m = 0) (z : ℂ) (X : End ℂ V) :
    ex N z * X = (∑ i ∈ range m, (z ^ i / (i.factorial : ℂ)) • (adN N ^ i) X) * ex N z := by
  obtain ⟨K, hK⟩ := hN
  have hzK : (z • N) ^ K = 0 := by rw [smul_pow, hK, smul_zero]
  have hL : LinearMap.mulLeft ℂ (z • N) ^ K = 0 := by
    rw [LinearMap.pow_mulLeft, hzK, LinearMap.mulLeft_zero_eq_zero]
  have hR : LinearMap.mulRight ℂ (z • N) ^ K = 0 := by
    rw [LinearMap.pow_mulRight, hzK, LinearMap.mulRight_zero_eq_zero]
  have hD : (z • adN N) ^ m = 0 := by rw [smul_pow, hm, smul_zero]
  have hsum : LinearMap.mulLeft ℂ (z • N) = LinearMap.mulRight ℂ (z • N) + z • adN N := by
    ext X : 1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, adN_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hcom : Commute (LinearMap.mulRight ℂ (z • N)) (z • adN N) := by
    have h1 : z • adN N = LinearMap.mulLeft ℂ (z • N) - LinearMap.mulRight ℂ (z • N) := by
      rw [hsum]; abel
    rw [h1]
    exact (LinearMap.commute_mulLeft_right _ _).symm.sub_right (Commute.refl _)
  have key := congrArg (fun T : End ℂ (End ℂ V) => T X)
    (hsum ▸ IsNilpotent.exp_add_of_commute hcom ⟨K, hR⟩ ⟨m, hD⟩ :
      IsNilpotent.exp (LinearMap.mulLeft ℂ (z • N)) = _)
  simp only [Module.End.mul_apply] at key
  have e1 : IsNilpotent.exp (LinearMap.mulLeft ℂ (z • N)) X = ex N z * X := by
    rw [IsNilpotent.exp_eq_sum hL, ex, IsNilpotent.exp_eq_sum hzK, sum_mul, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, smul_mul_assoc]
  have e2 : ∀ Y, IsNilpotent.exp (LinearMap.mulRight ℂ (z • N)) Y = Y * ex N z := by
    intro Y
    rw [IsNilpotent.exp_eq_sum hR, ex, IsNilpotent.exp_eq_sum hzK, mul_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, LinearMap.pow_mulRight, LinearMap.mulRight_apply, mul_smul_comm]
  have e3 : IsNilpotent.exp (z • adN N) X =
      ∑ i ∈ range m, (z ^ i / (i.factorial : ℂ)) • (adN N ^ i) X := by
    rw [IsNilpotent.exp_eq_sum hD, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, smul_pow, LinearMap.smul_apply, ← Rat.cast_smul_eq_qsmul ℂ, smul_smul]
    congr 1
    push_cast
    ring
  rw [e1, e2, e3] at key
  exact key

/-- The coefficients in `elem_conj`. -/
noncomputable def aC (i : ℕ) : ℂ := ((i.factorial : ℂ))⁻¹ - (((i + 1).factorial : ℂ))⁻¹

lemma aC_zero : aC 0 = 0 := by simp [aC]

lemma aC_ne {i : ℕ} (hi : i ≠ 0) : aC i ≠ 0 := by
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast i.succ_ne_zero
  have h3 : aC i = (i : ℂ) / ((i + 1) * i.factorial) := by
    rw [aC, Nat.factorial_succ]; push_cast; field_simp; ring
  rw [h3]
  exact div_ne_zero (by exact_mod_cast hi) (mul_ne_zero h2 h1)

/-- An element, moved through an exponential. -/
theorem Ops.elem_conj (h : Ops N I M) (hN : IsNilpotent N) {m : ℕ} (hm : adN N ^ m = 0) {ξ : ℤ}
    (hξ : ξ ≠ 0) (z : ℂ) : ex N z * (z • I ξ + M ξ) =
      (M ξ + ∑ i ∈ range m, (z ^ (i + 1) * aC i) • cI N I i ξ) * ex N z := by
  have hM : ∀ i, (adN N ^ (i + 1)) (M ξ) = -cI N I i ξ := by
    intro i
    rw [pow_succ, Module.End.mul_apply, adN_apply, cI, ← map_neg, ← h.comm_N hξ]
    congr 1; abel
  have hm1 : adN N ^ (m + 1) = 0 := by rw [pow_succ, hm, zero_mul]
  rw [mul_add, ex_conj hN hm z (z • I ξ), ex_conj hN hm1 z (M ξ), ← add_mul, sum_range_succ']
  congr 1
  simp only [hM, pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  rw [add_comm (∑ i ∈ range m, _) (M ξ), add_left_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_neg, smul_smul, ← cI, ← sub_eq_add_neg, ← sub_smul]
  congr 1
  rw [aC]
  ring

/-- Vanishing for a range of positions of the lowest element. -/
theorem Ops.lowest (h : Ops N I M) (hN : IsNilpotent N) {ξ : ℤ} (hξ : ξ ≠ 0) (φ : V →ₗ[ℂ] ℂ) (v : V)
    (z₀ : ℂ) {s : Set ℂ} (hs : s.Infinite)
    (H : ∀ z ∈ s, φ (ex N z ((z • I ξ + M ξ) (ex N (z₀ - z) v))) = 0) :
    φ (M ξ (ex N z₀ v)) = 0 ∧ ∀ i, φ (cI N I (i + 1) ξ (ex N z₀ v)) = 0 := by
  obtain ⟨m, hm⟩ := adN_nilpotent hN
  let P : Polynomial ℂ := Polynomial.C (φ (M ξ (ex N z₀ v))) +
    ∑ i ∈ range m, Polynomial.monomial (i + 1) (aC i * φ (cI N I i ξ (ex N z₀ v)))
  have hP : ∀ z ∈ s, P.eval z = 0 := by
    intro z hz
    have h1 := H z hz
    have h2 : ex N z ((z • I ξ + M ξ) (ex N (z₀ - z) v)) =
        (ex N z * (z • I ξ + M ξ)) (ex N (z₀ - z) v) := rfl
    have h3 : ex N z (ex N (z₀ - z) v) = ex N z₀ v := by
      rw [← Module.End.mul_apply, ← ex_add hN]; congr 2; ring
    rw [h2, h.elem_conj hN hm hξ, Module.End.mul_apply, h3, LinearMap.add_apply, map_add,
      LinearMap.sum_apply, map_sum] at h1
    simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial]
    rw [← h1]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul]
    ring
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hs.mono fun z hz => hP z hz)
  have hc : ∀ j, P.coeff j = 0 := fun j => by rw [hP0, Polynomial.coeff_zero]
  refine ⟨?_, fun i => ?_⟩
  · have := hc 0
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] using this
  · by_cases hi : i + 1 < m
    · have h1 := hc (i + 1 + 1)
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial, Finsupp.single_apply, zero_add] at h1
      rw [sum_eq_single_of_mem (i + 1) (mem_range.mpr hi) fun j _ hj => if_neg (by omega),
        if_pos rfl] at h1
      exact (mul_eq_zero.mp h1).resolve_left (aC_ne (Nat.succ_ne_zero i))
    · rw [cI, pow_eq_zero_of_le (not_lt.mp hi) hm]; simp

/-- The operators that are allowed in front of the functional. -/
def IsGen (N : End ℂ V) (I M : ℤ → End ℂ V) (g : End ℂ V) : Prop :=
  (∃ ξ : ℤ, ξ ≠ 0 ∧ g = M ξ) ∨ ∃ (i : ℕ) (ξ : ℤ), ξ ≠ 0 ∧ g = cI N I (i + 1) ξ

/-- If a functional vanishes on all words in the generators, applied to `exp N w`, then it vanishes
on `exp N` of all words of insertions. -/
theorem Ops.vanish_words (h : Ops N I M) (hN : IsNilpotent N) {w : V}
    (hw : ∀ ξ : ℤ, ξ ≠ 0 → M ξ w = 0) (φ : V →ₗ[ℂ] ℂ)
    (H : ∀ L : List (End ℂ V), (∀ g ∈ L, IsGen N I M g) → φ (L.prod (ex N 1 w)) = 0)
    (l : List (ℕ × ℤ)) (hl : ∀ q ∈ l, q.2 ≠ 0) : φ (ex N 1 (cAct N I w l)) = 0 := by
  obtain ⟨m, hm⟩ := adN_nilpotent hN
  let S : Submodule ℂ V :=
    { carrier := {v | ∀ L : List (End ℂ V), (∀ g ∈ L, IsGen N I M g) → φ (L.prod (ex N 1 v)) = 0}
      zero_mem' := fun L _ => by simp
      add_mem' := fun {a b} ha hb L hL => by rw [map_add, map_add, map_add, ha L hL, hb L hL, add_zero]
      smul_mem' := fun a v hv L hL => by rw [map_smul, map_smul, map_smul, hv L hL, smul_zero] }
  have hgen : ∀ v ∈ S, ∀ g, IsGen N I M g → ∀ L : List (End ℂ V), (∀ g ∈ L, IsGen N I M g) →
      φ (L.prod (g (ex N 1 v))) = 0 := by
    intro v hv g hg L hL
    have h1 := hv (L ++ [g]) fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hL x hx
      · rw [List.mem_singleton.mp hx]; exact hg
    rwa [List.prod_append, List.prod_singleton, Module.End.mul_apply] at h1
  have hmem := h.words_mem hw S H (fun v hv ξ hξ L hL => ?_) (fun v hv i ξ hξ L hL => ?_) l hl
  · simpa using hmem [] (by simp)
  · have h1 : I ξ v + M ξ v = ((1 : ℂ) • I ξ + M ξ) v := by rw [one_smul]; rfl
    rw [h1, ← Module.End.mul_apply (ex N 1), h.elem_conj hN hm hξ, Module.End.mul_apply,
      LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, map_add, map_sum,
      hgen v hv _ (Or.inl ⟨ξ, hξ, rfl⟩) L hL, zero_add]
    refine sum_eq_zero fun i _ => ?_
    rw [LinearMap.smul_apply, map_smul, map_smul]
    cases i with
    | zero => rw [aC_zero, mul_zero, zero_smul]
    | succ i => rw [hgen v hv _ (Or.inr ⟨i, ξ, hξ, rfl⟩) L hL, smul_zero]
  · rw [← Module.End.mul_apply (ex N 1), ex_conj hN hm 1, Module.End.mul_apply, LinearMap.sum_apply,
      map_sum, map_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [LinearMap.smul_apply, map_smul, map_smul]
    have h2 : (adN N ^ j) (cI N I (i + 1) ξ) = cI N I (j + i + 1) ξ := by
      rw [cI, cI, ← Module.End.mul_apply, ← pow_add, add_assoc]
    rw [h2, hgen v hv _ (Or.inr ⟨j + i, ξ, hξ, rfl⟩) L hL, smul_zero]

end LehmerLim
