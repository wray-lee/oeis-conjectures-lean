import Proofs.LehmerPin_Zero
import Mathlib.Order.Interval.Set.Infinite

/-!
# Removing the elements

A functional that vanishes on the states of all lists of elements vanishes on all words of
insertions (`free_words`).
-/

open Finset Module

namespace LehmerLim

/-- Decreasing rational positions in `(0, 1)` with nonzero frequencies. -/
def AdmE (E : List (ℤ × ℚ)) : Prop :=
  (∀ p ∈ E, p.1 ≠ 0) ∧ (E.Pairwise fun p q => q.2 < p.2) ∧ ∀ p ∈ E, 0 < p.2 ∧ p.2 < 1

/-- The state after the elements `E`, at the position `0`. -/
noncomputable def stE (k : ℕ) (w : Wv) (E : List (ℤ × ℚ)) : Wv :=
  wRun k 0 1 (E.map fun p => (p.1, (p.2 : ℝ))) w

lemma exists_low (E : List (ℤ × ℚ)) (h : ∀ p ∈ E, 0 < p.2) :
    ∃ m : ℚ, 0 < m ∧ m < 1 ∧ ∀ p ∈ E, m ≤ p.2 := by
  induction E with
  | nil => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  | cons q E ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    refine ⟨min m q.2, lt_min h1 (h q List.mem_cons_self), (min_le_left _ _).trans_lt h2, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h3 p hp)

lemma stE_append (k : ℕ) (w : Wv) (E : List (ℤ × ℚ)) (ξ : ℤ) {z : ℚ} (hz : z ≠ 0) :
    ex (insW k 0) (z : ℂ) (((z : ℂ) • insW k ξ + motW ξ) (ex (insW k 0) (0 - (z : ℂ)) (stE k w E))) =
      (z : ℂ) • stE k w (E ++ [(ξ, z)]) := by
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  have e : ∀ v : Wv, ((z : ℂ) • insW k ξ + motW ξ) v =
      (z : ℂ) • (insW k ξ + (((z : ℝ) : ℂ))⁻¹ • motW ξ) v := by
    intro v
    have h1 : (z : ℂ) * (((z : ℝ) : ℂ))⁻¹ = 1 := by
      rw [Complex.ofReal_ratCast, mul_inv_cancel₀ hz']
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul, h1, one_smul]
  have c1 : (((z : ℝ) - 0 : ℝ) : ℂ) = (z : ℂ) := by push_cast; ring
  have c2 : ((0 - (z : ℝ) : ℝ) : ℂ) = 0 - (z : ℂ) := by push_cast; ring
  have h2 : ∀ v : Wv, wRun k 0 0 [(ξ, (z : ℝ))] v = ex (insW k 0) (((z : ℝ) - 0 : ℝ) : ℂ)
      ((insW k ξ + (((z : ℝ) : ℂ))⁻¹ • motW ξ) (ex (insW k 0) ((0 - (z : ℝ) : ℝ) : ℂ) v)) :=
    fun v => by rw [wRun, wRun]
  have h3 : stE k w (E ++ [(ξ, z)]) = wRun k 0 0 [(ξ, (z : ℝ))] (stE k w E) := by
    unfold stE; rw [List.map_append, wRun_append]; rfl
  rw [e, map_smul, h3, h2, c1, c2]

/-- A generator can be put in front of the functional. -/
lemma gen_step {k : ℕ} {w : Wv} {φ : Wv →ₗ[ℂ] ℂ} (H : ∀ E, AdmE E → φ (stE k w E) = 0)
    {g : End ℂ Wv} (hg : IsGen (insW k 0) (insW k) motW g) (E : List (ℤ × ℚ)) (hE : AdmE E) :
    φ (g (stE k w E)) = 0 := by
  obtain ⟨m, hm0, hm1, hmE⟩ := exists_low E fun p hp => (hE.2.2 p hp).1
  have key : ∀ ξ : ℤ, ξ ≠ 0 → φ (motW ξ (stE k w E)) = 0 ∧
      ∀ i, φ (cI (insW k 0) (insW k) (i + 1) ξ (stE k w E)) = 0 := by
    intro ξ hξ
    have h := (ops_W k).lowest ⟨_, insW_nilpotent k⟩ hξ φ (stE k w E) 0
      (s := (fun q : ℚ => (q : ℂ)) '' Set.Ioo 0 m)
      ((Set.Ioo_infinite hm0).image (Rat.cast_injective.injOn)) ?_
    · rwa [ex_zero] at h
    · rintro _ ⟨z, ⟨hz0, hzm⟩, rfl⟩
      simp only
      rw [stE_append k w E ξ hz0.ne', map_smul, H, smul_zero]
      refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨hE.2.1, List.pairwise_singleton _ _, ?_⟩,
        fun p hp => ?_⟩
      · rcases List.mem_append.mp hp with hp | hp
        · exact hE.1 p hp
        · rw [List.mem_singleton.mp hp]; exact hξ
      · intro p hp q hq
        rw [List.mem_singleton.mp hq]; exact hzm.trans_le (hmE p hp)
      · rcases List.mem_append.mp hp with hp | hp
        · exact hE.2.2 p hp
        · rw [List.mem_singleton.mp hp]; exact ⟨hz0, hzm.trans hm1⟩
  rcases hg with ⟨ξ, hξ, rfl⟩ | ⟨i, ξ, hξ, rfl⟩
  · exact (key ξ hξ).1
  · exact (key ξ hξ).2 i

lemma gen_list {k : ℕ} {w : Wv} : ∀ (L : List (End ℂ Wv)) (φ : Wv →ₗ[ℂ] ℂ),
    (∀ E, AdmE E → φ (stE k w E) = 0) → (∀ g ∈ L, IsGen (insW k 0) (insW k) motW g) →
      ∀ E, AdmE E → φ (L.prod (stE k w E)) = 0
  | [], φ, H, _, E, hE => by simpa using H E hE
  | g :: L, φ, H, hL, E, hE => by
    rw [List.prod_cons]
    exact gen_list L (φ ∘ₗ g) (fun E hE => gen_step H (hL g List.mem_cons_self) E hE)
      (fun x hx => hL x (List.mem_cons_of_mem _ hx)) E hE

/-- Vanishing on all words of commutators. -/
theorem free_cAct {k : ℕ} {w : Wv} (hw : ∀ ξ : ℤ, ξ ≠ 0 → motW ξ w = 0) {φ : Wv →ₗ[ℂ] ℂ}
    (H : ∀ E, AdmE E → φ (stE k w E) = 0) (l : List (ℕ × ℤ)) (hl : ∀ q ∈ l, q.2 ≠ 0) :
    φ (ex (insW k 0) 1 (cAct (insW k 0) (insW k) w l)) = 0 := by
  refine (ops_W k).vanish_words ⟨_, insW_nilpotent k⟩ hw φ (fun L hL => ?_) l hl
  have h := gen_list L φ H hL [] ⟨by simp, List.Pairwise.nil, by simp⟩
  simpa [stE, wRun] using h

/-! ### Lengths -/

/-- Only sequences of length `m` have nonzero values. -/
def Hom (m : ℤ) (v : Wv) : Prop := ∀ (j : ℕ) (a : Fin j → ℤ), (j : ℤ) ≠ m → v j a = 0

lemma Hom.insW {m : ℤ} {v : Wv} (h : Hom m v) (k : ℕ) (η : ℤ) :
    Hom (m - 1) (LehmerLim.insW k η v) := by
  intro j a hj
  rw [insW_apply]
  split_ifs
  · exact h _ _ (by push_cast; omega)
  · rfl

lemma Hom.sub {m : ℤ} {v v' : Wv} (h : Hom m v) (h' : Hom m v') : Hom m (v - v') := by
  intro j a hj
  rw [Pi.sub_apply, Pi.sub_apply, h j a hj, h' j a hj, sub_zero]

lemma Hom.pow {m : ℤ} {v : Wv} (h : Hom m v) (k r : ℕ) :
    Hom (m - r) ((LehmerLim.insW k 0 ^ r : End ℂ Wv) v) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, ← sub_sub]
    exact ih.insW k 0

lemma Hom.cI {k : ℕ} (i : ℕ) (ξ : ℤ) : ∀ {m : ℤ} {v : Wv}, Hom m v →
    Hom (m - i - 1) (LehmerLim.cI (LehmerLim.insW k 0) (LehmerLim.insW k) i ξ v) := by
  induction i with
  | zero => intro m v h; rw [cI_zero]; simpa using h.insW k ξ
  | succ i ih =>
    intro m v h
    rw [cI_succ, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    refine Hom.sub ?_ ?_
    · have := (ih h).insW k 0
      rwa [show m - (i : ℤ) - 1 - 1 = m - ((i + 1 : ℕ) : ℤ) - 1 by push_cast; ring] at this
    · have := ih (h.insW k 0)
      rwa [show m - 1 - (i : ℤ) - 1 = m - ((i + 1 : ℕ) : ℤ) - 1 by push_cast; ring] at this

lemma Hom.cAct {k : ℕ} {m : ℤ} {w : Wv} (h : Hom m w) : ∀ l : List (ℕ × ℤ),
    ∃ m', Hom m' (LehmerLim.cAct (LehmerLim.insW k 0) (LehmerLim.insW k) w l)
  | [] => ⟨m, h⟩
  | q :: l => by obtain ⟨m', h'⟩ := Hom.cAct h l; exact ⟨_, h'.cI q.1 q.2⟩

lemma hom_fourW (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) : Hom k (fourW k c) := by
  intro j a hj
  exact dite_eq_right (by exact_mod_cast hj)

/-- One term of the exponential. -/
lemma pow_of_ex {k : ℕ} {d m : ℤ} {φ : Wv →ₗ[ℂ] ℂ} (hφ : ∀ m', m' ≠ d → ∀ v, Hom m' v → φ v = 0)
    {u : Wv} (hu : Hom m u) (h : φ (ex (insW k 0) 1 u) = 0) (r : ℕ) :
    φ ((insW k 0 ^ r : End ℂ Wv) u) = 0 := by
  by_cases hr : m - r = d
  · by_cases hrk : r < k + 1
    · rw [ex_eq_sum (insW_nilpotent k), LinearMap.sum_apply, map_sum,
        sum_eq_single_of_mem r (mem_range.mpr hrk) fun i _ hi => ?_] at h
      · rw [LinearMap.smul_apply, map_smul, one_pow] at h
        exact (smul_eq_zero.mp h).resolve_left
          (one_div_ne_zero (by exact_mod_cast r.factorial_ne_zero))
      · rw [LinearMap.smul_apply, map_smul, hφ (m - i) (by omega) _ (hu.pow k i), smul_zero]
    · rw [pow_eq_zero_of_le (not_lt.mp hrk) (insW_nilpotent k), LinearMap.zero_apply, map_zero]
  · exact hφ _ hr _ (hu.pow k r)

/-- A word of insertions. -/
noncomputable def insL (k : ℕ) (w : Wv) : List ℤ → Wv
  | [] => w
  | η :: l => insW k η (insL k w l)

/-- The span of the words `N ^ r` times commutators. -/
def Qs (k : ℕ) (w : Wv) : Submodule ℂ Wv :=
  Submodule.span ℂ {v | ∃ (r : ℕ) (l : List (ℕ × ℤ)), (∀ q ∈ l, q.2 ≠ 0) ∧
    v = (insW k 0 ^ r : End ℂ Wv) (cAct (insW k 0) (insW k) w l)}

lemma Qs_N {k : ℕ} {w v : Wv} (hv : v ∈ Qs k w) : insW k 0 v ∈ Qs k w := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, l, hl, rfl⟩ := hv
    exact Submodule.subset_span ⟨r + 1, l, hl, by rw [pow_succ']; rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

lemma Qs_cI {k : ℕ} {w : Wv} {l : List (ℕ × ℤ)} (hl : ∀ q ∈ l, q.2 ≠ 0) {ξ : ℤ} (hξ : ξ ≠ 0)
    (r : ℕ) : ∀ i, cI (insW k 0) (insW k) i ξ
      ((insW k 0 ^ r : End ℂ Wv) (cAct (insW k 0) (insW k) w l)) ∈ Qs k w := by
  induction r with
  | zero =>
    intro i
    refine Submodule.subset_span ⟨0, (i, ξ) :: l, fun q hq => ?_, rfl⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hξ
    · exact hl q hq
  | succ r ih =>
    intro i
    set v := (insW k 0 ^ r : End ℂ Wv) (cAct (insW k 0) (insW k) w l) with hv
    have h1 : (insW k 0 ^ (r + 1) : End ℂ Wv) (cAct (insW k 0) (insW k) w l) = insW k 0 v := by
      rw [pow_succ']; rfl
    have h2 : cI (insW k 0) (insW k) i ξ (insW k 0 v) =
        insW k 0 (cI (insW k 0) (insW k) i ξ v) - cI (insW k 0) (insW k) (i + 1) ξ v := by
      rw [cI_succ, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]; abel
    rw [h1, h2]
    exact sub_mem (Qs_N (ih i)) (ih (i + 1))

lemma insL_mem {k : ℕ} {w : Wv} : ∀ l : List ℤ, insL k w l ∈ Qs k w
  | [] => Submodule.subset_span ⟨0, [], by simp, rfl⟩
  | η :: l => by
    have h := insL_mem (k := k) (w := w) l
    rw [insL]
    by_cases hη : η = 0
    · rw [hη]; exact Qs_N h
    · generalize insL k w l = v at h
      induction h using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨r, l', hl', rfl⟩ := hv
        have := Qs_cI (k := k) (w := w) hl' hη r 0
        rwa [cI_zero] at this
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- A functional of one length that vanishes on all states vanishes on all words of insertions. -/
theorem free_words {k : ℕ} {m d : ℤ} {w : Wv} (hm : Hom m w)
    (hw : ∀ ξ : ℤ, ξ ≠ 0 → motW ξ w = 0) {φ : Wv →ₗ[ℂ] ℂ}
    (hφ : ∀ m', m' ≠ d → ∀ v, Hom m' v → φ v = 0) (H : ∀ E, AdmE E → φ (stE k w E) = 0)
    (l : List ℤ) : φ (insL k w l) = 0 := by
  have h := insL_mem (k := k) (w := w) l
  generalize insL k w l = v at h
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, l', hl', rfl⟩ := hv
    obtain ⟨m', hm'⟩ := Hom.cAct (k := k) hm l'
    exact pow_of_ex hφ hm' (free_cAct hw H l' hl') r
  | zero => exact map_zero φ
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

end LehmerLim
