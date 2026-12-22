import Proofs.LehmerChar_General
import Proofs.LehmerChar_Coef4
import Proofs.LehmerChar_Except7
import Proofs.LehmerChar_Except8
import Proofs.LehmerChar_Except9

/-!
# Length four: the coefficient table

For `k = 4` the tail sum `S(n) = Σ_J tailCoeff(J)` is decomposed over the
sixteen tail-use classes, using `classSum_eq` and the pair cancellation of
`LehmerChar_General`, with the class coefficients identified with the kernel
table of `LehmerChar_Coef4` (`720 * patCoeff`) and the class cardinalities
from `LehmerChar_Count`. For every mask the resulting expression is a
quadratic polynomial in `mm = n - 4`. Its zeros are determined in `LehmerChar_T1`.

Note on `tail_sum_formula`: at `k = 4` the classes `{1,2}` and `{0,1,2}` are
not empty when the last mask bit is true, so the six-class formula of
`LehmerChar_General` does not specialize to `k = 4` (it was verified
numerically only for `k ≥ 5`). This module therefore uses the sixteen-class
decomposition directly, proved here for `k = 4`.
-/

namespace LehmerHomomesy

open scoped BigOperators

/-! ### Coefficient bridge: `patCoeff` at `k = 4` against the kernel table -/

private lemma patCoeff_eq_of_ref (q : Fin 24) (S : Finset ℕ)
    (hS4 : ∀ t ∈ S, t < 4) (hScard : S.card ≤ 4) (hSpos : 0 < S.card)
    (idx : Fin 4 → Fin 8) (hmono : StrictMono idx)
    (hpat : ∀ t, t < 4 → (UsesTail idx t ↔ t ∈ S)) :
    patCoeff (pat4c q) S = tailCoeff (by omega : 4 ≤ 8) (pat4c q) idx :=
  (tailCoeff_eq_patCoeff (by omega : 4 ≤ 8) (pat4c q) S hS4 hScard hSpos idx hmono hpat).symm

/-- Reference tuple for class `{0,1,2,3}` at `n = 8`. -/
def ref0123 : Fin 4 → Fin 8 := ![4, 5, 6, 7]

/-- Reference tuple for class `{0,2,3}` at `n = 8`. -/
def ref023 : Fin 4 → Fin 8 := ![0, 4, 6, 7]

/-- Reference tuple for class `{1,2,3}` at `n = 8`. -/
def ref123 : Fin 4 → Fin 8 := ![0, 5, 6, 7]

/-- Reference tuple for class `{2,3}` at `n = 8`. -/
def ref23 : Fin 4 → Fin 8 := ![0, 1, 6, 7]

/-- Reference tuple for class `{0,1,2}` at `n = 8`. -/
def ref012 : Fin 4 → Fin 8 := ![0, 4, 5, 6]

/-- Reference tuple for class `{1,2}` at `n = 8`. -/
def ref12 : Fin 4 → Fin 8 := ![0, 1, 5, 6]

theorem ref0123_strictMono : StrictMono ref0123 := by decide
theorem ref023_strictMono : StrictMono ref023 := by decide
theorem ref123_strictMono : StrictMono ref123 := by decide
theorem ref23_strictMono : StrictMono ref23 := by decide
theorem ref012_strictMono : StrictMono ref012 := by decide
theorem ref12_strictMono : StrictMono ref12 := by decide

theorem usesTail_ref0123 (t : ℕ) (ht : t < 4) :
    UsesTail ref0123 t ↔ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  unfold UsesTail ref0123
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩

theorem usesTail_ref023 (t : ℕ) (ht : t < 4) :
    UsesTail ref023 t ↔ t = 0 ∨ t = 2 ∨ t = 3 := by
  unfold UsesTail ref023
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩

theorem usesTail_ref123 (t : ℕ) (ht : t < 4) :
    UsesTail ref123 t ↔ t = 1 ∨ t = 2 ∨ t = 3 := by
  unfold UsesTail ref123
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩

theorem usesTail_ref23 (t : ℕ) (ht : t < 4) :
    UsesTail ref23 t ↔ t = 2 ∨ t = 3 := by
  unfold UsesTail ref23
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all <;> omega
  · rintro (rfl | rfl)
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩

theorem usesTail_ref012 (t : ℕ) (ht : t < 4) :
    UsesTail ref012 t ↔ t = 0 ∨ t = 1 ∨ t = 2 := by
  unfold UsesTail ref012
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩

theorem usesTail_ref12 (t : ℕ) (ht : t < 4) :
    UsesTail ref12 t ↔ t = 1 ∨ t = 2 := by
  unfold UsesTail ref12
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all <;> omega
  · rintro (rfl | rfl)
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩

theorem patCoeff_0123 (q : Fin 24) :
    patCoeff (pat4c q) {0, 1, 2, 3} = (coef0123 q : ℚ) / 720 := by
  have hpat : ∀ t, t < 4 → (UsesTail ref0123 t ↔ t ∈ ({0, 1, 2, 3} : Finset ℕ)) := by
    intro t ht
    rw [usesTail_ref0123 t ht]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [patCoeff_eq_of_ref q {0, 1, 2, 3} hS4_0123 (by decide) (by decide)
    ref0123 ref0123_strictMono hpat]
  exact tailCoeff4_0123 (by omega) q ref0123 ref0123_strictMono (usesTail_ref0123)

theorem patCoeff_023 (q : Fin 24) :
    patCoeff (pat4c q) {0, 2, 3} = (coef023 q : ℚ) / 720 := by
  have hpat : ∀ t, t < 4 → (UsesTail ref023 t ↔ t ∈ ({0, 2, 3} : Finset ℕ)) := by
    intro t ht
    rw [usesTail_ref023 t ht]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [patCoeff_eq_of_ref q {0, 2, 3} hS4_023 (by decide) (by decide)
    ref023 ref023_strictMono hpat]
  exact tailCoeff4_023 (by omega) q ref023 ref023_strictMono (usesTail_ref023)

theorem patCoeff_123 (q : Fin 24) :
    patCoeff (pat4c q) {1, 2, 3} = (coef123 q : ℚ) / 720 := by
  have hpat : ∀ t, t < 4 → (UsesTail ref123 t ↔ t ∈ ({1, 2, 3} : Finset ℕ)) := by
    intro t ht
    rw [usesTail_ref123 t ht]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [patCoeff_eq_of_ref q {1, 2, 3} hS4_123 (by decide) (by decide)
    ref123 ref123_strictMono hpat]
  exact tailCoeff4_123 (by omega) q ref123 ref123_strictMono (usesTail_ref123)

theorem patCoeff_23 (q : Fin 24) :
    patCoeff (pat4c q) {2, 3} = (coef23 q : ℚ) / 720 := by
  have hpat : ∀ t, t < 4 → (UsesTail ref23 t ↔ t ∈ ({2, 3} : Finset ℕ)) := by
    intro t ht
    rw [usesTail_ref23 t ht]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [patCoeff_eq_of_ref q {2, 3} hS4_23 (by decide) (by decide)
    ref23 ref23_strictMono hpat]
  exact tailCoeff4_23 (by omega) q ref23 ref23_strictMono (usesTail_ref23)

theorem patCoeff_012 (q : Fin 24) :
    patCoeff (pat4c q) {0, 1, 2} = (coef012 q : ℚ) / 720 := by
  have hpat : ∀ t, t < 4 → (UsesTail ref012 t ↔ t ∈ ({0, 1, 2} : Finset ℕ)) := by
    intro t ht
    rw [usesTail_ref012 t ht]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [patCoeff_eq_of_ref q {0, 1, 2} hS4_012 (by decide) (by decide)
    ref012 ref012_strictMono hpat]
  exact tailCoeff4_012 (by omega) q ref012 ref012_strictMono (usesTail_ref012)

theorem patCoeff_12 (q : Fin 24) :
    patCoeff (pat4c q) {1, 2} = (coef12 q : ℚ) / 720 := by
  have hpat : ∀ t, t < 4 → (UsesTail ref12 t ↔ t ∈ ({1, 2} : Finset ℕ)) := by
    intro t ht
    rw [usesTail_ref12 t ht]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [patCoeff_eq_of_ref q {1, 2} hS4_12 (by decide) (by decide)
    ref12 ref12_strictMono hpat]
  exact tailCoeff4_12 (by omega) q ref12 ref12_strictMono (usesTail_ref12)

/-! ### The sixteen-class decomposition at `k = 4` -/

open Classical in
/-- The tail sum at `k = 4` as a sum over the sixteen tail-use classes. -/
theorem tailSum4_eq_classSum16 {n : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin 4))
    (adj : Fin (4 - 1) → Bool) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin 4 → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeff hn pat idx) =
      ∑ S ∈ Finset.powerset (Finset.range 4),
        classSum hn pat (maskOf adj) S := by
  classical
  set m : ℕ → Bool := maskOf adj with hmdef
  have hF : Finset.univ.filter (fun idx : Fin 4 → Fin n => StrictMono idx ∧ Respects adj idx) =
      Finset.univ.filter (fun idx : Fin 4 → Fin n => StrictMono idx ∧ Resp m idx) := by
    apply Finset.filter_congr
    intro idx _
    exact ⟨fun h => ⟨h.1, (resp_maskOf_iff_respects adj idx).mpr h.2⟩,
      fun h => ⟨h.1, (resp_maskOf_iff_respects adj idx).mp h.2⟩⟩
  rw [hF]
  have hmaps : ∀ idx ∈ Finset.univ.filter (fun idx : Fin 4 → Fin n => StrictMono idx ∧ Resp m idx),
      usedTail idx ∈ Finset.powerset (Finset.range 4) := by
    intro idx _
    rw [Finset.mem_powerset]
    intro t ht
    exact Finset.mem_range.mpr (lt_four_of_mem_usedTail idx t ht)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun idx => tailCoeff hn pat idx)]
  apply Finset.sum_congr rfl
  intro S hSsub
  unfold classSum
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext idx
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    rw [mem_classSet]
    refine ⟨h1.2.1, h1.2.2, ?_⟩
    intro t ht
    rw [usesTail_iff_usesTail hn idx t ht, ← mem_usedTail idx t ht, h2]
  · intro h
    rw [mem_classSet] at h
    refine ⟨⟨Finset.mem_univ idx, h.1, h.2.1⟩, ?_⟩
    ext t
    constructor
    · intro ht1
      have ht4 : t < 4 := lt_four_of_mem_usedTail idx t ht1
      have hut : UsesTail idx t := (mem_usedTail idx t ht4).mp ht1
      have huse : usesTail idx t := (usesTail_iff_usesTail hn idx t ht4).mpr hut
      exact (h.2.2 t ht4).mp huse
    · intro htS
      have ht4 : t < 4 := by
        have hsub : S ⊆ Finset.range 4 := Finset.mem_powerset.mp hSsub
        exact Finset.mem_range.mp (hsub htS)
      have huse : usesTail idx t := (h.2.2 t ht4).mpr htS
      have hut : UsesTail idx t := (usesTail_iff_usesTail hn idx t ht4).mp huse
      exact (mem_usedTail idx t ht4).mpr hut

open Classical in
/-- The sixteen class sums, paired off according to the last mask bit. -/
theorem tailSum4_formula {n : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin 4))
    (adj : Fin (4 - 1) → Bool) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin 4 → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeff hn pat idx) =
      classSum hn pat (maskOf adj) {0, 1, 2, 3}
        + classSum hn pat (maskOf adj) {0, 2, 3}
        + classSum hn pat (maskOf adj) {1, 2, 3}
        + classSum hn pat (maskOf adj) {2, 3}
        + (if adj ⟨2, by omega⟩ = true then
            classSum hn pat (maskOf adj) {0, 1, 2}
              + classSum hn pat (maskOf adj) {1, 2}
          else 0) := by
  classical
  set m : ℕ → Bool := maskOf adj with hmdef
  have hF16 : (∑ S ∈ Finset.powerset (Finset.range 4), classSum hn pat m S) =
      classSum hn pat m ∅
        + classSum hn pat m {2} + classSum hn pat m {3}
        + classSum hn pat m {0} + classSum hn pat m {0, 2} + classSum hn pat m {0, 3}
        + classSum hn pat m {1} + classSum hn pat m {1, 2} + classSum hn pat m {1, 3}
        + classSum hn pat m {0, 1} + classSum hn pat m {0, 1, 2} + classSum hn pat m {0, 1, 3}
        + classSum hn pat m {2, 3}
        + classSum hn pat m {0, 2, 3}
        + classSum hn pat m {1, 2, 3}
        + classSum hn pat m {0, 1, 2, 3} := by
    have h16 : (Finset.powerset (Finset.range 4) : Finset (Finset ℕ)) =
        {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
          {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by decide
    rw [h16]
    rw [Finset.sum_insert (by decide : (∅ : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({0} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({1} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({2} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({3} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({0, 1} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({0, 2} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({0, 3} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({1, 2} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({1, 3} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({2, 3} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({0, 1, 2} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({0, 1, 3} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({0, 2, 3} : Finset ℕ) ∉ _),
      Finset.sum_insert (by decide : ({1, 2, 3} : Finset ℕ) ∉ _)]
    simp only [Finset.sum_singleton]
    ring
  have hm2 : m (4 - 2) = adj ⟨2, by omega⟩ := by
    rw [hmdef, maskOf_apply adj (show 2 < 4 - 1 by omega)]
  have hzero : ∀ S : Finset ℕ, (2 : ℕ) ∉ S → (3 : ℕ) ∉ S →
      classSum hn pat m S = 0 := by
    intro S h2S h3S
    unfold classSum
    apply Finset.sum_eq_zero
    intro idx hidx
    rw [mem_classSet] at hidx
    obtain ⟨hmono, -, huse⟩ := hidx
    have h2 : ¬ UsesTail idx 2 := by
      intro h2u
      have hmem := (huse 2 (by omega)).mp ((usesTail_iff_usesTail hn idx 2 (by omega)).mpr h2u)
      exact h2S hmem
    have h3 : ¬ UsesTail idx 3 := by
      intro h3u
      have hmem := (huse 3 (by omega)).mp ((usesTail_iff_usesTail hn idx 3 (by omega)).mpr h3u)
      exact h3S hmem
    exact tailCoeff_eq_zero hn pat idx hmono h2 h3
  have hP0 : ∀ t ∈ (∅ : Finset ℕ), t < 2 := by simp
  have hP01 : ∀ t ∈ ({0, 1} : Finset ℕ), t < 2 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    omega
  have hP1 : ∀ t ∈ ({1} : Finset ℕ), t < 2 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    omega
  have hP0' : ∀ t ∈ ({0} : Finset ℕ), t < 2 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    omega
  have hpair_empty : classSum hn pat m (insert 2 (∅ : Finset ℕ)) +
      classSum hn pat m (insert 3 (∅ : Finset ℕ)) =
      (if adj ⟨2, by omega⟩ = true then
        classSum hn pat m (insert 2 (∅ : Finset ℕ)) else 0) := by
    by_cases hy : adj ⟨2, by omega⟩ = true
    · rw [if_pos hy]
      have h3 : classSum hn pat m (insert 3 (∅ : Finset ℕ)) = 0 :=
        classSum_three_eq_zero hn (by omega) (by omega) pat m (by rw [hm2]; exact hy) ∅ hP0
      rw [h3, add_zero]
    · have hyf : adj ⟨2, by omega⟩ = false := by
        cases h : adj ⟨2, by omega⟩ with
        | false => rfl
        | true => exact absurd h hy
      rw [if_neg hy]
      exact classSum_pair_add_eq_zero hn (by omega) (by omega) pat m (by rw [hm2]; exact hyf) ∅ hP0
  have hpair_0 : classSum hn pat m (insert 2 ({0} : Finset ℕ)) +
      classSum hn pat m (insert 3 ({0} : Finset ℕ)) = 0 := by
    by_cases hy : adj ⟨2, by omega⟩ = true
    · have h3 : classSum hn pat m (insert 3 ({0} : Finset ℕ)) = 0 :=
        classSum_three_eq_zero hn (by omega) (by omega) pat m (by rw [hm2]; exact hy) {0} hP0'
      have h2 : classSum hn pat m (insert 2 ({0} : Finset ℕ)) = 0 := by
        have hempty : classSet m 4 n (insert 2 ({0} : Finset ℕ)) = ∅ := by
          apply classSet_eq_empty_of_two_not_one_three hn (by omega) m (by rw [hm2]; exact hy)
          · decide
          · decide
          · decide
        unfold classSum
        rw [hempty]
        simp
      rw [h2, h3, add_zero]
    · have hyf : adj ⟨2, by omega⟩ = false := by
        cases h : adj ⟨2, by omega⟩ with
        | false => rfl
        | true => exact absurd h hy
      exact classSum_pair_add_eq_zero hn (by omega) (by omega) pat m (by rw [hm2]; exact hyf) {0} hP0'
  have hpair_01 : classSum hn pat m (insert 2 ({0, 1} : Finset ℕ)) +
      classSum hn pat m (insert 3 ({0, 1} : Finset ℕ)) =
      (if adj ⟨2, by omega⟩ = true then
        classSum hn pat m (insert 2 ({0, 1} : Finset ℕ)) else 0) := by
    by_cases hy : adj ⟨2, by omega⟩ = true
    · rw [if_pos hy]
      have h3 : classSum hn pat m (insert 3 ({0, 1} : Finset ℕ)) = 0 :=
        classSum_three_eq_zero hn (by omega) (by omega) pat m (by rw [hm2]; exact hy) {0, 1} hP01
      rw [h3, add_zero]
    · have hyf : adj ⟨2, by omega⟩ = false := by
        cases h : adj ⟨2, by omega⟩ with
        | false => rfl
        | true => exact absurd h hy
      rw [if_neg hy]
      exact classSum_pair_add_eq_zero hn (by omega) (by omega) pat m (by rw [hm2]; exact hyf) {0, 1} hP01
  have hpair_1 : classSum hn pat m (insert 2 ({1} : Finset ℕ)) +
      classSum hn pat m (insert 3 ({1} : Finset ℕ)) =
      (if adj ⟨2, by omega⟩ = true then
        classSum hn pat m (insert 2 ({1} : Finset ℕ)) else 0) := by
    by_cases hy : adj ⟨2, by omega⟩ = true
    · rw [if_pos hy]
      have h3 : classSum hn pat m (insert 3 ({1} : Finset ℕ)) = 0 :=
        classSum_three_eq_zero hn (by omega) (by omega) pat m (by rw [hm2]; exact hy) {1} hP1
      rw [h3, add_zero]
    · have hyf : adj ⟨2, by omega⟩ = false := by
        cases h : adj ⟨2, by omega⟩ with
        | false => rfl
        | true => exact absurd h hy
      rw [if_neg hy]
      exact classSum_pair_add_eq_zero hn (by omega) (by omega) pat m (by rw [hm2]; exact hyf) {1} hP1
  rw [tailSum4_eq_classSum16 hn pat adj, hF16]
  rw [hzero ∅ (by decide) (by decide), hzero {0} (by decide) (by decide),
    hzero {1} (by decide) (by decide), hzero {0, 1} (by decide) (by decide)]
  have e1 : classSum hn pat m {2} + classSum hn pat m {3} =
      (if adj ⟨2, by omega⟩ = true then classSum hn pat m {2} else 0) := by
    have h := hpair_empty
    have e2 : insert 2 (∅ : Finset ℕ) = ({2} : Finset ℕ) := by decide
    have e3 : insert 3 (∅ : Finset ℕ) = ({3} : Finset ℕ) := by decide
    rw [e2, e3] at h
    exact h
  have e2 : classSum hn pat m {0, 2} + classSum hn pat m {0, 3} = 0 := by
    have h := hpair_0
    have e2' : insert 2 ({0} : Finset ℕ) = ({0, 2} : Finset ℕ) := by decide
    have e3' : insert 3 ({0} : Finset ℕ) = ({0, 3} : Finset ℕ) := by decide
    rw [e2', e3'] at h
    exact h
  have e3 : classSum hn pat m {1, 2} + classSum hn pat m {1, 3} =
      (if adj ⟨2, by omega⟩ = true then classSum hn pat m {1, 2} else 0) := by
    have h := hpair_1
    have e2' : insert 2 ({1} : Finset ℕ) = ({1, 2} : Finset ℕ) := by decide
    have e3' : insert 3 ({1} : Finset ℕ) = ({1, 3} : Finset ℕ) := by decide
    rw [e2', e3'] at h
    exact h
  have e4 : classSum hn pat m {0, 1, 2} + classSum hn pat m {0, 1, 3} =
      (if adj ⟨2, by omega⟩ = true then classSum hn pat m {0, 1, 2} else 0) := by
    have h := hpair_01
    have e2' : insert 2 ({0, 1} : Finset ℕ) = ({0, 1, 2} : Finset ℕ) := by decide
    have e3' : insert 3 ({0, 1} : Finset ℕ) = ({0, 1, 3} : Finset ℕ) := by decide
    rw [e2', e3'] at h
    exact h
  have h2zero : adj ⟨2, by omega⟩ = true → classSum hn pat m {2} = 0 := by
    intro hy
    have hempty : classSet m 4 n ({2} : Finset ℕ) = ∅ := by
      apply classSet_eq_empty_of_two_not_one_three hn (by omega) m (by rw [hm2]; exact hy)
      · decide
      · decide
      · decide
    unfold classSum
    rw [hempty]
    simp
  have h3zero : adj ⟨2, by omega⟩ = true → classSum hn pat m {3} = 0 := by
    intro hy
    have hempty : classSet m 4 n ({3} : Finset ℕ) = ∅ := by
      apply classSet_eq_empty_of_three_not_two hn (by omega) m (by rw [hm2]; exact hy)
      · decide
      · decide
    unfold classSum
    rw [hempty]
    simp
  by_cases hy : adj ⟨2, by omega⟩ = true
  · rw [if_pos hy] at e1 e3 e4 ⊢
    rw [h2zero hy, h3zero hy] at e1 ⊢
    linarith [e1, e2, e3, e4]
  · rw [if_neg hy] at e1 e3 e4 ⊢
    linarith [e1, e2, e3, e4]

/-! ### Class cardinalities at `k = 4` -/

theorem card1111_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ → Bool) :
    ((classSet m 4 n {0, 1, 2, 3}).card : ℚ) = 1 := by
  have h := class1111_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
  rw [if_neg (by omega : ¬ (4 < 4 ∧ m (4 - 5) = true))] at h
  rw [h, A_eq_choose m 0 n (n - 4) (Nat.sub_le n 4), blocksBefore_zero]
  simp

theorem card023_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ → Bool) (hx : m 1 = false) (hw : m 0 = true) :
    ((classSet m 4 n {0, 2, 3}).card : ℚ) = if 1 ≤ n - 4 then 1 else 0 := by
  have h := class1011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
  have hx1 : ¬ m (4 - 3) = true := by simp [hx]
  have hw0 : m (4 - 4) = true := hw
  rw [if_neg hx1, if_pos hw0] at h
  have hb1 : blocksBefore m 1 = 1 := by unfold blocksBefore; simp
  rw [h, E_eq_choose m 1 n (n - 4) (Nat.sub_le n 4), hb1]
  by_cases hmm : 1 ≤ n - 4 <;> simp [hmm]

theorem card023w_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ → Bool) (hx : m 1 = false) (hw : m 0 = false) :
    ((classSet m 4 n {0, 2, 3}).card : ℚ) = if 1 ≤ n - 4 then ((n : ℚ) - 4) else 0 := by
  have h := class1011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
  have hx1 : ¬ m (4 - 3) = true := by simp [hx]
  have hw0 : ¬ m (4 - 4) = true := by simp [hw]
  rw [if_neg hx1, if_neg hw0] at h
  have hb1 : blocksBefore m 1 = 1 := by unfold blocksBefore; simp
  rw [h, A_eq_choose m 1 n (n - 4) (Nat.sub_le n 4), hb1]
  by_cases hmm : 1 ≤ n - 4
  · rw [if_pos (by omega : 1 ≤ n - 4), if_pos hmm, Nat.choose_one_right]
    have hcast : ((n - 4 - 1 + 1 : ℕ) : ℚ) = (n : ℚ) - 4 := by
      have e : n - 4 - 1 + 1 = n - 4 := by omega
      rw [e, Nat.cast_sub (by omega : 4 ≤ n)]
      norm_num
    rw [hcast]
  · rw [if_neg (by omega : ¬ 1 ≤ n - 4), if_neg hmm]
    have h0 : n - 4 = 0 := by omega
    simp [h0]

theorem card123_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ → Bool) (hw : m 0 = false) :
    ((classSet m 4 n {1, 2, 3}).card : ℚ) = if 1 ≤ n - 4 then ((n : ℚ) - 4) else 0 := by
  have h := class0111_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
  have hw0 : ¬ m (4 - 4) = true := by simp [hw]
  rw [if_neg hw0] at h
  have hb1 : blocksBefore m 1 = 1 := by unfold blocksBefore; simp
  rw [h, A_eq_choose m 1 n (n - 4) (Nat.sub_le n 4), hb1]
  by_cases hmm : 1 ≤ n - 4
  · rw [if_pos (by omega : 1 ≤ n - 4), if_pos hmm, Nat.choose_one_right]
    have hcast : ((n - 4 - 1 + 1 : ℕ) : ℚ) = (n : ℚ) - 4 := by
      have e : n - 4 - 1 + 1 = n - 4 := by omega
      rw [e, Nat.cast_sub (by omega : 4 ≤ n)]
      norm_num
    rw [hcast]
  · rw [if_neg (by omega : ¬ 1 ≤ n - 4), if_neg hmm]
    have h0 : n - 4 = 0 := by omega
    simp [h0]

theorem card23_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ → Bool) (hx : m 1 = false) (hw : m 0 = true) :
    ((classSet m 4 n {2, 3}).card : ℚ) =
      if 2 ≤ n - 4 then ((n : ℚ) - 5) else 0 := by
  have h := class0011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
  have hx1 : ¬ m (4 - 3) = true := by simp [hx]
  rw [if_neg hx1] at h
  have hb2 : blocksBefore m 2 = 1 + (if m 0 = false then 1 else 0) := by
    unfold blocksBefore
    have hf : ((Finset.range 1).filter fun i => m i = false) =
        if m 0 = false then {0} else ∅ := by
      by_cases h0 : m 0 = false
      · rw [if_pos h0]
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hxlt, -⟩
          omega
        · intro hx
          exact ⟨by omega, by rw [hx]; exact h0⟩
      · rw [if_neg h0]
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨hxlt, hxm⟩ := hx
        have hx0 : x = 0 := by omega
        exact h0 (by rw [← hx0]; exact hxm)
    rw [if_neg (by norm_num : (2 : ℕ) ≠ 0), hf]
    by_cases h0 : m 0 = false <;> simp [h0]
  have hwt : ¬ m 0 = false := by simp [hw]
  rw [h, A_eq_choose m 2 n (n - 4) (Nat.sub_le n 4), hb2, if_neg hwt]
  by_cases hmm : 2 ≤ n - 4
  · rw [if_pos (by omega : 2 ≤ n - 4), if_pos hmm]
    simp only [Nat.add_zero]
    rw [Nat.choose_one_right]
    have hcast : ((n - 4 - 2 + 1 : ℕ) : ℚ) = (n : ℚ) - 5 := by
      have e : n - 4 - 2 + 1 = n - 5 := by omega
      rw [e, Nat.cast_sub (by omega : 5 ≤ n)]
      norm_num
    rw [hcast]
  · rw [if_neg (by omega : ¬ 2 ≤ n - 4), if_neg hmm]
    norm_num

theorem card23w_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ → Bool) (hx : m 1 = false) (hw : m 0 = false) :
    ((classSet m 4 n {2, 3}).card : ℚ) =
      if 2 ≤ n - 4 then (((n : ℚ) - 4) * ((n : ℚ) - 5) / 2) else 0 := by
  have h := class0011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
  have hx1 : ¬ m (4 - 3) = true := by simp [hx]
  rw [if_neg hx1] at h
  have hb2 : blocksBefore m 2 = 1 + (if m 0 = false then 1 else 0) := by
    unfold blocksBefore
    have hf : ((Finset.range 1).filter fun i => m i = false) =
        if m 0 = false then {0} else ∅ := by
      by_cases h0 : m 0 = false
      · rw [if_pos h0]
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hxlt, -⟩
          omega
        · intro hx
          exact ⟨by omega, by rw [hx]; exact h0⟩
      · rw [if_neg h0]
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨hxlt, hxm⟩ := hx
        have hx0 : x = 0 := by omega
        exact h0 (by rw [← hx0]; exact hxm)
    rw [if_neg (by norm_num : (2 : ℕ) ≠ 0), hf]
    by_cases h0 : m 0 = false <;> simp [h0]
  rw [h, A_eq_choose m 2 n (n - 4) (Nat.sub_le n 4), hb2, if_pos hw]
  by_cases hmm : 2 ≤ n - 4
  · rw [if_pos (by omega : 2 ≤ n - 4), if_pos hmm]
    have hcast : ((n - 4 - 2 + 2 : ℕ) : ℚ) = (n : ℚ) - 4 := by
      have e : n - 4 - 2 + 2 = n - 4 := by omega
      rw [e, Nat.cast_sub (by omega : 4 ≤ n)]
      norm_num
    have hcast2 : ((n - 4 - 2 + 2).choose 2 : ℚ) = ((n : ℚ) - 4) * ((n : ℚ) - 5) / 2 := by
      have e : n - 4 - 2 + 2 = n - 4 := by omega
      rw [e, Nat.choose_two_right]
      have h1 : (1 : ℕ) ≤ n - 4 := by omega
      have h4 : (4 : ℕ) ≤ n := by omega
      have h5 : (5 : ℕ) ≤ n := by omega
      have hdvd : (2 : ℕ) ∣ (n - 4) * (n - 4 - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self (n - 4))
      rw [Nat.cast_div hdvd (by norm_num : (2 : ℚ) ≠ 0)]
      push_cast [Nat.cast_sub h1, Nat.cast_sub h4, Nat.cast_sub h5]
      ring
    rw [hcast2]
  · rw [if_neg (by omega : ¬ 2 ≤ n - 4), if_neg hmm]
    norm_num

theorem card012_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ → Bool) (hw : m 0 = true) :
    ((classSet m 4 n {0, 1, 2}).card : ℚ) = if 1 ≤ n - 4 then 1 else 0 := by
  have h := class1110_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
  have hw0 : m (4 - 4) = true := hw
  rw [if_pos hw0] at h
  have hb1 : blocksBefore m 1 = 1 := by unfold blocksBefore; simp
  rw [h, E_eq_choose m 1 n (n - 4) (Nat.sub_le n 4), hb1]
  by_cases hmm : 1 ≤ n - 4 <;> simp [hmm]

theorem card012w_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ → Bool) (hw : m 0 = false) :
    ((classSet m 4 n {0, 1, 2}).card : ℚ) = if 1 ≤ n - 4 then ((n : ℚ) - 4) else 0 := by
  have h := class1110_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
  have hw0 : ¬ m (4 - 4) = true := by simp [hw]
  rw [if_neg hw0] at h
  have hb1 : blocksBefore m 1 = 1 := by unfold blocksBefore; simp
  rw [h, A_eq_choose m 1 n (n - 4) (Nat.sub_le n 4), hb1]
  by_cases hmm : 1 ≤ n - 4
  · rw [if_pos (by omega : 1 ≤ n - 4), if_pos hmm, Nat.choose_one_right]
    have hcast : ((n - 4 - 1 + 1 : ℕ) : ℚ) = (n : ℚ) - 4 := by
      have e : n - 4 - 1 + 1 = n - 4 := by omega
      rw [e, Nat.cast_sub (by omega : 4 ≤ n)]
      norm_num
    rw [hcast]
  · rw [if_neg (by omega : ¬ 1 ≤ n - 4), if_neg hmm]
    have h0 : n - 4 = 0 := by omega
    simp [h0]

theorem card12_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ → Bool) (hx : m 1 = false) (hw : m 0 = true) :
    ((classSet m 4 n {1, 2}).card : ℚ) =
      if 2 ≤ n - 4 then ((n : ℚ) - 5) else 0 := by
  have h := class1100_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
  have hx1 : ¬ m (4 - 3) = true := by simp [hx]
  rw [if_neg hx1] at h
  have hb2 : blocksBefore m 2 = 1 + (if m 0 = false then 1 else 0) := by
    unfold blocksBefore
    have hf : ((Finset.range 1).filter fun i => m i = false) =
        if m 0 = false then {0} else ∅ := by
      by_cases h0 : m 0 = false
      · rw [if_pos h0]
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hxlt, -⟩
          omega
        · intro hx
          exact ⟨by omega, by rw [hx]; exact h0⟩
      · rw [if_neg h0]
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨hxlt, hxm⟩ := hx
        have hx0 : x = 0 := by omega
        exact h0 (by rw [← hx0]; exact hxm)
    rw [if_neg (by norm_num : (2 : ℕ) ≠ 0), hf]
    by_cases h0 : m 0 = false <;> simp [h0]
  have hwt : ¬ m 0 = false := by simp [hw]
  rw [h, A_eq_choose m 2 n (n - 4) (Nat.sub_le n 4), hb2, if_neg hwt]
  by_cases hmm : 2 ≤ n - 4
  · rw [if_pos (by omega : 2 ≤ n - 4), if_pos hmm]
    simp only [Nat.add_zero]
    rw [Nat.choose_one_right]
    have hcast : ((n - 4 - 2 + 1 : ℕ) : ℚ) = (n : ℚ) - 5 := by
      have e : n - 4 - 2 + 1 = n - 5 := by omega
      rw [e, Nat.cast_sub (by omega : 5 ≤ n)]
      norm_num
    rw [hcast]
  · rw [if_neg (by omega : ¬ 2 ≤ n - 4), if_neg hmm]
    norm_num

theorem card12w_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ → Bool) (hx : m 1 = false) (hw : m 0 = false) :
    ((classSet m 4 n {1, 2}).card : ℚ) =
      if 2 ≤ n - 4 then (((n : ℚ) - 4) * ((n : ℚ) - 5) / 2) else 0 := by
  have h := class1100_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
  have hx1 : ¬ m (4 - 3) = true := by simp [hx]
  rw [if_neg hx1] at h
  have hb2 : blocksBefore m 2 = 1 + (if m 0 = false then 1 else 0) := by
    unfold blocksBefore
    have hf : ((Finset.range 1).filter fun i => m i = false) =
        if m 0 = false then {0} else ∅ := by
      by_cases h0 : m 0 = false
      · rw [if_pos h0]
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hxlt, -⟩
          omega
        · intro hx
          exact ⟨by omega, by rw [hx]; exact h0⟩
      · rw [if_neg h0]
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨hxlt, hxm⟩ := hx
        have hx0 : x = 0 := by omega
        exact h0 (by rw [← hx0]; exact hxm)
    rw [if_neg (by norm_num : (2 : ℕ) ≠ 0), hf]
    by_cases h0 : m 0 = false <;> simp [h0]
  rw [h, A_eq_choose m 2 n (n - 4) (Nat.sub_le n 4), hb2, if_pos hw]
  by_cases hmm : 2 ≤ n - 4
  · rw [if_pos (by omega : 2 ≤ n - 4), if_pos hmm]
    have hcast : ((n - 4 - 2 + 2 : ℕ) : ℚ) = (n : ℚ) - 4 := by
      have e : n - 4 - 2 + 2 = n - 4 := by omega
      rw [e, Nat.cast_sub (by omega : 4 ≤ n)]
      norm_num
    have hcast2 : ((n - 4 - 2 + 2).choose 2 : ℚ) = ((n : ℚ) - 4) * ((n : ℚ) - 5) / 2 := by
      have e : n - 4 - 2 + 2 = n - 4 := by omega
      rw [e, Nat.choose_two_right]
      have h1 : (1 : ℕ) ≤ n - 4 := by omega
      have h4 : (4 : ℕ) ≤ n := by omega
      have h5 : (5 : ℕ) ≤ n := by omega
      have hdvd : (2 : ℕ) ∣ (n - 4) * (n - 4 - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self (n - 4))
      rw [Nat.cast_div hdvd (by norm_num : (2 : ℚ) ≠ 0)]
      push_cast [Nat.cast_sub h1, Nat.cast_sub h4, Nat.cast_sub h5]
      ring
    rw [hcast2]
  · rw [if_neg (by omega : ¬ 2 ≤ n - 4), if_neg hmm]
    norm_num

/-! ### The tail sum at `k = 4`, mask by mask -/

private lemma classSum4_eq {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) (m : ℕ → Bool)
    (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4) (hScard : S.card ≤ 4) (hSpos : 0 < S.card) :
    classSum hn (pat4c q) m S = (classSet m 4 n S).card * patCoeff (pat4c q) S :=
  classSum_eq hn (by omega) (by omega) (pat4c q) m S hS4 hScard hSpos

open Classical in
/-- `720` times the tail sum at `k = 4`, for an arbitrary mask, in terms of
the six class cardinalities. -/
theorem tailSum4_master {n : ℕ} (hn : 4 ≤ n) (q : Fin 24)
    (adj : Fin (4 - 1) → Bool) :
    (720 : ℚ) * (∑ idx ∈ Finset.univ.filter
        (fun idx : Fin 4 → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeff hn (pat4c q) idx) =
      ((classSet (maskOf adj) 4 n {0, 1, 2, 3}).card : ℚ) * (coef0123 q : ℚ)
        + ((classSet (maskOf adj) 4 n {0, 2, 3}).card : ℚ) * (coef023 q : ℚ)
        + ((classSet (maskOf adj) 4 n {1, 2, 3}).card : ℚ) * (coef123 q : ℚ)
        + ((classSet (maskOf adj) 4 n {2, 3}).card : ℚ) * (coef23 q : ℚ)
        + (if adj ⟨2, by omega⟩ = true then
            ((classSet (maskOf adj) 4 n {0, 1, 2}).card : ℚ) * (coef012 q : ℚ)
              + ((classSet (maskOf adj) 4 n {1, 2}).card : ℚ) * (coef12 q : ℚ)
          else 0) := by
  classical
  set m : ℕ → Bool := maskOf adj with hmdef
  rw [tailSum4_formula hn (pat4c q) adj]
  have e0123 := classSum4_eq hn q m {0, 1, 2, 3} hS4_0123 (by decide) (by decide)
  have e023 := classSum4_eq hn q m {0, 2, 3} hS4_023 (by decide) (by decide)
  have e123 := classSum4_eq hn q m {1, 2, 3} hS4_123 (by decide) (by decide)
  have e23 := classSum4_eq hn q m {2, 3} hS4_23 (by decide) (by decide)
  have e012 := classSum4_eq hn q m {0, 1, 2} hS4_012 (by decide) (by decide)
  have e12 := classSum4_eq hn q m {1, 2} hS4_12 (by decide) (by decide)
  rw [e0123, e023, e123, e23, patCoeff_0123, patCoeff_023, patCoeff_123, patCoeff_23]
  by_cases hy : adj ⟨2, by omega⟩ = true
  · rw [if_pos hy, if_pos hy, e012, e12, patCoeff_012, patCoeff_12]
    field_simp
    try ring_nf
  · rw [if_neg hy, if_neg hy]
    field_simp
    try ring_nf

open Classical in
/-- `720` times the tail sum at mask `001` (`y = true`, `x = w = false`). -/
theorem tailSum4_001 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    (720 : ℚ) * (∑ idx ∈ Finset.univ.filter
        (fun idx : Fin 4 → Fin n => StrictMono idx ∧
          Respects (LehmerCharExcept.adjOf false false true) idx),
        tailCoeff hn (pat4c q) idx) =
      (coef0123 q : ℚ)
        + ((n : ℚ) - 4) * (coef023 q + coef123 q)
        + (if 2 ≤ n - 4 then (((n : ℚ) - 4) * ((n : ℚ) - 5) / 2) * (coef23 q : ℚ) else 0)
        + (if 1 ≤ n - 4 then ((n : ℚ) - 4) * (coef012 q : ℚ) else 0)
        + (if 2 ≤ n - 4 then (((n : ℚ) - 4) * ((n : ℚ) - 5) / 2) * (coef12 q : ℚ) else 0) := by
  classical
  set adj := LehmerCharExcept.adjOf false false true with hadjdef
  set m : ℕ → Bool := maskOf adj with hmdef
  have hm0 : m 0 = false := rfl
  have hm1 : m 1 = false := rfl
  have hadj2 : adj ⟨2, by omega⟩ = true := rfl
  rw [tailSum4_master hn q adj, if_pos hadj2,
    card1111_eq hn m,
    card023w_eq hn m hm1 hm0,
    card123_eq hn m hm0,
    card23w_eq hn m hm1 hm0,
    card012w_eq hn m hm0,
    card12w_eq hn m hm1 hm0]
  by_cases h2 : 2 ≤ n - 4
  · have h1 : 1 ≤ n - 4 := by omega
    split_ifs <;> ring
  · have h01 : n - 4 < 2 := by omega
    have h1 : ¬ 1 ≤ n - 4 ∨ n - 4 = 1 := by omega
    rcases h1 with h1 | h1
    · split_ifs
      have h0 : n - 4 = 0 := by omega
      have hcast : ((n : ℚ) - 4) = 0 := by
        have : (n : ℚ) = 4 := by
          have hn4 : n = 4 := by omega
          rw [hn4]
          norm_num
        rw [this]
        norm_num
      rw [hcast]
      ring
    · split_ifs with hif1 hif2 hif3 hif4 hif5 hif6
      all_goals try omega
      have hcast : (n : ℚ) = 5 := by
        have hn5 : n = 5 := by omega
        rw [hn5]
        norm_num
      rw [hcast]
      ring

open Classical in
/-- `720` times the tail sum at mask `000`. -/
theorem tailSum4_000 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    (720 : ℚ) * (∑ idx ∈ Finset.univ.filter
        (fun idx : Fin 4 → Fin n => StrictMono idx ∧
          Respects (LehmerCharExcept.adjOf false false false) idx),
        tailCoeff hn (pat4c q) idx) =
      (coef0123 q : ℚ)
        + ((n : ℚ) - 4) * (coef023 q + coef123 q)
        + (if 2 ≤ n - 4 then (((n : ℚ) - 4) * ((n : ℚ) - 5) / 2) * (coef23 q : ℚ) else 0) := by
  classical
  set adj := LehmerCharExcept.adjOf false false false with hadjdef
  set m : ℕ → Bool := maskOf adj with hmdef
  have hm0 : m 0 = false := rfl
  have hm1 : m 1 = false := rfl
  have hadj2 : adj ⟨2, by omega⟩ = false := rfl
  rw [tailSum4_master hn q adj, if_neg (by rw [hadj2]; simp),
    card1111_eq hn m,
    card023w_eq hn m hm1 hm0,
    card123_eq hn m hm0,
    card23w_eq hn m hm1 hm0]
  by_cases h2 : 2 ≤ n - 4
  · have h1 : 1 ≤ n - 4 := by omega
    split_ifs <;> ring
  · have h1 : ¬ 1 ≤ n - 4 ∨ n - 4 = 1 := by omega
    rcases h1 with h1 | h1
    · split_ifs with hif1 hif2 hif3 hif4 hif5 hif6
      all_goals try omega
      have hcast : ((n : ℚ) - 4) = 0 := by
        have hn4 : n = 4 := by omega
        rw [hn4]
        norm_num
      rw [hcast]
      ring
    · split_ifs with hif1 hif2 hif3 hif4 hif5 hif6
      all_goals try omega
      have hcast : (n : ℚ) = 5 := by
        have hn5 : n = 5 := by omega
        rw [hn5]
        norm_num
      rw [hcast]
      ring

open Classical in
/-- `720` times the tail sum at mask `010` (`x = true`). -/
theorem tailSum4_010 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    (720 : ℚ) * (∑ idx ∈ Finset.univ.filter
        (fun idx : Fin 4 → Fin n => StrictMono idx ∧
          Respects (LehmerCharExcept.adjOf false true false) idx),
        tailCoeff hn (pat4c q) idx) =
      (coef0123 q : ℚ)
        + (if 1 ≤ n - 4 then ((n : ℚ) - 4) * (coef123 q : ℚ) else 0) := by
  classical
  set adj := LehmerCharExcept.adjOf false true false with hadjdef
  set m : ℕ → Bool := maskOf adj with hmdef
  have hm0 : m 0 = false := rfl
  have hm1 : m 1 = true := rfl
  have hadj2 : adj ⟨2, by omega⟩ = false := rfl
  have h023 : ((classSet m 4 n {0, 2, 3}).card : ℚ) = 0 := by
    have h := class1011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hx1 : m (4 - 3) = true := hm1
    rw [if_pos hx1] at h
    rw [h]
    norm_num
  have h23 : ((classSet m 4 n {2, 3}).card : ℚ) = 0 := by
    have h := class0011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hx1 : m (4 - 3) = true := hm1
    rw [if_pos hx1] at h
    rw [h]
    norm_num
  rw [tailSum4_master hn q adj, if_neg (by rw [hadj2]; simp),
    card1111_eq hn m, h023, h23, card123_eq hn m hm0]
  split_ifs <;> ring

open Classical in
/-- `720` times the tail sum at mask `011` (`x = y = true`, `w = false`). -/
theorem tailSum4_011 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    (720 : ℚ) * (∑ idx ∈ Finset.univ.filter
        (fun idx : Fin 4 → Fin n => StrictMono idx ∧
          Respects (LehmerCharExcept.adjOf false true true) idx),
        tailCoeff hn (pat4c q) idx) =
      (coef0123 q : ℚ)
        + (if 1 ≤ n - 4 then ((n : ℚ) - 4) * (coef123 q + coef012 q : ℚ) else 0) := by
  classical
  set adj := LehmerCharExcept.adjOf false true true with hadjdef
  set m : ℕ → Bool := maskOf adj with hmdef
  have hm0 : m 0 = false := rfl
  have hm1 : m 1 = true := rfl
  have hadj2 : adj ⟨2, by omega⟩ = true := rfl
  have h023 : ((classSet m 4 n {0, 2, 3}).card : ℚ) = 0 := by
    have h := class1011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hx1 : m (4 - 3) = true := hm1
    rw [if_pos hx1] at h
    rw [h]
    norm_num
  have h23 : ((classSet m 4 n {2, 3}).card : ℚ) = 0 := by
    have h := class0011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hx1 : m (4 - 3) = true := hm1
    rw [if_pos hx1] at h
    rw [h]
    norm_num
  have h12z : ((classSet m 4 n {1, 2}).card : ℚ) = 0 := by
    have h := class1100_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hx1 : m (4 - 3) = true := hm1
    rw [if_pos hx1] at h
    rw [h]
    norm_num
  rw [tailSum4_master hn q adj, if_pos hadj2,
    card1111_eq hn m, h023, h23, card123_eq hn m hm0, card012w_eq hn m hm0, h12z]
  by_cases h1 : 1 ≤ n - 4
  · simp only [h1, if_true]
    ring
  · simp only [h1, if_false]
    ring

open Classical in
/-- `720` times the tail sum at mask `100` (`w = true`, `x = y = false`). -/
theorem tailSum4_100 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    (720 : ℚ) * (∑ idx ∈ Finset.univ.filter
        (fun idx : Fin 4 → Fin n => StrictMono idx ∧
          Respects (LehmerCharExcept.adjOf true false false) idx),
        tailCoeff hn (pat4c q) idx) =
      (coef0123 q : ℚ)
        + (if 1 ≤ n - 4 then (coef023 q : ℚ) + ((n : ℚ) - 5) * (coef23 q : ℚ) else 0) := by
  classical
  set adj := LehmerCharExcept.adjOf true false false with hadjdef
  set m : ℕ → Bool := maskOf adj with hmdef
  have hm0 : m 0 = true := rfl
  have hm1 : m 1 = false := rfl
  have hadj2 : adj ⟨2, by omega⟩ = false := rfl
  have h123z : ((classSet m 4 n {1, 2, 3}).card : ℚ) = 0 := by
    have h := class0111_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hw0 : m (4 - 4) = true := hm0
    rw [if_pos hw0] at h
    rw [h]
    norm_num
  rw [tailSum4_master hn q adj, if_neg (by rw [hadj2]; simp),
    card1111_eq hn m, card023_eq hn m hm1 hm0, h123z, card23_eq hn m hm1 hm0]
  by_cases h1 : 1 ≤ n - 4
  · by_cases h2 : 2 ≤ n - 4
    · simp only [h1, h2, if_true]
      ring
    · have hn5 : n = 5 := by omega
      simp only [h1, if_true, if_neg h2]
      have hcast : (n : ℚ) = 5 := by rw [hn5]; norm_num
      rw [hcast]
      ring
  · have hn4 : n = 4 := by omega
    simp only [h1, if_false, if_neg (show ¬ 2 ≤ n - 4 by omega)]
    ring

open Classical in
/-- `720` times the tail sum at mask `101` (`w = y = true`, `x = false`). -/
theorem tailSum4_101 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    (720 : ℚ) * (∑ idx ∈ Finset.univ.filter
        (fun idx : Fin 4 → Fin n => StrictMono idx ∧
          Respects (LehmerCharExcept.adjOf true false true) idx),
        tailCoeff hn (pat4c q) idx) =
      (coef0123 q : ℚ)
        + (if 1 ≤ n - 4 then (coef023 q + coef012 q : ℚ) + ((n : ℚ) - 5) * (coef23 q + coef12 q : ℚ) else 0) := by
  classical
  set adj := LehmerCharExcept.adjOf true false true with hadjdef
  set m : ℕ → Bool := maskOf adj with hmdef
  have hm0 : m 0 = true := rfl
  have hm1 : m 1 = false := rfl
  have hadj2 : adj ⟨2, by omega⟩ = true := rfl
  have h123z : ((classSet m 4 n {1, 2, 3}).card : ℚ) = 0 := by
    have h := class0111_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hw0 : m (4 - 4) = true := hm0
    rw [if_pos hw0] at h
    rw [h]
    norm_num
  rw [tailSum4_master hn q adj, if_pos hadj2,
    card1111_eq hn m, card023_eq hn m hm1 hm0, h123z, card23_eq hn m hm1 hm0,
    card012_eq hn m hm0, card12_eq hn m hm1 hm0]
  by_cases h1 : 1 ≤ n - 4
  · by_cases h2 : 2 ≤ n - 4
    · simp only [h1, h2, if_true]
      ring
    · have hn5 : n = 5 := by omega
      simp only [h1, if_true, if_neg h2]
      have hcast : (n : ℚ) = 5 := by rw [hn5]; norm_num
      rw [hcast]
      ring
  · have hn4 : n = 4 := by omega
    simp only [h1, if_false, if_neg (show ¬ 2 ≤ n - 4 by omega)]
    ring

open Classical in
/-- `720` times the tail sum at mask `110` (`w = x = true`). -/
theorem tailSum4_110 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    (720 : ℚ) * (∑ idx ∈ Finset.univ.filter
        (fun idx : Fin 4 → Fin n => StrictMono idx ∧
          Respects (LehmerCharExcept.adjOf true true false) idx),
        tailCoeff hn (pat4c q) idx) =
      (coef0123 q : ℚ) := by
  classical
  set adj := LehmerCharExcept.adjOf true true false with hadjdef
  set m : ℕ → Bool := maskOf adj with hmdef
  have hm0 : m 0 = true := rfl
  have hm1 : m 1 = true := rfl
  have hadj2 : adj ⟨2, by omega⟩ = false := rfl
  have h023 : ((classSet m 4 n {0, 2, 3}).card : ℚ) = 0 := by
    have h := class1011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hx1 : m (4 - 3) = true := hm1
    rw [if_pos hx1] at h
    rw [h]
    norm_num
  have h123z : ((classSet m 4 n {1, 2, 3}).card : ℚ) = 0 := by
    have h := class0111_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hw0 : m (4 - 4) = true := hm0
    rw [if_pos hw0] at h
    rw [h]
    norm_num
  have h23 : ((classSet m 4 n {2, 3}).card : ℚ) = 0 := by
    have h := class0011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hx1 : m (4 - 3) = true := hm1
    rw [if_pos hx1] at h
    rw [h]
    norm_num
  rw [tailSum4_master hn q adj, if_neg (by rw [hadj2]; simp),
    card1111_eq hn m, h023, h123z, h23]
  ring

open Classical in
/-- `720` times the tail sum at mask `111`. -/
theorem tailSum4_111 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    (720 : ℚ) * (∑ idx ∈ Finset.univ.filter
        (fun idx : Fin 4 → Fin n => StrictMono idx ∧
          Respects (LehmerCharExcept.adjOf true true true) idx),
        tailCoeff hn (pat4c q) idx) =
      (coef0123 q : ℚ) + (if 1 ≤ n - 4 then (coef012 q : ℚ) else 0) := by
  classical
  set adj := LehmerCharExcept.adjOf true true true with hadjdef
  set m : ℕ → Bool := maskOf adj with hmdef
  have hm0 : m 0 = true := rfl
  have hm1 : m 1 = true := rfl
  have hadj2 : adj ⟨2, by omega⟩ = true := rfl
  have h023 : ((classSet m 4 n {0, 2, 3}).card : ℚ) = 0 := by
    have h := class1011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hx1 : m (4 - 3) = true := hm1
    rw [if_pos hx1] at h
    rw [h]
    norm_num
  have h123z : ((classSet m 4 n {1, 2, 3}).card : ℚ) = 0 := by
    have h := class0111_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hw0 : m (4 - 4) = true := hm0
    rw [if_pos hw0] at h
    rw [h]
    norm_num
  have h23 : ((classSet m 4 n {2, 3}).card : ℚ) = 0 := by
    have h := class0011_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hx1 : m (4 - 3) = true := hm1
    rw [if_pos hx1] at h
    rw [h]
    norm_num
  have h12z : ((classSet m 4 n {1, 2}).card : ℚ) = 0 := by
    have h := class1100_card hn (by omega : 4 ≤ 4) (by omega : 4 ≤ n) (m := m)
    have hx1 : m (4 - 3) = true := hm1
    rw [if_pos hx1] at h
    rw [h]
    norm_num
  rw [tailSum4_master hn q adj, if_pos hadj2,
    card1111_eq hn m, h023, h123z, h23, card012_eq hn m hm0, h12z]
  by_cases h1 : 1 ≤ n - 4
  · simp only [h1, if_true]
    ring
  · simp only [h1, if_false]
    ring

/-! ### Zero sets: `720 * S` vanishes only at the fourteen points -/

/-- `pat4c` and the `pat4` of `LehmerChar_Except` agree pointwise. -/
theorem pat4c_eq_pat4 (q : Fin 24) : pat4c q = pat4 q := by
  fin_cases q <;> rfl

end LehmerHomomesy
