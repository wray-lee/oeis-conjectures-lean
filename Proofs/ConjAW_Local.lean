import Proofs.ConjAW_LocalBase
import Proofs.ConjAW_GProof

namespace ConjAW

-- (G) interface wired to the proved versions in ConjAW_GProof (statements verbatim).
theorem G_classify_S {A : ℕ} (hA : 2 ≤ A) {ms : List ℕ}
    (h : runW (shiftSpecsW A false) (onesW A) ms (onesW A)) :
    isS A (decListW A (shiftSpecsW A false) ms) ∧
      ∀ ms', runW (shiftSpecsW A false) (onesW A) ms' (onesW A) →
        decListW A (shiftSpecsW A false) ms' = decListW A (shiftSpecsW A false) ms →
        ms' = ms :=
  G_classify_S_proved hA h

theorem G_exists_S {A : ℕ} (hA : 2 ≤ A) {x : Bits} (hx : isS A x) :
    ∃ ms, runW (shiftSpecsW A false) (onesW A) ms (onesW A) ∧
      decListW A (shiftSpecsW A false) ms = x :=
  G_exists_S_proved hA hx

theorem G_unique_B {A : ℕ} (hA : 2 ≤ A) {ms ms' : List ℕ}
    (h : runW (shiftSpecsW A true) (onesW A) ms (onesW A))
    (h' : runW (shiftSpecsW A true) (onesW A) ms' (onesW A)) : ms' = ms :=
  G_unique_B_proved hA h h'

theorem G_exists_B {A : ℕ} (hA : 2 ≤ A) :
    ∃ ms, runW (shiftSpecsW A true) (onesW A) ms (onesW A) :=
  G_exists_B_proved hA

theorem not_letterB_of_isS {A : ℕ} (hA : 2 ≤ A) {x : Bits} (hx : isS A x) :
    ¬ x = letterB A := by
  intro h
  subst h
  exact not_isS_boundary hA hx

theorem masksW_run_aux {A : ℕ} (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A) :
    runW (shiftSpecsW A (decide (x = letterB A))) (onesW A) (masksW A x) (onesW A) := by
  rcases hx with hxS | hxB
  · have hxB : ¬ x = letterB A := not_letterB_of_isS hA hxS
    have hdec : decide (x = letterB A) = false := by
      rw [decide_eq_false_iff_not]; exact hxB
    obtain ⟨ms₀, hrun, hdecEq⟩ := G_exists_S hA hxS
    have hex : ∃ ms : List ℕ,
        (ms, onesW A) ∈ enumW (shiftSpecsW A (decide (x = letterB A))) (onesW A) ∧
        (x = letterB A ∨ decListW A (shiftSpecsW A (decide (x = letterB A))) ms = x) := by
      refine ⟨ms₀, ?_, Or.inr ?_⟩
      · rw [hdec]
        exact ((enumW_spec _ _).2 _ _).mpr hrun
      · rw [hdec]
        exact hdecEq
    obtain ⟨m₀, hm₀eq, hm₀enum, -⟩ := masksW_head hA (Or.inl hxS) hex
    rw [hm₀eq]
    exact ((enumW_spec _ _).2 _ _).mp hm₀enum
  · subst hxB
    have hdec : decide (letterB A = letterB A) = true := by simp
    obtain ⟨msB, hrunB⟩ := G_exists_B hA
    have hex : ∃ ms : List ℕ,
        (ms, onesW A) ∈ enumW (shiftSpecsW A (decide (letterB A = letterB A))) (onesW A) ∧
        (letterB A = letterB A ∨
          decListW A (shiftSpecsW A (decide (letterB A = letterB A))) ms = letterB A) := by
      refine ⟨msB, ?_, Or.inl rfl⟩
      rw [hdec]
      exact ((enumW_spec _ _).2 _ _).mpr hrunB
    obtain ⟨m₀, hm₀eq, hm₀enum, -⟩ := masksW_head hA (Or.inr rfl) hex
    rw [hm₀eq]
    exact ((enumW_spec _ _).2 _ _).mp hm₀enum

theorem masksW_spec_run {A : ℕ} (hA : 2 ≤ A) {x : Bits} (hx : isS A x ∨ x = letterB A) :
    runW (shiftSpecsW A (decide (x = letterB A))) (onesW A) (masksW A x) (onesW A) :=
  masksW_run_aux hA x hx

theorem masksW_inj_aux {A : ℕ} (hA : 2 ≤ A) :
    Set.InjOn (masksW A) {x : Bits | isS A x ∨ x = letterB A} := by
  intro x hx y hy hEq
  rcases hx with hxS | hxB <;> rcases hy with hyS | hyB
  · -- S, S
    obtain ⟨msx, hrunx, hdecx⟩ := G_exists_S hA hxS
    have hxB' : ¬ x = letterB A := not_letterB_of_isS hA hxS
    have hdecx_bool : decide (x = letterB A) = false := by
      rw [decide_eq_false_iff_not]; exact hxB'
    have hexX : ∃ ms : List ℕ,
        (ms, onesW A) ∈ enumW (shiftSpecsW A (decide (x = letterB A))) (onesW A) ∧
        (x = letterB A ∨ decListW A (shiftSpecsW A (decide (x = letterB A))) ms = x) := by
      refine ⟨msx, ?_, Or.inr ?_⟩
      · rw [hdecx_bool]
        exact ((enumW_spec _ _).2 _ _).mpr hrunx
      · rw [hdecx_bool]
        exact hdecx
    obtain ⟨mx, hmxeq, -, hmxcond⟩ := masksW_head hA (Or.inl hxS) hexX
    obtain ⟨msy, hruny, hdecy⟩ := G_exists_S hA hyS
    have hyB' : ¬ y = letterB A := not_letterB_of_isS hA hyS
    have hdecy_bool : decide (y = letterB A) = false := by
      rw [decide_eq_false_iff_not]; exact hyB'
    have hexY : ∃ ms : List ℕ,
        (ms, onesW A) ∈ enumW (shiftSpecsW A (decide (y = letterB A))) (onesW A) ∧
        (y = letterB A ∨ decListW A (shiftSpecsW A (decide (y = letterB A))) ms = y) := by
      refine ⟨msy, ?_, Or.inr ?_⟩
      · rw [hdecy_bool]
        exact ((enumW_spec _ _).2 _ _).mpr hruny
      · rw [hdecy_bool]
        exact hdecy
    obtain ⟨my, hmyeq, -, hmycond⟩ := masksW_head hA (Or.inl hyS) hexY
    have hmx : decListW A (shiftSpecsW A (decide (x = letterB A))) mx = x := by
      rcases hmxcond with h | h
      · exact absurd h hxB'
      · exact h
    have hmy : decListW A (shiftSpecsW A (decide (y = letterB A))) my = y := by
      rcases hmycond with h | h
      · exact absurd h hyB'
      · exact h
    rw [hdecx_bool] at hmx
    rw [hdecy_bool] at hmy
    have hmm : mx = my := by rw [← hmxeq, ← hmyeq]; exact hEq
    rw [← hmx, ← hmy, hmm]
  · -- S, B : lengths differ
    exfalso
    have hrunx := masksW_run_aux hA x (Or.inl hxS)
    have hruny := masksW_run_aux hA y (Or.inr hyB)
    have hxB' : ¬ x = letterB A := not_letterB_of_isS hA hxS
    have hyBdec : decide (y = letterB A) = true := by
      rw [decide_eq_true_eq]; exact hyB
    have hdecx_bool : decide (x = letterB A) = false := by
      rw [decide_eq_false_iff_not]; exact hxB'
    rw [hdecx_bool] at hrunx
    rw [hyBdec] at hruny
    have hlx := runW_lengthW _ _ _ _ hrunx
    have hly := runW_lengthW _ _ _ _ hruny
    rw [hEq] at hlx
    rw [hlx] at hly
    have hsx : (shiftSpecsW A false).length = 2 * A - 1 := by
      have h := shiftSpecs_length (A := A) hA false
      simp only [Bool.false_eq_true, if_false, mul_zero, add_zero] at h
      exact h
    have hsy : (shiftSpecsW A true).length = 2 * A + 1 := by
      have h := shiftSpecs_length (A := A) hA true
      simp only [if_true, mul_one] at h
      calc (shiftSpecsW A true).length = 2 * A - 1 + 2 := h
        _ = 2 * A + 1 := by omega
    rw [hsx] at hly
    rw [hsy] at hly
    omega
  · -- B, S : lengths differ
    exfalso
    have hrunx := masksW_run_aux hA x (Or.inr hxB)
    have hruny := masksW_run_aux hA y (Or.inl hyS)
    have hyB' : ¬ y = letterB A := not_letterB_of_isS hA hyS
    have hxBdec : decide (x = letterB A) = true := by
      rw [decide_eq_true_eq]; exact hxB
    have hdecy_bool : decide (y = letterB A) = false := by
      rw [decide_eq_false_iff_not]; exact hyB'
    rw [hxBdec] at hrunx
    rw [hdecy_bool] at hruny
    have hlx := runW_lengthW _ _ _ _ hrunx
    have hly := runW_lengthW _ _ _ _ hruny
    rw [hEq] at hlx
    rw [hlx] at hly
    have hsx : (shiftSpecsW A true).length = 2 * A + 1 := by
      have h := shiftSpecs_length (A := A) hA true
      simp only [if_true, mul_one] at h
      calc (shiftSpecsW A true).length = 2 * A - 1 + 2 := h
        _ = 2 * A + 1 := by omega
    have hsy : (shiftSpecsW A false).length = 2 * A - 1 := by
      have h := shiftSpecs_length (A := A) hA false
      simp only [Bool.false_eq_true, if_false, mul_zero, add_zero] at h
      exact h
    rw [hsx] at hly
    rw [hsy] at hly
    omega
  · -- B, B
    rw [hxB, hyB]

theorem lettersW_aux {A : ℕ} (hA : 2 ≤ A) (big : Bool) (ms : List ℕ) :
    runW (shiftSpecsW A big) (onesW A) ms (onesW A) ↔
    ∃! x : Bits, (isS A x ∨ x = letterB A) ∧ (x = letterB A ↔ big) ∧ masksW A x = ms := by
  constructor
  · intro hrun
    cases big with
    | false =>
      obtain ⟨hS, huniq⟩ := G_classify_S hA hrun
      set x₀ := decListW A (shiftSpecsW A false) ms with hx₀def
      have hx₀B : ¬ x₀ = letterB A := not_letterB_of_isS hA hS
      have hdecx₀ : decide (x₀ = letterB A) = false := by
        rw [decide_eq_false_iff_not]; exact hx₀B
      have hex : ∃ m : List ℕ,
          (m, onesW A) ∈ enumW (shiftSpecsW A (decide (x₀ = letterB A))) (onesW A) ∧
          (x₀ = letterB A ∨ decListW A (shiftSpecsW A (decide (x₀ = letterB A))) m = x₀) := by
        refine ⟨ms, ?_, Or.inr ?_⟩
        · rw [hdecx₀]
          exact ((enumW_spec _ _).2 _ _).mpr hrun
        · rw [hdecx₀]
      obtain ⟨m₀, hm₀eq, hm₀enum, hm₀cond⟩ := masksW_head hA (Or.inl hS) hex
      rw [hdecx₀] at hm₀enum hm₀cond
      have hdecm₀ : decListW A (shiftSpecsW A false) m₀ = x₀ := by
        rcases hm₀cond with h | h
        · exact absurd h hx₀B
        · exact h
      have hm₀run : runW (shiftSpecsW A false) (onesW A) m₀ (onesW A) :=
        ((enumW_spec _ _).2 _ _).mp hm₀enum
      have hmmeq : m₀ = ms := huniq m₀ hm₀run hdecm₀
      refine ⟨x₀, ⟨Or.inl hS, ?_, ?_⟩, ?_⟩
      · constructor
        · intro h; exact absurd h hx₀B
        · intro h; simp at h
      · rw [hm₀eq, hmmeq]
      · intro y hy
        obtain ⟨hyletter, hyb, hymasks⟩ := hy
        have hyB' : ¬ y = letterB A := by
          intro hyBeq
          have := hyb.mp hyBeq
          simp at this
        have hyS : isS A y := by
          rcases hyletter with h | h
          · exact h
          · exact absurd h hyB'
        obtain ⟨msy, hruny, hdecy⟩ := G_exists_S hA hyS
        have hdecy_bool : decide (y = letterB A) = false := by
          rw [decide_eq_false_iff_not]; exact hyB'
        have hexY : ∃ m : List ℕ,
            (m, onesW A) ∈ enumW (shiftSpecsW A (decide (y = letterB A))) (onesW A) ∧
            (y = letterB A ∨ decListW A (shiftSpecsW A (decide (y = letterB A))) m = y) := by
          refine ⟨msy, ?_, Or.inr ?_⟩
          · rw [hdecy_bool]
            exact ((enumW_spec _ _).2 _ _).mpr hruny
          · rw [hdecy_bool]
            exact hdecy
        obtain ⟨m₁, hm₁eq, -, hm₁cond⟩ := masksW_head hA (Or.inl hyS) hexY
        rw [hdecy_bool] at hm₁cond
        have hdecm₁ : decListW A (shiftSpecsW A false) m₁ = y := by
          rcases hm₁cond with h | h
          · exact absurd h hyB'
          · exact h
        have hm₁ms : m₁ = ms := by rw [← hm₁eq]; exact hymasks
        rw [hx₀def, ← hdecm₁, hm₁ms]
    | true =>
      have hdecB : decide (letterB A = letterB A) = true := by simp
      have hex : ∃ m : List ℕ,
          (m, onesW A) ∈ enumW (shiftSpecsW A (decide (letterB A = letterB A))) (onesW A) ∧
          (letterB A = letterB A ∨
            decListW A (shiftSpecsW A (decide (letterB A = letterB A))) m = letterB A) := by
        refine ⟨ms, ?_, Or.inl rfl⟩
        rw [hdecB]
        exact ((enumW_spec _ _).2 _ _).mpr hrun
      obtain ⟨m₀, hm₀eq, hm₀enum, -⟩ := masksW_head hA (Or.inr rfl) hex
      rw [hdecB] at hm₀enum
      have hm₀run : runW (shiftSpecsW A true) (onesW A) m₀ (onesW A) :=
        ((enumW_spec _ _).2 _ _).mp hm₀enum
      have hmmeq : m₀ = ms := G_unique_B hA hrun hm₀run
      refine ⟨letterB A, ⟨Or.inr rfl, ?_, ?_⟩, ?_⟩
      · constructor
        · intro _; rfl
        · intro _; rfl
      · rw [hm₀eq, hmmeq]
      · intro y hy
        obtain ⟨-, hyb, -⟩ := hy
        exact hyb.mpr rfl
  · intro h
    obtain ⟨x, hx, -⟩ := h
    obtain ⟨hxletter, hxb, hm⟩ := hx
    have hdec : decide (x = letterB A) = big := by
      by_cases hxB : x = letterB A
      · have hb : big = true := hxb.mp hxB
        rw [decide_eq_true_eq.mpr hxB] at *
        exact hb.symm
      · have hb : big = false := by
          cases big with
          | false => rfl
          | true =>
            have := hxb.mpr rfl
            exact absurd this hxB
        rw [decide_eq_false_iff_not.mpr hxB] at *
        exact hb.symm
    have hrun := masksW_run_aux hA x hxletter
    rw [hdec, hm] at hrun
    exact hrun

/-- Injectivity of masks on the letter set (the generalisation of `w5_masks_inj`; for A=5 the
source is `decide +kernel`). The unrestricted version is false: non-letters and some letters
both map to `[]`. In general, filling is in bijection with the bits of the `(A-1)`-subsets,
and the forcing lemma (G) is proved in the Boxes/Codec files. -/
theorem masksW_inj {A : ℕ} (hA : 2 ≤ A) :
    Set.InjOn (masksW A) {x : Bits | isS A x ∨ x = letterB A} := by
  exact masksW_inj_aux hA

/-- The mask of every letter is indeed a filling of the shift segment (the generalisation of
`w5_mask_mem`). The letter-domain hypothesis cannot be dropped: for a non-letter,
`masksW = []` and `runW` on the empty mask is `False`. The B letter is analogous (the branch
`decide (x = letterB A) = true`). -/
theorem masksW_run {A : ℕ} (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A) :
    runW (shiftSpecsW A (decide (x = letterB A))) (onesW A) (masksW A x) (onesW A) := by
  exact masksW_run_aux hA x hx

/-- Bijection between shift-segment fillings and letters (the generalisation of `w5_letters`).
Uniqueness must be restricted to the letter set: the `masksW` of a non-letter maps only to `[]`
(or collides), so the quantifier of `∃!` is restricted to `isS ∨ =B`. -/
theorem lettersW {A : ℕ} (hA : 2 ≤ A) (big : Bool) (ms : List ℕ) :
    runW (shiftSpecsW A big) (onesW A) ms (onesW A) ↔
    ∃! x : Bits, (isS A x ∨ x = letterB A) ∧ (x = letterB A ↔ big) ∧ masksW A x = ms := by
  exact lettersW_aux hA big ms


#print axioms G_classify_S
#print axioms G_exists_S
#print axioms G_unique_B
#print axioms G_exists_B
#print axioms masksW_inj
#print axioms masksW_run
#print axioms lettersW
end ConjAW
