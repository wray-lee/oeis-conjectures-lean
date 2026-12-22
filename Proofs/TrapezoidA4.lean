import Proofs.TrapezoidA4_Span
import Proofs.TrapezoidA4_Rowmotion
import Proofs.TrapezoidA4_RowA0
import Proofs.TrapezoidA4_RowA1
import Proofs.TrapezoidA4_RowA2
import Proofs.TrapezoidA4_RowA3
import Proofs.TrapezoidA4_RowA4
import Proofs.TrapezoidA4_RowA5
import Proofs.TrapezoidA4_RowA6
import Proofs.TrapezoidA4_RowB0
import Proofs.TrapezoidA4_RowB1
import Proofs.TrapezoidA4_RowB2
import Proofs.TrapezoidA4_RowB3
import Proofs.TrapezoidA4_RowB4
import Proofs.TrapezoidA4_RowB5
import Proofs.TrapezoidA4_RowB6
import Proofs.TrapezoidA4_RowB7
import Mathlib.Tactic.IntervalCases

/-!
Down-degree homomesy for rowmotion on `J(T(4, b))`, `b ≥ 4`: the `a = 4` case of
Conjecture 6.3 of Dao, Wellman, Yost-Wolff and Zhang.
-/

namespace TrapezoidA4

open scoped BigOperators

theorem rowsA : ∀ a ≤ 6, checkRow 6 8 termsA a = true := by
  intro a ha
  interval_cases a
  exacts [checkA0, checkA1, checkA2, checkA3, checkA4, checkA5, checkA6]

theorem rowsB : ∀ a ≤ 7, checkRow 7 7 termsB a = true := by
  intro a ha
  interval_cases a
  exacts [checkB0, checkB1, checkB2, checkB3, checkB4, checkB5, checkB6, checkB7]

/-- A passed check vanishes on every ideal profile. -/
theorem value_profile {C m b : ℕ} {ts : List Term} (hC : 6 ≤ C) (hb : 4 ≤ b) (hm : m ≤ b + 3)
    (hbd : boundedTerms C ts = true) (hrow : ∀ a ≤ C, checkRow C m ts a = true)
    {p : Fin 4 → ℕ} (hp : IsIdealProfile b p) : value (X b p) ts = 0 := by
  have h1 := profile_steps hp
  have h2 := profile_bounds hb hp
  have hx : X b p = G (p 3) (p 2 - p 3) (p 1 - p 2) (p 0 - p 1) (b + 3 - p 0) := by
    unfold X G
    congr 1 <;> omega
  rw [hx]
  apply value_eq_zero hC hbd hrow <;> omega

/-- `scaledFam` is `targetFam` times `b - 4`. -/
def Fam.scale (f : Fam) : Fam := { f with w0 := -7 * f.w0, wb := f.w0 }

theorem scaledFam_eq : scaledFam = targetFam.map Fam.scale := rfl

theorem value_scale (x : ℕ → ℕ) (l : List Fam)
    (hl : (l.all fun f => decide (f.wb = 0 ∧ f.wt = 0)) = true) :
    value x ((l.map Fam.scale).map fun f => f.term 1 1) =
      ((x 5 : ℤ) - 7) * value x (l.map fun f => f.term 1 1) := by
  induction l with
  | nil => simp [value]
  | cons f l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    obtain ⟨h1, h2⟩ := of_decide_eq_true hl.1
    simp only [List.map_cons, value, ih hl.2, mul_add]
    congr 1
    have hc : evalCNF x (f.scale.term 1 1).cnf = evalCNF x (f.term 1 1).cnf := rfl
    rw [hc]
    cases evalCNF x (f.term 1 1).cnf
    · simp
    · simp only [ite_true, Fam.term, Fam.scale, Aff.val, Fam.aff, h1, h2]
      simp only [mul_zero, zero_mul, ite_self]
      ring

theorem deg_value {b : ℕ} (hb : 4 ≤ b) {p : Fin 4 → ℕ} (hp : IsIdealProfile b p) :
    value (X b p) (degFam.map fun f => f.term 1 1) = (4 + b : ℤ) * ddegProfile p := by
  have h1 := profile_steps hp
  have h2 := profile_bounds hb hp
  have hval : ∀ (P : Prop) [Decidable P] (cnf : Bool), (cnf = true ↔ P) →
      ∀ v : ℤ, v = 4 + b → (if cnf = true then v else 0) = (4 + b : ℤ) * if P then 1 else 0 := by
    intro P _ cnf h v hv
    by_cases hP : P
    · rw [ite_eq_left (h.2 hP), ite_eq_left hP, hv, mul_one]
    · rw [ite_eq_right fun hc => hP (h.1 hc), ite_eq_right hP, mul_zero]
  have hc : ∀ f : Fam, f ∈ degFam → (f.term 1 1).w.val (X b p) = 4 + b := by
    intro f hf
    simp only [degFam, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (simp [Fam.term, Fam.aff, Aff.val, X, St]; ring)
  have e1 := hval (p 0 > 0 ∧ (p 1 = 0 ∨ p 1 ≤ p 0 - 2)) (evalCNF (X b p) ((⟨1, 1, 0, 1, [], ⟨0, 1, 0⟩, ⟨5, 1, 1⟩⟩ : Fam).term 1 1).cnf) (by
    change evalCNF (X b p) [[⟨0, 2, 1, 1⟩], [⟨1, 2, 5, 2⟩],
      [⟨1, 0, 0, 1⟩, ⟨2, 2, 1, 0⟩]] = true ↔ _
    simp only [evalCNF, Atom.eval, X, St, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
      and_true]
    omega) _ (hc (⟨1, 1, 0, 1, [], ⟨0, 1, 0⟩, ⟨5, 1, 1⟩⟩ : Fam) (by simp [degFam]))
  have e2 := hval (p 1 > 0 ∧ (p 2 = 0 ∨ p 2 ≤ p 1 - 2)) (evalCNF (X b p) ((⟨1, 1, 0, 2, [], ⟨0, 2, 0⟩, ⟨5, 2, 1⟩⟩ : Fam).term 1 1).cnf) (by
    change evalCNF (X b p) [[⟨0, 3, 2, 2⟩], [⟨2, 4, 5, 2⟩],
      [⟨2, 0, 0, 1⟩, ⟨3, 2, 2, 0⟩]] = true ↔ _
    simp only [evalCNF, Atom.eval, X, St, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
      and_true]
    omega) _ (hc (⟨1, 1, 0, 2, [], ⟨0, 2, 0⟩, ⟨5, 2, 1⟩⟩ : Fam) (by simp [degFam]))
  have e3 := hval (p 2 > 0 ∧ (p 3 = 0 ∨ p 3 ≤ p 2 - 2)) (evalCNF (X b p) ((⟨1, 1, 0, 3, [], ⟨0, 3, 0⟩, ⟨5, 3, 1⟩⟩ : Fam).term 1 1).cnf) (by
    change evalCNF (X b p) [[⟨0, 4, 3, 3⟩], [⟨3, 6, 5, 2⟩],
      [⟨3, 0, 0, 1⟩, ⟨4, 2, 3, 0⟩]] = true ↔ _
    simp only [evalCNF, Atom.eval, X, St, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
      and_true]
    omega) _ (hc (⟨1, 1, 0, 3, [], ⟨0, 3, 0⟩, ⟨5, 3, 1⟩⟩ : Fam) (by simp [degFam]))
  have e4 := hval (p 3 > 0 ∧ True) (evalCNF (X b p) ((⟨1, 1, 0, 4, [], ⟨0, 4, 0⟩, ⟨5, 4, 1⟩⟩ : Fam).term 1 1).cnf) (by
    change evalCNF (X b p) [[⟨0, 5, 4, 4⟩], [⟨4, 8, 5, 2⟩]] = true ↔ _
    simp only [evalCNF, Atom.eval, X, St, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
      and_true]
    omega) _ (hc (⟨1, 1, 0, 4, [], ⟨0, 4, 0⟩, ⟨5, 4, 1⟩⟩ : Fam) (by simp [degFam]))
  rw [ddegProfile, Fin.sum_univ_four, mul_add, mul_add, mul_add]
  simp only [degFam, List.map_cons, List.map_nil, value, add_zero, ← add_assoc]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 e2) e3) e4

/-- The near-diagonal statistic is a combination of antichain toggles for `b ≥ 5`. -/
theorem target_span {b : ℕ} (hb : 5 ≤ b) :
    ToggleSpan b fun p => value (X b p) (targetFam.map fun f => f.term 1 1) := by
  refine (list_span (m := 8) (by omega) (by omega) (l := certFam) (by decide +kernel)).congr
    fun p hp => ?_
  have h := value_profile (le_refl 6) (by omega) (show 8 ≤ b + 3 by omega) boundedA rowsA hp
  rw [termsA, value_append, value_append, value_neg] at h
  linarith

/-- One integer combination of antichain toggles expresses the down-degree on all ideals. -/
theorem ddeg_span {b : ℕ} (hb : 4 ≤ b) :
    ToggleSpan b fun p => (4 + b : ℤ) * ddegProfile p - 4 * b := by
  have hcell := list_span (m := 7) hb (by omega) (l := cellFam) (by decide +kernel)
  have hscaled : ToggleSpan b fun p =>
      -((b : ℤ) - 4) * value (X b p) (targetFam.map fun f => f.term 1 1) := by
    rcases Nat.eq_or_lt_of_le hb with h | h
    · subst h
      exact ToggleSpan.zero.congr fun p _ => by norm_num
    · exact (target_span h).mul _
  refine (hcell.add hscaled).congr fun p hp => ?_
  have h := value_profile (by omega) hb (show 7 ≤ b + 3 by omega) boundedB rowsB hp
  rw [termsB, value_append, deg_value hb hp, value, value_append, value_append, value_neg,
    scaledFam_eq, value_scale _ _ (by decide)] at h
  have h5 : (X b p 5 : ℤ) = b + 3 := by simp [X, St]
  have h0 : (if evalCNF (X b p) ([] : List (List Atom)) = true then
      Aff.val ⟨12, 0, 0, 0, 0, -4⟩ (X b p) else 0) = -4 * (b : ℤ) := by
    simp [evalCNF, Aff.val, h5]
    ring
  simp only at h
  rw [h0, h5] at h
  linear_combination h

/-- The coefficients can be chosen independently of the ideal. -/
theorem uniform_toggle_identity (b : ℕ) (hb : 4 ≤ b) :
    ∃ c : Finset (TrapElem 4 b) → ℤ, ∀ I ∈ ideals b,
      (4 + b : ℤ) * (ddeg I : ℤ) - 4 * b =
        ∑ A ∈ (Finset.univ : Finset (Finset (TrapElem 4 b))).filter IsAntichain,
          c A * tdiff (profileOf I) A := by
  obtain ⟨c, hc⟩ := ddeg_span hb
  refine ⟨c, fun I hI => ?_⟩
  rw [← ddegProfile_profileOf b hb I hI]
  exact hc _ (profileOf_isIdealProfile b hb I hI)

/-- Pointwise toggle identity at an ideal profile. -/
theorem pointwise_toggle_identity (b : ℕ) (hb : 4 ≤ b) (p : Fin 4 → ℕ)
    (hp : IsIdealProfile b p) :
    ∃ c : Finset (TrapElem 4 b) → ℤ,
      (4 + b : ℤ) * (ddegProfile p) - 4 * b =
        ∑ A ∈ (Finset.univ : Finset (Finset (TrapElem 4 b))).filter IsAntichain,
          c A * tdiff p A := by
  obtain ⟨c, hc⟩ := ddeg_span hb
  exact ⟨c, hc p hp⟩

/-- Expected down-degree under every toggle-symmetric distribution. -/
theorem expected_ddeg_eq (b : ℕ) (hb : 4 ≤ b)
    (ν : Finset (TrapElem 4 b) → ℚ) (hν : IsToggleSymmetric b ν) :
    (4 + b : ℚ) * expect ν (fun I => (ddeg I : ℚ)) = 4 * b := by
  obtain ⟨c, hc⟩ := uniform_toggle_identity b hb
  obtain ⟨_, h1, h0⟩ := hν
  have key : ∑ I ∈ ideals b, ν I * ((4 + b : ℚ) * (ddeg I : ℚ) - 4 * b) = 0 := by
    have : ∀ I ∈ ideals b, ν I * ((4 + b : ℚ) * (ddeg I : ℚ) - 4 * b) =
        ∑ A ∈ (Finset.univ : Finset (Finset (TrapElem 4 b))).filter IsAntichain,
          (c A : ℚ) * (ν I * (tdiff (profileOf I) A : ℚ)) := by
      intro I hI
      have h := congrArg (fun z : ℤ => (z : ℚ)) (hc I hI)
      push_cast at h
      rw [h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_eq_zero fun A hA => ?_
    rw [← Finset.mul_sum, h0 A (Finset.mem_filter.1 hA).2, mul_zero]
  have h2 : ∑ I ∈ ideals b, ν I * ((4 + b : ℚ) * (ddeg I : ℚ) - 4 * b) =
      (4 + b : ℚ) * expect ν (fun I => (ddeg I : ℚ)) - 4 * b * ∑ I ∈ ideals b, ν I := by
    rw [expect, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun I _ => by ring
  rw [h2, h1] at key
  linarith

/-- The down-degree is `4b / (4 + b)`-mesic under rowmotion on `J(T(4, b))`. -/
theorem ddeg_mesic (b : ℕ) (hb : 4 ≤ b) (I : Finset (TrapElem 4 b))
    (hI : I ∈ ideals b) :
    (4 + b : ℤ) * (∑ J ∈ orbitOf b I, (ddeg J : ℤ)) =
      4 * b * (orbitOf b I).card := by
  obtain ⟨c, hc⟩ := uniform_toggle_identity b hb
  have key : ∑ J ∈ orbitOf b I, ((4 + b : ℤ) * (ddeg J : ℤ) - 4 * b) = 0 := by
    rw [Finset.sum_congr rfl fun J hJ => hc J (orbitOf_subset hI hJ), Finset.sum_comm]
    refine Finset.sum_eq_zero fun A _ => ?_
    rw [← Finset.mul_sum, sum_orbit_tdiff hb hI, mul_zero]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at key
  linarith

/-- Orbit-average form for the trapezoid `T_{4, b+4}` in the indexing of Hopkins. -/
theorem hopkins_orbit_average (b : ℕ) (hb : 4 ≤ b) (I : Finset (TrapElem 4 b))
    (hI : I ∈ ideals b) :
    (4 + b : ℤ) * (∑ J ∈ orbitOf b I, (ddeg J : ℤ)) =
      4 * b * (orbitOf b I).card := ddeg_mesic b hb I hI

end TrapezoidA4
