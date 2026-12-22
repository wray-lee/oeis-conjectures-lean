import Proofs.LehmerChar_General
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Integrality of the six tail coefficients and the total-count divisibility
bridge for single vincular patterns under Lehmer code rotation.

Everything here holds for every length `k ≥ 4` and every adjacency mask.
The two exported bridges are:

* `factorial_dvd_of_homomesic`: homomesy forces
  `k! ∣ orbitPeriod n * (number of placements)`, where the placement count
  is `(n - k + B).choose B` with `B = blocksBefore (maskOf adj) k`;
* `coeffInt_le`: the scaled coefficients `k! * D * c` (with
  `D = (k + 1) * (k + 2)`) are integers of absolute value at most `D`.

Together with the quadratic forms of `LehmerChar_General` these give the
root bound `n - k ≤ 4 * (k + 2) ^ 3` and the `2`-adic obstruction used for
large `k`; both are usable for the remaining small lengths as well.
-/

namespace LehmerHomomesy

open Classical in
/-- Numerator sum over `S_r`: the sum of `chiR` over the matching
permutations, as an integer. -/
noncomputable def matchSum {k r : ℕ} (pat : Equiv.Perm (Fin k))
    (g : Fin k → Fin r) (p0 p1 p2 p3 : Fin r) : ℤ :=
  ∑ ρ ∈ Finset.univ.filter (fun ρ => MatchesR pat ρ g),
    (if chiR p0 p1 p2 p3 ρ = 1 then 1 else -1 : ℤ)

/-! ### The scaled coefficients -/

/-- The scaling factor `(k + 1) * (k + 2)`. -/
def scaleD (k : ℕ) : ℕ := (k + 1) * (k + 2)

/-- The integer behind the class with used-tail set `S`:
`k! * D * patCoeff pat S`, shown below to be an integer. -/
noncomputable def coeffInt {k : ℕ} (pat : Equiv.Perm (Fin k)) (S : Finset ℕ) : ℤ :=
  ⌊(k.factorial : ℚ) * (scaleD k : ℚ) * patCoeff pat S⌋

open Classical in
/-- Each `chiR` value is `1` or `-1`, so the integer `matchSum` agrees with
the rational summand sum. -/
lemma matchSum_cast {k r : ℕ} (pat : Equiv.Perm (Fin k))
    (g : Fin k → Fin r) (p0 p1 p2 p3 : Fin r) :
    (matchSum pat g p0 p1 p2 p3 : ℚ) =
      ∑ ρ : Equiv.Perm (Fin r),
        (if MatchesR pat ρ g then chiR p0 p1 p2 p3 ρ else 0) := by
  classical
  unfold matchSum
  rw [Int.cast_sum]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ρ _
  have hterm : (((if chiR p0 p1 p2 p3 ρ = 1 then (1 : ℤ) else (-1 : ℤ))) : ℚ) =
      chiR p0 p1 p2 p3 ρ := by
    rcases chiR_eq_one_or_neg_one p0 p1 p2 p3 ρ with h | h
    · simp [h]
    · have hne : chiR p0 p1 p2 p3 ρ ≠ 1 := by
        rw [h]; norm_num
      rw [if_neg hne, h]
      simp
  push_cast
  exact hterm

open Classical in
/-- The matching-set cardinality in `ℚ`: `r! / k!` when `g` is injective. -/
lemma card_matchesR_rat {k r : ℕ} (pat : Equiv.Perm (Fin k))
    (g : Fin k → Fin r) (hg : Function.Injective g) :
    ((Finset.univ.filter (fun ρ => MatchesR pat ρ g)).card : ℚ) =
      (r.factorial : ℚ) / (k.factorial : ℚ) := by
  classical
  have hfactk : (k.factorial : ℚ) ≠ 0 := by
    have hpos : 0 < k.factorial := Nat.factorial_pos k
    exact_mod_cast hpos.ne'
  have hterm : ∀ ρ : Equiv.Perm (Fin r),
      (if MatchesR pat ρ g then (1 : ℚ) else 0) =
        (fun τ : Equiv.Perm (Fin k) => if τ = pat then (1 : ℚ) else 0)
          (stdPerm ⟨g, hg⟩ ρ) := by
    intro ρ
    by_cases hm : MatchesR pat ρ g
    · have hτ : stdPerm ⟨g, hg⟩ ρ = pat := by
        apply Equiv.Perm.ext
        intro x
        apply Fin.ext
        have e1 : (stdPerm ⟨g, hg⟩ ρ x).val =
            (Finset.univ.filter (fun b => ρ (g b) < ρ (g x))).card := rfl
        have e2 : (pat x).val =
            (Finset.univ.filter (fun b => pat b < pat x)).card :=
          perm_apply_val_eq_card_filter pat x
        rw [e1, e2]
        apply Finset.card_bij (fun b _ => b)
        · intro b hb
          rw [Finset.mem_filter] at hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (hm b x).mp hb.2⟩
        · intro b₁ _ b₂ _ hbb
          exact hbb
        · intro y hy
          rw [Finset.mem_filter] at hy
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, (hm y x).mpr hy.2⟩, rfl⟩
      rw [if_pos hm]
      show (1 : ℚ) = if stdPerm ⟨g, hg⟩ ρ = pat then (1 : ℚ) else 0
      rw [if_pos hτ]
    · have hτ : stdPerm ⟨g, hg⟩ ρ ≠ pat := by
        intro hτ
        apply hm
        intro a b
        have hlt := stdPerm_lt_iff ⟨g, hg⟩ ρ a b
        rw [hτ] at hlt
        exact hlt.symm
      rw [if_neg hm]
      show (0 : ℚ) = if stdPerm ⟨g, hg⟩ ρ = pat then (1 : ℚ) else 0
      rw [if_neg hτ]
  have hsum : (∑ ρ : Equiv.Perm (Fin r),
        if MatchesR pat ρ g then (1 : ℚ) else 0) =
      (r.factorial : ℚ) / (k.factorial : ℚ) := by
    rw [Finset.sum_congr rfl (fun ρ _ => hterm ρ),
      sum_perm_eq_mul_sum_perm ⟨g, hg⟩
        (fun τ : Equiv.Perm (Fin k) => if τ = pat then (1 : ℚ) else 0)]
    have hsingle : (∑ τ : Equiv.Perm (Fin k),
        if τ = pat then (1 : ℚ) else 0) = 1 := by
      rw [Finset.sum_eq_single pat
        (by intro τ _ hne; exact if_neg hne)
        (by intro hmem; simp at hmem)]
      exact if_pos rfl
    rw [hsingle, mul_one]
  have hcardcast : ((Finset.univ.filter
        (fun ρ => MatchesR pat ρ g)).card : ℚ) =
      ∑ ρ : Equiv.Perm (Fin r),
        if MatchesR pat ρ g then (1 : ℚ) else 0 :=
    Finset.natCast_card_filter _ _
  rw [hcardcast, hsum]

/-- `r! ∣ k! * D` when `r ≤ k + 2`, in `ℕ`. -/
lemma factorial_dvd_mul_scaleD {k r : ℕ} (hr : r ≤ k + 2) :
    r.factorial ∣ k.factorial * scaleD k := by
  unfold scaleD
  rcases le_or_gt r k with hrk | hrk
  · obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hrk
    -- `k! = r! * c`, so `k! * (k+1)(k+2) = r! * (c * (k+1) * (k+2))`.
    refine ⟨c * (k + 1) * (k + 2), ?_⟩
    rw [hc]
    ring
  · have hr1 : r = k + 1 ∨ r = k + 2 := by omega
    rcases hr1 with rfl | rfl
    · refine ⟨k + 2, ?_⟩
      have h1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      rw [h1]
      ring
    · refine ⟨1, ?_⟩
      have h1 : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [h1]
      ring

/-- The integrality identity for one class: `k! * D * c` equals a concrete
integer built from the matching sum. -/
lemma scaled_eq_matchSum {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k))
    (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4) (hSpos : 2 ≤ S.card) :
    ∃ M : ℤ, (k.factorial : ℚ) * (scaleD k : ℚ) * patCoeff pat S = M := by
  classical
  obtain ⟨idx0, hmono0, hpat0⟩ :=
    exists_idx_pattern_ref (k := k) S hS4
    (by
      have hsub : S ⊆ Finset.range 4 := fun t ht => Finset.mem_range.mpr (hS4 t ht)
      have hcard : S.card ≤ (Finset.range 4).card := Finset.card_le_card hsub
      simp only [Finset.card_range] at hcard
      omega)
    (by omega : 0 < S.card)
  have htail : tailCoeff (show 4 ≤ k + 4 by omega) pat idx0 = patCoeff pat S :=
    tailCoeff_eq_patCoeff (show 4 ≤ k + 4 by omega) pat S hS4
      (by
        have hsub : S ⊆ Finset.range 4 := fun t ht => Finset.mem_range.mpr (hS4 t ht)
        have hcard : S.card ≤ (Finset.range 4).card := Finset.card_le_card hsub
        simp only [Finset.card_range] at hcard
        omega)
      (by omega : 0 < S.card) idx0 hmono0 hpat0
  have hrform : tailCard (show 4 ≤ k + 4 by omega) idx0 = k + 4 - S.card := by
    rw [tailCard_eq_add _ _ hmono0]
    congr 1
    apply Finset.card_bij (fun t _ => t)
    · intro t ht
      have ht4 : t < 4 := lt_four_of_mem_usedTail idx0 t ht
      rw [mem_usedTail idx0 t ht4] at ht
      exact (hpat0 t ht4).mp ht
    · intro t₁ _ t₂ _ h
      exact h
    · intro t ht
      have ht4 : t < 4 := hS4 t ht
      exact ⟨t, (mem_usedTail idx0 t ht4).mpr ((hpat0 t ht4).mpr ht), rfl⟩
  have hr_le : tailCard (show 4 ≤ k + 4 by omega) idx0 ≤ k + 2 := by
    rw [hrform]
    have h1 : 1 ≤ S.card := by omega
    omega
  have hr_ge : 2 ≤ S.card := hSpos
  obtain ⟨c, hc⟩ := factorial_dvd_mul_scaleD hr_le
  refine ⟨(c : ℤ) * matchSum pat (posOfIdx (show 4 ≤ k + 4 by omega) idx0)
    (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
    (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
    (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
    (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)), ?_⟩
  rw [← htail, tailCoeff_eq_div_sum]
  have hfactr : ((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) ≠ 0 := by
    have hpos : 0 < (tailCard (show 4 ≤ k + 4 by omega) idx0).factorial :=
      Nat.factorial_pos _
    exact_mod_cast hpos.ne'
  have hsum_eq : (∑ ρ : Equiv.Perm (Fin (tailCard (show 4 ≤ k + 4 by omega) idx0)),
        summandR (show 4 ≤ k + 4 by omega) pat idx0 ρ) =
      (matchSum pat (posOfIdx (show 4 ≤ k + 4 by omega) idx0)
        (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)) : ℚ) := by
    rw [matchSum_cast]
    apply Finset.sum_congr rfl
    intro ρ _
    unfold summandR
    split_ifs <;> simp_all
  rw [hsum_eq]
  have hc0 : (c : ℚ) ≠ 0 := by
    have hpos : 0 < c := by
      by_contra hcz
      push_neg at hcz
      have hc0' : c = 0 := by omega
      rw [hc0'] at hc
      simp only [mul_zero] at hc
      have h1 : 0 < k.factorial * scaleD k :=
        Nat.mul_pos (Nat.factorial_pos k) (by unfold scaleD; positivity)
      omega
    exact_mod_cast hpos.ne'
  have hcQ : (((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℕ) : ℚ) =
      (k.factorial : ℚ) * (scaleD k : ℚ) / (c : ℚ) := by
    have hcast : ((k.factorial * scaleD k : ℕ) : ℚ) =
        (((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial * c : ℕ) : ℚ) := by exact_mod_cast hc
    push_cast at hcast
    rw [eq_div_iff hc0]
    linarith [hcast]
  rw [hcQ]
  have hD0 : ((scaleD k : ℚ)) ≠ 0 := by
    have hpos : 0 < scaleD k := by unfold scaleD; positivity
    exact_mod_cast hpos.ne'
  push_cast
  field_simp [hD0, hc0]

/-- `k! * D * c` is an integer for every class `S` with `|S| ≥ 2`. -/
lemma scaled_int {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k))
    (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4) (hS2 : 2 ≤ S.card) :
    ∃ M : ℤ, (k.factorial : ℚ) * (scaleD k : ℚ) * patCoeff pat S = M :=
  scaled_eq_matchSum hk pat S hS4 (by omega)

/-- `|k! * c| ≤ 1` for every class, from the matching-set count. -/
lemma abs_scaled_le_one {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k))
    (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4) (hSpos : 0 < S.card) :
    |(k.factorial : ℚ) * patCoeff pat S| ≤ 1 := by
  classical
  obtain ⟨idx0, hmono0, hpat0⟩ :=
    exists_idx_pattern_ref (k := k) S hS4
    (by
      have hsub : S ⊆ Finset.range 4 := fun t ht => Finset.mem_range.mpr (hS4 t ht)
      have hcard : S.card ≤ (Finset.range 4).card := Finset.card_le_card hsub
      simp only [Finset.card_range] at hcard
      omega)
    (by omega : 0 < S.card)
  have htail : tailCoeff (show 4 ≤ k + 4 by omega) pat idx0 = patCoeff pat S :=
    tailCoeff_eq_patCoeff (show 4 ≤ k + 4 by omega) pat S hS4
      (by
        have hsub : S ⊆ Finset.range 4 := fun t ht => Finset.mem_range.mpr (hS4 t ht)
        have hcard : S.card ≤ (Finset.range 4).card := Finset.card_le_card hsub
        simp only [Finset.card_range] at hcard
        omega)
      hSpos idx0 hmono0 hpat0
  rw [← htail, tailCoeff_eq_div_sum]
  have hfactk : (k.factorial : ℚ) ≠ 0 := by
    have hpos : 0 < k.factorial := Nat.factorial_pos k
    exact_mod_cast hpos.ne'
  have hfactr : ((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) ≠ 0 := by
    have hpos : 0 < (tailCard (show 4 ≤ k + 4 by omega) idx0).factorial := Nat.factorial_pos _
    exact_mod_cast hpos.ne'
  have hcard := card_matchesR_div (show 4 ≤ k + 4 by omega) pat idx0 hmono0
  have hsum_eq : ((∑ ρ : Equiv.Perm (Fin (tailCard (show 4 ≤ k + 4 by omega) idx0)),
        summandR (show 4 ≤ k + 4 by omega) pat idx0 ρ) : ℚ) =
      ∑ ρ : Equiv.Perm (Fin (tailCard (show 4 ≤ k + 4 by omega) idx0)),
        (if MatchesR pat ρ (posOfIdx (show 4 ≤ k + 4 by omega) idx0) then
          chiR (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
            (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
            (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
            (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)) ρ else 0) := by
    apply Finset.sum_congr rfl
    intro ρ _
    unfold summandR
    split_ifs <;> simp_all
  have hbound : |(∑ ρ ∈ Finset.univ.filter (fun ρ => MatchesR pat ρ
          (posOfIdx (show 4 ≤ k + 4 by omega) idx0)),
        chiR (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
          (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
          (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
          (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)) ρ)| ≤
      ((Finset.univ.filter (fun ρ => MatchesR pat ρ
          (posOfIdx (show 4 ≤ k + 4 by omega) idx0))).card : ℚ) := by
    have hstep1 := Finset.abs_sum_le_sum_abs
      (s := Finset.univ.filter (fun ρ => MatchesR pat ρ
        (posOfIdx (show 4 ≤ k + 4 by omega) idx0)))
      (f := fun ρ => chiR (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)) ρ)
    have hstep2 : (∑ ρ ∈ Finset.univ.filter (fun ρ => MatchesR pat ρ
          (posOfIdx (show 4 ≤ k + 4 by omega) idx0)),
        |chiR (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
          (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
          (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
          (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)) ρ|) =
        ((Finset.univ.filter (fun ρ => MatchesR pat ρ
          (posOfIdx (show 4 ≤ k + 4 by omega) idx0))).card : ℚ) := by
      have hcong : (∑ ρ ∈ Finset.univ.filter (fun ρ => MatchesR pat ρ
            (posOfIdx (show 4 ≤ k + 4 by omega) idx0)),
          |chiR (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
            (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
            (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
            (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)) ρ|) =
          ∑ _ρ ∈ Finset.univ.filter (fun ρ => MatchesR pat ρ
            (posOfIdx (show 4 ≤ k + 4 by omega) idx0)), (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro ρ _
        rcases chiR_eq_one_or_neg_one _ _ _ _ ρ with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      rw [hcong, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact le_trans hstep1 (le_of_eq hstep2)
  have hsumabs : |(∑ ρ : Equiv.Perm (Fin (tailCard (show 4 ≤ k + 4 by omega) idx0)),
        (if MatchesR pat ρ (posOfIdx (show 4 ≤ k + 4 by omega) idx0) then
          chiR (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
            (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
            (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
            (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)) ρ else 0))| ≤
      ((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) / (k.factorial : ℚ) := by
    rw [← Finset.sum_filter]
    rw [hcard] at hbound
    exact hbound
  have hfactkpos : (0 : ℚ) < (k.factorial : ℚ) := by
    have hpos : 0 < k.factorial := Nat.factorial_pos k
    exact_mod_cast hpos
  have hfactrpos : (0 : ℚ) < ((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) := by
    have hpos : 0 < (tailCard (show 4 ≤ k + 4 by omega) idx0).factorial := Nat.factorial_pos _
    exact_mod_cast hpos
  rw [← hsum_eq] at hsumabs
  have htarget : (k.factorial : ℚ) *
      ((∑ ρ : Equiv.Perm (Fin (tailCard (show 4 ≤ k + 4 by omega) idx0)),
        summandR (show 4 ≤ k + 4 by omega) pat idx0 ρ) / ((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ)) =
      ((∑ ρ : Equiv.Perm (Fin (tailCard (show 4 ≤ k + 4 by omega) idx0)),
        summandR (show 4 ≤ k + 4 by omega) pat idx0 ρ)) * (k.factorial : ℚ) /
        ((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) := by ring
  rw [htarget]
  rw [abs_div, abs_of_pos hfactrpos]
  have habs2 : |(∑ ρ : Equiv.Perm (Fin (tailCard (show 4 ≤ k + 4 by omega) idx0)),
        summandR (show 4 ≤ k + 4 by omega) pat idx0 ρ) * (k.factorial : ℚ)| =
      |(∑ ρ : Equiv.Perm (Fin (tailCard (show 4 ≤ k + 4 by omega) idx0)),
        summandR (show 4 ≤ k + 4 by omega) pat idx0 ρ)| * (k.factorial : ℚ) := by
    rw [abs_mul, abs_of_pos hfactkpos]
  rw [habs2]
  have hle : |(∑ ρ : Equiv.Perm (Fin (tailCard (show 4 ≤ k + 4 by omega) idx0)),
        summandR (show 4 ≤ k + 4 by omega) pat idx0 ρ)| * (k.factorial : ℚ) /
        ((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) ≤
      (((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) / (k.factorial : ℚ)) * (k.factorial : ℚ) /
        ((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hfactrpos)
    exact mul_le_mul_of_nonneg_right hsumabs (le_of_lt hfactkpos)
  have heq1 : (((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) / (k.factorial : ℚ)) * (k.factorial : ℚ) /
      ((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) = 1 := by
    field_simp
  linarith [hle, heq1.le]

open Classical in
/-- The integer `coeffInt` is bounded by `D` in absolute value. -/
lemma coeffInt_le {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k))
    (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4) (hS2 : 2 ≤ S.card) :
    (coeffInt pat S).natAbs ≤ scaleD k := by
  have hval := scaled_eq_matchSum hk pat S hS4 (by omega)
  obtain ⟨M, hM⟩ := hval
  have hbound := abs_scaled_le_one hk pat S hS4 (by omega)
  have hD0 : (0 : ℚ) ≤ (scaleD k : ℚ) := by positivity
  have hscaled : |(k.factorial : ℚ) * (scaleD k : ℚ) * patCoeff pat S| ≤
      (scaleD k : ℚ) := by
    rw [show |(k.factorial : ℚ) * (scaleD k : ℚ) * patCoeff pat S| =
      (scaleD k : ℚ) * |(k.factorial : ℚ) * patCoeff pat S| by
      have hf1 : |(k.factorial : ℚ)| = (k.factorial : ℚ) :=
        abs_of_nonneg (by positivity)
      have hf2 : |(scaleD k : ℚ)| = (scaleD k : ℚ) := abs_of_nonneg hD0
      simp only [abs_mul, hf1, hf2]
      ring]
    exact mul_le_of_le_one_right hD0 hbound
  have hMnat : (M.natAbs : ℚ) ≤ (scaleD k : ℚ) := by
    have hcast : ((M.natAbs : ℤ) : ℚ) = |(M : ℚ)| := by
      rw [← Int.cast_abs, Int.natCast_natAbs]
    rw [show (M.natAbs : ℚ) = ((M.natAbs : ℤ) : ℚ) by simp, hcast, ← hM]
    exact hscaled
  have hInt : coeffInt pat S = M := by
    unfold coeffInt
    rw [hM]
    exact Int.floor_intCast M
  rw [hInt]
  exact_mod_cast hMnat

/-! ### Total count and the divisibility bridge -/

open Classical in
/-- `Σ_σ occGen pat adj σ = (#placements) * n! / k!`, in `ℚ`. -/
lemma sum_occGen_eq {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) :
    (∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℚ)) =
      ((Finset.univ.filter (fun idx : Fin k → Fin n =>
          StrictMono idx ∧ Respects adj idx)).card : ℚ) *
        ((n.factorial : ℚ) / (k.factorial : ℚ)) := by
  classical
  have hn4 : 4 ≤ n := by omega
  have hcardσ : ∀ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℚ) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n =>
          StrictMono idx ∧ Respects adj idx),
        (if Matches pat σ idx then (1 : ℚ) else 0) := by
    intro σ
    have hset : (Finset.univ.filter (isOccGen pat adj σ)) =
        (Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx)).filter
          (fun idx => Matches pat σ idx) := by
      ext idx
      constructor
      · intro hidx
        rw [Finset.mem_filter] at hidx ⊢
        obtain ⟨-, hocc⟩ := hidx
        obtain ⟨h1, h2, h3⟩ := hocc
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ idx, h1, h2⟩, h3⟩
      · intro hidx
        rw [Finset.mem_filter] at hidx ⊢
        obtain ⟨hmem, h3⟩ := hidx
        rw [Finset.mem_filter] at hmem
        obtain ⟨-, h1, h2⟩ := hmem
        exact ⟨Finset.mem_univ idx, h1, h2, h3⟩
    unfold occGen
    rw [hset, Finset.card_filter]
    push_cast
    rfl
  rw [Finset.sum_congr rfl (fun σ _ => by rw [hcardσ σ])]
  rw [Finset.sum_comm]
  have hconst : ((Finset.univ.filter (fun idx : Fin k → Fin n =>
        StrictMono idx ∧ Respects adj idx)).card : ℚ) *
      ((n.factorial : ℚ) / (k.factorial : ℚ)) =
      ∑ _idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n =>
        StrictMono idx ∧ Respects adj idx),
        ((n.factorial : ℚ) / (k.factorial : ℚ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  apply Finset.sum_congr rfl
  intro idx hidx
  rw [Finset.mem_filter] at hidx
  obtain ⟨_, hmono, _⟩ := hidx
  -- Count of `σ` matching at `idx`: `n! / k!` via standardization.
  set ιe : Fin k ↪ Fin n := ⟨idx, hmono.injective⟩ with hιdef
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (if Matches pat σ idx then (1 : ℚ) else 0) =
        (fun τ : Equiv.Perm (Fin k) => if τ = pat then (1 : ℚ) else 0)
          (stdPerm ιe σ) := by
    intro σ
    by_cases hm : Matches pat σ idx
    · have hτ : stdPerm ιe σ = pat := by
        apply Equiv.Perm.ext
        intro x
        apply Fin.ext
        have e1 : (stdPerm ιe σ x).val =
            (Finset.univ.filter (fun b => σ (idx b) < σ (idx x))).card := rfl
        have e2 : (pat x).val =
            (Finset.univ.filter (fun b => pat b < pat x)).card :=
          perm_apply_val_eq_card_filter pat x
        rw [e1, e2]
        apply Finset.card_bij (fun b _ => b)
        · intro b hb
          rw [Finset.mem_filter] at hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (hm b x).mp hb.2⟩
        · intro b₁ _ b₂ _ hbb
          exact hbb
        · intro y hy
          rw [Finset.mem_filter] at hy
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, (hm y x).mpr hy.2⟩, rfl⟩
      rw [if_pos hm]
      show (1 : ℚ) = if stdPerm ιe σ = pat then (1 : ℚ) else 0
      rw [if_pos hτ]
    · have hτ : stdPerm ιe σ ≠ pat := by
        intro hτ
        apply hm
        intro a b
        have hlt := stdPerm_lt_iff ιe σ a b
        have hιe : ∀ x : Fin k, ιe x = idx x := fun x => rfl
        rw [hιe a, hιe b] at hlt
        rw [hτ] at hlt
        exact hlt.symm
      rw [if_neg hm]
      show (0 : ℚ) = if stdPerm ιe σ = pat then (1 : ℚ) else 0
      rw [if_neg hτ]
  have hsum := sum_perm_eq_mul_sum_perm ιe
    (fun τ : Equiv.Perm (Fin k) => if τ = pat then (1 : ℚ) else 0)
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  rw [hsum]
  have hsingle : (∑ τ : Equiv.Perm (Fin k),
      if τ = pat then (1 : ℚ) else 0) = 1 := by
    rw [Finset.sum_eq_single pat
      (by intro τ _ hne; exact if_neg hne)
      (by intro hmem; simp at hmem)]
    exact if_pos rfl
  rw [hsingle, mul_one]

open Classical in
/-- The filtered placement finset is `placeSet (maskOf adj) k n n`. -/
lemma placements_filter_eq_placeSet {n k : ℕ} (adj : Fin (k - 1) → Bool) :
    (Finset.univ.filter (fun idx : Fin k → Fin n =>
        StrictMono idx ∧ Respects adj idx)) =
      placeSet (maskOf adj) k n n := by
  classical
  ext idx
  rw [Finset.mem_filter, mem_placeSet]
  constructor
  · rintro ⟨_, hmono, hresp⟩
    refine ⟨hmono, ?_, ?_⟩
    · exact (resp_maskOf_iff_respects adj idx).mpr hresp
    · intro a
      exact (idx a).2
  · rintro ⟨hmono, hresp, -⟩
    refine ⟨Finset.mem_univ _, hmono, ?_⟩
    exact (resp_maskOf_iff_respects adj idx).mp hresp

open Classical in
/-- The placement count is `(n - k + B).choose B`. -/
lemma placements_card_eq_choose {n k : ℕ} (hkn : k ≤ n)
    (adj : Fin (k - 1) → Bool) :
    (Finset.univ.filter (fun idx : Fin k → Fin n =>
        StrictMono idx ∧ Respects adj idx)).card =
      (n - k + blocksBefore (maskOf adj) k).choose (blocksBefore (maskOf adj) k) := by
  rw [placements_filter_eq_placeSet]
  have hA : A (maskOf adj) k n n =
      (placeSet (maskOf adj) k n n).card := rfl
  rw [← hA, A_eq_choose _ k n n (le_refl n)]
  rw [if_pos (by omega : k ≤ n)]

/-- The `2`-adic valuation of the orbit period is `Nat.log 2 n`. -/
lemma orbitPeriod_factorization_two (n : ℕ) :
    (orbitPeriod n).factorization 2 = Nat.log 2 n := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have hdef : orbitPeriod n = Nat.lcmUpto n := rfl
  rw [hdef, Nat.factorization_lcmUpto n h2]

/-- The divisibility bridge: homomesy forces
`k! ∣ orbitPeriod n * (#placements)`. -/
lemma factorial_dvd_of_homomesic {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    k.factorial ∣ orbitPeriod n *
      (n - k + blocksBefore (maskOf adj) k).choose (blocksBefore (maskOf adj) k) := by
  classical
  have hfactk0 : k.factorial ≠ 0 := (Nat.factorial_pos k).ne'
  have hfactn0 : n.factorial ≠ 0 := (Nat.factorial_pos n).ne'
  have hPpos : 0 < orbitPeriod n := orbitPeriod_pos n
  -- The double count, in `ℤ`.
  set A : ℤ := ∑ j ∈ Finset.range (orbitPeriod n),
    (occGen pat adj ((lehmerRot ^ j) 1) : ℤ) with hAdef
  have hconst := (isHomomesicZ_iff_sum_eq _).mp hhom
  have hdouble : (orbitPeriod n : ℤ) *
        (∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ)) =
      (n.factorial : ℤ) * A := by
    calc (orbitPeriod n : ℤ) *
          (∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ))
        = ∑ j ∈ Finset.range (orbitPeriod n),
            ∑ σ : Equiv.Perm (Fin n), (occGen pat adj ((lehmerRot ^ j) σ) : ℤ) := by
          have hbij : ∀ j : ℕ, (∑ σ : Equiv.Perm (Fin n),
                (occGen pat adj ((lehmerRot ^ j) σ) : ℤ)) =
              ∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ) :=
            fun j => Equiv.sum_comp (lehmerRot ^ j) (fun σ => (occGen pat adj σ : ℤ))
          simp only [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Finset.range (orbitPeriod n),
            (occGen pat adj ((lehmerRot ^ j) σ) : ℤ) := Finset.sum_comm
      _ = ∑ _σ : Equiv.Perm (Fin n), A :=
          Finset.sum_congr rfl (fun σ _ => hconst σ 1)
      _ = (n.factorial : ℤ) * A := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  -- Total count in `ℚ`, transported to `ℤ`.
  have htotalQ := sum_occGen_eq hk hn pat adj
  rw [placements_card_eq_choose hn adj] at htotalQ
  set N : ℕ := (n - k + blocksBefore (maskOf adj) k).choose
    (blocksBefore (maskOf adj) k) with hNdef
  have hfactkQ : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast hfactk0
  have hfactnQ : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast hfactn0
  have htotalZ : (∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ)) * (k.factorial : ℤ) =
      (N : ℤ) * (n.factorial : ℤ) := by
    have hcast : ((∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ)) : ℚ) =
        ∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℚ) := by
      push_cast
      rfl
    have hcast2 : ((∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ)) * (k.factorial : ℤ) : ℚ) =
        ((N : ℤ) * (n.factorial : ℤ) : ℚ) := by
      have e1 : ((∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ)) * (k.factorial : ℤ) : ℚ) =
          (∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℚ)) * (k.factorial : ℚ) := by
        have h1 : (((∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ)) : ℚ)) =
            ∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℚ) := hcast
        have h2 : (((k.factorial : ℤ)) : ℚ) = ((k.factorial : ℕ) : ℚ) := by simp
        calc ((∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ)) * (k.factorial : ℤ) : ℚ)
            = (((∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ)) : ℚ)) *
              (((k.factorial : ℤ)) : ℚ) := by push_cast; ring
          _ = (∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℚ)) * (k.factorial : ℚ) := by
              rw [h1, h2]
      have e2 : ((N : ℤ) * (n.factorial : ℤ) : ℚ) =
          (N : ℚ) * (n.factorial : ℚ) := by simp
      rw [e1, e2, htotalQ]
      field_simp
    exact_mod_cast hcast2
  have hdoubleZ : (orbitPeriod n : ℤ) * ((N : ℤ) * (n.factorial : ℤ)) =
      (n.factorial : ℤ) * A * (k.factorial : ℤ) := by
    have e1 : (orbitPeriod n : ℤ) * ((∑ σ : Equiv.Perm (Fin n),
        (occGen pat adj σ : ℤ)) * (k.factorial : ℤ)) =
        (orbitPeriod n : ℤ) * ((N : ℤ) * (n.factorial : ℤ)) := by
      rw [htotalZ]
    have e2 : (orbitPeriod n : ℤ) * ((∑ σ : Equiv.Perm (Fin n),
        (occGen pat adj σ : ℤ)) * (k.factorial : ℤ)) =
        (n.factorial : ℤ) * A * (k.factorial : ℤ) := by
      have h := congrArg (fun x : ℤ => x * (k.factorial : ℤ)) hdouble
      have e : (orbitPeriod n : ℤ) * ((∑ σ : Equiv.Perm (Fin n),
          (occGen pat adj σ : ℤ)) * (k.factorial : ℤ)) =
          ((orbitPeriod n : ℤ) * (∑ σ : Equiv.Perm (Fin n),
            (occGen pat adj σ : ℤ))) * (k.factorial : ℤ) := by ring
      rw [e, h]
    rw [← e1, e2]
  have hcancel : (orbitPeriod n : ℤ) * (N : ℤ) = A * (k.factorial : ℤ) := by
    have h := hdoubleZ
    have hfactnZ : ((n.factorial : ℤ)) ≠ 0 := by exact_mod_cast hfactn0
    apply mul_left_cancel₀ hfactnZ
    linarith [h]
  have hcast : ((k.factorial : ℤ)) ∣ ((orbitPeriod n * N : ℕ) : ℤ) := by
    refine ⟨A, ?_⟩
    push_cast
    rw [hcancel]
    ring
  have hdvd : k.factorial ∣ orbitPeriod n * N := by
    exact_mod_cast hcast
  exact hdvd

/-- The `2`-adic consequence: `v₂(k!) ≤ log₂ n + log₂ (m + B)`. -/
lemma factorization_factorial_le_of_homomesic {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    (k.factorial).factorization 2 ≤
      Nat.log 2 n + Nat.log 2 (n - k + blocksBefore (maskOf adj) k) := by
  have hdvd := factorial_dvd_of_homomesic hk hn pat adj hhom
  have hP0 : orbitPeriod n ≠ 0 := (orbitPeriod_pos n).ne'
  have hN0 : (n - k + blocksBefore (maskOf adj) k).choose
      (blocksBefore (maskOf adj) k) ≠ 0 := by
    apply Nat.choose_ne_zero
    omega
  have hprod0 : orbitPeriod n *
      (n - k + blocksBefore (maskOf adj) k).choose (blocksBefore (maskOf adj) k) ≠ 0 :=
    mul_ne_zero hP0 hN0
  have hfact0 : k.factorial ≠ 0 := (Nat.factorial_pos k).ne'
  have hle := (Nat.factorization_le_iff_dvd hfact0 hprod0).mpr hdvd
  have h2 := hle 2
  rw [Nat.factorization_mul hP0 hN0] at h2
  simp only [Finsupp.add_apply] at h2
  rw [orbitPeriod_factorization_two] at h2
  have hchoose := Nat.factorization_choose_le_log (p := 2)
    (n := n - k + blocksBefore (maskOf adj) k) (k := blocksBefore (maskOf adj) k)
  linarith [h2, hchoose]

end LehmerHomomesy
