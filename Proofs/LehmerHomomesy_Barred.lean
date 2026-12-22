import Proofs.LehmerHomomesy_Vincular3
import Proofs.LehmerHomomesy_Consecutive3

/-!
Position-anchored length-three patterns, the last entry, and the indicator
`σ_1 < σ_n` under Lehmer code rotation.
-/

namespace LehmerHomomesy

open scoped BigOperators

/-! ### Last entry and first-versus-last -/

theorem orbit6_lastEntry (ck : LehmerCode 6) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm ck), (lastEntry (by omega) σ : ℤ)) =
      (WitnessData.sumScalarOverOrbit WitnessData.lastVal1
        (WitnessData.orbitPerms 6 60 (codeList ck)) : ℤ) := by
  refine orbit6_scalar_sum _ _ (fun σ => ?_) ck
  unfold WitnessData.lastVal1 lastEntry
  rw [getLastD_permList (by omega) σ]

theorem orbit6_firstLtLast (ck : LehmerCode 6) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm ck), (occFirstLtLast (by omega) σ : ℤ)) =
      (WitnessData.sumScalarOverOrbit WitnessData.firstLtLast
        (WitnessData.orbitPerms 6 60 (codeList ck)) : ℤ) := by
  refine orbit6_scalar_sum _ _ (fun σ => ?_) ck
  unfold WitnessData.firstLtLast occFirstLtLast
  rw [getLastD_permList (by omega) σ, getAt_permList σ 0 (by omega)]
  rfl

theorem orbit6_lastEntry_ne :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm code6_0), (lastEntry (by omega) σ : ℤ)) ≠
      ∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm code6_2), (lastEntry (by omega) σ : ℤ) := by
  rw [orbit6_lastEntry, orbit6_lastEntry, codeList_code6_0, codeList_code6_2]
  have h0 : WitnessData.sumScalarOverOrbit WitnessData.lastVal1
      (WitnessData.orbitPerms 6 60 [0, 0, 0, 0, 0, 0]) = 210 := WitnessData.lastVal1_O.1
  have h2 : WitnessData.sumScalarOverOrbit WitnessData.lastVal1
      (WitnessData.orbitPerms 6 60 [0, 0, 0, 1, 0, 0]) = 202 := WitnessData.lastVal1_O.2.2.1
  rw [h0, h2]
  decide

theorem lastEntry_not_homomesic {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      (lastEntry (by omega) σ : ℤ)) := by
  intro hf
  have h := homomesic_preimage_sum_eq hn _ hf ((lehmerEquiv 6).symm code6_0)
    ((lehmerEquiv 6).symm code6_2)
  have h0 := sum_projPreimage_lastEntry (by omega) hn (orbitFinset ((lehmerEquiv 6).symm code6_0))
  have h2 := sum_projPreimage_lastEntry (by omega) hn (orbitFinset ((lehmerEquiv 6).symm code6_2))
  rw [h, h2] at h0
  have hne : ((n + 1 : ℤ) * (n.factorial : ℤ)) ≠ 0 :=
    mul_ne_zero (by omega) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  exact orbit6_lastEntry_ne (mul_left_cancel₀ hne h0).symm

theorem firstLtLast_not_homomesic {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      (occFirstLtLast (by omega) σ : ℤ)) := by
  intro hf
  have h := homomesic_preimage_sum_eq hn _ hf ((lehmerEquiv 6).symm code6_0)
    ((lehmerEquiv 6).symm code6_2)
  rcases Nat.lt_or_ge 6 n with hlt | hge
  · have h0 := sum_projPreimage_occFirstLtLast (by omega) hlt
      (orbitFinset ((lehmerEquiv 6).symm code6_0))
    have h2 := sum_projPreimage_occFirstLtLast (by omega) hlt
      (orbitFinset ((lehmerEquiv 6).symm code6_2))
    rw [h, h2] at h0
    exact orbit6_lastEntry_ne
      (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) h0).symm
  · obtain rfl : n = 6 := by omega
    rw [projPreimage_refl, projPreimage_refl] at h
    have w := (orbit6_firstLtLast code6_0).symm.trans (h.trans (orbit6_firstLtLast code6_2))
    rw [codeList_code6_0, codeList_code6_2] at w
    have h0 : WitnessData.sumScalarOverOrbit WitnessData.firstLtLast
        (WitnessData.orbitPerms 6 60 [0, 0, 0, 0, 0, 0]) = 30 := WitnessData.firstLtLast_O.1
    have h2 : WitnessData.sumScalarOverOrbit WitnessData.firstLtLast
        (WitnessData.orbitPerms 6 60 [0, 0, 0, 1, 0, 0]) = 22 := WitnessData.firstLtLast_O.2.2.1
    rw [h0, h2] at w
    exact absurd w (by decide)

/-! ### `|ab-c`, `abc|`, and `|abc` -/

theorem startPair_homomesic {n : ℕ} (pat : Equiv.Perm (Fin 3)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occStartPair pat σ : ℤ)) := by
  obtain ⟨i, rfl⟩ := pat3_surjective pat
  obtain ⟨j, hj⟩ := patIdx3_rot i
  obtain ⟨g, hg⟩ := late_digits (n := n) j
  refine isHomomesicZ_congr (fun σ => ?_) (adjSum_homomesic
    (fun σ b c => if b.1 = 0 then late σ j b c else 0)
    (fun b l r => if b = 0 then g b l r else 0)
    (fun σ b c hbc => by rw [hg σ b c hbc]))
  have hsum : (occStartPair (pat3 i) σ : ℤ) = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if (a.1 = 0 ∧ b.1 = 1 ∧ b < c) ∧
        WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1 then (1 : ℤ) else 0 := by
    unfold occStartPair
    refine card_filter_fin3 _ (fun a b c => (a.1 = 0 ∧ b.1 = 1 ∧ b < c) ∧
      WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1) (fun idx => ?_)
    rw [isOccGen3_iff]
    constructor
    · rintro ⟨⟨_, h2, h3, _⟩, h0, h1⟩
      exact ⟨⟨h0, h1, h2⟩, h3⟩
    · rintro ⟨⟨h0, h1, h2⟩, h3⟩
      exact ⟨⟨Fin.lt_def.mpr (by omega), h2, h3, fun h => Bool.noConfusion h,
        fun h => Bool.noConfusion h⟩, h0, h1⟩
  rw [hsum]
  unfold adjSum late
  dsimp only
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  by_cases hbc : c.1 = b.1 + 1
  · rw [if_pos hbc]
    by_cases hb : b.1 = 0
    · rw [if_pos hb]
      apply Finset.sum_congr rfl; intro a _
      by_cases hca : c < a
      · have ha := Fin.lt_def.mp hca
        have hiff := hj _ _ _ (perm_val_ne σ (fun h => by rw [h] at hbc; omega : b ≠ c))
          (perm_val_ne σ (fun h => by rw [h] at hbc; omega : b ≠ a))
          (perm_val_ne σ (ne_of_lt hca))
        exact if_congr ⟨fun h => ⟨⟨hb, by omega, hca⟩, hiff.mpr h.2⟩,
          fun h => ⟨hca, hiff.mp h.2⟩⟩ rfl rfl
      · rw [if_neg fun h => hca h.1, if_neg fun h => hca h.1.2.2]
    · rw [if_neg hb]
      symm; exact Finset.sum_eq_zero fun a _ => if_neg fun h => hb h.1.1
  · rw [if_neg hbc]
    symm; exact Finset.sum_eq_zero fun a _ => if_neg fun h => hbc (by
      have h1 := h.1.1
      have h2 := h.1.2.1
      omega)

/-- No strictly increasing triple exists below length three. -/
theorem no_triple {n : ℕ} (hn : ¬ 3 ≤ n) {i : Fin 6} {adj : Fin (3 - 1) → Bool}
    {σ : Equiv.Perm (Fin n)} {idx : Fin 3 → Fin n} : ¬ isOccGen (pat3 i) adj σ idx := by
  intro h
  obtain ⟨h1, h2, _⟩ := (isOccGen3_iff i adj σ idx).mp h
  have h1' := Fin.lt_def.mp h1
  have h2' := Fin.lt_def.mp h2
  have := (idx 2).2
  omega

theorem endBlock_homomesic {n : ℕ} (pat : Equiv.Perm (Fin 3)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occEndBlock pat σ : ℤ)) := by
  obtain ⟨p, rfl⟩ := pat3_surjective pat
  by_cases hn : 3 ≤ n
  · have hodd : Odd (n - (n - 3) - 2) := by
      rw [show n - (n - 3) - 2 = 1 by omega]; exact odd_one
    refine isHomomesicZ_congr (fun σ => ?_) (isHomomesicZ_consec_triple_odd_fn
      (n := n) ⟨n - 3, by omega⟩ (show n - 3 + 2 < n by omega) hodd
      (fun a b c => if consecPatCode a b c = p then (1 : ℤ) else 0))
    rw [occEndBlock_eq_lehmer hn p σ]
    have e1 : (⟨n - 3 + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by
      change n - 3 + 1 = n - 2; omega)
    have e2 : (⟨n - 3 + 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by
      change n - 3 + 2 = n - 1; omega)
    rw [e1, e2]
  · refine isHomomesicZ_congr (fun σ => ?_) (isHomomesicZ_const 0)
    unfold occEndBlock
    rw [Finset.filter_false_of_mem fun idx _ h => no_triple hn h.1]
    rfl

theorem startBlock_odd_homomesic {n : ℕ} (hn : Odd n)
    (pat : Equiv.Perm (Fin 3)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occStartBlock pat σ : ℤ)) := by
  obtain ⟨p, rfl⟩ := pat3_surjective pat
  by_cases h3 : 3 ≤ n
  · have hodd : Odd (n - 0 - 2) := by
      obtain ⟨k, hk⟩ := hn
      exact ⟨k - 1, by omega⟩
    refine isHomomesicZ_congr (fun σ => ?_) (isHomomesicZ_consec_triple_odd_fn
      (n := n) ⟨0, by omega⟩ (show 0 + 2 < n by omega) hodd
      (fun a b c => if consecPatCode a b c = p then (1 : ℤ) else 0))
    rw [occStartBlock_eq_lehmer h3 p σ]
  · refine isHomomesicZ_congr (fun σ => ?_) (isHomomesicZ_const 0)
    unfold occStartBlock
    rw [Finset.filter_false_of_mem fun idx _ h => no_triple h3 h.1]
    rfl

theorem startBlock_even_iff {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (pat : Equiv.Perm (Fin 3)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occStartBlock pat σ : ℤ)) ↔
    pat = pat123 ∨ pat = pat321 := by
  obtain ⟨p, rfl⟩ := pat3_surjective pat
  obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 2 := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k - 1, by omega⟩
  have hq : 1 ≤ q := by omega
  have hpat : (pat3 p = pat123 ∨ pat3 p = pat321) ↔ consecEps p = 0 := by
    have h1 : pat3 p = pat123 ↔ p = 0 := ⟨fun h => pat3_injective h, fun h => by rw [h]; rfl⟩
    have h2 : pat3 p = pat321 ↔ p = 5 := ⟨fun h => pat3_injective h, fun h => by rw [h]; rfl⟩
    rw [h1, h2]
    clear h1 h2
    revert p
    decide
  rw [hpat]
  let K : ℕ := orbitPeriod (2 * q + 2) /
    ((2 * q + 2 - 0) * (2 * q + 2 - 0 - 1) * ((2 * q + 2 - 0 - 2) / 2))
  let r : Equiv.Perm (Fin (2 * q + 2)) → ℕ := fun σ =>
    ((lehmerCodeOf σ ⟨0, by omega⟩).1 + (lehmerCodeOf σ ⟨2, by omega⟩).1) % 2
  have heven : Even (2 * q + 2 - 0 - 2) := ⟨q, by omega⟩
  have horbit : ∀ σ : Equiv.Perm (Fin (2 * q + 2)),
      (∑ k ∈ Finset.range (orbitPeriod (2 * q + 2)),
        (occStartBlock (pat3 p) ((lehmerRot ^ k) σ) : ℤ)) =
        (K : ℤ) * countEvenParity q (r σ) p := by
    intro σ
    rw [Finset.sum_congr rfl fun k _ => occStartBlock_eq_lehmer (by omega) p ((lehmerRot ^ k) σ)]
    exact sum_consec_triple_even_fn_eq σ ⟨0, by omega⟩ (show 0 + 2 < 2 * q + 2 by omega) heven
      (fun a b c => if consecPatCode a b c = p then (1 : ℤ) else 0)
  have hK : (K : ℤ) ≠ 0 := by
    intro hK0
    have h := sum_consec_triple_even_fn_eq (1 : Equiv.Perm (Fin (2 * q + 2))) ⟨0, by omega⟩
      (show 0 + 2 < 2 * q + 2 by omega) heven (fun _ _ _ => (1 : ℤ))
    have h' := h.trans (congrArg (· * _) hK0)
    rw [zero_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h'
    exact absurd (Nat.cast_eq_zero.mp h') (Nat.pos_iff_ne_zero.mp (orbitPeriod_pos _))
  have hdiff := countEvenParity_diff q hq p
  rw [isHomomesicZ_iff_sum_eq]
  constructor
  · intro hhom
    let c1 : LehmerCode (2 * q + 2) := fun j => ⟨if j.1 = 2 then 1 else 0, by
      have := j.2; split_ifs <;> omega⟩
    let c0 : LehmerCode (2 * q + 2) := fun j => ⟨0, by have := j.2; omega⟩
    have hcode : ∀ c : LehmerCode (2 * q + 2),
        lehmerCodeOf ((lehmerEquiv (2 * q + 2)).symm c) = c := fun c => by
      rw [← lehmerEquiv_apply]; exact (lehmerEquiv _).apply_symm_apply c
    have h := hhom ((lehmerEquiv _).symm c0) ((lehmerEquiv _).symm c1)
    rw [horbit, horbit] at h
    have r0 : r ((lehmerEquiv _).symm c0) = 0 := by dsimp only [r]; rw [hcode]; rfl
    have r1 : r ((lehmerEquiv _).symm c1) = 1 := by dsimp only [r]; rw [hcode]; rfl
    rw [r0, r1] at h
    rw [mul_left_cancel₀ hK h, sub_self] at hdiff
    have hpos : ((q : ℤ) * (q + 1)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hdiff.symm).resolve_right hpos
  · intro h0 σ τ
    rw [h0, zero_mul] at hdiff
    have hr : ∀ σ, countEvenParity q (r σ) p = countEvenParity q 0 p := by
      intro σ
      have hlt : r σ < 2 := Nat.mod_lt _ (by omega)
      have h01 : r σ = 0 ∨ r σ = 1 := by omega
      rcases h01 with h | h
      · rw [h]
      · rw [h]; exact (sub_eq_zero.mp hdiff).symm
    rw [horbit, horbit, hr σ, hr τ]

/-! ### `|a-b-c` and `|a-bc` -/

/-- If start counts inherit the fibre differences of a scaling family `F`, then homomesy of
the start count at `n ≥ 6` forces equal `S_6` orbit sums for the start count or for `F`. -/
theorem start_transfer (F S : ∀ n : ℕ, Equiv.Perm (Fin n) → ℤ) (τ₁ τ₂ : Equiv.Perm (Fin 6))
    (hF : ∀ (n : ℕ) (h : 6 ≤ n),
      (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₁), F (n + 1) σ) -
        (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₂), F (n + 1) σ) =
      ((n : ℤ) + 2) * ((∑ σ ∈ projPreimage h (orbitFinset τ₁), F n σ) -
        ∑ σ ∈ projPreimage h (orbitFinset τ₂), F n σ))
    (hS : ∀ (n : ℕ) (h : 6 ≤ n),
      (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₁), S (n + 1) σ) -
        (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) (orbitFinset τ₂), S (n + 1) σ) =
      (∑ σ ∈ projPreimage h (orbitFinset τ₁), F n σ) -
        ∑ σ ∈ projPreimage h (orbitFinset τ₂), F n σ)
    {n : ℕ} (hn : 6 ≤ n) (hf : IsHomomesicZ (S n)) :
    ((∑ σ ∈ orbitFinset τ₁, S 6 σ) = ∑ σ ∈ orbitFinset τ₂, S 6 σ) ∨
      ((∑ σ ∈ orbitFinset τ₁, F 6 σ) = ∑ σ ∈ orbitFinset τ₂, F 6 σ) := by
  have h := homomesic_preimage_sum_eq hn _ hf τ₁ τ₂
  rcases Nat.lt_or_ge 6 n with hlt | hge
  · right
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 6 ≤ m := by omega
    have h0 := hS m hm
    rw [h, sub_self] at h0
    clear h hf hlt hn
    induction m, hm using Nat.le_induction with
    | base =>
      rw [projPreimage_refl, projPreimage_refl] at h0
      exact sub_eq_zero.mp h0.symm
    | succ m hm ih =>
      rw [hF m hm] at h0
      exact ih ((mul_eq_zero.mp h0.symm).resolve_left (by positivity)).symm
  · left
    obtain rfl : n = 6 := by omega
    rwa [projPreimage_refl, projPreimage_refl] at h

/-- Position constraint of `|a-b-c`. -/
def posStart (a b c : ℕ) : Bool := decide (a = 0) && decide (a < b) && decide (b < c)

/-- Position constraint of `|a-bc`. -/
def posStart23 (a b c : ℕ) : Bool := decide (a = 0) && decide (a < b) && decide (c = b + 1)

/-- Second witness orbit: patterns `213` and `231` need `O_2`, all others use `O_1`. -/
def secondCode (i : Fin 6) : LehmerCode 6 := if i = 2 ∨ i = 3 then code6_2 else code6_1

theorem posStart_O0 : ∀ i : Fin 6, WitnessData.sumScalarOverOrbit (tripleCount posStart i.1)
    (WitnessData.orbitPerms 6 60 [0, 0, 0, 0, 0, 0]) = [117, 83, 100, 100, 83, 117].getD i.1 0 := by
  decide +kernel

theorem posStart_O1 : ∀ i : Fin 6, WitnessData.sumScalarOverOrbit (tripleCount posStart i.1)
    (WitnessData.orbitPerms 6 60 [0, 0, 0, 0, 1, 0]) = [110, 90, 100, 100, 90, 110].getD i.1 0 := by
  decide +kernel

theorem posStart_O2 : ∀ i : Fin 6, WitnessData.sumScalarOverOrbit (tripleCount posStart i.1)
    (WitnessData.orbitPerms 6 60 [0, 0, 0, 1, 0, 0]) = [109, 91, 89, 111, 102, 98].getD i.1 0 := by
  decide +kernel

theorem posStart23_O0 : ∀ i : Fin 6, WitnessData.sumScalarOverOrbit (tripleCount posStart23 i.1)
    (WitnessData.orbitPerms 6 60 [0, 0, 0, 0, 0, 0]) = [57, 30, 33, 33, 30, 57].getD i.1 0 := by
  decide +kernel

theorem posStart23_O1 : ∀ i : Fin 6, WitnessData.sumScalarOverOrbit (tripleCount posStart23 i.1)
    (WitnessData.orbitPerms 6 60 [0, 0, 0, 0, 1, 0]) = [40, 44, 36, 36, 44, 40].getD i.1 0 := by
  decide +kernel

theorem occStartClassical_sum {n : ℕ} (i : Fin 6) (σ : Equiv.Perm (Fin n)) :
    (occStartClassical (pat3 i) σ : ℤ) = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if (a.1 = 0 ∧ a < b ∧ b < c) ∧
        WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1 then (1 : ℤ) else 0 := by
  unfold occStartClassical
  refine card_filter_fin3 _ (fun a b c => (a.1 = 0 ∧ a < b ∧ b < c) ∧
    WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1) (fun idx => ?_)
  rw [isOccGen3_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, _⟩, h0⟩
    exact ⟨⟨h0, h1, h2⟩, h3⟩
  · rintro ⟨⟨h0, h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2, h3, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩, h0⟩

theorem orbit6_startClassical (ck : LehmerCode 6) (i : Fin 6) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm ck), (occStartClassical (pat3 i) σ : ℤ)) =
      (WitnessData.sumScalarOverOrbit (tripleCount posStart i.1)
        (WitnessData.orbitPerms 6 60 (codeList ck)) : ℤ) := by
  refine orbit6_scalar_sum _ _ (fun σ => ?_) ck
  rw [occStartClassical_sum, tripleCount_eq]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  refine if_congr ?_ rfl rfl
  simp only [posStart, Bool.and_eq_true, decide_eq_true_eq, and_assoc, Fin.lt_def]

theorem orbit6_startConsec23 (ck : LehmerCode 6) (i : Fin 6) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm ck), (occStartConsec23 (pat3 i) σ : ℤ)) =
      (WitnessData.sumScalarOverOrbit (tripleCount posStart23 i.1)
        (WitnessData.orbitPerms 6 60 (codeList ck)) : ℤ) := by
  refine orbit6_scalar_sum _ _ (fun σ => ?_) ck
  rw [occStartConsec23_sum, tripleCount_eq]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  refine if_congr ?_ rfl rfl
  simp only [posStart23, Bool.and_eq_true, decide_eq_true_eq, and_assoc, Fin.lt_def]

theorem startClassical_not_homomesic {n : ℕ} (hn : 6 ≤ n)
    (pat : Equiv.Perm (Fin 3)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occStartClassical pat σ : ℤ)) := by
  obtain ⟨i, rfl⟩ := pat3_surjective pat
  intro hf
  rcases start_transfer (fun k σ => (occClassical (pat3 i) σ : ℤ))
    (fun k σ => (occStartClassical (pat3 i) σ : ℤ)) ((lehmerEquiv 6).symm code6_0)
    ((lehmerEquiv 6).symm (secondCode i))
    (fun k h => occClassical_fiber_diff_scaling h i _ _)
    (fun k h => occStart_fiber_diff h i _ _) hn hf with h | h
  · have h' := (orbit6_startClassical code6_0 i).symm.trans
      (h.trans (orbit6_startClassical (secondCode i) i))
    have hdata : ∀ i : Fin 6, i ≠ 2 → i ≠ 3 →
        [117, 83, 100, 100, 83, 117].getD i.1 0 ≠
          [110, 90, 100, 100, 90, 110].getD i.1 0 := by decide
    have hdata' : ∀ i : Fin 6, i = 2 ∨ i = 3 →
        [117, 83, 100, 100, 83, 117].getD i.1 0 ≠
          [109, 91, 89, 111, 102, 98].getD i.1 0 := by decide
    by_cases hi : i = 2 ∨ i = 3
    · rw [show secondCode i = code6_2 from if_pos hi, codeList_code6_0, codeList_code6_2,
        posStart_O0, posStart_O2] at h'
      exact hdata' i hi (Nat.cast_injective h')
    · rw [show secondCode i = code6_1 from if_neg hi, codeList_code6_0, codeList_code6_1,
        posStart_O0, posStart_O1] at h'
      exact hdata i (fun hh => hi (Or.inl hh)) (fun hh => hi (Or.inr hh))
        (Nat.cast_injective h')
  · have hdata : ∀ i : Fin 6, i ≠ 2 → i ≠ 3 →
        [223, 177, 200, 200, 177, 223].getD i.1 0 ≠
          [204, 196, 200, 200, 196, 204].getD i.1 0 := by decide
    have hdata' : ∀ i : Fin 6, i = 2 ∨ i = 3 →
        [223, 177, 200, 200, 177, 223].getD i.1 0 ≠
          [215, 185, 189, 211, 196, 204].getD i.1 0 := by decide
    by_cases hi : i = 2 ∨ i = 3
    · rw [show secondCode i = code6_2 from if_pos hi] at h
      exact hdata' i hi (Nat.cast_injective ((orbit6_O0 i).symm.trans (h.trans (orbit6_O2 i))))
    · rw [show secondCode i = code6_1 from if_neg hi] at h
      exact hdata i (fun hh => hi (Or.inl hh)) (fun hh => hi (Or.inr hh))
        (Nat.cast_injective ((orbit6_O0 i).symm.trans (h.trans (orbit6_O1 i))))

theorem startConsec23_not_homomesic {n : ℕ} (hn : 6 ≤ n)
    (pat : Equiv.Perm (Fin 3)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occStartConsec23 pat σ : ℤ)) := by
  obtain ⟨i, rfl⟩ := pat3_surjective pat
  intro hf
  rcases start_transfer (fun k σ => (occVincA_BC (pat3 i) σ : ℤ))
    (fun k σ => (occStartConsec23 (pat3 i) σ : ℤ)) ((lehmerEquiv 6).symm code6_0)
    ((lehmerEquiv 6).symm code6_1)
    (fun k h => fiber_diff_scaling h _ _ _ (vincBracket_homomesic i)
      (sum_insertFirst_occVincA_BC i) _ _)
    (fun k h => fiber_diff_start h _ _ _ (vincBracket_homomesic i)
      (sum_insertFirst_occStartConsec23 i) _ _) hn hf with h | h
  · have h' := (orbit6_startConsec23 code6_0 i).symm.trans
      (h.trans (orbit6_startConsec23 code6_1 i))
    rw [codeList_code6_0, codeList_code6_1, posStart23_O0, posStart23_O1] at h'
    have hdata : ∀ i : Fin 6, [57, 30, 33, 33, 30, 57].getD i.1 0 ≠
        [40, 44, 36, 36, 44, 40].getD i.1 0 := by decide
    exact hdata i (Nat.cast_injective h')
  · have h' := (orbit6_vincA_BC code6_0 i).symm.trans (h.trans (orbit6_vincA_BC code6_1 i))
    rw [codeList_code6_0, codeList_code6_1, posA_BC_O0, posA_BC_O1] at h'
    have hdata : ∀ i : Fin 6, [123, 90, 87, 87, 90, 123].getD i.1 0 ≠
        [94, 104, 102, 102, 104, 94].getD i.1 0 := by decide
    exact hdata i (Nat.cast_injective h')

end LehmerHomomesy
