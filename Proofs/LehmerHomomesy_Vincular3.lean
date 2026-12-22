import Proofs.LehmerHomomesy_Classical3

/-!
Vincular length-3 patterns `ab-c` and `a-bc` under Lehmer code rotation.

For an adjacent pair of positions `(b, c)`, `c = b + 1`, the pattern formed with a
third entry `a` is read off from `patIdx3 (σ a) (σ b) (σ c)`.  Entries `a` to the
right of the pair are counted by functions of the two adjacent Lehmer digits, hence
are homomesic; entries to the left give the `a-bc` counts.
-/

namespace LehmerHomomesy

open scoped BigOperators

/-! ### Occurrences as triple sums -/

theorem isOccGen3_iff {n : ℕ} (i : Fin 6) (adj : Fin (3 - 1) → Bool)
    (σ : Equiv.Perm (Fin n)) (idx : Fin 3 → Fin n) :
    isOccGen (pat3 i) adj σ idx ↔
      idx 0 < idx 1 ∧ idx 1 < idx 2 ∧
      WitnessData.patIdx3 (σ (idx 0)).1 (σ (idx 1)).1 (σ (idx 2)).1 = i.1 ∧
      (adj ⟨0, by omega⟩ = true → (idx 1).1 = (idx 0).1 + 1) ∧
      (adj ⟨1, by omega⟩ = true → (idx 2).1 = (idx 1).1 + 1) := by
  have hne : ∀ {a b : Fin n}, a < b → (σ a).1 ≠ (σ b).1 := fun h heq =>
    ne_of_lt h (σ.injective (Fin.ext heq))
  constructor
  · rintro ⟨hm, ha, hc⟩
    have h01 : idx 0 < idx 1 := hm (by decide)
    have h12 : idx 1 < idx 2 := hm (by decide)
    exact ⟨h01, h12, (patIdx3_eq_iff (hne h01) (hne (lt_trans h01 h12)) (hne h12) i).mpr
      ⟨hc 0 1, hc 0 2, hc 1 2⟩, fun h => ha ⟨0, by omega⟩ h, fun h => ha ⟨1, by omega⟩ h⟩
  · rintro ⟨h01, h12, hp, ha0, ha1⟩
    have h02 := lt_trans h01 h12
    obtain ⟨c01, c02, c12⟩ := (patIdx3_eq_iff (hne h01) (hne h02) (hne h12) i).mp hp
    have hpne : ∀ {p q : Fin 3}, p ≠ q → ((pat3 i) p).1 ≠ ((pat3 i) q).1 := fun h heq =>
      h ((pat3 i).injective (Fin.ext heq))
    have p01 := hpne (by decide : (0 : Fin 3) ≠ 1)
    have p02 := hpne (by decide : (0 : Fin 3) ≠ 2)
    have p12 := hpne (by decide : (1 : Fin 3) ≠ 2)
    have n01 := hne h01
    have n02 := hne h02
    have n12 := hne h12
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
          | exact absurd hab (by decide)
          | exact h01
          | exact h02
          | exact h12
    · rintro ⟨j, hj⟩ h
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · exact ha0 h
      · exact ha1 h
    · simp only [Fin.lt_def] at c01 c02 c12
      intro a b
      fin_cases a <;> fin_cases b
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact c01
      · exact c02
      · change (σ (idx 1)).1 < (σ (idx 0)).1 ↔ ((pat3 i) 1).1 < ((pat3 i) 0).1
        omega
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact c12
      · change (σ (idx 2)).1 < (σ (idx 0)).1 ↔ ((pat3 i) 2).1 < ((pat3 i) 0).1
        omega
      · change (σ (idx 2)).1 < (σ (idx 1)).1 ↔ ((pat3 i) 2).1 < ((pat3 i) 1).1
        omega
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)

/-- Cardinality of a filter on index triples as a nested indicator sum. -/
theorem card_filter_fin3 {n : ℕ} (S : (Fin 3 → Fin n) → Prop) [DecidablePred S]
    (P : Fin n → Fin n → Fin n → Prop) [∀ a b c, Decidable (P a b c)]
    (h : ∀ idx, S idx ↔ P (idx 0) (idx 1) (idx 2)) :
    (((Finset.univ : Finset (Fin 3 → Fin n)).filter S).card : ℤ) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if P a b c then (1 : ℤ) else 0 := by
  have hcard : ((Finset.univ : Finset (Fin 3 → Fin n)).filter S).card =
      ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t => P t.1 t.2.1 t.2.2).card := by
    apply Finset.card_bij (fun idx _ => (idx 0, idx 1, idx 2))
    · intro idx hidx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h idx).mp (Finset.mem_filter.mp hidx).2⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      funext x
      fin_cases x
      · exact hab.1
      · exact hab.2.1
      · exact hab.2.2
    · intro t ht
      exact ⟨![t.1, t.2.1, t.2.2], Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (h _).mpr (Finset.mem_filter.mp ht).2⟩, rfl⟩
  rw [hcard, card_triple_eq_sum]
  push_cast
  rfl

theorem occVincA_BC_sum {n : ℕ} (i : Fin 6) (σ : Equiv.Perm (Fin n)) :
    (occVincA_BC (pat3 i) σ : ℤ) = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a < b ∧ c.1 = b.1 + 1 ∧
        WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1 then (1 : ℤ) else 0 := by
  unfold occVincA_BC occGen
  refine card_filter_fin3 _ (fun a b c => a < b ∧ c.1 = b.1 + 1 ∧
    WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1) (fun idx => ?_)
  rw [isOccGen3_iff]
  constructor
  · rintro ⟨h1, _, h3, _, h5⟩
    exact ⟨h1, h5 rfl, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Fin.lt_def.mpr (by omega), h3, fun h => by simp at h, fun _ => h2⟩

theorem occVincAB_C_sum {n : ℕ} (i : Fin 6) (σ : Equiv.Perm (Fin n)) :
    (occVincAB_C (pat3 i) σ : ℤ) = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if b.1 = a.1 + 1 ∧ b < c ∧
        WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1 then (1 : ℤ) else 0 := by
  unfold occVincAB_C occGen
  refine card_filter_fin3 _ (fun a b c => b.1 = a.1 + 1 ∧ b < c ∧
    WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1) (fun idx => ?_)
  rw [isOccGen3_iff]
  constructor
  · rintro ⟨_, h2, h3, h4, _⟩
    exact ⟨h4 rfl, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Fin.lt_def.mpr (by omega), h2, h3, fun _ => h1, fun h => by simp at h⟩

theorem occStartConsec23_sum {n : ℕ} (i : Fin 6) (σ : Equiv.Perm (Fin n)) :
    (occStartConsec23 (pat3 i) σ : ℤ) = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a.1 = 0 ∧ a < b ∧ c.1 = b.1 + 1 ∧
        WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1 then (1 : ℤ) else 0 := by
  unfold occStartConsec23
  refine card_filter_fin3 _ (fun a b c => a.1 = 0 ∧ a < b ∧ c.1 = b.1 + 1 ∧
    WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1) (fun idx => ?_)
  rw [isOccGen3_iff]
  constructor
  · rintro ⟨⟨h1, _, h3, _, h5⟩, h0⟩
    exact ⟨h0, h1, h5 rfl, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨h1, Fin.lt_def.mpr (by omega), h3, fun h => by simp at h, fun _ => h2⟩, h0⟩

/-! ### Sums over adjacent position pairs -/

/-- Sum of `F b c` over adjacent positions `c = b + 1`. -/
def adjSum {n : ℕ} (F : Fin n → Fin n → ℤ) : ℤ :=
  ∑ b : Fin n, ∑ c : Fin n, if c.1 = b.1 + 1 then F b c else 0

theorem adjSum_congr {n : ℕ} {F G : Fin n → Fin n → ℤ}
    (h : ∀ b c : Fin n, c.1 = b.1 + 1 → F b c = G b c) : adjSum F = adjSum G := by
  unfold adjSum
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  by_cases hbc : c.1 = b.1 + 1
  · rw [if_pos hbc, if_pos hbc, h b c hbc]
  · rw [if_neg hbc, if_neg hbc]

theorem adjSum_add {n : ℕ} (F G : Fin n → Fin n → ℤ) :
    adjSum (fun b c => F b c + G b c) = adjSum F + adjSum G := by
  unfold adjSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  split_ifs <;> simp

theorem adjSum_sub {n : ℕ} (F G : Fin n → Fin n → ℤ) :
    adjSum (fun b c => F b c - G b c) = adjSum F - adjSum G := by
  unfold adjSum
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  split_ifs <;> simp

/-- An adjacent-pair sum of functions of the two adjacent digits is homomesic. -/
theorem adjSum_homomesic {n : ℕ} (F : Equiv.Perm (Fin n) → Fin n → Fin n → ℤ)
    (g : ℕ → ℕ → ℕ → ℤ)
    (h : ∀ σ (b c : Fin n), c.1 = b.1 + 1 →
      F σ b c = g b.1 (lehmerCodeOf σ b).1 (lehmerCodeOf σ c).1) :
    IsHomomesicZ (fun σ => adjSum (F σ)) := by
  unfold adjSum
  apply isHomomesicZ_sum; intro b _
  apply isHomomesicZ_sum; intro c _
  by_cases hbc : c.1 = b.1 + 1
  · have hlt : b.1 + 1 < n := hbc ▸ c.2
    have hc : c = ⟨b.1 + 1, hlt⟩ := Fin.ext hbc
    refine isHomomesicZ_congr (fun σ => ?_) (isHomomesicZ_adj_pair_fn b hlt (g b.1))
    rw [if_pos hbc, h σ b c hbc, hc]
  · refine isHomomesicZ_congr (fun σ => ?_) (isHomomesicZ_const 0)
    rw [if_neg hbc]

/-! ### The class-count engine -/

/-- Count of third entries in pattern class `i`, from the counts `p`, `q` of entries below
the two pair values and the total `M`; `A` says the pair is an ascent. -/
def classCount (i : Fin 6) (A : Prop) [Decidable A] (p q M : ℤ) : ℤ :=
  if A then (if i.1 = 0 then p else if i.1 = 2 then q - p else if i.1 = 4 then M - q else 0)
  else (if i.1 = 1 then q else if i.1 = 3 then p - q else if i.1 = 5 then M - p else 0)

theorem sum_class_eq {ι : Type*} [Fintype ι] (Q : ι → Prop) [DecidablePred Q] (v : ι → ℕ)
    (u w : ℕ) (huw : u ≠ w) (hv : ∀ a, Q a → v a ≠ u ∧ v a ≠ w) (i : Fin 6) :
    (∑ a, if Q a ∧ WitnessData.patIdx3 (v a) u w = i.1 then (1 : ℤ) else 0) =
      classCount i (u < w) (∑ a, if Q a ∧ v a < u then (1 : ℤ) else 0)
        (∑ a, if Q a ∧ v a < w then (1 : ℤ) else 0) (∑ a, if Q a then (1 : ℤ) else 0) := by
  have key : ∀ a, (if Q a ∧ WitnessData.patIdx3 (v a) u w = i.1 then (1 : ℤ) else 0) =
      classCount i (u < w) (if Q a ∧ v a < u then (1 : ℤ) else 0)
        (if Q a ∧ v a < w then (1 : ℤ) else 0) (if Q a then (1 : ℤ) else 0) := by
    intro a
    by_cases hQ : Q a
    · obtain ⟨h1, h2⟩ := hv a hQ
      have ht : WitnessData.patIdx3 (v a) u w =
          if u < w then (if v a < u then 0 else if v a < w then 2 else 4)
          else (if v a < w then 1 else if v a < u then 3 else 5) := by
        simp only [WitnessData.patIdx3]
        split_ifs <;> omega
      have hi := i.2
      rw [ht]
      by_cases hA : u < w <;> by_cases hu : v a < u <;> by_cases hw : v a < w <;>
        first
          | (exfalso; omega)
          | (simp only [hQ, hA, hu, hw, true_and, ite_true, ite_false, and_true, and_false,
              classCount]
             split_ifs <;> omega)
    · simp only [hQ, false_and, ite_false, classCount]
      split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun a _ => key a]
  unfold classCount
  by_cases hA : u < w
  · simp only [if_pos hA]
    split_ifs <;> first | rfl | rw [Finset.sum_sub_distrib] | exact Finset.sum_const_zero
  · simp only [if_neg hA]
    split_ifs <;> first | rfl | rw [Finset.sum_sub_distrib] | exact Finset.sum_const_zero

theorem sum_ite_eq_and {n : ℕ} (c : Fin n) (P : Prop) [Decidable P] :
    (∑ a : Fin n, if a = c ∧ P then (1 : ℤ) else 0) = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

theorem perm_val_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) {a b : Fin n} (h : a ≠ b) :
    (σ a).1 ≠ (σ b).1 := fun heq => h (σ.injective (Fin.ext heq))

/-! ### Adjacent Lehmer digits -/

theorem digit_eq_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ((lehmerCodeOf σ j).1 : ℤ) =
      ∑ a : Fin n, if j < a ∧ (σ a).1 < (σ j).1 then (1 : ℤ) else 0 := by
  change (((Finset.univ : Finset (Fin n)).filter fun a => j < a ∧ σ a < σ j).card : ℤ) = _
  rw [Finset.card_filter]
  push_cast
  rfl

theorem digit_adj {n : ℕ} (σ : Equiv.Perm (Fin n)) {b c : Fin n} (hbc : c.1 = b.1 + 1) :
    ((lehmerCodeOf σ b).1 : ℤ) =
      (∑ a : Fin n, if c < a ∧ (σ a).1 < (σ b).1 then (1 : ℤ) else 0) +
        if (σ c).1 < (σ b).1 then 1 else 0 := by
  rw [digit_eq_sum, ← sum_ite_eq_and c, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  by_cases hac : a = c
  · subst hac
    have h1 : b < a := Fin.lt_def.mpr (by omega)
    simp [h1]
  · have hac' : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
    have h1 : b < a ↔ c < a := by rw [Fin.lt_def, Fin.lt_def]; omega
    simp [h1, hac]

theorem asc_iff_digit_le {n : ℕ} (σ : Equiv.Perm (Fin n)) {b c : Fin n} (hbc : c.1 = b.1 + 1) :
    (σ b).1 < (σ c).1 ↔ (lehmerCodeOf σ b).1 ≤ (lehmerCodeOf σ c).1 := by
  have hb := digit_adj σ hbc
  have hc := digit_eq_sum σ c
  have hne : (σ b).1 ≠ (σ c).1 := perm_val_ne σ (fun h => by rw [h] at hbc; omega)
  have hmono : ∀ u v : ℕ, u ≤ v →
      (∑ a : Fin n, if c < a ∧ (σ a).1 < u then (1 : ℤ) else 0) ≤
        ∑ a : Fin n, if c < a ∧ (σ a).1 < v then (1 : ℤ) else 0 := by
    intro u v huv
    apply Finset.sum_le_sum; intro a _
    split_ifs with h1 h2
    · exact le_refl _
    · exact absurd ⟨h1.1, lt_of_lt_of_le h1.2 huv⟩ h2
    · exact zero_le_one
    · exact le_refl _
  constructor
  · intro h
    have := hmono _ _ (le_of_lt h)
    rw [if_neg (by omega)] at hb
    omega
  · intro h
    by_contra hcon
    have := hmono _ _ (not_lt.mp hcon)
    rw [if_pos (by omega)] at hb
    omega

/-! ### Entries to the left and to the right of an adjacent pair -/

/-- Entries left of the pair in class `i`. -/
def early {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin 6) (b c : Fin n) : ℤ :=
  ∑ a : Fin n, if a < b ∧ WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1 then 1 else 0

/-- Entries right of the pair in class `i`. -/
def late {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin 6) (b c : Fin n) : ℤ :=
  ∑ a : Fin n, if c < a ∧ WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1 then 1 else 0

theorem early_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin 6) {b c : Fin n}
    (hbc : c.1 = b.1 + 1) :
    early σ i b c = classCount i ((σ b).1 < (σ c).1)
      (∑ a : Fin n, if a < b ∧ (σ a).1 < (σ b).1 then (1 : ℤ) else 0)
      (∑ a : Fin n, if a < b ∧ (σ a).1 < (σ c).1 then (1 : ℤ) else 0)
      (∑ a : Fin n, if a < b then (1 : ℤ) else 0) :=
  sum_class_eq (fun a => a < b) (fun a => (σ a).1) _ _
    (perm_val_ne σ (fun h => by rw [h] at hbc; omega))
    (fun a ha => ⟨perm_val_ne σ (ne_of_lt ha),
      perm_val_ne σ (fun h => by rw [h, Fin.lt_def] at ha; omega)⟩) i

/-- The counts to the right of an adjacent pair only depend on its two digits. -/
theorem late_digits {n : ℕ} (i : Fin 6) : ∃ g : ℕ → ℕ → ℕ → ℤ,
    ∀ (σ : Equiv.Perm (Fin n)) (b c : Fin n), c.1 = b.1 + 1 →
      late σ i b c = g b.1 (lehmerCodeOf σ b).1 (lehmerCodeOf σ c).1 := by
  refine ⟨fun b l r => classCount i (l ≤ r)
    ((l : ℤ) - if l ≤ r then 0 else 1) r
    (∑ a : Fin n, if b + 1 < a.1 then (1 : ℤ) else 0), fun σ b c hbc => ?_⟩
  have hne : (σ b).1 ≠ (σ c).1 := perm_val_ne σ (fun h => by rw [h] at hbc; omega)
  have h := sum_class_eq (fun a : Fin n => c < a) (fun a => (σ a).1) (σ b).1 (σ c).1 hne
    (fun a ha => ⟨perm_val_ne σ (fun h => by rw [h, Fin.lt_def] at ha; omega),
      perm_val_ne σ (ne_of_gt ha)⟩) i
  have hb := digit_adj σ hbc
  have hc := digit_eq_sum σ c
  have hM : (∑ a : Fin n, if c < a then (1 : ℤ) else 0) =
      ∑ a : Fin n, if b.1 + 1 < a.1 then (1 : ℤ) else 0 := by
    apply Finset.sum_congr rfl; intro a _
    exact if_congr (by rw [Fin.lt_def, hbc]) rfl rfl
  have hasc := asc_iff_digit_le σ hbc
  refine h.trans ?_
  rw [hM, ← hc]
  by_cases hA : (σ b).1 < (σ c).1
  · have hA' := hasc.mp hA
    rw [if_neg (by omega), add_zero] at hb
    rw [← hb]
    simp only [classCount, if_pos hA, if_pos hA', sub_zero]
  · have hA' := fun h => hA (hasc.mpr h)
    rw [if_pos (by omega)] at hb
    have hb' : (∑ a : Fin n, if c < a ∧ (σ a).1 < (σ b).1 then (1 : ℤ) else 0) =
        ((lehmerCodeOf σ b).1 : ℤ) - 1 := by omega
    rw [hb']
    simp only [classCount, if_neg hA, if_neg hA']

theorem late_homomesic {n : ℕ} (i : Fin 6) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => adjSum (late σ i)) := by
  obtain ⟨g, hg⟩ := late_digits (n := n) i
  exact adjSum_homomesic _ g hg

/-- An adjacent-pair statistic that only depends on position and ascent status is homomesic. -/
theorem ascent_homomesic {n : ℕ} (f g : ℕ → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      adjSum (fun b c => if (σ b).1 < (σ c).1 then f b.1 else g b.1)) := by
  refine adjSum_homomesic _ (fun b l r => if l ≤ r then f b else g b) (fun σ b c hbc => ?_)
  exact if_congr (asc_iff_digit_le σ hbc) rfl rfl

/-! ### The pattern `ab-c` -/

theorem patIdx3_rot (i : Fin 6) : ∃ j : Fin 6, ∀ u v w : ℕ, u ≠ v → u ≠ w → v ≠ w →
    (WitnessData.patIdx3 u v w = i.1 ↔ WitnessData.patIdx3 w u v = j.1) := by
  have h : ∀ k l : ℕ, ((k, l) = (0, 4) ∨ (k, l) = (1, 2) ∨ (k, l) = (2, 5) ∨
      (k, l) = (3, 0) ∨ (k, l) = (4, 3) ∨ (k, l) = (5, 1)) →
      ∀ u v w : ℕ, u ≠ v → u ≠ w → v ≠ w →
        (WitnessData.patIdx3 u v w = k ↔ WitnessData.patIdx3 w u v = l) := by
    intro k l hkl u v w h1 h2 h3
    simp only [Prod.mk.injEq] at hkl
    simp only [WitnessData.patIdx3]
    split_ifs <;> omega
  fin_cases i
  · exact ⟨4, h 0 4 (by simp)⟩
  · exact ⟨2, h 1 2 (by simp)⟩
  · exact ⟨5, h 2 5 (by simp)⟩
  · exact ⟨0, h 3 0 (by simp)⟩
  · exact ⟨3, h 4 3 (by simp)⟩
  · exact ⟨1, h 5 1 (by simp)⟩

theorem vincAB_C_homomesic {n : ℕ} (pat : Equiv.Perm (Fin 3)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occVincAB_C pat σ : ℤ)) := by
  obtain ⟨i, rfl⟩ := pat3_surjective pat
  obtain ⟨j, hj⟩ := patIdx3_rot i
  refine isHomomesicZ_congr (fun σ => ?_) (late_homomesic j)
  rw [occVincAB_C_sum]
  unfold adjSum late
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  by_cases hbc : c.1 = b.1 + 1
  · rw [if_pos hbc]
    apply Finset.sum_congr rfl; intro a _
    refine if_congr ⟨fun h => ⟨hbc, h.1, ?_⟩, fun h => ⟨h.2.1, ?_⟩⟩ rfl rfl
    · have ha := Fin.lt_def.mp h.1
      exact (hj _ _ _ (perm_val_ne σ (fun h => by rw [h] at hbc; omega))
        (perm_val_ne σ (fun h => by rw [h] at hbc; omega))
        (perm_val_ne σ (ne_of_lt h.1))).mpr h.2
    · have ha := Fin.lt_def.mp h.2.1
      exact (hj _ _ _ (perm_val_ne σ (fun h => by rw [h] at hbc; omega))
        (perm_val_ne σ (fun h => by rw [h] at hbc; omega))
        (perm_val_ne σ (ne_of_lt h.2.1))).mp h.2.2
  · rw [if_neg hbc]
    symm; apply Finset.sum_eq_zero; intro a _
    exact if_neg fun h => hbc h.1

/-! ### The pattern `a-bc`: sufficiency -/

theorem occVincA_BC_eq_adjSum {n : ℕ} (i : Fin 6) (σ : Equiv.Perm (Fin n)) :
    (occVincA_BC (pat3 i) σ : ℤ) = adjSum (early σ i) := by
  rw [occVincA_BC_sum, Finset.sum_comm]
  unfold adjSum early
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  by_cases hbc : c.1 = b.1 + 1
  · rw [if_pos hbc]
    apply Finset.sum_congr rfl; intro a _
    exact if_congr ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hbc, h.2⟩⟩ rfl rfl
  · rw [if_neg hbc]
    apply Finset.sum_eq_zero; intro a _
    exact if_neg fun h => hbc h.2.1

/-- Number of positions before `k`, as a function of `k` only. -/
private def before (n k : ℕ) : ℤ := ∑ a : Fin n, if a.1 < k then (1 : ℤ) else 0

theorem vincA_BC_asc_homomesic {n : ℕ} :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occVincA_BC (pat3 0) σ : ℤ) +
      occVincA_BC (pat3 2) σ + occVincA_BC (pat3 4) σ) := by
  refine isHomomesicZ_congr (fun σ => ?_) (ascent_homomesic (before n) (fun _ => 0))
  rw [occVincA_BC_eq_adjSum, occVincA_BC_eq_adjSum, occVincA_BC_eq_adjSum, ← adjSum_add,
    ← adjSum_add]
  refine adjSum_congr (fun b c hbc => ?_)
  have hM : before n b.1 = ∑ a : Fin n, if a < b then (1 : ℤ) else 0 := rfl
  rw [early_eq σ 0 hbc, early_eq σ 2 hbc, early_eq σ 4 hbc]
  by_cases hA : (σ b).1 < (σ c).1
  · simp [classCount, hA, hM]
  · simp [classCount, hA]

theorem vincA_BC_desc_homomesic {n : ℕ} :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occVincA_BC (pat3 1) σ : ℤ) +
      occVincA_BC (pat3 3) σ + occVincA_BC (pat3 5) σ) := by
  refine isHomomesicZ_congr (fun σ => ?_) (ascent_homomesic (fun _ => 0) (before n))
  rw [occVincA_BC_eq_adjSum, occVincA_BC_eq_adjSum, occVincA_BC_eq_adjSum, ← adjSum_add,
    ← adjSum_add]
  refine adjSum_congr (fun b c hbc => ?_)
  have hM : before n b.1 = ∑ a : Fin n, if a < b then (1 : ℤ) else 0 := rfl
  rw [early_eq σ 1 hbc, early_eq σ 3 hbc, early_eq σ 5 hbc]
  by_cases hA : (σ b).1 < (σ c).1
  · simp [classCount, hA]
  · simp [classCount, hA, hM]

/-- Noninversions split by whether the left entry is adjacent to the right one. -/
theorem adjSum_below_add_asc {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    adjSum (fun b c => (∑ a : Fin n, if a < b ∧ (σ a).1 < (σ c).1 then (1 : ℤ) else 0) +
      if (σ b).1 < (σ c).1 then 1 else 0) =
    (((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.1 < p.2 ∧ σ p.1 < σ p.2).card : ℤ) := by
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  unfold adjSum
  rw [Finset.sum_comm]
  push_cast
  apply Finset.sum_congr rfl; intro c _
  by_cases h0 : c.1 = 0
  · rw [Finset.sum_eq_zero fun b _ => if_neg (by omega), Finset.sum_eq_zero fun a _ => ?_]
    exact if_neg fun h => by have := Fin.lt_def.mp h.1; omega
  · have hb : c.1 - 1 < n := by omega
    rw [Finset.sum_eq_single (⟨c.1 - 1, hb⟩ : Fin n)]
    · rw [if_pos (by change c.1 = c.1 - 1 + 1; omega), ← sum_ite_eq_and ⟨c.1 - 1, hb⟩,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      by_cases hab : a = ⟨c.1 - 1, hb⟩
      · have h1 : a < c := by rw [hab, Fin.lt_def]; change c.1 - 1 < c.1; omega
        subst hab
        simp only [lt_irrefl, false_and, ite_false, true_and, h1, zero_add]
        rfl
      · have hne : a.1 ≠ c.1 - 1 := fun h => hab (Fin.ext h)
        have h1 : a < (⟨c.1 - 1, hb⟩ : Fin n) ↔ a < c := by
          rw [Fin.lt_def, Fin.lt_def]; change a.1 < c.1 - 1 ↔ _; omega
        simp only [h1, hab, false_and, ite_false, add_zero]
        rfl
    · intro b _ hne
      refine if_neg fun h => hne (Fin.ext ?_)
      change b.1 = c.1 - 1
      omega
    · intro h; exact absurd (Finset.mem_univ _) h

theorem vincA_BC_diff_homomesic {n : ℕ} :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      (occVincA_BC (pat3 4) σ : ℤ) - occVincA_BC (pat3 1) σ) := by
  refine isHomomesicZ_congr (fun σ => ?_) (isHomomesicZ_sub
    (ascent_homomesic (fun k => before n k + 1) (fun _ => 0)) ascPair_homomesic)
  rw [occVincA_BC_eq_adjSum, occVincA_BC_eq_adjSum, ← adjSum_sub, ← adjSum_below_add_asc,
    ← adjSum_sub]
  refine adjSum_congr (fun b c hbc => ?_)
  have hM : before n b.1 = ∑ a : Fin n, if a < b then (1 : ℤ) else 0 := rfl
  rw [early_eq σ 4 hbc, early_eq σ 1 hbc]
  by_cases hA : (σ b).1 < (σ c).1
  · simp [classCount, hA, hM]
  · simp [classCount, hA]

theorem vincA_BC_linear_homomesic_of {n : ℕ} (α : Fin 6 → ℤ)
    (h02 : α 0 = α 2) (h35 : α 3 = α 5) (h14 : α 1 + α 4 = α 0 + α 5) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occVincA_BC (pat3 i) σ : ℤ)) := by
  refine isHomomesicZ_congr (fun σ => ?_) (isHomomesicZ_add (isHomomesicZ_add
    (isHomomesicZ_smul vincA_BC_asc_homomesic (α 0))
    (isHomomesicZ_smul vincA_BC_desc_homomesic (α 5)))
    (isHomomesicZ_smul vincA_BC_diff_homomesic (α 4 - α 0)))
  rw [Fin.sum_univ_six, ← h02, h35, show α 1 = α 0 + α 5 - α 4 by linarith]
  ring

/-! ### One-step `insertFirst` identities -/

theorem patIdx3_congr {a b c a' b' c' : ℕ} (h1 : a < b ↔ a' < b') (h2 : b < a ↔ b' < a')
    (h3 : a < c ↔ a' < c') (h4 : c < a ↔ c' < a') (h5 : b < c ↔ b' < c')
    (h6 : c < b ↔ c' < b') : WitnessData.patIdx3 a b c = WitnessData.patIdx3 a' b' c' := by
  simp only [WitnessData.patIdx3, h1, h2, h3, h4, h5, h6]

theorem patIdx3_succAbove {n : ℕ} (x : Fin (n + 1)) (a b c : Fin n) :
    WitnessData.patIdx3 (x.succAbove a).1 (x.succAbove b).1 (x.succAbove c).1 =
      WitnessData.patIdx3 a.1 b.1 c.1 :=
  patIdx3_congr (succAbove_lt_succAbove_iff' x a b) (succAbove_lt_succAbove_iff' x b a)
    (succAbove_lt_succAbove_iff' x a c) (succAbove_lt_succAbove_iff' x c a)
    (succAbove_lt_succAbove_iff' x b c) (succAbove_lt_succAbove_iff' x c b)

theorem patIdx3_insert {n : ℕ} (x : Fin (n + 1)) (b c : Fin n) :
    WitnessData.patIdx3 x.1 (x.succAbove b).1 (x.succAbove c).1 =
      WitnessData.patIdx3 (2 * x.1) (2 * b.1 + 1) (2 * c.1 + 1) := by
  have h : ∀ u : Fin n, (x.1 < (x.succAbove u).1 ↔ 2 * x.1 < 2 * u.1 + 1) ∧
      ((x.succAbove u).1 < x.1 ↔ 2 * u.1 + 1 < 2 * x.1) := fun u =>
    ⟨(lt_succAbove_iff x u).trans (by omega), (succAbove_lt_iff x u).trans (by omega)⟩
  exact patIdx3_congr (h b).1 (h b).2 (h c).1 (h c).2
    ((succAbove_lt_succAbove_iff' x b c).trans (by rw [Fin.lt_def]; omega))
    ((succAbove_lt_succAbove_iff' x c b).trans (by rw [Fin.lt_def]; omega))

/-- Drop the zero row and column of a double sum. -/
theorem sum_succ_succ {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℤ)
    (h0 : ∀ c, f 0 c = 0) (h1 : ∀ b, f b 0 = 0) :
    (∑ b, ∑ c, f b c) = ∑ b : Fin n, ∑ c : Fin n, f b.succ c.succ := by
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun c _ => h0 c, zero_add]
  apply Finset.sum_congr rfl; intro b _
  rw [Fin.sum_univ_succ, h1, zero_add]

theorem occStartConsec23_succ {n : ℕ} (i : Fin 6) (σ : Equiv.Perm (Fin (n + 1))) :
    (occStartConsec23 (pat3 i) σ : ℤ) = ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
      if 0 < b ∧ c.1 = b.1 + 1 ∧
        WitnessData.patIdx3 (σ 0).1 (σ b).1 (σ c).1 = i.1 then (1 : ℤ) else 0 := by
  rw [occStartConsec23_sum, Fin.sum_univ_succ, Finset.sum_eq_zero (s := Finset.univ)
    (f := fun a : Fin n => _) (fun a _ => ?_), add_zero]
  · apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    exact if_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ rfl rfl
  · apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro c _
    exact if_neg fun h => absurd h.1 (by simp)

theorem occStartConsec23_insertFirst {n : ℕ} (i : Fin 6) (x : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) :
    (occStartConsec23 (pat3 i) (insertFirst x τ) : ℤ) =
      adjSum (fun b c => if WitnessData.patIdx3 x.1 (x.succAbove (τ b)).1
        (x.succAbove (τ c)).1 = i.1 then (1 : ℤ) else 0) := by
  rw [occStartConsec23_succ, sum_succ_succ]
  · unfold adjSum
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    rw [insertFirst_zero, insertFirst_succ, insertFirst_succ, Fin.val_succ, Fin.val_succ,
      ← ite_and]
    exact if_congr ⟨fun h => ⟨by omega, h.2.2⟩,
      fun h => ⟨Fin.succ_pos b, by omega, h.2⟩⟩ rfl rfl
  · intro c; exact if_neg fun h => lt_irrefl _ h.1
  · intro b; exact if_neg fun h => by have := h.2.1; simp at this

theorem occVincA_BC_insertFirst {n : ℕ} (i : Fin 6) (x : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) :
    (occVincA_BC (pat3 i) (insertFirst x τ) : ℤ) =
      occVincA_BC (pat3 i) τ + occStartConsec23 (pat3 i) (insertFirst x τ) := by
  rw [occVincA_BC_sum, Fin.sum_univ_succ, occStartConsec23_succ, add_comm, occVincA_BC_sum]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  rw [sum_succ_succ]
  · apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    rw [insertFirst_succ, insertFirst_succ, insertFirst_succ, patIdx3_succAbove,
      Fin.val_succ, Fin.val_succ]
    exact if_congr ⟨fun h => ⟨Fin.succ_lt_succ_iff.mp h.1, by omega, h.2.2⟩,
      fun h => ⟨Fin.succ_lt_succ_iff.mpr h.1, by omega, h.2.2⟩⟩ rfl rfl
  · intro c; exact if_neg fun h => absurd h.1 (Fin.not_lt_zero _)
  · intro b; exact if_neg fun h => by have := h.2.1; simp at this

/-- Parity indicator: class `i` is compatible with the ascent status of the pair. -/
def pairUnit (i : Fin 6) (A : Prop) [Decidable A] : ℤ :=
  if A then (if i.1 % 2 = 0 then 1 else 0) else (if i.1 % 2 = 0 then 0 else 1)

/-- Counting insertion values in class `i` against all other entries of `τ`. -/
theorem sum_x_class {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin 6) {b c : Fin n}
    (hbc : c.1 = b.1 + 1) :
    (∑ x : Fin (n + 1), if WitnessData.patIdx3 x.1 (x.succAbove (τ b)).1
        (x.succAbove (τ c)).1 = i.1 then (1 : ℤ) else 0) =
      early τ i b c + (late τ i b c + pairUnit i ((τ b).1 < (τ c).1)) := by
  have hbc' : b ≠ c := fun h => by rw [h] at hbc; omega
  have hne := perm_val_ne τ hbc'
  have hT : early τ i b c + late τ i b c =
      ∑ a : Fin n, if (a ≠ b ∧ a ≠ c) ∧
        WitnessData.patIdx3 (τ a).1 (τ b).1 (τ c).1 = i.1 then (1 : ℤ) else 0 := by
    unfold early late
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    by_cases hp : WitnessData.patIdx3 (τ a).1 (τ b).1 (τ c).1 = i.1
    · simp only [hp, and_true, Fin.lt_def, ne_eq, Fin.ext_iff]
      split_ifs <;> omega
    · simp [hp]
  rw [← add_assoc, hT, sum_class_eq (fun a : Fin n => a ≠ b ∧ a ≠ c) (fun a => (τ a).1) _ _ hne
    (fun a ha => ⟨perm_val_ne τ ha.1, perm_val_ne τ ha.2⟩) i]
  have hX : (∑ x : Fin (n + 1), if WitnessData.patIdx3 x.1 (x.succAbove (τ b)).1
        (x.succAbove (τ c)).1 = i.1 then (1 : ℤ) else 0) =
      ∑ x : Fin (n + 1), if True ∧ WitnessData.patIdx3 (2 * x.1) (2 * (τ b).1 + 1)
        (2 * (τ c).1 + 1) = i.1 then (1 : ℤ) else 0 := by
    apply Finset.sum_congr rfl; intro x _
    rw [patIdx3_insert]
    exact if_congr ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩ rfl rfl
  rw [hX, sum_class_eq (fun _ : Fin (n + 1) => True) (fun x => 2 * x.1) _ _ (by omega)
    (fun x _ => ⟨by omega, by omega⟩) i]
  have hx : ∀ u : Fin n, (∑ x : Fin (n + 1), if True ∧ 2 * x.1 < 2 * u.1 + 1
      then (1 : ℤ) else 0) = u.1 + 1 := by
    intro u
    have h := sum_x_le u
    rw [← Nat.cast_inj (R := ℤ)] at h
    push_cast at h
    rw [← h]
    apply Finset.sum_congr rfl; intro x _
    exact if_congr ⟨fun h => by omega, fun h => ⟨trivial, by omega⟩⟩ rfl rfl
  have hall : ∀ u : Fin n, (∑ a : Fin n, if (τ a).1 < u.1 then (1 : ℤ) else 0) = u.1 := by
    intro u
    have h := card_lt_perm τ u
    rw [Finset.card_filter, ← Nat.cast_inj (R := ℤ)] at h
    push_cast at h
    exact h
  have hTb : (∑ a : Fin n, if (a ≠ b ∧ a ≠ c) ∧ (τ a).1 < (τ b).1 then (1 : ℤ) else 0) +
      (if (τ c).1 < (τ b).1 then 1 else 0) = (τ b).1 := by
    rw [← hall (τ b), ← sum_ite_eq_and c, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    by_cases h1 : a = b
    · subst h1; simp [hbc']
    · by_cases h2 : a = c
      · subst h2; simp
      · simp [h1, h2]
  have hTc : (∑ a : Fin n, if (a ≠ b ∧ a ≠ c) ∧ (τ a).1 < (τ c).1 then (1 : ℤ) else 0) +
      (if (τ b).1 < (τ c).1 then 1 else 0) = (τ c).1 := by
    rw [← hall (τ c), ← sum_ite_eq_and b, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    by_cases h1 : a = b
    · subst h1; simp
    · by_cases h2 : a = c
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hTn : (∑ a : Fin n, if a ≠ b ∧ a ≠ c then (1 : ℤ) else 0) + 1 + 1 = n := by
    have hs : ∀ d : Fin n, (∑ a : Fin n, if a = d then (1 : ℤ) else 0) = 1 := fun d => by simp
    have hn : (∑ _a : Fin n, (1 : ℤ)) = n := by simp
    have hall' : (∑ a : Fin n, if a ≠ b ∧ a ≠ c then (1 : ℤ) else 0) +
        (∑ a : Fin n, if a = b then (1 : ℤ) else 0) +
        (∑ a : Fin n, if a = c then (1 : ℤ) else 0) = ∑ _a : Fin n, (1 : ℤ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      by_cases h1 : a = b
      · subst h1; simp [hbc']
      · by_cases h2 : a = c
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [hs, hs, hn] at hall'
    exact hall'
  have hXn : (∑ _x : Fin (n + 1), if True then (1 : ℤ) else 0) = n + 1 := by simp
  rw [hx, hx, hXn]
  have hi := i.2
  by_cases hA : (τ b).1 < (τ c).1
  · rw [if_neg (by omega)] at hTb
    rw [if_pos hA] at hTc
    simp only [classCount, pairUnit, if_pos hA, if_pos (show 2 * (τ b).1 + 1 < 2 * (τ c).1 + 1 by omega)]
    split_ifs <;> omega
  · rw [if_pos (by omega)] at hTb
    rw [if_neg hA] at hTc
    simp only [classCount, pairUnit, if_neg hA,
      if_neg (show ¬ 2 * (τ b).1 + 1 < 2 * (τ c).1 + 1 by omega)]
    split_ifs <;> omega

/-- The homomesic correction term in the one-step identities. -/
def vincBracket {n : ℕ} (i : Fin 6) (τ : Equiv.Perm (Fin n)) : ℤ :=
  adjSum (late τ i) + adjSum (fun b c => pairUnit i ((τ b).1 < (τ c).1))

theorem vincBracket_homomesic {n : ℕ} (i : Fin 6) :
    IsHomomesicZ (vincBracket (n := n) i) :=
  isHomomesicZ_add (late_homomesic i)
    (ascent_homomesic (fun _ => if i.1 % 2 = 0 then 1 else 0)
      (fun _ => if i.1 % 2 = 0 then 0 else 1))

theorem sum_insertFirst_occStartConsec23 {n : ℕ} (i : Fin 6) (τ : Equiv.Perm (Fin n)) :
    (∑ x : Fin (n + 1), (occStartConsec23 (pat3 i) (insertFirst x τ) : ℤ)) =
      occVincA_BC (pat3 i) τ + vincBracket i τ := by
  rw [occVincA_BC_eq_adjSum, vincBracket, ← adjSum_add, ← adjSum_add,
    Finset.sum_congr rfl fun x _ => occStartConsec23_insertFirst i x τ]
  unfold adjSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  by_cases hbc : c.1 = b.1 + 1
  · simp only [if_pos hbc]
    exact sum_x_class τ i hbc
  · simp only [if_neg hbc, Finset.sum_const_zero]

theorem sum_insertFirst_occVincA_BC {n : ℕ} (i : Fin 6) (τ : Equiv.Perm (Fin n)) :
    (∑ x : Fin (n + 1), (occVincA_BC (pat3 i) (insertFirst x τ) : ℤ)) =
      ((n : ℤ) + 2) * occVincA_BC (pat3 i) τ + vincBracket i τ := by
  rw [Finset.sum_congr rfl fun x _ => occVincA_BC_insertFirst i x τ, Finset.sum_add_distrib,
    sum_insertFirst_occStartConsec23, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-! ### Transfer to a small witness level -/

/-- If a family scales by `n + 2` up to homomesic terms, then homomesy at level `N`
forces equal orbit sums at every lower level `m`. -/
theorem orbit_sum_eq_of_scaling {m : ℕ} (f g : ∀ n : ℕ, Equiv.Perm (Fin n) → ℤ)
    (hg : ∀ n, IsHomomesicZ (g n))
    (hstep : ∀ (n : ℕ) (τ : Equiv.Perm (Fin n)),
      (∑ x : Fin (n + 1), f (n + 1) (insertFirst x τ)) = ((n : ℤ) + 2) * f n τ + g n τ)
    {N : ℕ} (hN : m ≤ N) (hf : IsHomomesicZ (f N)) (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    (∑ σ ∈ orbitFinset τ₁, f m σ) = ∑ σ ∈ orbitFinset τ₂, f m σ := by
  have hprod : (∑ σ ∈ projPreimage hN (orbitFinset τ₁), f N σ) -
      (∑ σ ∈ projPreimage hN (orbitFinset τ₂), f N σ) =
      (∏ k ∈ Finset.Ico m N, ((k : ℤ) + 2)) *
        ((∑ σ ∈ orbitFinset τ₁, f m σ) - ∑ σ ∈ orbitFinset τ₂, f m σ) := by
    clear hf
    induction N, hN using Nat.le_induction with
    | base => simp only [projPreimage_refl, Finset.Ico_self, Finset.prod_empty, one_mul]
    | succ N hN ih =>
      rw [fiber_diff_scaling hN (f (N + 1)) (f N) (g N) (hg N) (hstep N) τ₁ τ₂, ih,
        Finset.prod_Ico_succ_top hN]
      ring
  rw [homomesic_preimage_sum_eq hN (f N) hf τ₁ τ₂, sub_self] at hprod
  have hne : (∏ k ∈ Finset.Ico m N, ((k : ℤ) + 2)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod.symm).resolve_left hne)

/-- Orbit sums in `S_6` of a scalar list statistic. -/
theorem orbit6_scalar_sum (f : List ℕ → ℕ) (F : Equiv.Perm (Fin 6) → ℤ)
    (h : ∀ σ, F σ = (f (permList σ) : ℤ)) (ck : LehmerCode 6) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm ck), F σ) =
      (WitnessData.sumScalarOverOrbit f (WitnessData.orbitPerms 6 60 (codeList ck)) : ℤ) := by
  rw [sum_orbitFinset_eq_sum_range, orbitPeriod_six, sumScalar_foldl_range, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => h _

/-- Count of index triples below `6` satisfying `C` whose values form pattern `i`. -/
def tripleCount (C : ℕ → ℕ → ℕ → Bool) (i : ℕ) (p : List ℕ) : ℕ :=
  ((List.range 6).map fun a => ((List.range 6).map fun b => ((List.range 6).map fun c =>
    if C a b c = true ∧ WitnessData.patIdx3 (WitnessData.getAt p a) (WitnessData.getAt p b)
      (WitnessData.getAt p c) = i then 1 else 0).sum).sum).sum

theorem tripleCount_eq (C : ℕ → ℕ → ℕ → Bool) (i : ℕ) (σ : Equiv.Perm (Fin 6)) :
    (tripleCount C i (permList σ) : ℤ) = ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
      if C a.1 b.1 c.1 = true ∧
        WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i then (1 : ℤ) else 0 := by
  have h : tripleCount C i (permList σ) = ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
      if C a.1 b.1 c.1 = true ∧
        WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i then 1 else 0 := by
    unfold tripleCount
    rw [listSum_range_eq_finsetSum, sum_range_eq_sum_fin]
    apply Finset.sum_congr rfl; intro a _
    rw [listSum_range_eq_finsetSum, sum_range_eq_sum_fin]
    apply Finset.sum_congr rfl; intro b _
    rw [listSum_range_eq_finsetSum, sum_range_eq_sum_fin]
    apply Finset.sum_congr rfl; intro c _
    rw [getAt_permList σ a.1 a.2, getAt_permList σ b.1 b.2, getAt_permList σ c.1 c.2]
  rw [h]
  push_cast
  rfl

/-- The fourth `S_6` witness code. -/
def code6_3 : LehmerCode 6 :=
  fun j => ⟨if j.1 = 3 ∨ j.1 = 4 then 1 else 0, by have := j.2; split_ifs <;> omega⟩

theorem codeList_code6_3 : codeList code6_3 = [0, 0, 0, 1, 1, 0] := by decide

/-- Position constraint of `a-bc`. -/
def posA_BC (a b c : ℕ) : Bool := decide (a < b) && decide (c = b + 1)

theorem posA_BC_O0 : ∀ i : Fin 6, WitnessData.sumScalarOverOrbit (tripleCount posA_BC i.1)
    (WitnessData.orbitPerms 6 60 [0, 0, 0, 0, 0, 0]) = [123, 90, 87, 87, 90, 123].getD i.1 0 := by
  decide +kernel

theorem posA_BC_O1 : ∀ i : Fin 6, WitnessData.sumScalarOverOrbit (tripleCount posA_BC i.1)
    (WitnessData.orbitPerms 6 60 [0, 0, 0, 0, 1, 0]) = [94, 104, 102, 102, 104, 94].getD i.1 0 := by
  decide +kernel

theorem posA_BC_O2 : ∀ i : Fin 6, WitnessData.sumScalarOverOrbit (tripleCount posA_BC i.1)
    (WitnessData.orbitPerms 6 60 [0, 0, 0, 1, 0, 0]) = [108, 105, 87, 95, 105, 100].getD i.1 0 := by
  decide +kernel

theorem posA_BC_O3 : ∀ i : Fin 6, WitnessData.sumScalarOverOrbit (tripleCount posA_BC i.1)
    (WitnessData.orbitPerms 6 60 [0, 0, 0, 1, 1, 0]) = [88, 102, 110, 105, 102, 93].getD i.1 0 := by
  decide +kernel

theorem orbit6_vincA_BC (ck : LehmerCode 6) (i : Fin 6) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv 6).symm ck), (occVincA_BC (pat3 i) σ : ℤ)) =
      (WitnessData.sumScalarOverOrbit (tripleCount posA_BC i.1)
        (WitnessData.orbitPerms 6 60 (codeList ck)) : ℤ) := by
  refine orbit6_scalar_sum _ _ (fun σ => ?_) ck
  rw [occVincA_BC_sum, tripleCount_eq]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  refine if_congr ?_ rfl rfl
  simp only [posA_BC, Bool.and_eq_true, decide_eq_true_eq, and_assoc, Fin.lt_def]

theorem sum_weighted {ι : Type*} (S : Finset ι) (α : Fin 6 → ℤ) (F : Fin 6 → ι → ℤ)
    (v : Fin 6 → ℤ) (h : ∀ i, (∑ σ ∈ S, F i σ) = v i) :
    (∑ σ ∈ S, ∑ i : Fin 6, α i * F i σ) =
      α 0 * v 0 + α 1 * v 1 + α 2 * v 2 + α 3 * v 3 + α 4 * v 4 + α 5 * v 5 := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => (Finset.mul_sum S (F i) (α i)).symm,
    Finset.sum_congr rfl fun i _ => congrArg (α i * ·) (h i), Fin.sum_univ_six]

theorem vincA_BC_linear_homomesic_iff {n : ℕ} (hn : 6 ≤ n) (α : Fin 6 → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occVincA_BC (pat3 i) σ : ℤ)) ↔
    (α 0 = α 2 ∧ α 3 = α 5 ∧ α 1 + α 4 = α 0 + α 5) := by
  refine ⟨fun hf => ?_, fun ⟨h1, h2, h3⟩ => vincA_BC_linear_homomesic_of α h1 h2 h3⟩
  have hsum := orbit_sum_eq_of_scaling (m := 6)
    (fun k σ => ∑ i : Fin 6, α i * (occVincA_BC (pat3 i) σ : ℤ))
    (fun k σ => ∑ i : Fin 6, α i * vincBracket i σ)
    (fun k => isHomomesicZ_sum _ _ fun i _ => isHomomesicZ_smul (vincBracket_homomesic i) (α i))
    (fun k τ => by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.mul_sum, sum_insertFirst_occVincA_BC]
      ring) hn hf
  have e1 := hsum ((lehmerEquiv 6).symm code6_0) ((lehmerEquiv 6).symm code6_1)
  have e2 := hsum ((lehmerEquiv 6).symm code6_0) ((lehmerEquiv 6).symm code6_2)
  have e3 := hsum ((lehmerEquiv 6).symm code6_0) ((lehmerEquiv 6).symm code6_3)
  have w0 := fun i => (orbit6_vincA_BC code6_0 i).trans
    (congrArg Nat.cast ((congrArg _ (congrArg _ codeList_code6_0)).trans (posA_BC_O0 i)))
  have w1 := fun i => (orbit6_vincA_BC code6_1 i).trans
    (congrArg Nat.cast ((congrArg _ (congrArg _ codeList_code6_1)).trans (posA_BC_O1 i)))
  have w2 := fun i => (orbit6_vincA_BC code6_2 i).trans
    (congrArg Nat.cast ((congrArg _ (congrArg _ codeList_code6_2)).trans (posA_BC_O2 i)))
  have w3 := fun i => (orbit6_vincA_BC code6_3 i).trans
    (congrArg Nat.cast ((congrArg _ (congrArg _ codeList_code6_3)).trans (posA_BC_O3 i)))
  rw [sum_weighted _ α _ _ w0, sum_weighted _ α _ _ w1] at e1
  rw [sum_weighted _ α _ _ w0, sum_weighted _ α _ _ w2] at e2
  rw [sum_weighted _ α _ _ w0, sum_weighted _ α _ _ w3] at e3
  norm_num at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A single pattern is the linear combination with a unit coefficient vector. -/
theorem single_as_linear {n : ℕ} {F : Fin 6 → Equiv.Perm (Fin n) → ℤ} (i : Fin 6)
    (h : IsHomomesicZ (F i)) :
    IsHomomesicZ (fun σ => ∑ j : Fin 6, (if j = i then (1 : ℤ) else 0) * F j σ) := by
  refine isHomomesicZ_congr (fun σ => ?_) h
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

theorem vincA_BC_single_not_homomesic {n : ℕ} (hn : 6 ≤ n)
    (pat : Equiv.Perm (Fin 3)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occVincA_BC pat σ : ℤ)) := by
  obtain ⟨i, rfl⟩ := pat3_surjective pat
  intro hf
  have ⟨h1, h2, h3⟩ := (vincA_BC_linear_homomesic_iff hn
    (fun j => if j = i then (1 : ℤ) else 0)).mp
      (single_as_linear (F := fun j σ => (occVincA_BC (pat3 j) σ : ℤ)) i hf)
  fin_cases i <;> simp_all

end LehmerHomomesy
