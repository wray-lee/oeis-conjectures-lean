import Proofs.TrapezoidA4_Defs

/-!
Ideals of `T(4, b)` in row-length coordinates: membership, maximal elements, minimal
elements of the complement, and the bridges between ideal and profile statistics.
-/

namespace TrapezoidA4

open scoped BigOperators

variable {b : ℕ}

/-- Number of elements of `I` in row `r` (rows are numbered from `1`). -/
def rowCount (I : Finset (TrapElem 4 b)) (r : ℕ) : ℕ := (I.filter fun e => e.row = r).card

theorem profileOf_apply (I : Finset (TrapElem 4 b)) (r : Fin 4) :
    profileOf I r = rowCount I (r.1 + 1) := rfl

theorem profileOf_row (I : Finset (TrapElem 4 b)) (e : TrapElem 4 b) (h : e.row - 1 < 4) :
    profileOf I ⟨e.row - 1, h⟩ = rowCount I e.row := by
  rw [profileOf_apply]
  congr 1
  exact Nat.sub_add_cancel e.hrow.1

theorem mem_ideals {I : Finset (TrapElem 4 b)} :
    I ∈ ideals b ↔ ∀ x ∈ I, ∀ y : TrapElem 4 b, y.LE x → y ∈ I := by
  simp [ideals]

theorem elem_ext {x y : TrapElem 4 b} (h1 : x.row = y.row) (h2 : x.col = y.col) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

theorem mem_downset_iff {C : Finset ℕ} {m : ℕ} (h1 : ∀ c ∈ C, m ≤ c)
    (h2 : ∀ c ∈ C, ∀ d, m ≤ d → d ≤ c → d ∈ C) {d : ℕ} (hd : m ≤ d) :
    d ∈ C ↔ d < C.card + m := by
  constructor
  · intro h
    have hs : Finset.Icc m d ⊆ C := fun x hx => by
      rw [Finset.mem_Icc] at hx; exact h2 d h x hx.1 hx.2
    have := Finset.card_le_card hs
    rw [Nat.card_Icc] at this
    omega
  · intro h
    by_contra hn
    have hs : C ⊆ Finset.Ico m d := fun x hx => by
      rw [Finset.mem_Ico]
      refine ⟨h1 x hx, ?_⟩
      by_contra hlt
      exact hn (h2 x hx d hd (by omega))
    have := Finset.card_le_card hs
    rw [Nat.card_Ico] at this
    omega

/-- Columns occupied by `I` in row `r`. -/
def rowCols (I : Finset (TrapElem 4 b)) (r : ℕ) : Finset ℕ :=
  (I.filter fun e => e.row = r).image TrapElem.col

theorem card_rowCols (I : Finset (TrapElem 4 b)) (r : ℕ) :
    (rowCols I r).card = rowCount I r := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
  exact elem_ext (hx.2.trans hy.2.symm) hxy

theorem mem_rowCols {I : Finset (TrapElem 4 b)} {r c : ℕ} :
    c ∈ rowCols I r ↔ ∃ e ∈ I, e.row = r ∧ e.col = c := by
  simp [rowCols, and_assoc]

/-- Membership in an ideal is a comparison with the row length. -/
theorem mem_iff {I : Finset (TrapElem 4 b)} (hI : I ∈ ideals b) (e : TrapElem 4 b) :
    e ∈ I ↔ e.col < rowCount I e.row + e.row := by
  rw [mem_ideals] at hI
  rw [← card_rowCols, ← mem_downset_iff (C := rowCols I e.row) (m := e.row) _ _ e.hcol.1,
    mem_rowCols]
  · constructor
    · intro h; exact ⟨e, h, rfl, rfl⟩
    · rintro ⟨x, hx, h1, h2⟩; rwa [← elem_ext h1 h2]
  · intro c hc
    obtain ⟨x, _, h1, h2⟩ := mem_rowCols.1 hc
    have := x.hcol.1
    omega
  · intro c hc d hd hdc
    obtain ⟨x, hx, h1, h2⟩ := mem_rowCols.1 hc
    have h3 := x.hcol
    have h4 := x.hrow
    refine mem_rowCols.2 ⟨⟨e.row, d, e.hrow, by omega⟩, hI x hx _ ⟨?_, ?_⟩, rfl, rfl⟩
    · exact h1.ge
    · change d ≤ x.col; omega

theorem rowCount_le (I : Finset (TrapElem 4 b)) {r : ℕ} (hr : r ≤ 4) (hb : 4 ≤ b) :
    rowCount I r + r ≤ 5 + b - r := by
  rw [← card_rowCols]
  have hs : rowCols I r ⊆ Finset.Icc r (4 + b - r) := fun c hc => by
    obtain ⟨x, _, h1, h2⟩ := mem_rowCols.1 hc
    have := x.hcol
    rw [Finset.mem_Icc]
    omega
  have := Finset.card_le_card hs
  rw [Nat.card_Icc] at this
  omega

theorem mem_maximalElems {I : Finset (TrapElem 4 b)} (hb : 4 ≤ b) (hI : I ∈ ideals b)
    (e : TrapElem 4 b) :
    e ∈ maximalElems I ↔ rowCount I e.row + e.row = e.col + 1 ∧
      ∀ s, e.row < s → s ≤ 4 → s ≤ e.col → rowCount I s + s ≤ e.col := by
  have hr := e.hrow
  have hc := e.hcol
  rw [maximalElems, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    rw [mem_iff hI] at h1
    constructor
    · by_contra hne
      have hle := rowCount_le I hr.2 hb
      let y : TrapElem 4 b := ⟨e.row, e.col + 1, hr, by omega⟩
      have hy : y ∈ I := by rw [mem_iff hI]; change e.col + 1 < rowCount I e.row + e.row; omega
      have := congrArg TrapElem.col (h2 y hy ⟨le_refl _, Nat.le_succ _⟩)
      change e.col = e.col + 1 at this
      omega
    · intro s hs hs4 hsc
      by_contra hne
      have hle := rowCount_le I hs4 hb
      let y : TrapElem 4 b := ⟨s, e.col, by omega, by omega⟩
      have hy : y ∈ I := by rw [mem_iff hI]; change e.col < rowCount I s + s; omega
      have := congrArg TrapElem.row (h2 y hy ⟨hs.le, le_refl _⟩)
      change e.row = s at this
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [mem_iff hI]; omega, fun y hy hle => ?_⟩
    have hy' := (mem_iff hI y).1 hy
    obtain ⟨hle1, hle2⟩ := hle
    have hyr := y.hrow
    have hyc := y.hcol
    rcases Nat.eq_or_lt_of_le hle1 with heq | hlt
    · rw [← heq] at hy'
      exact elem_ext heq (by omega)
    · exfalso
      by_cases hs : y.row ≤ e.col
      · have := h2 y.row hlt hyr.2 hs
        omega
      · let z : TrapElem 4 b := ⟨e.row, y.row, hr, by omega⟩
        have hz : z ∈ I := mem_ideals.1 hI y hy z ⟨hle1, hyc.1⟩
        rw [mem_iff hI] at hz
        change y.row < rowCount I e.row + e.row at hz
        omega

/-- Minimal elements of the complement. -/
def minimalCompl (I : Finset (TrapElem 4 b)) : Finset (TrapElem 4 b) :=
  Finset.univ.filter fun y => y ∉ I ∧ ∀ z : TrapElem 4 b, z.LE y → z ≠ y → z ∈ I

theorem mem_minimalCompl {I : Finset (TrapElem 4 b)} (hI : I ∈ ideals b) (e : TrapElem 4 b) :
    e ∈ minimalCompl I ↔ rowCount I e.row + e.row = e.col ∧
      ∀ t, 1 ≤ t → t < e.row → e.col < rowCount I t + t := by
  have hr := e.hrow
  have hc := e.hcol
  rw [minimalCompl, Finset.mem_filter]
  constructor
  · rintro ⟨_, h1, h2⟩
    rw [mem_iff hI] at h1
    constructor
    · by_contra hne
      let z : TrapElem 4 b := ⟨e.row, e.col - 1, hr, by omega⟩
      have hz := h2 z ⟨le_refl _, Nat.sub_le _ _⟩ fun h => by
        have := congrArg TrapElem.col h
        change e.col - 1 = e.col at this
        omega
      rw [mem_iff hI] at hz
      change e.col - 1 < rowCount I e.row + e.row at hz
      omega
    · intro t ht1 ht
      let z : TrapElem 4 b := ⟨t, e.col, by omega, by omega⟩
      have hz := h2 z ⟨ht.le, le_refl _⟩ fun h => by
        have := congrArg TrapElem.row h
        change t = e.row at this
        omega
      rwa [mem_iff hI] at hz
  · rintro ⟨h1, h2⟩
    refine ⟨Finset.mem_univ _, by rw [mem_iff hI]; omega, fun z hz hne => ?_⟩
    obtain ⟨hz1, hz2⟩ := hz
    rw [mem_iff hI]
    rcases Nat.eq_or_lt_of_le hz1 with heq | hlt
    · have : z.col ≠ e.col := fun h => hne (elem_ext heq h)
      rw [heq]
      omega
    · have := h2 z.row z.hrow.1 hlt
      omega

/-! ### Toggle indicators -/

theorem tminusIdeal_eq {I A : Finset (TrapElem 4 b)} (hI : I ∈ ideals b) (hA : IsAntichain A) :
    tminusIdeal I A = if A ⊆ maximalElems I then 1 else 0 := by
  rw [tminusIdeal]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h1, h2⟩ e he
    rw [maximalElems, Finset.mem_filter]
    refine ⟨h1 he, fun y hy hle => ?_⟩
    by_contra hne
    have hyA : y ∉ A := fun hyA => (hA e he y hyA hne).1 hle
    have := h2 y (Finset.mem_sdiff.2 ⟨hy, hyA⟩) e hle
    exact (Finset.mem_sdiff.1 this).2 he
  · intro h
    refine ⟨fun e he => (Finset.mem_filter.1 (h he)).1, fun x hx y hle => ?_⟩
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    refine Finset.mem_sdiff.2 ⟨mem_ideals.1 hI x hx1 y hle, fun hy => ?_⟩
    have := (Finset.mem_filter.1 (h hy)).2 x hx1 hle
    exact hx2 (this ▸ hy)

theorem tplusIdeal_eq {I A : Finset (TrapElem 4 b)} (hI : I ∈ ideals b) (hA : IsAntichain A) :
    tplusIdeal I A = if A ⊆ minimalCompl I then 1 else 0 := by
  rw [tplusIdeal]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h1, h2⟩ e he
    rw [minimalCompl, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.disjoint_left.1 h1 he, fun z hz hne => ?_⟩
    rcases Finset.mem_union.1 (h2 e (Finset.mem_union_right _ he) z hz) with h | h
    · exact h
    · exact absurd hz (hA z h e he hne).1
  · intro h
    refine ⟨Finset.disjoint_left.2 fun e he => (Finset.mem_filter.1 (h he)).2.1,
      fun x hx y hle => ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_left _ (mem_ideals.1 hI x hx y hle)
    · by_cases hne : y = x
      · exact hne ▸ Finset.mem_union_right _ hx
      · exact Finset.mem_union_left _ ((Finset.mem_filter.1 (h hx)).2.2 y hle hne)

theorem tminusProfile_eq {I : Finset (TrapElem 4 b)} (hb : 4 ≤ b) (hI : I ∈ ideals b)
    (A : Finset (TrapElem 4 b)) :
    tminusProfile (profileOf I) A = if A ⊆ maximalElems I then 1 else 0 := by
  rw [tminusProfile]
  refine if_congr (forall₂_congr fun e _ => ?_) rfl rfl
  have hr := e.hrow
  have hc := e.hcol
  rw [mem_maximalElems hb hI, profileOf_row, off]
  refine and_congr (by omega) ⟨fun h s h1 h2 h3 => ?_, fun h s h1 h2 => ?_⟩
  · have := h ⟨s - 1, by omega⟩ (by change e.row < s - 1 + 1; omega)
      (by change s - 1 + 1 ≤ e.col; omega)
    rw [profileOf_apply] at this
    change rowCount I (s - 1 + 1) ≤ e.col - (s - 1 + 1) at this
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at this
    omega
  · have := h (s.1 + 1) h1 (by omega) h2
    rw [profileOf_apply]
    omega

theorem tplusProfile_eq {I : Finset (TrapElem 4 b)} (hI : I ∈ ideals b)
    (A : Finset (TrapElem 4 b)) :
    tplusProfile (profileOf I) A = if A ⊆ minimalCompl I then 1 else 0 := by
  rw [tplusProfile]
  refine if_congr (forall₂_congr fun e _ => ?_) rfl rfl
  have hr := e.hrow
  have hc := e.hcol
  rw [mem_minimalCompl hI, profileOf_row, off]
  refine and_congr (by omega) ⟨fun h t h1 h2 => ?_, fun h t h1 => ?_⟩
  · have := h ⟨t - 1, by omega⟩ (by change t - 1 + 1 < e.row; omega)
    rw [profileOf_apply] at this
    change rowCount I (t - 1 + 1) ≥ e.col - (t - 1 + 1) + 1 at this
    rw [Nat.sub_add_cancel h1] at this
    omega
  · have := h (t.1 + 1) (by omega) h1
    rw [profileOf_apply]
    omega

/-- Profile toggle indicators agree with the ideal definitions on ideals. -/
theorem tProfile_profileOf (b : ℕ) (hb : 4 ≤ b)
    (I : Finset (TrapElem 4 b)) (hI : I ∈ ideals b)
    (A : Finset (TrapElem 4 b)) (hA : IsAntichain A) :
    tminusProfile (profileOf I) A = tminusIdeal I A ∧
    tplusProfile (profileOf I) A = tplusIdeal I A :=
  ⟨(tminusProfile_eq hb hI A).trans (tminusIdeal_eq hI hA).symm,
    (tplusProfile_eq hI A).trans (tplusIdeal_eq hI hA).symm⟩

/-! ### Profiles and the down-degree -/

theorem rowCount_step {I : Finset (TrapElem 4 b)} (hb : 4 ≤ b) (hI : I ∈ ideals b) {r : ℕ}
    (h1 : 1 ≤ r) (h3 : r ≤ 3) (hpos : 0 < rowCount I (r + 1)) :
    rowCount I (r + 1) + 1 ≤ rowCount I r := by
  have hle := rowCount_le I (show r + 1 ≤ 4 by omega) hb
  let x : TrapElem 4 b := ⟨r + 1, rowCount I (r + 1) + r, by omega, by omega⟩
  have hx : x ∈ I := by
    rw [mem_iff hI]
    change rowCount I (r + 1) + r < rowCount I (r + 1) + (r + 1)
    omega
  let y : TrapElem 4 b := ⟨r, rowCount I (r + 1) + r, by omega, by omega⟩
  have hy : y ∈ I := mem_ideals.1 hI x hx y ⟨Nat.le_succ _, le_refl _⟩
  rw [mem_iff hI] at hy
  change rowCount I (r + 1) + r < rowCount I r + r at hy
  omega

/-- The profile of an ideal is an ideal profile. -/
theorem profileOf_isIdealProfile (b : ℕ) (hb : 4 ≤ b)
    (I : Finset (TrapElem 4 b)) (hI : I ∈ ideals b) :
    IsIdealProfile b (profileOf I) := by
  refine ⟨fun r => ?_, fun r h => ?_⟩
  · have := rowCount_le I (show r.1 + 1 ≤ 4 by omega) hb
    rw [profileOf_apply, rowLen4]
    omega
  · exact rowCount_step hb hI (r := r.1 + 1) (by omega) (by omega) h

theorem card_maximal_row {I : Finset (TrapElem 4 b)} (hb : 4 ≤ b) (hI : I ∈ ideals b)
    {r : ℕ} (h1 : 1 ≤ r) (h4 : r ≤ 4) :
    ((maximalElems I).filter fun e => e.row = r).card =
      if 0 < rowCount I r ∧ (r < 4 → rowCount I (r + 1) = 0 ∨
        rowCount I (r + 1) ≤ rowCount I r - 2) then 1 else 0 := by
  have hle := rowCount_le I h4 hb
  split_ifs with h
  · obtain ⟨hpos, hnext⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨⟨r, rowCount I r + r - 1, ⟨h1, h4⟩, by omega⟩, ?_⟩
    ext e
    rw [Finset.mem_filter, Finset.mem_singleton, mem_maximalElems hb hI]
    constructor
    · rintro ⟨⟨h2, _⟩, rfl⟩
      exact elem_ext rfl (by change e.col = rowCount I e.row + e.row - 1; omega)
    · rintro rfl
      refine ⟨⟨by change rowCount I r + r = rowCount I r + r - 1 + 1; omega, ?_⟩, rfl⟩
      intro s hs hs4 hsc
      change r < s at hs
      change s ≤ rowCount I r + r - 1 at hsc
      change rowCount I s + s ≤ rowCount I r + r - 1
      have key : ∀ k, r + 1 + k ≤ 4 → rowCount I (r + 1 + k) = 0 ∨
          rowCount I (r + 1 + k) + (r + 1 + k) ≤ rowCount I r + r - 1 := by
        intro k
        induction k with
        | zero =>
          intro hk
          rcases hnext (by omega) with h | h
          · exact Or.inl h
          · rcases Nat.eq_zero_or_pos (rowCount I (r + 1)) with h0 | h0
            · exact Or.inl h0
            · right; change rowCount I (r + 1) + (r + 1) ≤ _; omega
        | succ k ih =>
          intro hk
          rcases Nat.eq_zero_or_pos (rowCount I (r + 1 + (k + 1))) with h0 | h0
          · exact Or.inl h0
          · right
            have := rowCount_step hb hI (r := r + 1 + k) (by omega) (by omega) h0
            change rowCount I (r + 1 + (k + 1)) + 1 ≤ _ at this
            rcases ih (by omega) with h | h <;> omega
      have := key (s - (r + 1)) (by omega)
      rw [show r + 1 + (s - (r + 1)) = s by omega] at this
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro e he rfl
    rw [mem_maximalElems hb hI] at he
    have hc := e.hcol
    refine h ⟨by omega, fun hlt => ?_⟩
    by_cases hs : e.row + 1 ≤ e.col
    · have := he.2 (e.row + 1) (by omega) (by omega) hs
      omega
    · left
      by_contra h0
      have := rowCount_step hb hI h1 (by omega) (Nat.pos_of_ne_zero h0)
      omega

theorem sum_rows (S : Finset (TrapElem 4 b)) :
    S.card = ∑ r : Fin 4, (S.filter fun e => e.row = r.1 + 1).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e : TrapElem 4 b =>
    (⟨e.row - 1, by have := e.hrow; omega⟩ : Fin 4)) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  refine Finset.filter_congr fun e _ => ?_
  have := e.hrow
  rw [Fin.ext_iff]
  change e.row - 1 = r.1 ↔ _
  omega

/-- Profile down-degree agrees with ideal down-degree. -/
theorem ddegProfile_profileOf (b : ℕ) (hb : 4 ≤ b)
    (I : Finset (TrapElem 4 b)) (hI : I ∈ ideals b) :
    ddegProfile (profileOf I) = (ddeg I : ℤ) := by
  rw [ddeg, sum_rows, ddegProfile]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [card_maximal_row hb hI (by omega) (by omega)]
  push_cast
  refine if_congr (and_congr Iff.rfl ?_) rfl rfl
  by_cases h : r.1 < 3
  · rw [dif_pos h]
    simp only [show r.1 + 1 < 4 by omega, true_implies]
    exact Iff.rfl
  · rw [dif_neg h]
    simp only [show ¬ r.1 + 1 < 4 by omega, false_implies]

end TrapezoidA4
