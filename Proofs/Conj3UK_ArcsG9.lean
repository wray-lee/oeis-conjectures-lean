import Proofs.Conj3UK_ArcsG9A
import Mathlib.Tactic.Ring

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: G9 (Lemmas 5.0-5.3)

Part 1 (Lemma 5.0 criteria, wrap lemma, x-slot G9x) is in `Proofs.Conj3UK_ArcsG9A`.
This file: boundary families (Lemma 4), E values (Lemmas 5.1, 5.2), and G9 (Lemma 5.3).
-/

namespace Leaper

/-! ## Bottom-cell predicate values and y-family list (Lemmas 4, 5.2) -/

/-- The bottom predicates at `(k-1, j, l)` and `(k, s=j+1, l)` are complementary. -/
theorem kinZA_bot_opp {k d r j l : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) :
    kinZA k d r j l (k - 1) j l ↔ ¬ kinZA k d r j l k (j + 1) l := by
  have hk1 : 1 ≤ k := by omega
  have hl' : l < d := by omega
  have hjc : j ≤ k - 2 ∨ k - 1 ≤ j := by omega
  rcases hjc with hjc | hjc
  · have hA : kinZA k d r j l (k - 1) j l := by
      refine ⟨hl', by omega, ?_⟩
      unfold kArms; rw [if_pos hjc]
      refine Or.inl ⟨rfl, by omega, by omega, by omega, by omega⟩
    have hB : ¬ kinZA k d r j l k (j + 1) l := by
      rintro ⟨-, -, h⟩; unfold kArms at h; rw [if_pos hjc] at h
      rcases h with ⟨-, -, -, -, h4⟩ | ⟨hc, -, -, -, -⟩
      · have h5 := h4 (by omega : k ≤ k)
        omega
      · omega
    exact ⟨fun _ => hB, fun _ => hA⟩
  · have hA : ¬ kinZA k d r j l (k - 1) j l := by
      rintro ⟨-, -, h⟩; unfold kArms at h; rw [if_neg (by omega : ¬ j ≤ k - 2)] at h
      rcases h with ⟨-, -, -, -, h4, -⟩ | ⟨hc, -, -, -⟩
      · have h5 := h4 (by omega : k - 1 < k)
        omega
      · omega
    have hB : kinZA k d r j l k (j + 1) l := by
      refine ⟨hl', by omega, ?_⟩
      unfold kArms; rw [if_neg (by omega : ¬ j ≤ k - 2)]
      left
      refine ⟨rfl, by omega, by omega, ?_, ?_, by omega⟩
      · intro _
        have h0 : j - (k - 1) ≤ k - 1 := by omega
        omega
      · intro hlt; omega
    exact ⟨fun hP => (hA hP).elim, fun hn => (hn hB).elim⟩

/-- Case I low-arm height bound `g1(t)`. -/
def kG1 (k j t : ℕ) : ℕ := if t ≤ k - 1 then t - (k - 1 - j) else t - (k - 1 - j) - 1
/-- Case II high-arm height bound `g3(t)`. -/
def kG3 (k j t : ℕ) : ℕ := t + (j - (k - 1)) + (if t < k then 1 else 0)

/-- Arm predicate, case I low. -/
def kArmIL (k d r j l t s c : ℕ) : Prop :=
  c = l ∧ k - 1 - j ≤ t ∧ t ≤ k + 1 + j ∧ s ≤ kG1 k j t
/-- Arm predicate, case I high. -/
def kArmIH (k d r j l t s c : ℕ) : Prop :=
  c = l + r ∧ k - 2 - j ≤ t ∧ t ≤ k + j ∧ t + (k - 2 - j) ≤ s ∧ s ≤ 2 * k - 2
/-- Arm predicate, case II high. -/
def kArmIIH (k d r j l t s c : ℕ) : Prop :=
  c = l ∧ j - (k - 1) + 1 ≤ t ∧ t ≤ 2 * k - 1 - (j - (k - 1)) ∧
    kG3 k j t ≤ s ∧ s ≤ 2 * k - 1
/-- Arm predicate, case II low. -/
def kArmIIL (k d r j l t s c : ℕ) : Prop :=
  c = l + (d - r) ∧ j - (k - 1) + 2 ≤ t ∧ t ≤ 2 * k - (j - (k - 1)) ∧
    s ≤ t - (j - (k - 1)) - 2

/-- `kArms` in terms of the named arm predicates. -/
theorem kArms_iff_arms {k d r j l t s c : ℕ} (hk : 1 ≤ k) (hj : j < 2 * k - 1) :
    kArms k d r j l t s c ↔
      if j ≤ k - 2 then kArmIL k d r j l t s c ∨ kArmIH k d r j l t s c
      else kArmIIH k d r j l t s c ∨ kArmIIL k d r j l t s c := by
  unfold kArms kArmIL kArmIH kArmIIH kArmIIL kG1 kG3
  by_cases hjc : j ≤ k - 2
  · rw [if_pos hjc, if_pos hjc]
    constructor
    · rintro (⟨hcl, h1, h2, h3, h4⟩ | hh)
      · left
        refine ⟨hcl, h1, h2, ?_⟩
        by_cases htk : t < k
        · have htle : t ≤ k - 1 := by omega
          rw [if_pos htle]; omega
        · have htle : ¬ t ≤ k - 1 := by omega
          rw [if_neg htle]
          have := h4 (by omega)
          omega
      · exact Or.inr hh
    · rintro (⟨hcl, h1, h2, hs⟩ | hh)
      · left
        refine ⟨hcl, h1, h2, ?_, ?_⟩
        · by_cases htk : t < k
          · have htle : t ≤ k - 1 := by omega
            rw [if_pos htle] at hs; omega
          · have htle : ¬ t ≤ k - 1 := by omega
            rw [if_neg htle] at hs; omega
        · intro hkt
          have htle : ¬ t ≤ k - 1 := by omega
          rw [if_neg htle] at hs; omega
      · exact Or.inr hh
  · rw [if_neg hjc, if_neg hjc]
    constructor
    · rintro (⟨hcl, h1, h2, h3, h4, h5⟩ | hh)
      · left
        refine ⟨hcl, h1, h2, ?_, h5⟩
        by_cases htk : t < k
        · rw [if_pos htk]; exact h4 htk
        · rw [if_neg htk]; exact h3 (by omega)
      · right
        exact ⟨hh.1, hh.2.1, by omega, by omega⟩
    · rintro (⟨hcl, h1, h2, h3, h5⟩ | hh)
      · left
        refine ⟨hcl, h1, h2, ?_, ?_, h5⟩
        · intro hkt
          by_cases htk : t < k
          · rw [if_pos htk] at h3; omega
          · rw [if_neg htk] at h3; omega
        · intro htk
          rw [if_pos htk] at h3; omega
      · right
        exact ⟨hh.1, hh.2.1, by omega, by omega⟩

/-- Family list of non-wrap crossing `y`-slots (Lemma 4), in state `(e,t,s,c)`. -/
def kyFam (k d r j l e t s c : ℕ) : Prop :=
  if j ≤ k - 2 then
    (e = 0 ∧ c = l ∧ k - 1 - j ≤ t ∧ t ≤ k + 1 + j ∧ kG1 k j t = s)
    ∨ (e = 1 ∧ c = l ∧ t = k - 1 ∧ s = j)
    ∨ (e = 1 ∧ c = l ∧ t = k + 1 + j ∧ s ≤ 2 * j + 1)
    ∨ (e = 1 ∧ c = l + r ∧ j ≤ k - 3 ∧ t = k - 3 - j ∧
        2 * (k - 2 - j) - 1 ≤ s ∧ s ≤ 2 * k - 3)
    ∨ (e = 0 ∧ c = l + r ∧ k - 2 - j ≤ t ∧ t ≤ k + j ∧
        1 ≤ t + (k - 2 - j) ∧ s = t + (k - 2 - j) - 1)
  else
    (e = 0 ∧ c = l ∧ j - (k - 1) + 1 ≤ t ∧ t ≤ 2 * k - 1 - (j - (k - 1)) ∧
      s = kG3 k j t - 1)
    ∨ (e = 1 ∧ c = l ∧ t = j - (k - 1) ∧
        kG3 k j (j - (k - 1) + 1) - 1 ≤ s ∧ s ≤ 2 * k - 2)
    ∨ (e = 1 ∧ c = l ∧ j - (k - 1) ≤ k - 2 ∧ t = k - 1 ∧ s = k + (j - (k - 1)) - 1)
    ∨ (e = 0 ∧ c = l + (d - r) ∧ j - (k - 1) + 2 ≤ t ∧ t ≤ 2 * k - (j - (k - 1)) ∧
        s = t - (j - (k - 1)) - 2)
    ∨ (e = 1 ∧ c = l + (d - r) ∧ t = 2 * k - (j - (k - 1)) ∧
        s ≤ 2 * k - 2 * (j - (k - 1)) - 2)

/-! ### Auxiliary lemmas for the crossing family list -/

theorem kArmIL_iff {k d r j l t s c : ℕ} :
    kArmIL k d r j l t s c ↔ c = l ∧ k - 1 - j ≤ t ∧ t ≤ k + 1 + j ∧ s ≤ kG1 k j t := Iff.rfl
theorem kArmIH_iff {k d r j l t s c : ℕ} :
    kArmIH k d r j l t s c ↔ c = l + r ∧ k - 2 - j ≤ t ∧ t ≤ k + j ∧
      t + (k - 2 - j) ≤ s ∧ s ≤ 2 * k - 2 := Iff.rfl
theorem kArmIIH_iff {k d r j l t s c : ℕ} :
    kArmIIH k d r j l t s c ↔ c = l ∧ j - (k - 1) + 1 ≤ t ∧ t ≤ 2 * k - 1 - (j - (k - 1)) ∧
      kG3 k j t ≤ s ∧ s ≤ 2 * k - 1 := Iff.rfl
theorem kArmIIL_iff {k d r j l t s c : ℕ} :
    kArmIIL k d r j l t s c ↔ c = l + (d - r) ∧ j - (k - 1) + 2 ≤ t ∧
      t ≤ 2 * k - (j - (k - 1)) ∧ s ≤ t - (j - (k - 1)) - 2 := Iff.rfl

/-- Case I, `e = 0`, `c = l`, cross: `Y0L`. -/
theorem kyFam_I_e0_cl {k d r j l t s : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hjc : j ≤ k - 2)
    (hcross : kArmIL k d r j l t s l ∨ kArmIH k d r j l t s l ↔
      ¬ (kArmIL k d r j l t (s + 1) l ∨ kArmIH k d r j l t (s + 1) l)) :
    k - 1 - j ≤ t ∧ t ≤ k + 1 + j ∧ kG1 k j t = s := by
  have hIHs : ¬ kArmIH k d r j l t s l := by
    rw [kArmIH_iff]; rintro ⟨h, -⟩; omega
  have hIHt : ¬ kArmIH k d r j l t (s + 1) l := by
    rw [kArmIH_iff]; rintro ⟨h, -⟩; omega
  have hl' : l ≠ l + r := by omega
  have hILs : kArmIL k d r j l t s l ↔ ¬ kArmIL k d r j l t (s + 1) l := by
    constructor
    · intro h1 h2
      exact hcross.mp (Or.inl h1) (Or.inl h2)
    · intro h
      by_contra h1
      have hT : ¬ (kArmIL k d r j l t (s + 1) l ∨ kArmIH k d r j l t (s + 1) l) :=
        fun hT => hT.elim h hIHt
      have hS : kArmIL k d r j l t s l ∨ kArmIH k d r j l t s l := hcross.mpr hT
      exact hS.elim h1 hIHs
  rw [kArmIL_iff] at hILs
  by_cases hrng : k - 1 - j ≤ t ∧ t ≤ k + 1 + j
  · by_cases hle : s ≤ kG1 k j t
    · by_cases heq : s = kG1 k j t
      · exact ⟨hrng.1, hrng.2, heq.symm⟩
      · exfalso
        have hlt : s + 1 ≤ kG1 k j t := by omega
        have h1 : l = l ∧ k - 1 - j ≤ t ∧ t ≤ k + 1 + j ∧ s ≤ kG1 k j t := ⟨rfl, hrng.1, hrng.2, hle⟩
        have h2 : l = l ∧ k - 1 - j ≤ t ∧ t ≤ k + 1 + j ∧ s + 1 ≤ kG1 k j t := ⟨rfl, hrng.1, hrng.2, hlt⟩
        exact (hILs.mp h1) h2
    · exfalso
      have hnt : ¬ kArmIL k d r j l t s l := by
        rw [kArmIL_iff]; rintro ⟨-, -, -, h⟩; exact hle h
      have hT : ¬ (kArmIL k d r j l t (s + 1) l ∨ kArmIH k d r j l t (s + 1) l) := by
        intro hT
        rcases hT with h | h
        · rw [kArmIL_iff] at h; have := h.2.2.2; omega
        · exact hIHt h
      have hS := hcross.mpr hT
      exact hS.elim hnt hIHs
  · exfalso
    have hnt : ¬ kArmIL k d r j l t s l := by
      rw [kArmIL_iff]; rintro ⟨-, h1, h2, -⟩; exact hrng ⟨h1, h2⟩
    have hT : ¬ (kArmIL k d r j l t (s + 1) l ∨ kArmIH k d r j l t (s + 1) l) := by
      intro hT
      rcases hT with h | h
      · rw [kArmIL_iff] at h; exact hrng ⟨h.2.1, h.2.2.1⟩
      · exact hIHt h
    have hS := hcross.mpr hT
    exact hS.elim hnt hIHs


/-! ### Step lemmas for `kG1` -/

theorem kG1_def (k j t : ℕ) :
    kG1 k j t = if t ≤ k - 1 then t - (k - 1 - j) else t - (k - 1 - j) - 1 := rfl

theorem kG1_mono {k j t : ℕ} (hjc : j ≤ k - 2) : kG1 k j (t + 1) ≤ kG1 k j t + 1 := by
  rw [kG1_def, kG1_def]
  by_cases h : t + 1 ≤ k - 1
  · rw [if_pos h, if_pos (by omega)]
    omega
  · rw [if_neg h]
    by_cases h2 : t ≤ k - 1
    · rw [if_pos h2]; omega
    · rw [if_neg h2]; omega

theorem kG1_flat {k j : ℕ} (hjc : j ≤ k - 2) :
    kG1 k j ((k - 1) + 1) = kG1 k j (k - 1) := by
  rw [kG1_def, kG1_def]
  rw [if_neg (by omega), if_pos (by omega)]
  omega

theorem kG1_step {k j t : ℕ} (hjc : j ≤ k - 2) (hT1 : k - 1 - j ≤ t) :
    kG1 k j (t + 1) = kG1 k j t ∨ kG1 k j (t + 1) = kG1 k j t + 1 := by
  have hkj : k - 1 - j = k - (j + 1) := (Nat.sub_sub k 1 j).trans (by rw [Nat.add_comm])
  rw [hkj] at hT1
  unfold kG1
  by_cases h1 : t ≤ k - 1
  · by_cases h2 : t + 1 ≤ k - 1
    · right
      rw [if_pos h2, if_pos h1]
      omega
    · have ht : t = k - 1 := by omega
      left
      rw [if_neg h2, if_pos h1, ht]
      omega
  · have ht : ¬ (t + 1 ≤ k - 1) := by omega
    right
    rw [if_neg ht, if_neg h1]
    omega


/-! ### Remaining case-I family subcases -/

/-- Case I, `e = 0`, `c = l + r`: crossing forces `Y0H`. -/
theorem kyFam_I_e0_hr {k d r j l t s : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hjc : j ≤ k - 2)
    (hwrap : s * d + l + r + d < (2 * k - 1) * d + r)
    (hcross : kArmIL k d r j l t s (l + r) ∨ kArmIH k d r j l t s (l + r) ↔
      ¬ (kArmIL k d r j l t (s + 1) (l + r) ∨ kArmIH k d r j l t (s + 1) (l + r))) :
    k - 2 - j ≤ t ∧ t ≤ k + j ∧ 1 ≤ t + (k - 2 - j) ∧ s = t + (k - 2 - j) - 1 := by
  have hILs : ¬ kArmIL k d r j l t s (l + r) := by
    rw [kArmIL_iff]; rintro ⟨h, -⟩; omega
  have hILt : ¬ kArmIL k d r j l t (s + 1) (l + r) := by
    rw [kArmIL_iff]; rintro ⟨h, -⟩; omega
  have hIHs : kArmIH k d r j l t s (l + r) ↔ ¬ kArmIH k d r j l t (s + 1) (l + r) := by
    constructor
    · intro h1 h2
      exact hcross.mp (Or.inr h1) (Or.inr h2)
    · intro h
      by_contra h1
      have hT : ¬ (kArmIL k d r j l t (s + 1) (l + r) ∨ kArmIH k d r j l t (s + 1) (l + r)) :=
        fun hT => hT.elim hILt h
      have hS : kArmIL k d r j l t s (l + r) ∨ kArmIH k d r j l t s (l + r) := hcross.mpr hT
      exact hS.elim hILs h1
  rw [kArmIH_iff] at hIHs
  set T2 := k - 2 - j with hT2
  set S : Prop := l + r = l + r ∧ T2 ≤ t ∧ t ≤ k + j ∧ t + T2 ≤ s ∧ s ≤ 2 * k - 2
  set T : Prop := l + r = l + r ∧ T2 ≤ t ∧ t ≤ k + j ∧ t + T2 ≤ s + 1 ∧ s + 1 ≤ 2 * k - 2
  have hSc : S ↔ ¬ T := hIHs
  by_cases hS : S
  · -- crossing with source true forces T false, hence s = 2k-2, contradicting non-wrap
    have hT : ¬ T := hSc.mp hS
    have hs : s = 2 * k - 2 := by
      rcases hS with ⟨-, h1, h2, h3, h4⟩
      rcases hT with hTabsurd
      -- T is a conjunction; ¬T with all parts but last true forces s+1 > 2k-2
      by_cases h5 : s + 1 ≤ 2 * k - 2
      · exact absurd ⟨rfl, h1, h2, by omega, h5⟩ hT
      · omega
    have hw : (2 * k - 1) * d + r ≤ s * d + l + r + d := by
      rw [hs]
      have h3 : (2 * k - 2) * d + d = (2 * k - 1) * d := by
        rw [← show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.add_mul, Nat.one_mul]
      have h4 : r ≤ l + r := by omega
      omega
    omega
  · have hT : T := by
      by_contra hnt
      exact hS (hSc.mpr hnt)
    rcases hT with ⟨-, h1, h2, h3, h4⟩
    have hslt : s < t + T2 := by
      by_contra hge
      apply hS
      exact ⟨rfl, h1, h2, by omega, by omega⟩
    have hs : s = t + T2 - 1 := by omega
    have hT2pos : 1 ≤ t + T2 := by omega
    exact ⟨h1, h2, hT2pos, hs⟩


theorem kG1_at_end {k j : ℕ} (hk : 2 ≤ k) (hjc : j ≤ k - 2) : kG1 k j (k + 1 + j) = 2 * j + 1 := by
  have hkj : k - 1 - j = k - (j + 1) := (Nat.sub_sub k 1 j).trans (by rw [Nat.add_comm])
  have hle : j + 1 ≤ k := by omega
  have hk' : k = (k - (j + 1)) + (j + 1) := (Nat.sub_add_cancel hle).symm
  rw [kG1_def, if_neg (by omega), hkj, hk']
  exact (Nat.sub_sub _ _ _).trans (Nat.sub_eq_of_eq_add (by omega))

theorem kG1_at_km1 {k j : ℕ} (hk : 2 ≤ k) (hjc : j ≤ k - 2) : kG1 k j (k - 1) = j := by
  have hkj : k - 1 - j = k - (j + 1) := (Nat.sub_sub k 1 j).trans (by rw [Nat.add_comm])
  have hk' : k - 1 = (k - (j + 1)) + j := by omega
  rw [kG1_def, if_pos (by omega), hkj, hk']
  exact Nat.add_sub_cancel_left _ _

/-- Case I, `e = 1`, `c = l`: crossing forces `Y1Lf` or `Y1Lx`. -/
theorem kyFam_I_e1_cl {k d r j l t s : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hjc : j ≤ k - 2)
    (hcross : kArmIL k d r j l t s l ∨ kArmIH k d r j l t s l ↔
      ¬ (kArmIL k d r j l (t + 1) (s + 1) l ∨ kArmIH k d r j l (t + 1) (s + 1) l)) :
    (t = k - 1 ∧ s = j) ∨ (t = k + 1 + j ∧ s ≤ 2 * j + 1) := by
  have hIHs : ¬ kArmIH k d r j l t s l := by
    rw [kArmIH_iff]; rintro ⟨h, -⟩; omega
  have hIHt : ¬ kArmIH k d r j l (t + 1) (s + 1) l := by
    rw [kArmIH_iff]; rintro ⟨h, -⟩; omega
  have hILs : kArmIL k d r j l t s l ↔ ¬ kArmIL k d r j l (t + 1) (s + 1) l := by
    constructor
    · intro h1 h2; exact hcross.mp (Or.inl h1) (Or.inl h2)
    · intro h
      by_contra h1
      have hT : ¬ (kArmIL k d r j l (t + 1) (s + 1) l ∨ kArmIH k d r j l (t + 1) (s + 1) l) :=
        fun hT => hT.elim h hIHt
      have hS := hcross.mpr hT
      exact hS.elim h1 hIHs
  rw [kArmIL_iff] at hILs
  by_cases hA : k - 1 - j ≤ t ∧ t ≤ k + 1 + j ∧ s ≤ kG1 k j t
  · have hBt : ¬ (k - 1 - j ≤ t + 1 ∧ t + 1 ≤ k + 1 + j ∧ s + 1 ≤ kG1 k j (t + 1)) := by
      intro hB
      exact (hILs.mp ⟨rfl, hA.1, hA.2.1, hA.2.2⟩) ⟨rfl, hB.1, hB.2.1, hB.2.2⟩
    by_cases ht1 : t = k + 1 + j
    · right
      refine ⟨ht1, ?_⟩
      rw [ht1, kG1_at_end hk hjc] at hA
      exact hA.2.2
    · by_cases ht2 : t = k - 1
      · left
        refine ⟨ht2, ?_⟩
        have hA' := hA
        rw [ht2, kG1_at_km1 hk hjc] at hA'
        by_contra hsne
        have hslt : s + 1 ≤ j := by omega
        have ht1 : t + 1 = (k - 1) + 1 := by omega
        have hgk : kG1 k j (t + 1) = j := by rw [ht1, kG1_flat hjc, kG1_at_km1 hk hjc]
        exact hBt ⟨by omega, by omega, by rw [hgk]; exact hslt⟩
      · exfalso
        have hstep : kG1 k j (t + 1) = kG1 k j t + 1 := by
          unfold kG1
          by_cases htk : t ≤ k - 2
          · rw [if_pos (by omega), if_pos (by omega)]; omega
          · rw [if_neg (by omega), if_neg (by omega)]; omega
        apply hBt
        exact ⟨by omega, by omega, by omega⟩
  · have hB : k - 1 - j ≤ t + 1 ∧ t + 1 ≤ k + 1 + j ∧ s + 1 ≤ kG1 k j (t + 1) := by
      by_contra hB
      have hT : ¬ (kArmIL k d r j l (t + 1) (s + 1) l ∨ kArmIH k d r j l (t + 1) (s + 1) l) :=
        fun hT => hT.elim (fun h => hB ⟨h.2.1, h.2.2.1, h.2.2.2⟩) hIHt
      have hS := hcross.mpr hT
      exact hS.elim (fun h => hA ⟨h.2.1, h.2.2.1, h.2.2.2⟩) hIHs
    exfalso
    have hT1 : k - 1 - j ≤ t := by
      have hg1 : kG1 k j (t + 1) ≤ t + 1 - (k - 1 - j) := by
        unfold kG1
        split_ifs <;> omega
      omega
    apply hA
    refine ⟨hT1, by omega, ?_⟩
    by_cases hle : t ≤ k - 1
    · have hgt : kG1 k j t = t - (k - 1 - j) := by unfold kG1; rw [if_pos hle]
      have hgt1 : kG1 k j (t + 1) ≤ t + 1 - (k - 1 - j) := by
        unfold kG1; split_ifs <;> omega
      omega
    · have htge : k ≤ t := by omega
      have hgt : kG1 k j t = t - (k - 1 - j) - 1 := by unfold kG1; rw [if_neg hle]
      have hgt1 : kG1 k j (t + 1) = t + 1 - (k - 1 - j) - 1 := by
        unfold kG1; rw [if_neg (by omega)]
      omega


/-! ### Case-I `e = 1`, `c = l + r` (Y1Hx) -/

theorem kG1_le {k j t : ℕ} (hT1 : k - 1 - j ≤ t) : kG1 k j t ≤ t - (k - 1 - j) := by
  unfold kG1
  split_ifs <;> omega

theorem kG1_ge {k j t : ℕ} (hT1 : k - 1 - j ≤ t) : t - (k - 1 - j) - 1 ≤ kG1 k j t := by
  unfold kG1
  split_ifs <;> omega

theorem kG1_eq_of_lt {k j t : ℕ} (hk : 2 ≤ k) (hjc : j ≤ k - 2) (hT1 : k - 1 - j ≤ t)
    (ht : t ≤ k - 2) : kG1 k j t = t - (k - 1 - j) := by
  unfold kG1; rw [if_pos (by omega)]

/-- Case I, `e = 1`, `c = l + r`: crossing forces `Y1Hx`. -/
theorem kyFam_I_e1_hr {k d r j l t s : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hjc : j ≤ k - 2)
    (hwrap : s * d + (l + r) + d < (2 * k - 1) * d + r)
    (hcross : kArmIL k d r j l t s (l + r) ∨ kArmIH k d r j l t s (l + r) ↔
      ¬ (kArmIL k d r j l (t + 1) (s + 1) (l + r) ∨ kArmIH k d r j l (t + 1) (s + 1) (l + r))) :
    j ≤ k - 3 ∧ t = k - 3 - j ∧ 2 * (k - 2 - j) - 1 ≤ s ∧ s ≤ 2 * k - 3 := by
  have hsle : s ≤ 2 * k - 3 := by
    by_contra hge
    have hge' : 2 * k - 2 ≤ s := by omega
    have hmul : (2 * k - 2) * d ≤ s * d := Nat.mul_le_mul_right d hge'
    have h3 : (2 * k - 1) * d = (2 * k - 2) * d + d := by
      rw [← show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  have hILs : ¬ kArmIL k d r j l t s (l + r) := by
    rw [kArmIL_iff]; rintro ⟨h, -⟩; omega
  have hILt : ¬ kArmIL k d r j l (t + 1) (s + 1) (l + r) := by
    rw [kArmIL_iff]; rintro ⟨h, -⟩; omega
  have hIHs : kArmIH k d r j l t s (l + r) ↔ ¬ kArmIH k d r j l (t + 1) (s + 1) (l + r) := by
    constructor
    · intro h1 h2
      exact hcross.mp (Or.inr h1) (Or.inr h2)
    · intro h
      by_contra h1
      have hT : ¬ (kArmIL k d r j l (t + 1) (s + 1) (l + r) ∨ kArmIH k d r j l (t + 1) (s + 1) (l + r)) :=
        fun hT => hT.elim hILt h
      have hS : kArmIL k d r j l t s (l + r) ∨ kArmIH k d r j l t s (l + r) := hcross.mpr hT
      exact hS.elim hILs h1
  set T2 := k - 2 - j with hT2
  have hT2pos : 1 ≤ T2 := by
    by_contra hz
    have hT2eq : T2 = 0 := by omega
    have hz' : k - 2 - j = 0 := by omega
    have hS' : kArmIH k d r j l t s (l + r) ↔ t ≤ k + j ∧ t ≤ s := by
      rw [kArmIH_iff]
      constructor
      · intro h; exact ⟨h.2.2.1, by have := h.2.2.2.1; omega⟩
      · intro h; exact ⟨rfl, by omega, h.1, by omega, by omega⟩
    have hT' : kArmIH k d r j l (t + 1) (s + 1) (l + r) ↔ t + 1 ≤ k + j ∧ t + 1 ≤ s + 1 := by
      rw [kArmIH_iff]
      constructor
      · intro h; exact ⟨h.2.2.1, by have := h.2.2.2.1; omega⟩
      · intro h; exact ⟨rfl, by omega, h.1, by omega, by omega⟩
    have h' : (t ≤ k + j ∧ t ≤ s) ↔ ¬ (t + 1 ≤ k + j ∧ t + 1 ≤ s + 1) := by
      rw [← hS', ← hT']; exact hIHs
    by_cases hts : t ≤ s
    · have hlt : t < k + j := by
        by_contra hge
        have hte : t = k + j := by omega
        omega
      have := h'.mp ⟨by omega, hts⟩
      exact this ⟨by omega, by omega⟩
    · have hnt : ¬ (t + 1 ≤ k + j ∧ t + 1 ≤ s + 1) := by omega
      exact hts (h'.mpr hnt).2
  have hns : ¬ kArmIH k d r j l t s (l + r) := by
    intro hS
    rw [kArmIH_iff] at hS
    rcases hS with ⟨-, h1, h2, h3, h4⟩
    have htj : t + 1 ≤ k + j := by
      by_contra hge
      have hte : t = k + j := by omega
      have h2k : k + j + T2 = 2 * k - 2 := by omega
      omega
    have hT : kArmIH k d r j l (t + 1) (s + 1) (l + r) := by
      rw [kArmIH_iff]; exact ⟨rfl, by omega, htj, by omega, by omega⟩
    exact (hIHs.mp (by rw [kArmIH_iff]; exact ⟨rfl, h1, h2, h3, h4⟩)) hT
  have hT : kArmIH k d r j l (t + 1) (s + 1) (l + r) := by
    by_contra hnt
    have hS : kArmIL k d r j l t s (l + r) ∨ kArmIH k d r j l t s (l + r) := hcross.mpr (by simp [hnt, hILt])
    exact hS.elim hILs hns
  rw [kArmIH_iff] at hT
  rcases hT with ⟨-, h1, h2, h3, h4⟩
  have htge : T2 - 1 ≤ t := by omega
  have htlt : t < T2 := by
    by_contra hge
    apply hns
    rw [kArmIH_iff]
    exact ⟨rfl, by omega, by omega, by omega, by omega⟩
  have hteq : t = T2 - 1 := by omega
  exact ⟨by omega, by omega, by omega, hsle⟩


/-! ### Case II (`j ≥ k - 1`) -/

theorem kG3_def (k j t : ℕ) :
    kG3 k j t = t + (j - (k - 1)) + (if t < k then 1 else 0) := rfl

theorem kG3_lt {k j t : ℕ} (ht : t < k) : kG3 k j t = t + (j - (k - 1)) + 1 := by
  rw [kG3_def, if_pos ht]

theorem kG3_ge {k j t : ℕ} (ht : k ≤ t) : kG3 k j t = t + (j - (k - 1)) := by
  rw [kG3_def, if_neg (by omega), Nat.add_zero]

theorem k_two_sub_lt {k : ℕ} (hk : 2 ≤ k) : 2 * k - 2 < 2 * k - 1 := by omega

/-- Case II, `e = 0`, `c = l`: crossing forces `Y0H`. -/
theorem kyFam_II_e0_cl {k d r j l t s : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hjc : k - 1 ≤ j)
    (hwrap : s * d + l + d < (2 * k - 1) * d + r)
    (hcross : kArmIIH k d r j l t s l ∨ kArmIIL k d r j l t s l ↔
      ¬ (kArmIIH k d r j l t (s + 1) l ∨ kArmIIL k d r j l t (s + 1) l)) :
    j - (k - 1) + 1 ≤ t ∧ t ≤ 2 * k - 1 - (j - (k - 1)) ∧ s = kG3 k j t - 1 := by
  have hL1 : ¬ kArmIIL k d r j l t s l := by
    rw [kArmIIL_iff]; intro h; have := h.1; omega
  have hL2 : ¬ kArmIIL k d r j l t (s + 1) l := by
    rw [kArmIIL_iff]; intro h; have := h.1; omega
  have hH : kArmIIH k d r j l t s l ↔ ¬ kArmIIH k d r j l t (s + 1) l := by
    constructor
    · intro h1 h2; exact hcross.mp (Or.inl h1) (Or.inl h2)
    · intro h
      by_contra h1
      have hT : ¬ (kArmIIH k d r j l t (s + 1) l ∨ kArmIIL k d r j l t (s + 1) l) :=
        fun hT => hT.elim h hL2
      have hS := hcross.mpr hT
      exact hS.elim h1 hL1
  rw [kArmIIH_iff, kArmIIH_iff] at hH
  have hnS : ¬ (l = l ∧ j - (k - 1) + 1 ≤ t ∧ t ≤ 2 * k - 1 - (j - (k - 1)) ∧
      kG3 k j t ≤ s ∧ s ≤ 2 * k - 1) := by
    rintro ⟨-, h1, h2, h3, h4⟩
    have hsle : s ≤ 2 * k - 2 := by
      by_contra hge
      have hseq : s = 2 * k - 1 := by omega
      rw [hseq] at hwrap
      omega
    exact (hH.mp ⟨rfl, h1, h2, h3, h4⟩) ⟨rfl, h1, h2, by omega, by omega⟩
  have hT : l = l ∧ j - (k - 1) + 1 ≤ t ∧ t ≤ 2 * k - 1 - (j - (k - 1)) ∧
      kG3 k j t ≤ s + 1 ∧ s + 1 ≤ 2 * k - 1 := by
    by_contra hnt
    exact hnS (hH.mpr hnt)
  rcases hT with ⟨-, h1, h2, h3, h4⟩
  have hns' : ¬ kG3 k j t ≤ s := by
    intro hle
    exact hnS ⟨rfl, h1, h2, hle, by omega⟩
  exact ⟨h1, h2, by omega⟩

set_option maxHeartbeats 1000000 in
/-- Case II, `e = 1`, `c = l`, source at `t = j - (k - 1)`: crossing forces `Y1Hxp`. -/
theorem kyFam_II_e1_cl {k d r j l t s : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hjc : k - 1 ≤ j)
    (hwrap : s * d + l + d < (2 * k - 1) * d + r)
    (hcross : kArmIIH k d r j l t s l ∨ kArmIIL k d r j l t s l ↔
      ¬ (kArmIIH k d r j l (t + 1) (s + 1) l ∨ kArmIIL k d r j l (t + 1) (s + 1) l)) :
    (t = j - (k - 1) ∧ kG3 k j (j - (k - 1) + 1) - 1 ≤ s) ∨ (t = k - 1 ∧ s = j) := by
  set p := j - (k - 1) with hp
  have hjk : j = p + (k - 1) := by omega
  have hL1 : ¬ kArmIIL k d r j l t s l := by
    rw [kArmIIL_iff]; intro h; have := h.1; omega
  have hL2 : ¬ kArmIIL k d r j l (t + 1) (s + 1) l := by
    rw [kArmIIL_iff]; intro h; have := h.1; omega
  have hH : kArmIIH k d r j l t s l ↔ ¬ kArmIIH k d r j l (t + 1) (s + 1) l := by
    constructor
    · intro h1 h2; exact hcross.mp (Or.inl h1) (Or.inl h2)
    · intro h
      by_contra h1
      have hT : ¬ (kArmIIH k d r j l (t + 1) (s + 1) l ∨ kArmIIL k d r j l (t + 1) (s + 1) l) :=
        fun hT => hT.elim h hL2
      have hS := hcross.mpr hT
      exact hS.elim h1 hL1
  rw [kArmIIH_iff, kArmIIH_iff] at hH
  have hS : kArmIIH k d r j l t s l ↔
      (p + 1 ≤ t ∧ t ≤ 2 * k - 1 - p ∧ kG3 k j t ≤ s ∧ s ≤ 2 * k - 1) := by
    constructor
    · intro h; exact ⟨by have := h.2.1; omega, by have := h.2.2.1; omega, h.2.2.2.1, h.2.2.2.2⟩
    · intro h; exact ⟨rfl, by omega, by omega, h.2.2.1, h.2.2.2⟩
  have hT : kArmIIH k d r j l (t + 1) (s + 1) l ↔
      (p + 1 ≤ t + 1 ∧ t + 1 ≤ 2 * k - 1 - p ∧ kG3 k j (t + 1) ≤ s + 1 ∧ s + 1 ≤ 2 * k - 1) := by
    constructor
    · intro h; exact ⟨by have := h.2.1; omega, by have := h.2.2.1; omega, h.2.2.2.1, h.2.2.2.2⟩
    · intro h; exact ⟨rfl, by omega, by omega, h.2.2.1, h.2.2.2⟩
  have hHe : (p + 1 ≤ t ∧ t ≤ 2 * k - 1 - p ∧ kG3 k j t ≤ s ∧ s ≤ 2 * k - 1) ↔
      ¬ (p + 1 ≤ t + 1 ∧ t + 1 ≤ 2 * k - 1 - p ∧ kG3 k j (t + 1) ≤ s + 1 ∧ s + 1 ≤ 2 * k - 1) := by
    rw [← hS, ← hT]; exact hH
  have hsle : s ≤ 2 * k - 2 := by
    by_contra hge
    have hseq : s = 2 * k - 1 := by omega
    rw [hseq] at hwrap
    omega
  by_cases htp : t = p
  · left
    refine ⟨htp, ?_⟩
    have hPf : ¬ (p + 1 ≤ t ∧ t ≤ 2 * k - 1 - p ∧ kG3 k j t ≤ s ∧ s ≤ 2 * k - 1) := by
      rintro ⟨h1, -⟩; omega
    have hQ : p + 1 ≤ t + 1 ∧ t + 1 ≤ 2 * k - 1 - p ∧ kG3 k j (t + 1) ≤ s + 1 ∧ s + 1 ≤ 2 * k - 1 := by
      by_contra hnt
      exact hPf (hHe.mpr hnt)
    rw [htp] at hQ
    omega
  · by_cases hlt : t < p
    · exfalso
      have hQf : ¬ (p + 1 ≤ t + 1 ∧ t + 1 ≤ 2 * k - 1 - p ∧ kG3 k j (t + 1) ≤ s + 1 ∧ s + 1 ≤ 2 * k - 1) := by
        rintro ⟨h1, -⟩; omega
      have hP := hHe.mpr hQf
      omega
    · have htge : p + 1 ≤ t := by omega
      have hP : (p + 1 ≤ t ∧ t ≤ 2 * k - 1 - p ∧ kG3 k j t ≤ s ∧ s ≤ 2 * k - 1) ↔
          (t ≤ 2 * k - 1 - p ∧ kG3 k j t ≤ s) := by
        constructor
        · intro h; exact ⟨h.2.1, h.2.2.1⟩
        · intro h; exact ⟨htge, h.1, h.2, by omega⟩
      have hQ : (p + 1 ≤ t + 1 ∧ t + 1 ≤ 2 * k - 1 - p ∧ kG3 k j (t + 1) ≤ s + 1 ∧ s + 1 ≤ 2 * k - 1) ↔
          (t + 1 ≤ 2 * k - 1 - p ∧ kG3 k j (t + 1) ≤ s + 1) := by
        constructor
        · intro h; exact ⟨h.2.1, h.2.2.1⟩
        · intro h; exact ⟨by omega, h.1, h.2, by omega⟩
      rw [hP, hQ] at hHe
      by_cases htu : t + 1 ≤ 2 * k - 1 - p
      · have hP' : (t ≤ 2 * k - 1 - p ∧ kG3 k j t ≤ s) ↔ ¬ (kG3 k j (t + 1) ≤ s + 1) := by
          constructor
          · intro h1 h2
            exact (hHe.mp h1) ⟨htu, h2⟩
          · intro h
            by_contra h1
            have hP := hHe.mpr (fun hT => h hT.2)
            exact h1 hP
        by_cases htk : t + 1 = k
        · right
          have ht_eq : t = k - 1 := by omega
          have hg1 : kG3 k j (t + 1) = kG3 k j t := by
            rw [htk, ht_eq, kG3_ge (le_refl k), kG3_lt (by omega)]; omega
          rw [hg1] at hP'
          constructor
          · exact ht_eq
          · by_contra hne
            by_cases hg : kG3 k j t ≤ s
            · have hnb := hP'.mp (show t ≤ 2 * k - 1 - p ∧ kG3 k j t ≤ s by exact ⟨by omega, hg⟩)
              exact hnb (by omega)
            · have hB : kG3 k j t ≤ s + 1 := by
                by_contra hc
                exact hg (hP'.mpr hc).2
              have hg3val : kG3 k j t = k + p := by
                rw [ht_eq, kG3_lt (by omega)]; omega
              omega
        · have hstep : kG3 k j (t + 1) = kG3 k j t + 1 := by
            rw [kG3_def, kG3_def]
            by_cases h1 : t + 1 < k
            · rw [if_pos h1, if_pos (by omega)]; omega
            · rw [if_neg h1]
              by_cases h2 : t < k
              · rw [if_pos h2]; omega
              · rw [if_neg h2]; omega
          rw [hstep] at hP'
          exfalso
          by_cases hg : kG3 k j t ≤ s
          · exact (hP'.mp ⟨by omega, hg⟩) (by omega)
          · have hA := hP'.mpr (by omega : ¬ (kG3 k j t + 1 ≤ s + 1))
            exact hg hA.2
      · exfalso
        have ht_eq : t = 2 * k - 1 - p := by omega
        have hQf : ¬ (t + 1 ≤ 2 * k - 1 - p ∧ kG3 k j (t + 1) ≤ s + 1) := by
          rintro ⟨h1, -⟩; omega
        have hS : t ≤ 2 * k - 1 - p ∧ kG3 k j t ≤ s := hHe.mpr hQf
        have hg3 : kG3 k j t = 2 * k - 1 := by
          have hge : k ≤ t := by omega
          rw [kG3_ge hge, ht_eq, hjk]; omega
        rw [hg3] at hS
        have h3 : 2 * k - 1 ≤ 2 * k - 2 := le_trans hS.2 hsle
        exact absurd h3 (Nat.not_le.mpr (k_two_sub_lt hk))

/-- Case II, `e = 0`, `c = l + (d - r)`: crossing forces `Y0Lp`. -/
theorem kyFam_II_e0_hl {k d r j l t s : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hjc : k - 1 ≤ j)
    (hcross : kArmIIH k d r j l t s (l + (d - r)) ∨ kArmIIL k d r j l t s (l + (d - r)) ↔
      ¬ (kArmIIH k d r j l t (s + 1) (l + (d - r)) ∨
          kArmIIL k d r j l t (s + 1) (l + (d - r)))) :
    j - (k - 1) + 2 ≤ t ∧ t ≤ 2 * k - (j - (k - 1)) ∧ s = t - (j - (k - 1)) - 2 := by
  set p := j - (k - 1) with hp
  have hH1 : ¬ kArmIIH k d r j l t s (l + (d - r)) := by
    rw [kArmIIH_iff]; intro h; have := h.1; omega
  have hH2 : ¬ kArmIIH k d r j l t (s + 1) (l + (d - r)) := by
    rw [kArmIIH_iff]; intro h; have := h.1; omega
  have hL : kArmIIL k d r j l t s (l + (d - r)) ↔
      ¬ kArmIIL k d r j l t (s + 1) (l + (d - r)) := by
    constructor
    · intro h1 h2; exact hcross.mp (Or.inr h1) (Or.inr h2)
    · intro h
      by_contra h1
      have hT : ¬ (kArmIIH k d r j l t (s + 1) (l + (d - r)) ∨
          kArmIIL k d r j l t (s + 1) (l + (d - r))) := fun hT => hT.elim hH2 h
      have hS := hcross.mpr hT
      exact hS.elim hH1 h1
  rw [kArmIIL_iff, kArmIIL_iff] at hL
  have hS : kArmIIL k d r j l t s (l + (d - r)) ↔ (p + 2 ≤ t ∧ t ≤ 2 * k - p ∧ s ≤ t - p - 2) := by
    constructor
    · intro h; exact ⟨by have := h.2.1; omega, by have := h.2.2.1; omega, h.2.2.2⟩
    · intro h; exact ⟨rfl, by omega, by omega, h.2.2⟩
  have hT : kArmIIL k d r j l t (s + 1) (l + (d - r)) ↔
      (p + 2 ≤ t ∧ t ≤ 2 * k - p ∧ s + 1 ≤ t - p - 2) := by
    constructor
    · intro h; exact ⟨by have := h.2.1; omega, by have := h.2.2.1; omega, h.2.2.2⟩
    · intro h; exact ⟨rfl, by omega, by omega, h.2.2⟩
  have hLe : (p + 2 ≤ t ∧ t ≤ 2 * k - p ∧ s ≤ t - p - 2) ↔
      ¬ (p + 2 ≤ t ∧ t ≤ 2 * k - p ∧ s + 1 ≤ t - p - 2) := by
    rw [← hS, ← hT]; exact hL
  have hrng : p + 2 ≤ t ∧ t ≤ 2 * k - p := by
    by_contra hnr
    have hnt : ¬ (p + 2 ≤ t ∧ t ≤ 2 * k - p ∧ s + 1 ≤ t - p - 2) := by
      rintro ⟨h1, h2, -⟩; exact hnr ⟨h1, h2⟩
    have hs := hLe.mpr hnt
    exact hnr ⟨hs.1, hs.2.1⟩
  have hle : s ≤ t - p - 2 := by
    by_contra hgt
    have hnt : ¬ (p + 2 ≤ t ∧ t ≤ 2 * k - p ∧ s + 1 ≤ t - p - 2) := by
      rintro ⟨-, -, hc⟩; omega
    have hs := hLe.mpr hnt
    omega
  have hge : ¬ (s + 1 ≤ t - p - 2) := by
    intro h
    exact (hLe.mp ⟨hrng.1, hrng.2, hle⟩) ⟨hrng.1, hrng.2, h⟩
  exact ⟨hrng.1, hrng.2, by omega⟩

/-- Case II, `e = 1`, `c = l + (d - r)`: crossing forces `Y1Lxp`. -/
theorem kyFam_II_e1_hl {k d r j l t s : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hjc : k - 1 ≤ j)
    (hcross : kArmIIH k d r j l t s (l + (d - r)) ∨ kArmIIL k d r j l t s (l + (d - r)) ↔
      ¬ (kArmIIH k d r j l (t + 1) (s + 1) (l + (d - r)) ∨
          kArmIIL k d r j l (t + 1) (s + 1) (l + (d - r)))) :
    t = 2 * k - (j - (k - 1)) ∧ s ≤ 2 * k - 2 * (j - (k - 1)) - 2 := by
  set p := j - (k - 1) with hp
  have hH1 : ¬ kArmIIH k d r j l t s (l + (d - r)) := by
    rw [kArmIIH_iff]; intro h; have := h.1; omega
  have hH2 : ¬ kArmIIH k d r j l (t + 1) (s + 1) (l + (d - r)) := by
    rw [kArmIIH_iff]; intro h; have := h.1; omega
  have hL : kArmIIL k d r j l t s (l + (d - r)) ↔
      ¬ kArmIIL k d r j l (t + 1) (s + 1) (l + (d - r)) := by
    constructor
    · intro h1 h2; exact hcross.mp (Or.inr h1) (Or.inr h2)
    · intro h
      by_contra h1
      have hT : ¬ (kArmIIH k d r j l (t + 1) (s + 1) (l + (d - r)) ∨
          kArmIIL k d r j l (t + 1) (s + 1) (l + (d - r))) := fun hT => hT.elim hH2 h
      have hS := hcross.mpr hT
      exact hS.elim hH1 h1
  rw [kArmIIL_iff, kArmIIL_iff] at hL
  have hS : kArmIIL k d r j l t s (l + (d - r)) ↔ (p + 2 ≤ t ∧ t ≤ 2 * k - p ∧ s ≤ t - p - 2) := by
    constructor
    · intro h; exact ⟨by have := h.2.1; omega, by have := h.2.2.1; omega, h.2.2.2⟩
    · intro h; exact ⟨rfl, by omega, by omega, h.2.2⟩
  have hT : kArmIIL k d r j l (t + 1) (s + 1) (l + (d - r)) ↔
      (p + 2 ≤ t + 1 ∧ t + 1 ≤ 2 * k - p ∧ s + 1 ≤ t + 1 - p - 2) := by
    constructor
    · intro h; exact ⟨by have := h.2.1; omega, by have := h.2.2.1; omega, h.2.2.2⟩
    · intro h; exact ⟨rfl, by omega, by omega, h.2.2⟩
  have hLe : (p + 2 ≤ t ∧ t ≤ 2 * k - p ∧ s ≤ t - p - 2) ↔
      ¬ (p + 2 ≤ t + 1 ∧ t + 1 ≤ 2 * k - p ∧ s + 1 ≤ t + 1 - p - 2) := by
    rw [← hS, ← hT]; exact hL
  have hrng : p + 2 ≤ t ∧ t ≤ 2 * k - p := by
    by_contra hnr
    by_cases h1 : p + 2 ≤ t
    · have ht : 2 * k - p < t := by omega
      have hTf : ¬ (p + 2 ≤ t + 1 ∧ t + 1 ≤ 2 * k - p ∧ s + 1 ≤ t + 1 - p - 2) := by
        rintro ⟨-, h2, -⟩; omega
      have hSt := hLe.mpr hTf
      exact hnr ⟨hSt.1, hSt.2.1⟩
    · have ht : t < p + 2 := by omega
      have hSf : ¬ (p + 2 ≤ t ∧ t ≤ 2 * k - p ∧ s ≤ t - p - 2) := by
        rintro ⟨h1', -⟩; omega
      have hTt2 : p + 2 ≤ t + 1 ∧ t + 1 ≤ 2 * k - p ∧ s + 1 ≤ t + 1 - p - 2 := by
        by_contra hnt
        exact hSf (hLe.mpr hnt)
      have hle' : s + 1 ≤ t + 1 - p - 2 := hTt2.2.2
      omega
  have hle : s ≤ t - p - 2 := by
    by_contra hgt
    have hSf : ¬ (p + 2 ≤ t ∧ t ≤ 2 * k - p ∧ s ≤ t - p - 2) := by
      rintro ⟨-, -, hc⟩; omega
    have hTt := hLe.mpr (by
      intro hcon
      exact hgt (by have := hcon.2.2; omega))
    exact hgt (by have := hTt.2.2; omega)
  have hteq : t = 2 * k - p := by
    by_contra hne
    have ht1 : t + 1 ≤ 2 * k - p := by omega
    have hTt : p + 2 ≤ t + 1 ∧ t + 1 ≤ 2 * k - p ∧ s + 1 ≤ t + 1 - p - 2 :=
      ⟨by omega, ht1, by omega⟩
    have hSf := hLe.mpr (by
      intro hcon
      omega)
    rcases hSf with h | h | h
    · omega
    · omega
    · omega
  refine ⟨hteq, ?_⟩
  rw [hteq] at hle
  omega


/-! ### Helper facts for `kG1`, `kG3` used to evaluate `kyE` on families -/

theorem kG1_eq_iff {k j t s : ℕ} (hk : 2 ≤ k) (hjc : j ≤ k - 2) (hT1 : k - 1 - j ≤ t) :
    s ≤ kG1 k j t ↔
      (t ≤ k - 1 ∧ s ≤ t - (k - 1 - j)) ∨ (k ≤ t ∧ s ≤ t - (k - 1 - j) - 1) := by
  rw [kG1_def]
  by_cases htk : t ≤ k - 1
  · rw [if_pos htk]
    constructor
    · intro h; exact Or.inl ⟨htk, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · omega
  · rw [if_neg htk]
    constructor
    · intro h; exact Or.inr ⟨by omega, h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · omega
      · exact h

theorem kG3_eq_iff {k j t s : ℕ} (hk : 2 ≤ k) (hjc : k - 1 ≤ j) :
    kG3 k j t ≤ s ↔
      (t < k ∧ t + (j - (k - 1)) + 1 ≤ s) ∨ (k ≤ t ∧ t + (j - (k - 1)) ≤ s) := by
  rw [kG3_def]
  by_cases htk : t < k
  · rw [if_pos htk]
    constructor
    · intro h; exact Or.inl ⟨htk, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · omega
  · rw [if_neg htk]
    constructor
    · intro h; exact Or.inr ⟨by omega, by simpa using h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · omega
      · simpa using h


/-! ### Non-wrap crossing `y`-slots and the family list `kyFam` -/

/-- If `u = (2t+e)a + (sd+c)` with `u` and `u+b` of valid block shape, then
`kZA` at `u` and `u+b` are the `kinZA` indicator at the two states. -/
theorem kZA_yslot_step {k d r j l t e s c : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (he : e ≤ 1) (hc : c < d) (hu : s * d + c < (2 * k - 1) * d + r)
    (hu1 : (s + 1) * d + c < (2 * k - 1) * d + r)
    (hv : (2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d)
    (hvb : (2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c) < 4 * k * (2 * k * d + r) - d) :
    kZA k d r j l ((2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c)) =
        (if kinZA k d r j l t s c then 1 else 0) ∧
      kZA k d r j l ((2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r)) =
        (if kinZA k d r j l (t + e) (s + 1) c then 1 else 0) := by
  have hk1 : 1 ≤ k := by omega
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hbd : b = a + d := by rw [ha, hb]; exact k_b_def k d r hk1
  have hstep : (2 * t + e) * a + (s * d + c) + b =
      (2 * (t + e) + (1 - e)) * a + ((s + 1) * d + c) := by
    have h1 : (2 * (t + e) + (1 - e)) = 2 * t + e + 1 := by omega
    have h2 : (s + 1) * d + c = s * d + c + d := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [h1, h2, hbd]
    have h3 : (2 * t + e + 1) * a = (2 * t + e) * a + a := by rw [Nat.add_mul, Nat.one_mul]
    omega
  constructor
  · exact kZA_state (k := k) (d := d) (r := r) (j := j) (l := l) (t := t) (e := e) (s := s) (c := c)
      hk1 hd he hc hu hvb
  · have hdst : (2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r) =
        (2 * (t + e) + (1 - e)) * ((2 * k - 1) * d + r) + ((s + 1) * d + c) := by
      rw [← ha, ← hb]; exact hstep
    have hv' : (2 * (t + e) + (1 - e)) * ((2 * k - 1) * d + r) + ((s + 1) * d + c) <
        4 * k * (2 * k * d + r) - d := by rw [← hdst]; exact hv
    rw [hdst]
    exact kZA_state (k := k) (d := d) (r := r) (j := j) (l := l) (t := t + e) (e := 1 - e)
      (s := s + 1) (c := c) hk1 hd (by omega) hc hu1 hv'


/-- Case I part of the family lemma: crossing state belongs to the five case-I families. -/
theorem kyFam_of_cross_I {k d r j l e t s c : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (he : e ≤ 1) (hc : c < d)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hu1 : (s + 1) * d + c < (2 * k - 1) * d + r)
    (hjc : j ≤ k - 2)
    (hArms : kArms k d r j l t s c ↔ ¬ kArms k d r j l (t + e) (s + 1) c) :
    (e = 0 ∧ c = l ∧ k - 1 - j ≤ t ∧ t ≤ k + 1 + j ∧ kG1 k j t = s)
    ∨ (e = 1 ∧ c = l ∧ t = k - 1 ∧ s = j)
    ∨ (e = 1 ∧ c = l ∧ t = k + 1 + j ∧ s ≤ 2 * j + 1)
    ∨ (e = 1 ∧ c = l + r ∧ j ≤ k - 3 ∧ t = k - 3 - j ∧
        2 * (k - 2 - j) - 1 ≤ s ∧ s ≤ 2 * k - 3)
    ∨ (e = 0 ∧ c = l + r ∧ k - 2 - j ≤ t ∧ t ≤ k + j ∧
        1 ≤ t + (k - 2 - j) ∧ s = t + (k - 2 - j) - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hsle1 := k_s_le_of_u_lt_a hk1 (by omega : 0 < d) hr hc hu1
  have hsle : s ≤ 2 * k - 2 := by omega
  have hwrap : s * d + c + d < (2 * k - 1) * d + r := by
    have h1 : (s + 1) * d + c = s * d + c + d := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [← h1]; exact hu1
  have h1 : kArms k d r j l t s c ↔ kArmIL k d r j l t s c ∨ kArmIH k d r j l t s c := by
    rw [kArms_iff_arms hk1 hj, if_pos hjc]
  have h2 : kArms k d r j l (t + e) (s + 1) c ↔
      kArmIL k d r j l (t + e) (s + 1) c ∨ kArmIH k d r j l (t + e) (s + 1) c := by
    rw [kArms_iff_arms hk1 hj, if_pos hjc]
  rw [h1, h2] at hArms
  have hc_shape : c = l ∨ c = l + r := by
    by_cases hs : kArmIL k d r j l t s c ∨ kArmIH k d r j l t s c
    · exact hs.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    · have ht : kArmIL k d r j l (t + e) (s + 1) c ∨ kArmIH k d r j l (t + e) (s + 1) c := by
        by_contra hnt; exact hs (hArms.mpr hnt)
      exact ht.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  cases hc_shape with
  | inl hcl =>
    cases (show e = 0 ∨ e = 1 by omega) with
    | inl he0 =>
      subst he0
      have hc' : kArmIL k d r j l t s l ∨ kArmIH k d r j l t s l ↔
          ¬ (kArmIL k d r j l t (s + 1) l ∨ kArmIH k d r j l t (s + 1) l) := by
        rw [hcl] at hArms; exact hArms
      have h := kyFam_I_e0_cl hk hr hmr hl hj hjc hc'
      left
      exact ⟨rfl, hcl, h.1, h.2.1, h.2.2⟩
    | inr he1 =>
      subst he1
      have hc' : kArmIL k d r j l t s l ∨ kArmIH k d r j l t s l ↔
          ¬ (kArmIL k d r j l (t + 1) (s + 1) l ∨ kArmIH k d r j l (t + 1) (s + 1) l) := by
        rw [hcl] at hArms; exact hArms
      have h := kyFam_I_e1_cl hk hr hmr hl hj hjc hc'
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; exact ⟨rfl, hcl, h1, h2⟩
      · right; right; left; exact ⟨rfl, hcl, h1, h2⟩
  | inr hcl =>
    cases (show e = 0 ∨ e = 1 by omega) with
    | inl he0 =>
      subst he0
      have hc' : kArmIL k d r j l t s (l + r) ∨ kArmIH k d r j l t s (l + r) ↔
          ¬ (kArmIL k d r j l t (s + 1) (l + r) ∨ kArmIH k d r j l t (s + 1) (l + r)) := by
        rw [hcl] at hArms; exact hArms
      have hwrap' : s * d + l + r + d < (2 * k - 1) * d + r := by
        have h2 := hwrap; rw [hcl] at h2
        have h3 : s * d + l + r + d = s * d + (l + r) + d := by omega
        rw [h3]; exact h2
      have h := kyFam_I_e0_hr hk hr hmr hl hj hjc hwrap' hc'
      right; right; right; right
      exact ⟨rfl, hcl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    | inr he1 =>
      subst he1
      have hc' : kArmIL k d r j l t s (l + r) ∨ kArmIH k d r j l t s (l + r) ↔
          ¬ (kArmIL k d r j l (t + 1) (s + 1) (l + r) ∨ kArmIH k d r j l (t + 1) (s + 1) (l + r)) := by
        rw [hcl] at hArms; exact hArms
      have hwrap' : s * d + (l + r) + d < (2 * k - 1) * d + r := by
        have := hwrap; rw [hcl] at this; exact this
      have h := kyFam_I_e1_hr hk hr hmr hl hj hjc hwrap' hc'
      right; right; right; left
      exact ⟨rfl, hcl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩




/-- Case II, `e = 0`: crossing state lies in `Y0H` (c = l) or `Y0Lp` (c = l+m). -/
theorem kyFam_of_cross_II0 {k d r j l t s c : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hc : c < d)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hu1 : (s + 1) * d + c < (2 * k - 1) * d + r)
    (hjc : ¬ j ≤ k - 2)
    (hArms : kArms k d r j l t s c ↔ ¬ kArms k d r j l t (s + 1) c) :
    (c = l ∧ j - (k - 1) + 1 ≤ t ∧ t ≤ 2 * k - 1 - (j - (k - 1)) ∧ s = kG3 k j t - 1)
    ∨ (c = l + (d - r) ∧ j - (k - 1) + 2 ≤ t ∧ t ≤ 2 * k - (j - (k - 1)) ∧
        s = t - (j - (k - 1)) - 2) := by
  have hk1 : 1 ≤ k := by omega
  have hjc' : k - 1 ≤ j := by omega
  have h1 : kArms k d r j l t s c ↔ kArmIIH k d r j l t s c ∨ kArmIIL k d r j l t s c := by
    rw [kArms_iff_arms hk1 hj, if_neg hjc]
  have h2 : kArms k d r j l t (s + 1) c ↔
      kArmIIH k d r j l t (s + 1) c ∨ kArmIIL k d r j l t (s + 1) c := by
    rw [kArms_iff_arms hk1 hj, if_neg hjc]
  rw [h1, h2] at hArms
  by_cases hcl : c = l
  · left
    have hc' : kArmIIH k d r j l t s l ∨ kArmIIL k d r j l t s l ↔
        ¬ (kArmIIH k d r j l t (s + 1) l ∨ kArmIIL k d r j l t (s + 1) l) := by
      rw [hcl] at hArms; exact hArms
    have hwrap : s * d + l + d < (2 * k - 1) * d + r := by
      have h3 : (s + 1) * d + l = s * d + l + d := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hcl] at hu1; rw [← h3]; exact hu1
    have h := kyFam_II_e0_cl hk hr hmr hl hj hjc' hwrap hc'
    exact ⟨hcl, h.1, h.2.1, h.2.2⟩
  · right
    have hcl2 : c = l + (d - r) := by
      by_cases hs : kArmIIH k d r j l t s c ∨ kArmIIL k d r j l t s c
      · exact hs.elim (fun h => (hcl h.1).elim) (fun h => h.1)
      · have ht : kArmIIH k d r j l t (s + 1) c ∨ kArmIIL k d r j l t (s + 1) c := by
          by_contra hnt; exact hs (hArms.mpr hnt)
        exact ht.elim (fun h => (hcl h.1).elim) (fun h => h.1)
    have hc' : kArmIIH k d r j l t s (l + (d - r)) ∨ kArmIIL k d r j l t s (l + (d - r)) ↔
        ¬ (kArmIIH k d r j l t (s + 1) (l + (d - r)) ∨
            kArmIIL k d r j l t (s + 1) (l + (d - r))) := by
      rw [hcl2] at hArms; exact hArms
    have h := kyFam_II_e0_hl hk hr hmr hl hj hjc' hc'
    exact ⟨hcl2, h.1, h.2.1, h.2.2⟩


/-- Case II, `e = 1`: crossing state lies in `Y1Hxp`/`Y1Hfp` (c = l) or `Y1Lxp` (c = l+m). -/
theorem kyFam_of_cross_II1 {k d r j l t s c : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hc : c < d)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hu1 : (s + 1) * d + c < (2 * k - 1) * d + r)
    (hjc : ¬ j ≤ k - 2)
    (hArms : kArms k d r j l t s c ↔ ¬ kArms k d r j l (t + 1) (s + 1) c) :
    (c = l ∧ t = j - (k - 1) ∧ kG3 k j (j - (k - 1) + 1) - 1 ≤ s ∧ s ≤ 2 * k - 2)
    ∨ (c = l ∧ j - (k - 1) ≤ k - 2 ∧ t = k - 1 ∧ s = k + (j - (k - 1)) - 1)
    ∨ (c = l + (d - r) ∧ t = 2 * k - (j - (k - 1)) ∧
        s ≤ 2 * k - 2 * (j - (k - 1)) - 2) := by
  have hk1 : 1 ≤ k := by omega
  have hsle1 := k_s_le_of_u_lt_a hk1 (by omega : 0 < d) hr (by omega : c < d) hu1
  have hsle : s ≤ 2 * k - 2 := by omega
  have hjc' : k - 1 ≤ j := by omega
  have h1 : kArms k d r j l t s c ↔ kArmIIH k d r j l t s c ∨ kArmIIL k d r j l t s c := by
    rw [kArms_iff_arms hk1 hj, if_neg hjc]
  have h2 : kArms k d r j l (t + 1) (s + 1) c ↔
      kArmIIH k d r j l (t + 1) (s + 1) c ∨ kArmIIL k d r j l (t + 1) (s + 1) c := by
    rw [kArms_iff_arms hk1 hj, if_neg hjc]
  rw [h1, h2] at hArms
  have hjk : j = (j - (k - 1)) + (k - 1) := by omega
  by_cases hcl : c = l
  · have hc' : kArmIIH k d r j l t s l ∨ kArmIIL k d r j l t s l ↔
        ¬ (kArmIIH k d r j l (t + 1) (s + 1) l ∨ kArmIIL k d r j l (t + 1) (s + 1) l) := by
      rw [hcl] at hArms; exact hArms
    have hwrap : s * d + l + d < (2 * k - 1) * d + r := by
      have h3 : (s + 1) * d + l = s * d + l + d := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hcl] at hu1; rw [← h3]; exact hu1
    have h := kyFam_II_e1_cl hk hr hmr hl hj hjc' hwrap hc'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨hcl, h1, h2, hsle⟩
    · by_cases hp2 : j - (k - 1) ≤ k - 2
      · right; left; exact ⟨hcl, hp2, h1, by omega⟩
      · have hg3view : kG3 k j (j - (k - 1) + 1) - 1 = j := by
          rw [show j - (k - 1) + 1 = k by omega, kG3_ge (le_refl k), hjk]; omega
        have ht_eq : t = j - (k - 1) := by omega
        left; exact ⟨hcl, ht_eq, by omega, hsle⟩
  · right; right
    have hcl2 : c = l + (d - r) := by
      by_cases hs : kArmIIH k d r j l t s c ∨ kArmIIL k d r j l t s c
      · exact hs.elim (fun h => (hcl h.1).elim) (fun h => h.1)
      · have ht : kArmIIH k d r j l (t + 1) (s + 1) c ∨ kArmIIL k d r j l (t + 1) (s + 1) c := by
          by_contra hnt; exact hs (hArms.mpr hnt)
        exact ht.elim (fun h => (hcl h.1).elim) (fun h => h.1)
    have hc' : kArmIIH k d r j l t s (l + (d - r)) ∨ kArmIIL k d r j l t s (l + (d - r)) ↔
        ¬ (kArmIIH k d r j l (t + 1) (s + 1) (l + (d - r)) ∨
            kArmIIL k d r j l (t + 1) (s + 1) (l + (d - r))) := by
      rw [hcl2] at hArms; exact hArms
    have h := kyFam_II_e1_hl hk hr hmr hl hj hjc' hc'
    exact ⟨hcl2, h.1, h.2⟩

/-- A non-wrap crossing `y`-slot source state lies in the family list `kyFam`. -/
theorem kyFam_of_cross {k d r j l e t s c : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (he : e ≤ 1) (hc : c < d)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hu1 : (s + 1) * d + c < (2 * k - 1) * d + r)
    (hcross : kinZA k d r j l t s c ↔ ¬ kinZA k d r j l (t + e) (s + 1) c) :
    kyFam k d r j l e t s c := by
  have hk1 : 1 ≤ k := by omega
  have hArms : kArms k d r j l t s c ↔ ¬ kArms k d r j l (t + e) (s + 1) c := by
    have h1 : kinZA k d r j l t s c ↔ kArms k d r j l t s c := kinZA_iff_arms hk1 hr hmr hl
    have h2 : kinZA k d r j l (t + e) (s + 1) c ↔ kArms k d r j l (t + e) (s + 1) c :=
      kinZA_iff_arms hk1 hr hmr hl
    rw [h1, h2] at hcross; exact hcross
  by_cases hjc : j ≤ k - 2
  · have h := kyFam_of_cross_I hk hr hmr hl hj he hc hu hu1 hjc hArms
    rw [kyFam, if_pos hjc]; exact h
  · have hjc' : k - 1 ≤ j := by omega
    rcases (show e = 0 ∨ e = 1 by omega) with he0 | he1
    · subst he0
      have h := kyFam_of_cross_II0 hk hr hmr hl hj hc hu hu1 hjc hArms
      rw [kyFam, if_neg hjc]
      rcases h with ⟨hcl, h1, h2, h3⟩ | ⟨hcl, h1, h2, h3⟩
      · left; exact ⟨rfl, hcl, h1, h2, h3⟩
      · right; right; right; left; exact ⟨rfl, hcl, h1, h2, h3⟩
    · subst he1
      have h := kyFam_of_cross_II1 hk hr hmr hl hj hc hu hu1 hjc hArms
      rw [kyFam, if_neg hjc]
      rcases h with ⟨hcl, h1, h2, h3⟩ | ⟨hcl, h1, h2, h3⟩ | ⟨hcl, h1, h2⟩
      · right; left; exact ⟨rfl, hcl, h1, h2, h3⟩
      · right; right; left; exact ⟨rfl, hcl, h1, h2, h3⟩
      · right; right; right; right; exact ⟨rfl, hcl, h1, h2⟩


/-! ## Final G9 statements (Lemma 5.3) -/

/-- (G9x) for `Z_A(j,l)`: a crossing `x`-slot cannot have `kxE u = 1`. -/
theorem karc_G9x {k d r j l u : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hva : u + ((2 * k - 1) * d + r) < 4 * k * (2 * k * d + r) - d)
    (hne : kZA k d r j l u ≠ kZA k d r j l (u + ((2 * k - 1) * d + r))) :
    kxE k d r u = 0 :=
  karc_G9x_slot hk hd hr hmr hj hl hva hne

/-- Wrap `y`-slots of `Z_A(j,l)` never cross (Lemma 3). -/
theorem karc_G9y_wrap {k d r j l u : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1)
    (hvb : u + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hwrap : (2 * k - 1) * d + r ≤ u % ((2 * k - 1) * d + r) + d) :
    kZA k d r j l u = kZA k d r j l (u + (2 * k * d + r)) :=
  karc_wrap hk hd hr hmr hl hj hvb hwrap


/-! ### Evaluating `kyE` on the family list (Lemma 5.2) -/

/-- `kyE` at the bottom-A vertex `w = kcellA k d r (2k-1) j l` is 1. -/
theorem kyE_bottom_w {k d r j l : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kyE k d r (kcellA k d r (2 * k - 1) j l) = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hl' : l < d := by omega
  have hR := kZA_bot_repr hk1 hd hr hj hl
  set w := kcellA k d r (2 * k - 1) j l with hw
  have hsa : j * d + l < (2 * k - 1) * d + r := by
    have h1 : (j + 1) * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hwst : w = (2 * (k - 1) + 1) * ((2 * k - 1) * d + r) + (j * d + l) := hR.1
  rw [hwst]
  have hJ : kyE k d r ((2 * (k - 1) + 1) * ((2 * k - 1) * d + r) + (j * d + l)) =
      if (2 * (k - 1) + 1) % 2 = 0 then (if 2 * (k - 1) + 1 ≤ j then 1 else 0)
        else (if j < 2 * (k - 1) + 1 then 1 else 0) :=
    kyE_J_state hk1 hd hr hmr (by omega) (by omega) hsa (by omega)
  rw [hJ]
  have hodd : (2 * (k - 1) + 1) % 2 = 1 := by omega
  rw [if_neg (by omega : ¬ (2 * (k - 1) + 1) % 2 = 0)]
  have hlt : j < 2 * (k - 1) + 1 := by omega
  rw [if_pos hlt]

/-- `kyE` at `w + a` (state `(k, 0, j, l)`, `D` region `q = 2k`) is 1. -/
theorem kyE_bottom_wa {k d r j l : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kyE k d r (kcellA k d r (2 * k - 1) j l + ((2 * k - 1) * d + r)) = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hR := kZA_bot_repr hk1 hd hr hj hl
  set w := kcellA k d r (2 * k - 1) j l with hw
  have hsa : j * d + l < (2 * k - 1) * d + r := by
    have h1 : (j + 1) * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hwst : w + ((2 * k - 1) * d + r) = (2 * k + 0) * ((2 * k - 1) * d + r) + (j * d + l) := hR.2.1
  rw [hwst]
  rw [kyE_D2k_state (k := k) (d := d) (r := r) (s := j) (c := l) hk1 hd hr hmr (by omega) hsa]
  rw [if_pos]
  left
  exact ⟨by omega, by omega⟩


/-- Family member `w` belongs to `kyFam` in the `(e,t,s,c)` state of `w`. -/
theorem kyFam_at_w {k d r j l : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) :
    kyFam k d r j l 1 (k - 1) j l := by
  have hk1 : 1 ≤ k := by omega
  by_cases hjc : j ≤ k - 2
  · rw [kyFam, if_pos hjc]
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · rw [kyFam, if_neg hjc]
    have hjc' : k - 1 ≤ j := by omega
    have hjk : j = (j - (k - 1)) + (k - 1) := by omega
    by_cases hp2 : j - (k - 1) ≤ k - 2
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hp2, rfl, by omega⟩))
    · have hp3 : j - (k - 1) = k - 1 := by omega
      have hg3view : kG3 k j (j - (k - 1) + 1) - 1 = j := by
        rw [show j - (k - 1) + 1 = k by omega, kG3_ge (le_refl k), hjk]; omega
      have ht_eq : k - 1 = j - (k - 1) := by omega
      exact Or.inr (Or.inl ⟨rfl, rfl, ht_eq, by omega, by omega⟩)

/-- Family member `w + a` belongs to `kyFam` in state `(e=0, t=k, s=j, c=l)`. -/
theorem kyFam_at_wa {k d r j l : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) :
    kyFam k d r j l 0 k j l := by
  have hk1 : 1 ≤ k := by omega
  by_cases hjc : j ≤ k - 2
  · rw [kyFam, if_pos hjc]
    left
    have hg1 : kG1 k j k = j := by
      have hkj : k - 1 - j = k - (j + 1) := (Nat.sub_sub k 1 j).trans (by rw [Nat.add_comm])
      rw [kG1_def, if_neg (by omega : ¬ k ≤ k - 1), hkj]
      omega
    exact ⟨rfl, rfl, by omega, by omega, hg1⟩
  · rw [kyFam, if_neg hjc]
    have hjc' : k - 1 ≤ j := by omega
    have hjk : j = (j - (k - 1)) + (k - 1) := by omega
    left
    have hg3 : kG3 k j k - 1 = j := by
      rw [kG3_ge (le_refl k), hjk]; omega
    exact ⟨rfl, rfl, by omega, by omega, hg3.symm⟩



/-! Lemma 5.2 and (G9y) (Lemma 5.3 (ii)) are proved in `Conj3UK_ArcsG9y` (`kyE_cross_zero`, `karc_G9y`). -/

end Leaper
