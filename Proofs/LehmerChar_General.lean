import Proofs.LehmerChar_Avg
import Proofs.LehmerChar_Count

/-!
General pattern length: the character sum
`S(n) = Σ_J tailCoeff(J)` is reduced, by the sign cancellation under right
multiplication by `swap (n-2) (n-1)` and the six-class counts of
`LehmerChar_Count`, to explicit formulas in `m = n - k` whose coefficients
(the class representatives `patCoeff`) are independent of `n`.
-/

namespace LehmerHomomesy

/-! ### Class representatives: `coeffOf` and `patCoeff` -/

open Classical in
/-- The common `tailCoeff` value on a tail-use pattern `S` (0 if no strictly
monotone tuple realizes `S`). -/
noncomputable def coeffOf {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k))
    (S : Finset ℕ) : ℚ :=
  if h : ∃ idx : Fin k → Fin n, StrictMono idx ∧
      ∀ t, t < 4 → (UsesTail idx t ↔ t ∈ S)
    then tailCoeff hn pat (Classical.choose h) else 0

/-- `coeffOf` at the fixed reference size `k + 4`, where every pattern with
`S.card ≤ k` is realized (by `glue`). -/
noncomputable def patCoeff {k : ℕ} (pat : Equiv.Perm (Fin k)) (S : Finset ℕ) : ℚ :=
  coeffOf (n := k + 4) (by omega) pat S

/-- A strictly monotone tuple in `Fin (k + 4)` realizing the pattern `S`,
built with `glue` from the identity head. -/
lemma exists_idx_pattern_ref {k : ℕ} (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4)
    (hScard : S.card ≤ k) (hSpos : 0 < S.card) :
    ∃ idx : Fin k → Fin (k + 4), StrictMono idx ∧
      ∀ t, t < 4 → (UsesTail idx t ↔ t ∈ S) := by
  classical
  set j : ℕ := k - S.card with hjdef
  have hj : j + S.card = k := by omega
  have hjk : j ≤ k := by omega
  set θ : Fin j → Fin (k + 4) := fun a => ⟨a.1, by have ha := a.2; omega⟩ with hθdef
  have hθlt : ∀ a : Fin j, (θ a).1 < (k + 4) - 4 := by
    intro a
    show a.1 < (k + 4) - 4
    have ha := a.2
    omega
  have hθmono : StrictMono θ := by
    intro a b hab
    exact hab
  have hmono := glue_StrictMono S (show 4 ≤ k + 4 by omega) hS4 θ hθmono hθlt
  have huse := glue_usesTail_iff S (show 4 ≤ k + 4 by omega) hS4 θ hθlt
  refine ⟨fun a => glue S (show 4 ≤ k + 4 by omega) hS4 θ (Fin.cast hj.symm a), ?_, ?_⟩
  · intro a b hab
    exact hmono (show Fin.cast hj.symm a < Fin.cast hj.symm b from hab)
  · intro t ht
    constructor
    · rintro ⟨a, ha⟩
      exact (huse t ht).mp ⟨Fin.cast hj.symm a, by
        show (glue S (show 4 ≤ k + 4 by omega) hS4 θ (Fin.cast hj.symm a)).1 =
          (k + 4) - 4 + t
        dsimp only at ha
        omega⟩
    · intro htS
      obtain ⟨b, hb⟩ := (huse t ht).mpr htS
      refine ⟨Fin.cast hj b, ?_⟩
      have he : Fin.cast hj.symm (Fin.cast hj b) = b := by
        rw [Fin.cast_cast]
        simp
      show (glue S (show 4 ≤ k + 4 by omega) hS4 θ
        (Fin.cast hj.symm (Fin.cast hj b))).1 + 4 = (k + 4) + t
      rw [he]
      omega

/-- Every `tailCoeff` on the pattern `S` equals `patCoeff pat S`. -/
lemma tailCoeff_eq_patCoeff {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k))
    (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4) (hScard : S.card ≤ k) (hSpos : 0 < S.card)
    (idx : Fin k → Fin n) (hmono : StrictMono idx)
    (hpat : ∀ t, t < 4 → (UsesTail idx t ↔ t ∈ S)) :
    tailCoeff hn pat idx = patCoeff pat S := by
  classical
  obtain ⟨idx0, hmono0, hpat0⟩ := exists_idx_pattern_ref S hS4 hScard hSpos
  have hex : ∃ idx : Fin k → Fin (k + 4), StrictMono idx ∧
      ∀ t, t < 4 → (UsesTail idx t ↔ t ∈ S) := ⟨idx0, hmono0, hpat0⟩
  have hspec := Classical.choose_spec hex
  unfold patCoeff coeffOf
  rw [dif_pos hex]
  exact tailCoeff_congr hn (by omega) pat idx (Classical.choose hex) hmono hspec.1
    (fun t ht => (hpat t ht).trans (hspec.2 t ht).symm)

/-- `|patCoeff pat {0,1,2,3}| = 1 / k!`. -/
lemma abs_patCoeff_full {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) :
    |patCoeff pat {0, 1, 2, 3}| = 1 / (k.factorial : ℚ) := by
  obtain ⟨idx0, hmono0, hpat0⟩ := exists_idx_pattern_ref {0, 1, 2, 3}
    (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega)
    (by
      have hk_le : ({0, 1, 2, 3} : Finset ℕ).card ≤ k := by
        have h4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
        omega
      exact hk_le)
    (by decide)
  rw [← tailCoeff_eq_patCoeff (by omega : 4 ≤ k + 4) pat {0, 1, 2, 3}
    (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega)
    (by
      have hk_le : ({0, 1, 2, 3} : Finset ℕ).card ≤ k := by
        have h4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
        omega
      exact hk_le)
    (by decide) idx0 hmono0 hpat0]
  apply abs_tailCoeff_full (by omega) pat idx0 hmono0
  intro t ht
  exact (hpat0 t ht).mpr (by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

/-- `|patCoeff pat {0,1,2}| < 1 / k!` (the `u3` coefficient). -/
lemma abs_patCoeff_012_lt {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) :
    |patCoeff pat {0, 1, 2}| < 1 / (k.factorial : ℚ) := by
  obtain ⟨idx0, hmono0, hpat0⟩ := exists_idx_pattern_ref {0, 1, 2}
    (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega)
    (by
      have hk_le : ({0, 1, 2} : Finset ℕ).card ≤ k := by
        have h3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
        omega
      exact hk_le)
    (by decide)
  rw [← tailCoeff_eq_patCoeff (by omega : 4 ≤ k + 4) pat {0, 1, 2}
    (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega)
    (by
      have hk_le : ({0, 1, 2} : Finset ℕ).card ≤ k := by
        have h3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
        omega
      exact hk_le)
    (by decide) idx0 hmono0 hpat0]
  apply abs_tailCoeff_lt (by omega) hk pat idx0 hmono0
  left
  exact ⟨(hpat0 0 (by omega)).mpr (by decide), (hpat0 1 (by omega)).mpr (by decide),
    (hpat0 2 (by omega)).mpr (by decide),
    fun h => (by decide : (3 : ℕ) ∉ ({0, 1, 2} : Finset ℕ)) ((hpat0 3 (by omega)).mp h)⟩

/-- `|patCoeff pat {0,2,3}| < 1 / k!` (the `c10` coefficient). -/
lemma abs_patCoeff_023_lt {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) :
    |patCoeff pat {0, 2, 3}| < 1 / (k.factorial : ℚ) := by
  obtain ⟨idx0, hmono0, hpat0⟩ := exists_idx_pattern_ref {0, 2, 3}
    (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega)
    (by
      have hk_le : ({0, 2, 3} : Finset ℕ).card ≤ k := by
        have h3 : ({0, 2, 3} : Finset ℕ).card = 3 := by decide
        omega
      exact hk_le)
    (by decide)
  rw [← tailCoeff_eq_patCoeff (by omega : 4 ≤ k + 4) pat {0, 2, 3}
    (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega)
    (by
      have hk_le : ({0, 2, 3} : Finset ℕ).card ≤ k := by
        have h3 : ({0, 2, 3} : Finset ℕ).card = 3 := by decide
        omega
      exact hk_le)
    (by decide) idx0 hmono0 hpat0]
  apply abs_tailCoeff_lt (by omega) hk pat idx0 hmono0
  right
  exact ⟨(hpat0 0 (by omega)).mpr (by decide),
    fun h => (by decide : (1 : ℕ) ∉ ({0, 2, 3} : Finset ℕ)) ((hpat0 1 (by omega)).mp h),
    (hpat0 2 (by omega)).mpr (by decide), (hpat0 3 (by omega)).mpr (by decide)⟩

/-! ### Binomial identities -/

/-- `b * C(N, b) = (N + 1 - b) * C(N, b - 1)` for `1 ≤ b`. -/
lemma choose_mul_pred {N b : ℕ} (hb : 1 ≤ b) :
    b * N.choose b = (N + 1 - b) * N.choose (b - 1) := by
  cases N with
  | zero =>
    by_cases hb1 : b = 1
    · subst hb1; simp
    · have h1 : (0 : ℕ).choose b = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : (0 : ℕ).choose (b - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]
  | succ m =>
    obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    subst hb'
    have e2 := Nat.choose_mul_succ_eq m b'
    have earg : m + 1 + 1 - (b' + 1) = m + 1 - b' := by omega
    have hsub : b' + 1 - 1 = b' := Nat.add_sub_cancel b' 1
    have hpascal : (m + 1).choose (b' + 1) = m.choose b' + m.choose (b' + 1) :=
      Nat.choose_succ_succ' _ _
    have hright : (m + 1).choose (b' + 1) * (b' + 1) = m.choose b' * (m + 1) := by
      by_cases hle : b' ≤ m
      · have hf1 := Nat.choose_mul_factorial_mul_factorial (show b' + 1 ≤ m + 1 by omega)
        have hf3 := Nat.choose_mul_factorial_mul_factorial (show b' ≤ m by omega)
        have heq1 : (m + 1).choose (b' + 1) * (b' + 1).factorial * (m - b').factorial =
            (m + 1).factorial := by
          have harg : m + 1 - (b' + 1) = m - b' := by omega
          rw [harg] at hf1
          exact hf1
        have heq2 : m.choose b' * b'.factorial * (m - b').factorial = m.factorial := hf3
        have hfact2 : (m + 1).factorial = (m + 1) * m.factorial := by
          rw [Nat.factorial_succ]
        have hfact3 : (b' + 1).factorial = (b' + 1) * b'.factorial := by
          rw [Nat.factorial_succ]
        have hmul : ((m + 1).choose (b' + 1) * (b' + 1)) * (b'.factorial * (m - b').factorial) =
            (m.choose b' * (m + 1)) * (b'.factorial * (m - b').factorial) := by
          have stepA : ((m + 1).choose (b' + 1) * (b' + 1)) * (b'.factorial * (m - b').factorial) =
              (m + 1).choose (b' + 1) * (b' + 1).factorial * (m - b').factorial := by
            rw [hfact3]
            ring
          have stepB : (m.choose b' * (m + 1)) * (b'.factorial * (m - b').factorial) =
              (m + 1) * (m.choose b' * b'.factorial * (m - b').factorial) := by ring
          rw [stepA, stepB, heq1, heq2, hfact2]
        have hpos : (0 : ℕ) < b'.factorial * (m - b').factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        exact Nat.mul_right_cancel hpos hmul
      · have hgt : m < b' := by omega
        have hz1 : (m + 1).choose (b' + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        have hz2 : m.choose b' = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz1, hz2]
        simp
    have hleft : (b' + 1) * (m + 1).choose (b' + 1) =
        (m + 1).choose (b' + 1) * (b' + 1) := by ring
    rw [hsub, earg]
    calc (b' + 1) * (m + 1).choose (b' + 1)
        = (m + 1).choose (b' + 1) * (b' + 1) := hleft
      _ = m.choose b' * (m + 1) := hright
      _ = (m + 1).choose b' * (m + 1 - b') := e2
      _ = (m + 1 - b') * (m + 1).choose b' := by ring

/-- `(t + 1) * C(mm + t, t + 1) = mm * C(mm + t, t)`. -/
lemma choose_succ_mul (mm t : ℕ) :
    (t + 1) * (mm + t).choose (t + 1) = mm * (mm + t).choose t := by
  have h := choose_mul_pred (N := mm + t) (b := t + 1) (by omega)
  rwa [show mm + t + 1 - (t + 1) = mm from by omega] at h

/-- `(t + 1) * C(mm + t + 1, t + 1) = (mm + t + 1) * C(mm + t, t)`. -/
lemma choose_succ_succ_mul (mm t : ℕ) :
    (t + 1) * (mm + t + 1).choose (t + 1) = (mm + t + 1) * (mm + t).choose t := by
  have h := Nat.add_one_mul_choose_eq (mm + t) t
  calc (t + 1) * (mm + t + 1).choose (t + 1)
      = (mm + t + 1).choose (t + 1) * (t + 1) := by ring
    _ = (mm + t + 1) * (mm + t).choose t := h.symm

/-! ### Bridges between `LehmerChar_Count` and `LehmerChar_Avg` -/

/-- Count's `usesTail` agrees with Avg's `UsesTail` when `4 ≤ n`. -/
lemma usesTail_iff_usesTail {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (t : ℕ) (ht : t < 4) :
    usesTail idx t ↔ UsesTail idx t := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by have hlt := (idx a).2; omega⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by omega⟩

/-- `Resp (maskOf adj)` is `Respects adj`. -/
lemma resp_maskOf_iff_respects {k n : ℕ} (adj : Fin (k - 1) → Bool) (idx : Fin k → Fin n) :
    Resp (maskOf adj) idx ↔ Respects adj idx :=
  (resp_maskOf_iff adj idx).trans Iff.rfl

/-- `patCoeff pat ∅ = 0`. -/
lemma patCoeff_empty {k : ℕ} (pat : Equiv.Perm (Fin k)) :
    patCoeff pat ∅ = 0 := by
  classical
  unfold patCoeff coeffOf
  by_cases hex : ∃ idx : Fin k → Fin (k + 4), StrictMono idx ∧
      ∀ t, t < 4 → (UsesTail idx t ↔ t ∈ (∅ : Finset ℕ))
  · rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    apply tailCoeff_eq_zero (by omega) pat _ hspec.1
    · intro h
      have hmem := (hspec.2 2 (by omega)).mp h
      simp at hmem
    · intro h
      have hmem := (hspec.2 3 (by omega)).mp h
      simp at hmem
  · rw [dif_neg hex]

/-- Patterns avoiding `2` and `3` have coefficient `0`. -/
lemma patCoeff_eq_zero_of_not_mem {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k))
    (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4) (hScard : S.card ≤ k)
    (h2 : (2 : ℕ) ∉ S) (h3 : (3 : ℕ) ∉ S) :
    patCoeff pat S = 0 := by
  rcases Finset.eq_empty_or_nonempty S with rfl | hne
  · exact patCoeff_empty pat
  · have hSpos : 0 < S.card := Finset.card_pos.mpr hne
    obtain ⟨idx0, hmono0, hpat0⟩ := exists_idx_pattern_ref S hS4 hScard hSpos
    rw [← tailCoeff_eq_patCoeff (by omega : 4 ≤ k + 4) pat S hS4 hScard hSpos
      idx0 hmono0 hpat0]
    apply tailCoeff_eq_zero (by omega) pat idx0 hmono0
    · intro h
      exact h2 ((hpat0 2 (by omega)).mp h)
    · intro h
      exact h3 ((hpat0 3 (by omega)).mp h)

/-- Swapping tail positions `2` and `3` negates `patCoeff`. -/
lemma patCoeff_pair {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) (P : Finset ℕ)
    (hP : ∀ t ∈ P, t < 2) :
    patCoeff pat (insert 3 P) = -patCoeff pat (insert 2 P) := by
  have hP2 : (2 : ℕ) ∉ P := fun h => by have := hP 2 h; omega
  have hP3 : (3 : ℕ) ∉ P := fun h => by have := hP 3 h; omega
  have hPcard : P.card ≤ 2 := by
    have hsub : P ⊆ Finset.range 2 := fun t ht => Finset.mem_range.mpr (hP t ht)
    calc P.card ≤ (Finset.range 2).card := Finset.card_le_card hsub
      _ = 2 := by simp
  have hS4 : ∀ a : ℕ, a < 4 → ∀ t ∈ insert a P, t < 4 := by
    intro a ha t ht
    rcases Finset.mem_insert.mp ht with rfl | htP
    · exact ha
    · have := hP t htP; omega
  have hcard2 : (insert 2 P).card ≤ k := by
    rw [Finset.card_insert_of_notMem hP2]; omega
  have hcard3 : (insert 3 P).card ≤ k := by
    rw [Finset.card_insert_of_notMem hP3]; omega
  have hpos2 : 0 < (insert 2 P).card := by
    rw [Finset.card_insert_of_notMem hP2]; omega
  have hpos3 : 0 < (insert 3 P).card := by
    rw [Finset.card_insert_of_notMem hP3]; omega
  obtain ⟨idx2, hmono2, hpat2⟩ := exists_idx_pattern_ref (insert 2 P)
    (hS4 2 (by omega)) hcard2 hpos2
  obtain ⟨idx3, hmono3, hpat3⟩ := exists_idx_pattern_ref (insert 3 P)
    (hS4 3 (by omega)) hcard3 hpos3
  rw [← tailCoeff_eq_patCoeff (by omega : 4 ≤ k + 4) pat (insert 2 P)
      (hS4 2 (by omega)) hcard2 hpos2 idx2 hmono2 hpat2,
    ← tailCoeff_eq_patCoeff (by omega : 4 ≤ k + 4) pat (insert 3 P)
      (hS4 3 (by omega)) hcard3 hpos3 idx3 hmono3 hpat3]
  apply tailCoeff_swap (by omega) pat idx2 idx3 hmono2 hmono3
  · exact (hpat2 2 (by omega)).mpr (Finset.mem_insert_self 2 P)
  · intro h
    have hmem := (hpat2 3 (by omega)).mp h
    rcases Finset.mem_insert.mp hmem with h32 | h3P
    · omega
    · exact hP3 h3P
  · intro h
    have hmem := (hpat3 2 (by omega)).mp h
    rcases Finset.mem_insert.mp hmem with h23 | h2P
    · omega
    · exact hP2 h2P
  · exact (hpat3 3 (by omega)).mpr (Finset.mem_insert_self 3 P)
  · intro t ht
    have ht4 : t < 4 := by omega
    constructor
    · intro h
      have hmem := (hpat2 t ht4).mp h
      apply (hpat3 t ht4).mpr
      rcases Finset.mem_insert.mp hmem with rfl | htP
      · omega
      · exact Finset.mem_insert.mpr (Or.inr htP)
    · intro h
      have hmem := (hpat3 t ht4).mp h
      apply (hpat2 t ht4).mpr
      rcases Finset.mem_insert.mp hmem with rfl | htP
      · omega
      · exact Finset.mem_insert.mpr (Or.inr htP)

/-- The letter at `n - 2` is the last letter when `n - 1` is unused. -/
lemma last_val_of_usesTail_two {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) {idx : Fin k → Fin n}
    (hmono : StrictMono idx) (h2 : usesTail idx 2) (h3 : ¬ usesTail idx 3) :
    (idx ⟨k - 1, by omega⟩).1 = n - 2 := by
  obtain ⟨a, ha⟩ := h2
  have hval : (idx a).1 = n - 2 := by omega
  by_cases ha_last : a.1 = k - 1
  · have he : a = ⟨k - 1, by omega⟩ := Fin.ext ha_last
    rw [he] at hval
    exact hval
  · exfalso
    apply h3
    refine ⟨⟨a.1 + 1, by have := a.2; omega⟩, ?_⟩
    have hlt : (idx a).1 < (idx ⟨a.1 + 1, by have := a.2; omega⟩).1 :=
      hmono (show a < ⟨a.1 + 1, by have := a.2; omega⟩ from by show a.1 < a.1 + 1; omega)
    have hlt2 := (idx ⟨a.1 + 1, by have := a.2; omega⟩).2
    omega

/-- The letter at `n - 1` is the last letter. -/
lemma last_val_of_usesTail_three {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) {idx : Fin k → Fin n}
    (hmono : StrictMono idx) (h3 : usesTail idx 3) :
    (idx ⟨k - 1, by omega⟩).1 = n - 1 := by
  obtain ⟨a, ha⟩ := h3
  have hval : (idx a).1 = n - 1 := by omega
  by_cases ha_last : a.1 = k - 1
  · have he : a = ⟨k - 1, by omega⟩ := Fin.ext ha_last
    rw [he] at hval
    exact hval
  · exfalso
    have hlt : (idx a).1 < (idx ⟨a.1 + 1, by have := a.2; omega⟩).1 :=
      hmono (show a < ⟨a.1 + 1, by have := a.2; omega⟩ from by show a.1 < a.1 + 1; omega)
    have hlt2 := (idx ⟨a.1 + 1, by have := a.2; omega⟩).2
    omega

/-- Pattern facts for a placement in `classSet m k n (insert 2 P)`. -/
lemma class2_facts {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) {m : ℕ → Bool} {P : Finset ℕ}
    (hP : ∀ t ∈ P, t < 2) {idx : Fin k → Fin n} (hidx : idx ∈ classSet m k n (insert 2 P)) :
    usesTail idx 2 ∧ ¬ usesTail idx 3 ∧ (idx ⟨k - 1, by omega⟩).1 = n - 2 := by
  rw [mem_classSet] at hidx
  obtain ⟨hmono, -, huse⟩ := hidx
  have hP3 : (3 : ℕ) ∉ P := fun h => by have := hP 3 h; omega
  have h2u : usesTail idx 2 := (huse 2 (by omega)).mpr (Finset.mem_insert_self 2 P)
  have h3u : ¬ usesTail idx 3 := by
    intro h
    have hmem := (huse 3 (by omega)).mp h
    rcases Finset.mem_insert.mp hmem with h32 | h3P
    · omega
    · exact hP3 h3P
  exact ⟨h2u, h3u, last_val_of_usesTail_two hn hk hmono h2u h3u⟩

/-- Pattern facts for a placement in `classSet m k n (insert 3 P)`. -/
lemma class3_facts {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) {m : ℕ → Bool} {P : Finset ℕ}
    (hP : ∀ t ∈ P, t < 2) {idx : Fin k → Fin n} (hidx : idx ∈ classSet m k n (insert 3 P)) :
    usesTail idx 3 ∧ ¬ usesTail idx 2 ∧ (idx ⟨k - 1, by omega⟩).1 = n - 1 := by
  rw [mem_classSet] at hidx
  obtain ⟨hmono, -, huse⟩ := hidx
  have hP2 : (2 : ℕ) ∉ P := fun h => by have := hP 2 h; omega
  have h3u : usesTail idx 3 := (huse 3 (by omega)).mpr (Finset.mem_insert_self 3 P)
  have h2u : ¬ usesTail idx 2 := by
    intro h
    have hmem := (huse 2 (by omega)).mp h
    rcases Finset.mem_insert.mp hmem with h23 | h2P
    · omega
    · exact hP2 h2P
  exact ⟨h3u, h2u, last_val_of_usesTail_three hn hk hmono h3u⟩

/-- A non-last letter lies below `n - 2` in a class-`2` placement. -/
lemma val_lt_last_of_class2 {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) {m : ℕ → Bool} {P : Finset ℕ}
    (hP : ∀ t ∈ P, t < 2) {idx : Fin k → Fin n} (hidx : idx ∈ classSet m k n (insert 2 P))
    {a : Fin k} (ha : a ≠ ⟨k - 1, by omega⟩) : (idx a).1 < n - 2 := by
  have hidx0 := hidx
  rw [mem_classSet] at hidx
  obtain ⟨hmono, -, -⟩ := hidx
  obtain ⟨-, -, hlast⟩ := class2_facts hn hk hP hidx0
  have ha1 : a.1 < k - 1 := by
    have h2 := a.2
    have hne : a.1 ≠ k - 1 := fun h => ha (Fin.ext h)
    omega
  have hlt : (idx a).1 < (idx ⟨k - 1, by omega⟩).1 :=
    hmono (show a < ⟨k - 1, by omega⟩ from ha1)
  omega

/-- A non-last letter lies below `n - 1` and avoids `n - 2` in a class-`3` placement. -/
lemma val_lt_last_of_class3 {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) {m : ℕ → Bool} {P : Finset ℕ}
    (hP : ∀ t ∈ P, t < 2) {idx : Fin k → Fin n} (hidx : idx ∈ classSet m k n (insert 3 P))
    {a : Fin k} (ha : a ≠ ⟨k - 1, by omega⟩) : (idx a).1 < n - 1 ∧ (idx a).1 ≠ n - 2 := by
  have hidx0 := hidx
  rw [mem_classSet] at hidx0
  obtain ⟨hmono, -, huse⟩ := hidx0
  obtain ⟨-, h2u, hlast⟩ := class3_facts hn hk hP hidx
  have ha1 : a.1 < k - 1 := by
    have h2 := a.2
    have hne : a.1 ≠ k - 1 := fun h => ha (Fin.ext h)
    omega
  have hlt : (idx a).1 < (idx ⟨k - 1, by omega⟩).1 :=
    hmono (show a < ⟨k - 1, by omega⟩ from ha1)
  refine ⟨by omega, fun hv => h2u ⟨a, by omega⟩⟩

/-- Replacing the last letter `n - 2` by `n - 1` gives a bijection between the
paired classes when the last mask bit is `false`. -/
lemma classSet_card_pair {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (m : ℕ → Bool)
    (hm : m (k - 2) = false) (P : Finset ℕ) (hP : ∀ t ∈ P, t < 2) :
    (classSet m k n (insert 2 P)).card = (classSet m k n (insert 3 P)).card := by
  classical
  have hP2 : (2 : ℕ) ∉ P := fun h => by have := hP 2 h; omega
  have hP3 : (3 : ℕ) ∉ P := fun h => by have := hP 3 h; omega
  have key_fwd : ∀ idx ∈ classSet m k n (insert 2 P),
      Function.update idx ⟨k - 1, by omega⟩ ⟨n - 1, by omega⟩ ∈
        classSet m k n (insert 3 P) := by
    intro idx hidx
    have hidx0 := hidx
    rw [mem_classSet] at hidx0
    obtain ⟨hmono, hresp, huse⟩ := hidx0
    obtain ⟨h2u, h3u, hlast⟩ := class2_facts hn hk hP hidx
    rw [mem_classSet]
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      by_cases hb : b = ⟨k - 1, by omega⟩
      · have ha_ne : a ≠ ⟨k - 1, by omega⟩ := fun h => by
          rw [hb, h] at hab; exact lt_irrefl _ hab
        rw [hb, Function.update_of_ne ha_ne, Function.update_self]
        show (idx a).1 < n - 1
        have hab2 : a < ⟨k - 1, by omega⟩ := by rw [← hb]; exact hab
        have hlt : (idx a).1 < (idx ⟨k - 1, by omega⟩).1 := hmono hab2
        omega
      · have ha_ne : a ≠ ⟨k - 1, by omega⟩ := by
          intro h
          have h1 : a.1 < b.1 := hab
          have h2 : a.1 = k - 1 := by
            have hv := congrArg Fin.val h
            exact hv
          have h3 := b.2
          omega
        rw [Function.update_of_ne ha_ne, Function.update_of_ne hb]
        exact hmono hab
    · intro i hi
      by_cases hi_last : i.1 + 1 = k - 1
      · exfalso
        have he : i.1 = k - 2 := by omega
        rw [he, hm] at hi
        exact Bool.false_ne_true hi
      · have hne1 : (⟨i.1 + 1, by have := i.2; omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
          intro h
          apply hi_last
          have hv := congrArg Fin.val h
          exact hv
        have hne2 : (⟨i.1, by have := i.2; omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          change i.1 = k - 1 at hv
          have := i.2
          omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hresp i hi
    · intro t ht
      constructor
      · rintro ⟨a, ha⟩
        by_cases ha_last : a = ⟨k - 1, by omega⟩
        · rw [ha_last, Function.update_self] at ha
          have ha' : n - 1 = n - 4 + t := ha
          have ht3 : t = 3 := by omega
          rw [ht3]
          exact Finset.mem_insert_self 3 P
        · rw [Function.update_of_ne ha_last] at ha
          have hmem := (huse t ht).mp ⟨a, ha⟩
          rcases Finset.mem_insert.mp hmem with rfl | htP
          · exfalso
            have hlt := val_lt_last_of_class2 hn hk hP hidx ha_last
            omega
          · exact Finset.mem_insert.mpr (Or.inr htP)
      · intro htS
        rcases Finset.mem_insert.mp htS with rfl | htP
        · refine ⟨⟨k - 1, by omega⟩, ?_⟩
          rw [Function.update_self]
          show n - 1 = n - 4 + 3
          omega
        · have htP2 : t ∈ insert 2 P := Finset.mem_insert.mpr (Or.inr htP)
          obtain ⟨a, ha⟩ := (huse t ht).mpr htP2
          have ha_ne : a ≠ ⟨k - 1, by omega⟩ := by
            intro h
            rw [h, hlast] at ha
            have := hP t htP
            omega
          exact ⟨a, by rw [Function.update_of_ne ha_ne]; exact ha⟩
  have key_bwd : ∀ idx ∈ classSet m k n (insert 3 P),
      Function.update idx ⟨k - 1, by omega⟩ ⟨n - 2, by omega⟩ ∈
        classSet m k n (insert 2 P) := by
    intro idx hidx
    have hidx0 := hidx
    rw [mem_classSet] at hidx0
    obtain ⟨hmono, hresp, huse⟩ := hidx0
    obtain ⟨h3u, h2u, hlast⟩ := class3_facts hn hk hP hidx
    rw [mem_classSet]
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      by_cases hb : b = ⟨k - 1, by omega⟩
      · have ha_ne : a ≠ ⟨k - 1, by omega⟩ := fun h => by
          rw [hb, h] at hab; exact lt_irrefl _ hab
        rw [hb, Function.update_of_ne ha_ne, Function.update_self]
        show (idx a).1 < n - 2
        obtain ⟨hlt1, hlt2⟩ := val_lt_last_of_class3 hn hk hP hidx ha_ne
        omega
      · have ha_ne : a ≠ ⟨k - 1, by omega⟩ := by
          intro h
          have h1 : a.1 < b.1 := hab
          have h2 : a.1 = k - 1 := by
            have hv := congrArg Fin.val h
            exact hv
          have h3 := b.2
          omega
        rw [Function.update_of_ne ha_ne, Function.update_of_ne hb]
        exact hmono hab
    · intro i hi
      by_cases hi_last : i.1 + 1 = k - 1
      · exfalso
        have he : i.1 = k - 2 := by omega
        rw [he, hm] at hi
        exact Bool.false_ne_true hi
      · have hne1 : (⟨i.1 + 1, by have := i.2; omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
          intro h
          apply hi_last
          have hv := congrArg Fin.val h
          exact hv
        have hne2 : (⟨i.1, by have := i.2; omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          change i.1 = k - 1 at hv
          have := i.2
          omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hresp i hi
    · intro t ht
      constructor
      · rintro ⟨a, ha⟩
        by_cases ha_last : a = ⟨k - 1, by omega⟩
        · rw [ha_last, Function.update_self] at ha
          have ha' : n - 2 = n - 4 + t := ha
          have ht2 : t = 2 := by omega
          rw [ht2]
          exact Finset.mem_insert_self 2 P
        · rw [Function.update_of_ne ha_last] at ha
          have hmem := (huse t ht).mp ⟨a, ha⟩
          rcases Finset.mem_insert.mp hmem with rfl | htP
          · exfalso
            obtain ⟨hlt1, hlt2⟩ := val_lt_last_of_class3 hn hk hP hidx ha_last
            omega
          · exact Finset.mem_insert.mpr (Or.inr htP)
      · intro htS
        rcases Finset.mem_insert.mp htS with rfl | htP
        · refine ⟨⟨k - 1, by omega⟩, ?_⟩
          rw [Function.update_self]
          show n - 2 = n - 4 + 2
          omega
        · have htP3 : t ∈ insert 3 P := Finset.mem_insert.mpr (Or.inr htP)
          obtain ⟨a, ha⟩ := (huse t ht).mpr htP3
          have ha_ne : a ≠ ⟨k - 1, by omega⟩ := by
            intro h
            rw [h, hlast] at ha
            have := hP t htP
            omega
          exact ⟨a, by rw [Function.update_of_ne ha_ne]; exact ha⟩
  apply Finset.card_bij (fun idx _ => Function.update idx ⟨k - 1, by omega⟩ ⟨n - 1, by omega⟩)
  · intro idx hidx
    exact key_fwd idx hidx
  · intro idx1 h1 idx2 h2 heq
    obtain ⟨-, -, hlast1⟩ := class2_facts hn hk hP h1
    obtain ⟨-, -, hlast2⟩ := class2_facts hn hk hP h2
    funext a
    by_cases ha : a = ⟨k - 1, by omega⟩
    · subst ha
      exact Fin.ext (by rw [hlast1, hlast2])
    · have e1 : Function.update idx1 ⟨k - 1, by omega⟩ ⟨n - 1, by omega⟩ a = idx1 a :=
        Function.update_of_ne ha _ _
      have e2 : Function.update idx2 ⟨k - 1, by omega⟩ ⟨n - 1, by omega⟩ a = idx2 a :=
        Function.update_of_ne ha _ _
      have := congrFun heq a
      rw [e1, e2] at this
      exact this
  · intro idx hidx
    obtain ⟨-, -, hlast⟩ := class3_facts hn hk hP hidx
    refine ⟨Function.update idx ⟨k - 1, by omega⟩ ⟨n - 2, by omega⟩,
      key_bwd idx hidx, ?_⟩
    funext a
    by_cases ha : a = ⟨k - 1, by omega⟩
    · subst ha
      rw [Function.update_self]
      exact Fin.ext hlast.symm
    · rw [Function.update_of_ne ha, Function.update_of_ne ha]

/-- With the last mask bit true, classes using `3` but not `2` are empty. -/
lemma classSet_eq_empty_of_three_not_two {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (m : ℕ → Bool)
    (hm : m (k - 2) = true) (S : Finset ℕ) (h3S : (3 : ℕ) ∈ S) (h2S : (2 : ℕ) ∉ S) :
    classSet m k n S = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro idx hidx
  rw [mem_classSet] at hidx
  obtain ⟨hmono, hresp, huse⟩ := hidx
  have h3u : usesTail idx 3 := (huse 3 (by omega)).mpr h3S
  have hlast1 : (idx ⟨k - 1, by omega⟩).1 = n - 1 :=
    last_val_of_usesTail_three hn hk hmono h3u
  have hgap := hresp ⟨k - 2, by omega⟩ hm
  have hgap2 : (idx ⟨k - 1, by omega⟩).1 = (idx ⟨k - 2, by omega⟩).1 + 1 := by
    have he : (⟨(⟨k - 2, by omega⟩ : Fin (k - 1)).1 + 1, by have := (⟨k - 2, by omega⟩ : Fin (k - 1)).2; omega⟩ : Fin k) =
        ⟨k - 1, by omega⟩ := Fin.ext (by show k - 2 + 1 = k - 1; omega)
    rw [he] at hgap
    exact hgap
  have h2u : usesTail idx 2 := ⟨⟨k - 2, by omega⟩, by omega⟩
  exact h2S ((huse 2 (by omega)).mp h2u)

/-- With the last mask bit true, classes using `2` but neither `1` nor `3` are empty. -/
lemma classSet_eq_empty_of_two_not_one_three {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (m : ℕ → Bool)
    (hm : m (k - 2) = true) (S : Finset ℕ) (h2S : (2 : ℕ) ∈ S) (h1S : (1 : ℕ) ∉ S)
    (h3S : (3 : ℕ) ∉ S) :
    classSet m k n S = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro idx hidx
  rw [mem_classSet] at hidx
  obtain ⟨hmono, hresp, huse⟩ := hidx
  have h2u : usesTail idx 2 := (huse 2 (by omega)).mpr h2S
  obtain ⟨a, ha⟩ := h2u
  have hval : (idx a).1 = n - 2 := by omega
  by_cases ha_last : a.1 = k - 1
  · have he : a = ⟨k - 1, by omega⟩ := Fin.ext ha_last
    have hgap := hresp ⟨k - 2, by omega⟩ hm
    have hgap2 : (idx ⟨k - 1, by omega⟩).1 = (idx ⟨k - 2, by omega⟩).1 + 1 := by
      have he2 : (⟨(⟨k - 2, by omega⟩ : Fin (k - 1)).1 + 1, by have := (⟨k - 2, by omega⟩ : Fin (k - 1)).2; omega⟩ : Fin k) =
          ⟨k - 1, by omega⟩ := Fin.ext (by show k - 2 + 1 = k - 1; omega)
      rw [he2] at hgap
      exact hgap
    rw [← he, hval] at hgap2
    have h1u : usesTail idx 1 := ⟨⟨k - 2, by omega⟩, by omega⟩
    exact h1S ((huse 1 (by omega)).mp h1u)
  · exfalso
    apply h3S
    apply (huse 3 (by omega)).mp
    refine ⟨⟨a.1 + 1, by have := a.2; omega⟩, ?_⟩
    have hlt : (idx a).1 < (idx ⟨a.1 + 1, by have := a.2; omega⟩).1 :=
      hmono (show a < ⟨a.1 + 1, by have := a.2; omega⟩ from by show a.1 < a.1 + 1; omega)
    have hlt2 := (idx ⟨a.1 + 1, by have := a.2; omega⟩).2
    omega

/-! ### Class sums -/

/-- The sum over a Count class of `tailCoeff`. -/
noncomputable def classSum {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k))
    (m : ℕ → Bool) (S : Finset ℕ) : ℚ :=
  ∑ idx ∈ classSet m k n S, tailCoeff hn pat idx

/-- Every term in a class equals `patCoeff`, at the reference size `k + 4`. -/
lemma tailCoeff_eq_patCoeff_of_class {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (m : ℕ → Bool) (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4)
    (hScard : S.card ≤ k) (hSpos : 0 < S.card) {idx : Fin k → Fin n}
    (hidx : idx ∈ classSet m k n S) :
    tailCoeff hn pat idx = patCoeff pat S := by
  rw [mem_classSet] at hidx
  exact tailCoeff_eq_patCoeff hn pat S hS4 hScard hSpos idx hidx.1
    (fun t ht => (usesTail_iff_usesTail hn idx t ht).symm.trans (hidx.2.2 t ht))

/-- Sum over a class: cardinality times `patCoeff`. -/
lemma classSum_eq {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (m : ℕ → Bool) (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4)
    (hScard : S.card ≤ k) (hSpos : 0 < S.card) :
    classSum hn pat m S = (classSet m k n S).card * patCoeff pat S := by
  unfold classSum
  rw [Finset.sum_congr rfl (fun idx hidx =>
    tailCoeff_eq_patCoeff_of_class hn hk hkn pat m S hS4 hScard hSpos hidx),
    Finset.sum_const, nsmul_eq_mul]

/-- The paired classes `{2,3} ∪ P` contribute `0` when the last bit is false. -/
lemma classSum_pair_add_eq_zero {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (m : ℕ → Bool) (hm : m (k - 2) = false)
    (P : Finset ℕ) (hP : ∀ t ∈ P, t < 2) :
    classSum hn pat m (insert 2 P) + classSum hn pat m (insert 3 P) = 0 := by
  have hP2 : (2 : ℕ) ∉ P := fun h => by have := hP 2 h; omega
  have hP3 : (3 : ℕ) ∉ P := fun h => by have := hP 3 h; omega
  have hPcard : P.card ≤ 2 := by
    have hsub : P ⊆ Finset.range 2 := fun t ht => Finset.mem_range.mpr (hP t ht)
    calc P.card ≤ (Finset.range 2).card := Finset.card_le_card hsub
      _ = 2 := by simp
  have hS4 : ∀ a : ℕ, a < 4 → ∀ t ∈ insert a P, t < 4 := by
    intro a ha t ht
    rcases Finset.mem_insert.mp ht with rfl | htP
    · exact ha
    · have := hP t htP; omega
  have hcard2 : (insert 2 P).card ≤ k := by
    rw [Finset.card_insert_of_notMem hP2]; omega
  have hcard3 : (insert 3 P).card ≤ k := by
    rw [Finset.card_insert_of_notMem hP3]; omega
  have hpos2 : 0 < (insert 2 P).card := by
    rw [Finset.card_insert_of_notMem hP2]; omega
  have hpos3 : 0 < (insert 3 P).card := by
    rw [Finset.card_insert_of_notMem hP3]; omega
  rw [classSum_eq hn hk hkn pat m (insert 2 P) (hS4 2 (by omega)) hcard2 hpos2,
    classSum_eq hn hk hkn pat m (insert 3 P) (hS4 3 (by omega)) hcard3 hpos3,
    classSet_card_pair hn hk m hm P hP, patCoeff_pair hk pat P hP]
  ring

/-- The paired classes contribute `|class| * c` (last bit true, `3`-class empty). -/
lemma classSum_pair_add_eq_mul_add {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (m : ℕ → Bool) (hm : m (k - 2) = true)
    (P : Finset ℕ) (hP : ∀ t ∈ P, t < 2) :
    classSum hn pat m (insert 2 P) + classSum hn pat m (insert 3 P) =
      (classSet m k n (insert 2 P)).card * patCoeff pat (insert 2 P) := by
  have hP2 : (2 : ℕ) ∉ P := fun h => by have := hP 2 h; omega
  have hP3 : (3 : ℕ) ∉ P := fun h => by have := hP 3 h; omega
  have hPcard : P.card ≤ 2 := by
    have hsub : P ⊆ Finset.range 2 := fun t ht => Finset.mem_range.mpr (hP t ht)
    calc P.card ≤ (Finset.range 2).card := Finset.card_le_card hsub
      _ = 2 := by simp
  have hS4 : ∀ a : ℕ, a < 4 → ∀ t ∈ insert a P, t < 4 := by
    intro a ha t ht
    rcases Finset.mem_insert.mp ht with rfl | htP
    · exact ha
    · have := hP t htP; omega
  have hcard2 : (insert 2 P).card ≤ k := by
    rw [Finset.card_insert_of_notMem hP2]; omega
  have hcard3 : (insert 3 P).card ≤ k := by
    rw [Finset.card_insert_of_notMem hP3]; omega
  have hpos2 : 0 < (insert 2 P).card := by
    rw [Finset.card_insert_of_notMem hP2]; omega
  have hpos3 : 0 < (insert 3 P).card := by
    rw [Finset.card_insert_of_notMem hP3]; omega
  have hempty : classSet m k n (insert 3 P) = ∅ := by
    apply classSet_eq_empty_of_three_not_two hn hk m hm
    · exact Finset.mem_insert_self 3 P
    · intro h
      rcases Finset.mem_insert.mp h with h23 | h2P
      · omega
      · exact hP2 h2P
  have hsum3 : classSum hn pat m (insert 3 P) = 0 := by
    unfold classSum
    rw [hempty]
    simp
  rw [classSum_eq hn hk hkn pat m (insert 2 P) (hS4 2 (by omega)) hcard2 hpos2, hsum3]
  simp

/-- The `3`-only class contributes `0` when the last bit is true. -/
lemma classSum_three_eq_zero {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (m : ℕ → Bool) (hm : m (k - 2) = true)
    (P : Finset ℕ) (hP : ∀ t ∈ P, t < 2) :
    classSum hn pat m (insert 3 P) = 0 := by
  have hP2 : (2 : ℕ) ∉ P := fun h => by have := hP 2 h; omega
  have hempty : classSet m k n (insert 3 P) = ∅ := by
    apply classSet_eq_empty_of_three_not_two hn hk m hm
    · exact Finset.mem_insert_self 3 P
    · intro h
      rcases Finset.mem_insert.mp h with h23 | h2P
      · omega
      · exact hP2 h2P
  unfold classSum
  rw [hempty]
  simp

/-! ### The main formula -/

open Finset in
open Classical in
/-- The four-case formula for `∑_J tailCoeff(J)`, in terms of `patCoeff`
coefficients and the six class cardinalities from `LehmerChar_Count`.
Counts verified numerically against `A`/`E` closed forms (k=4..7). -/
theorem tail_sum_formula {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeff hn pat idx) =
      if adj ⟨k - 3, by omega⟩ = true then
        if adj ⟨k - 4, by omega⟩ = true then
          (classSet (maskOf adj) k n {0, 1, 2, 3}).card * patCoeff pat {0, 1, 2, 3}
            + (if adj ⟨k - 2, by omega⟩ = true then
                (classSet (maskOf adj) k n {0, 1, 2}).card * patCoeff pat {0, 1, 2}
              else 0)
        else
          (classSet (maskOf adj) k n {0, 1, 2, 3}).card * patCoeff pat {0, 1, 2, 3}
            + (classSet (maskOf adj) k n {0, 2, 3}).card * patCoeff pat {0, 2, 3}
            + (classSet (maskOf adj) k n {1, 2, 3}).card * patCoeff pat {1, 2, 3}
            + (classSet (maskOf adj) k n {0, 1, 2}).card *
                (patCoeff pat {0, 1, 2} *
                  (if adj ⟨k - 2, by omega⟩ = true then 1 else 0))
      else
        if adj ⟨k - 4, by omega⟩ = true then
          (classSet (maskOf adj) k n {0, 1, 2, 3}).card * patCoeff pat {0, 1, 2, 3}
            + (classSet (maskOf adj) k n {0, 2, 3}).card * patCoeff pat {0, 2, 3}
            + (classSet (maskOf adj) k n {0, 1, 2}).card * patCoeff pat {0, 1, 2} *
                (if adj ⟨k - 2, by omega⟩ = true then 1 else 0)
            + (classSet (maskOf adj) k n {2, 3}).card * patCoeff pat {2, 3}
            + (classSet (maskOf adj) k n {1, 2}).card * patCoeff pat {1, 2} *
                (if adj ⟨k - 2, by omega⟩ = true then 1 else 0)
            + (classSet (maskOf adj) k n {1, 2, 3}).card * patCoeff pat {1, 2, 3} *
                (if adj ⟨k - 2, by omega⟩ = true then 1 else 0)
        else
          (classSet (maskOf adj) k n {0, 1, 2, 3}).card * patCoeff pat {0, 1, 2, 3}
            + (classSet (maskOf adj) k n {0, 2, 3}).card * patCoeff pat {0, 2, 3}
            + (classSet (maskOf adj) k n {1, 2, 3}).card * patCoeff pat {1, 2, 3}
            + (classSet (maskOf adj) k n {0, 1, 2}).card * patCoeff pat {0, 1, 2} *
                (if adj ⟨k - 2, by omega⟩ = true then 1 else 0)
            + (classSet (maskOf adj) k n {2, 3}).card * patCoeff pat {2, 3}
            + (classSet (maskOf adj) k n {1, 2}).card * patCoeff pat {1, 2} *
                (if adj ⟨k - 2, by omega⟩ = true then 1 else 0) := by
  classical
  set m : ℕ → Bool := maskOf adj with hmdef
  have hF : Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx) =
      Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Resp m idx) := by
    apply Finset.filter_congr
    intro idx _
    exact ⟨fun h => ⟨h.1, (resp_maskOf_iff_respects adj idx).mpr h.2⟩,
      fun h => ⟨h.1, (resp_maskOf_iff_respects adj idx).mp h.2⟩⟩
  rw [hF]
  have hmaps : ∀ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Resp m idx),
      usedTail idx ∈ Finset.powerset (Finset.range 4) := by
    intro idx _
    rw [Finset.mem_powerset]
    intro t ht
    exact Finset.mem_range.mpr (lt_four_of_mem_usedTail idx t ht)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun idx => tailCoeff hn pat idx)]
  have hfiber : ∀ S ∈ Finset.powerset (Finset.range 4),
      (∑ idx ∈ (Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Resp m idx)).filter
          (fun idx => usedTail idx = S), tailCoeff hn pat idx) =
        classSum hn pat m S := by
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
  rw [Finset.sum_congr rfl (fun S hS => hfiber S hS)]
  -- abbreviations for the three last mask bits, in `m` form
  have hx_m : m (k - 3) = adj ⟨k - 3, by omega⟩ := by
    rw [hmdef, maskOf_apply adj (show k - 3 < k - 1 by omega)]
  have hy_m : m (k - 2) = adj ⟨k - 2, by omega⟩ := by
    rw [hmdef, maskOf_apply adj (show k - 2 < k - 1 by omega)]
  have hw_m : m (k - 4) = adj ⟨k - 4, by omega⟩ := by
    rw [hmdef, maskOf_apply adj (show k - 4 < k - 1 by omega)]
  -- class sums for the six classes with a `2`, in insert form
  have hP0 : ∀ t ∈ (∅ : Finset ℕ), t < 2 := by simp
  have hP01 : ∀ t ∈ ({0, 1} : Finset ℕ), t < 2 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    omega
  have hP0' : ∀ t ∈ ({0} : Finset ℕ), t < 2 := by
    intro t ht
    simp only [Finset.mem_singleton] at ht
    omega
  have hP1 : ∀ t ∈ ({1} : Finset ℕ), t < 2 := by
    intro t ht
    simp only [Finset.mem_singleton] at ht
    omega
  -- the full class {0,1,2,3}
  have h1111 : insert 2 (insert 3 ({0, 1} : Finset ℕ)) = ({0, 1, 2, 3} : Finset ℕ) := by decide
  have h1011 : insert 3 ({0} : Finset ℕ) = ({0, 3} : Finset ℕ) := by decide
  -- shorthand for the sixteen class sums
  set C : Finset ℕ → ℚ := fun S => classSum hn pat m S with hCdef
  have hC0 : C ∅ = 0 := by
    have hterm : ∀ idx ∈ classSet m k n ∅, tailCoeff hn pat idx = 0 := by
      intro idx hidx
      rw [mem_classSet] at hidx
      obtain ⟨hmono, -, huse⟩ := hidx
      have h2 : ¬ UsesTail idx 2 := by
        intro h2u
        have hmem := (huse 2 (by omega)).mp ((usesTail_iff_usesTail hn idx 2 (by omega)).mpr h2u)
        simp at hmem
      have h3 : ¬ UsesTail idx 3 := by
        intro h3u
        have hmem := (huse 3 (by omega)).mp ((usesTail_iff_usesTail hn idx 3 (by omega)).mpr h3u)
        simp at hmem
      exact tailCoeff_eq_zero hn pat idx hmono h2 h3
    have h0 : classSum hn pat m ∅ = 0 := by
      unfold classSum
      exact Finset.sum_eq_zero hterm
    exact h0
  -- classes determined by P ⊆ {0,1}: S, insert 2 S, insert 3 S, insert 2 (insert 3 S)
  have hsum16 : (∑ S ∈ Finset.powerset (Finset.range 4), C S) =
      C ∅ + C {2} + C {3} + C {2, 3}
        + C {0} + C {0, 2} + C {0, 3} + C {0, 2, 3}
        + C {1} + C {1, 2} + C {1, 3} + C {1, 2, 3}
        + C {0, 1} + C {0, 1, 2} + C {0, 1, 3} + C {0, 1, 2, 3} := by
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
      Finset.sum_insert (by decide : ({1, 2, 3} : Finset ℕ) ∉ _),
      Finset.sum_singleton]
    ring
  rw [hsum16]
  -- pair sums for the four P ⊆ {0,1}, in insert form
  have hpair00 : ∀ (hy : m (k - 2) = false),
      C {2} + C {3} = 0 := by
    intro hy
    have h := classSum_pair_add_eq_zero hn hk hkn pat m hy ∅ hP0
    simpa using h
  have hpair01 : ∀ (hy : m (k - 2) = false),
      C {0, 2} + C {0, 3} = 0 := by
    intro hy
    have h := classSum_pair_add_eq_zero hn hk hkn pat m hy {0} hP0'
    have e2 : insert 2 ({0} : Finset ℕ) = ({0, 2} : Finset ℕ) := by decide
    have e3 : insert 3 ({0} : Finset ℕ) = ({0, 3} : Finset ℕ) := by decide
    rw [e2, e3] at h
    exact h
  have hpair10 : ∀ (hy : m (k - 2) = false),
      C {1, 2} + C {1, 3} = 0 := by
    intro hy
    have h := classSum_pair_add_eq_zero hn hk hkn pat m hy {1} hP1
    have e2 : insert 2 ({1} : Finset ℕ) = ({1, 2} : Finset ℕ) := by decide
    have e3 : insert 3 ({1} : Finset ℕ) = ({1, 3} : Finset ℕ) := by decide
    rw [e2, e3] at h
    exact h
  have hpair11 : ∀ (hy : m (k - 2) = false),
      C {0, 1, 2} + C {0, 1, 3} = 0 := by
    intro hy
    have h := classSum_pair_add_eq_zero hn hk hkn pat m hy {0, 1} hP01
    have e2 : insert 2 ({0, 1} : Finset ℕ) = ({0, 1, 2} : Finset ℕ) := by decide
    have e3 : insert 3 ({0, 1} : Finset ℕ) = ({0, 1, 3} : Finset ℕ) := by decide
    rw [e2, e3] at h
    exact h
  have hpair00t : ∀ (hy : m (k - 2) = true),
      C {2} + C {3} = (classSet m k n {2}).card * patCoeff pat {2} := by
    intro hy
    have h := classSum_pair_add_eq_mul_add hn hk hkn pat m hy ∅ hP0
    simpa using h
  have hpair01t : ∀ (hy : m (k - 2) = true),
      C {0, 2} + C {0, 3} = (classSet m k n {0, 2}).card * patCoeff pat {0, 2} := by
    intro hy
    have h := classSum_pair_add_eq_mul_add hn hk hkn pat m hy {0} hP0'
    have e2 : insert 2 ({0} : Finset ℕ) = ({0, 2} : Finset ℕ) := by decide
    have e3 : insert 3 ({0} : Finset ℕ) = ({0, 3} : Finset ℕ) := by decide
    rw [e2, e3] at h
    exact h
  have hpair10t : ∀ (hy : m (k - 2) = true),
      C {1, 2} + C {1, 3} = (classSet m k n {1, 2}).card * patCoeff pat {1, 2} := by
    intro hy
    have h := classSum_pair_add_eq_mul_add hn hk hkn pat m hy {1} hP1
    have e2 : insert 2 ({1} : Finset ℕ) = ({1, 2} : Finset ℕ) := by decide
    have e3 : insert 3 ({1} : Finset ℕ) = ({1, 3} : Finset ℕ) := by decide
    rw [e2, e3] at h
    exact h
  have hpair11t : ∀ (hy : m (k - 2) = true),
      C {0, 1, 2} + C {0, 1, 3} =
        (classSet m k n {0, 1, 2}).card * patCoeff pat {0, 1, 2} := by
    intro hy
    have h := classSum_pair_add_eq_mul_add hn hk hkn pat m hy {0, 1} hP01
    have e2 : insert 2 ({0, 1} : Finset ℕ) = ({0, 1, 2} : Finset ℕ) := by decide
    have e3 : insert 3 ({0, 1} : Finset ℕ) = ({0, 1, 3} : Finset ℕ) := by decide
    rw [e2, e3] at h
    exact h
  -- cases on (x, w, y) where x = m(k-3), w = m(k-4), y = m(k-2)
  by_cases hx : adj ⟨k - 3, by omega⟩ = true
  · rw [if_pos hx]
    by_cases hw : adj ⟨k - 4, by omega⟩ = true
    · rw [if_pos hw]
      -- x,w true
      by_cases hy : adj ⟨k - 2, by omega⟩ = true
      · rw [if_pos hy]
        have hy' : m (k - 2) = true := by rw [hy_m]; exact hy
        have h00 := hpair00t hy'
        have h01 := hpair01t hy'
        have h10 := hpair10t hy'
        have h11 := hpair11t hy'
        have h3a : C {3} = 0 := classSum_three_eq_zero hn hk hkn pat m hy' ∅ hP0
        have h3b : C {0, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {0} hP0'
          have e3 : insert 3 ({0} : Finset ℕ) = ({0, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        have h3c : C {1, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {1} hP1
          have e3 : insert 3 ({1} : Finset ℕ) = ({1, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        have h3d : C {0, 1, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {0, 1} hP01
          have e3 : insert 3 ({0, 1} : Finset ℕ) = ({0, 1, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        -- zero coefficients: classes without 2,3 contribute 0 via patCoeff
        have hz : ∀ S : Finset ℕ, (2 : ℕ) ∉ S → (3 : ℕ) ∉ S →
            C S = 0 := by
          intro S h2S h3S
          rw [hCdef]
          by_cases hS : S = ∅
          · rw [hS]; exact hC0
          · unfold classSum
            apply Finset.sum_eq_zero
            intro idx hidx
            rw [mem_classSet] at hidx
            obtain ⟨hmono, -, huse⟩ := hidx
            have h2 : ¬ UsesTail idx 2 := by
              intro h2u
              exact h2S ((huse 2 (by omega)).mp ((usesTail_iff_usesTail hn idx 2 (by omega)).mpr h2u))
            have h3 : ¬ UsesTail idx 3 := by
              intro h3u
              exact h3S ((huse 3 (by omega)).mp ((usesTail_iff_usesTail hn idx 3 (by omega)).mpr h3u))
            exact tailCoeff_eq_zero hn pat idx hmono h2 h3
        have e1111 : C {0, 1, 2, 3} =
            (classSet m k n {0, 1, 2, 3}).card * patCoeff pat {0, 1, 2, 3} := by
          rw [hCdef]
          have hS4 : ∀ t ∈ ({0, 1, 2, 3} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({0, 1, 2, 3} : Finset ℕ).card ≤ k := by
            have h4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {0, 1, 2, 3} hS4 hcard (by decide)
        have e023 : C {0, 2, 3} =
            (classSet m k n {0, 2, 3}).card * patCoeff pat {0, 2, 3} := by
          rw [hCdef]
          have hS4 : ∀ t ∈ ({0, 2, 3} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({0, 2, 3} : Finset ℕ).card ≤ k := by
            have h3 : ({0, 2, 3} : Finset ℕ).card = 3 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {0, 2, 3} hS4 hcard (by decide)
        have e23 : C {2, 3} =
            (classSet m k n {2, 3}).card * patCoeff pat {2, 3} := by
          rw [hCdef]
          have hS4 : ∀ t ∈ ({2, 3} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({2, 3} : Finset ℕ).card ≤ k := by
            have h2 : ({2, 3} : Finset ℕ).card = 2 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {2, 3} hS4 hcard (by decide)
        have e0123 : C {1, 2, 3} =
            (classSet m k n {1, 2, 3}).card * patCoeff pat {1, 2, 3} := by
          rw [hCdef]
          have hS4 : ∀ t ∈ ({1, 2, 3} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({1, 2, 3} : Finset ℕ).card ≤ k := by
            have h3 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {1, 2, 3} hS4 hcard (by decide)
        have hz0 : C {0} = 0 := hz {0} (by decide) (by decide)
        have hz1 : C {1} = 0 := hz {1} (by decide) (by decide)
        have hz01 : C {0, 1} = 0 := hz {0, 1} (by decide) (by decide)
        have hz2 : C {2} = (classSet m k n {2}).card * patCoeff pat {2} := by
          rw [hCdef]
          have hS4 : ∀ t ∈ ({2} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_singleton] at ht
            omega
          have hcard : ({2} : Finset ℕ).card ≤ k := by
            have h1 : ({2} : Finset ℕ).card = 1 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {2} hS4 hcard (by decide)
        have hempty0 : (classSet m k n {0, 2, 3}).card = 0 := by
          have hx' : m (k - 3) = true := by rw [hx_m]; exact hx
          rw [class1011_card hn hk hkn (m := m), if_pos hx']
        have hempty1 : (classSet m k n {2, 3}).card = 0 := by
          have hx' : m (k - 3) = true := by rw [hx_m]; exact hx
          rw [class0011_card hn hk hkn (m := m), if_pos hx']
        have hempty2 : (classSet m k n {1, 2}).card = 0 := by
          have hx' : m (k - 3) = true := by rw [hx_m]; exact hx
          rw [class1100_card hn hk hkn (m := m), if_pos hx']
        have hempty3 : (classSet m k n {1, 2, 3}).card = 0 := by
          have hw' : m (k - 4) = true := by rw [hw_m]; exact hw
          rw [class0111_card hn hk hkn (m := m), if_pos hw']
        simp only [hempty0, hempty1, hempty2, hempty3] at e023 e23 e0123
        simp only [Nat.cast_zero, zero_mul, add_zero] at e023 e23 e0123
        -- remaining classes are empty directly from the last-bit gaps
        have hC2 : C {2} = 0 := by
          have he : classSet m k n ({2} : Finset ℕ) = ∅ := by
            apply classSet_eq_empty_of_two_not_one_three hn hk m hy'
            · simp
            · simp
            · simp
          show classSum hn pat m {2} = 0
          unfold classSum
          rw [he]
          simp
        have hC02 : C {0, 2} = 0 := by
          have he : classSet m k n ({0, 2} : Finset ℕ) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro idx hidx
            rw [mem_classSet] at hidx
            obtain ⟨hmono, hresp, huse⟩ := hidx
            have h2u : usesTail idx 2 := (huse 2 (by omega)).mpr (by simp)
            have h1u : ¬ usesTail idx 1 := by
              intro h1u'
              have hmem := (huse 1 (by omega)).mp h1u'
              simp at hmem
            have h3u : ¬ usesTail idx 3 := by
              intro h3u'
              have hmem := (huse 3 (by omega)).mp h3u'
              simp at hmem
            have h2u' := h2u
            obtain ⟨a, ha⟩ := h2u
            have hval : (idx a).1 = n - 2 := by omega
            have hlast := last_val_of_usesTail_two hn hk hmono h2u' h3u
            have ha_last : a = ⟨k - 1, by omega⟩ := by
              apply Fin.ext
              have hle : a ≤ ⟨k - 1, by omega⟩ := by
                show a.1 ≤ k - 1
                have := a.2
                omega
              have hlt : (idx a).1 ≤ (idx ⟨k - 1, by omega⟩).1 :=
                hmono.monotone hle
              have hge : (idx ⟨k - 1, by omega⟩).1 ≤ (idx a).1 := by
                rw [hlast, hval]
              have h1 : (idx a).1 = (idx ⟨k - 1, by omega⟩).1 := by omega
              have h2 : idx a = idx ⟨k - 1, by omega⟩ := Fin.ext h1
              have h3 : a.1 = k - 1 := by
                have hv := hmono.injective h2
                have := congrArg Fin.val hv
                exact this
              omega
            have hgap := hresp ⟨k - 2, by omega⟩ hy'
            have hgap2 : (idx ⟨k - 1, by omega⟩).1 = (idx ⟨k - 2, by omega⟩).1 + 1 := by
              have he2 : (⟨(⟨k - 2, by omega⟩ : Fin (k - 1)).1 + 1,
                  by have := (⟨k - 2, by omega⟩ : Fin (k - 1)).2; omega⟩ : Fin k) =
                  ⟨k - 1, by omega⟩ := Fin.ext (by show k - 2 + 1 = k - 1; omega)
              rw [he2] at hgap
              exact hgap
            have h1u' : usesTail idx 1 := ⟨⟨k - 2, by omega⟩, by omega⟩
            exact h1u h1u'
          show classSum hn pat m {0, 2} = 0
          unfold classSum
          rw [he]
          simp
        have hC12 : C {1, 2} = 0 := by
          show classSum hn pat m {1, 2} = 0
          have hS4 : ∀ t ∈ ({1, 2} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({1, 2} : Finset ℕ).card ≤ k := by
            have h2 : ({1, 2} : Finset ℕ).card = 2 := by decide
            omega
          rw [classSum_eq hn hk hkn pat m {1, 2} hS4 hcard (by decide), hempty2]
          simp
        have hC012 : C {0, 1, 2} =
            (classSet m k n {0, 1, 2}).card * patCoeff pat {0, 1, 2} := by
          show classSum hn pat m {0, 1, 2} =
            (classSet m k n {0, 1, 2}).card * patCoeff pat {0, 1, 2}
          have hS4 : ∀ t ∈ ({0, 1, 2} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({0, 1, 2} : Finset ℕ).card ≤ k := by
            have h3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {0, 1, 2} hS4 hcard (by decide)
        simp only [hCdef] at *
        linarith [h00, h01, h10, h11, h3a, h3b, h3c, h3d, e1111, e023, e23, e0123,
          hz0, hz1, hz01, hC0, hC2, hC02, hC12, hC012]
      · -- x = true, w = true, y = false
        rw [if_neg hy]
        have hy' : m (k - 2) = false := by
          rw [hy_m]
          cases h : adj ⟨k - 2, by omega⟩ with
          | false => rfl
          | true => exact absurd h hy
        have h01 := hpair01 hy'
        have h10 := hpair10 hy'
        have h11 := hpair11 hy'
        have h00 := hpair00 hy'
        have hz : ∀ S : Finset ℕ, (2 : ℕ) ∉ S → (3 : ℕ) ∉ S → C S = 0 := by
          intro S h2S h3S
          show classSum hn pat m S = 0
          unfold classSum
          apply Finset.sum_eq_zero
          intro idx hidx
          rw [mem_classSet] at hidx
          obtain ⟨hmono, -, huse⟩ := hidx
          have h2 : ¬ UsesTail idx 2 := by
            intro h2u
            exact h2S ((huse 2 (by omega)).mp ((usesTail_iff_usesTail hn idx 2 (by omega)).mpr h2u))
          have h3 : ¬ UsesTail idx 3 := by
            intro h3u
            exact h3S ((huse 3 (by omega)).mp ((usesTail_iff_usesTail hn idx 3 (by omega)).mpr h3u))
          exact tailCoeff_eq_zero hn pat idx hmono h2 h3
        have e1111 : C {0, 1, 2, 3} =
            (classSet m k n {0, 1, 2, 3}).card * patCoeff pat {0, 1, 2, 3} := by
          show classSum hn pat m {0, 1, 2, 3} = _
          have hS4 : ∀ t ∈ ({0, 1, 2, 3} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({0, 1, 2, 3} : Finset ℕ).card ≤ k := by
            have h4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {0, 1, 2, 3} hS4 hcard (by decide)
        have e023 : C {0, 2, 3} =
            (classSet m k n {0, 2, 3}).card * patCoeff pat {0, 2, 3} := by
          show classSum hn pat m {0, 2, 3} = _
          have hS4 : ∀ t ∈ ({0, 2, 3} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({0, 2, 3} : Finset ℕ).card ≤ k := by
            have h3 : ({0, 2, 3} : Finset ℕ).card = 3 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {0, 2, 3} hS4 hcard (by decide)
        have e23 : C {2, 3} =
            (classSet m k n {2, 3}).card * patCoeff pat {2, 3} := by
          show classSum hn pat m {2, 3} = _
          have hS4 : ∀ t ∈ ({2, 3} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({2, 3} : Finset ℕ).card ≤ k := by
            have h2 : ({2, 3} : Finset ℕ).card = 2 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {2, 3} hS4 hcard (by decide)
        have e0123 : C {1, 2, 3} =
            (classSet m k n {1, 2, 3}).card * patCoeff pat {1, 2, 3} := by
          show classSum hn pat m {1, 2, 3} = _
          have hS4 : ∀ t ∈ ({1, 2, 3} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({1, 2, 3} : Finset ℕ).card ≤ k := by
            have h3 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {1, 2, 3} hS4 hcard (by decide)
        have hempty0 : (classSet m k n {0, 2, 3}).card = 0 := by
          have hx' : m (k - 3) = true := by rw [hx_m]; exact hx
          rw [class1011_card hn hk hkn (m := m), if_pos hx']
        have hempty1 : (classSet m k n {2, 3}).card = 0 := by
          have hx' : m (k - 3) = true := by rw [hx_m]; exact hx
          rw [class0011_card hn hk hkn (m := m), if_pos hx']
        have hempty3 : (classSet m k n {1, 2, 3}).card = 0 := by
          have hw' : m (k - 4) = true := by rw [hw_m]; exact hw
          rw [class0111_card hn hk hkn (m := m), if_pos hw']
        simp only [hempty0, hempty1, hempty3] at e023 e23 e0123
        simp only [Nat.cast_zero, zero_mul, add_zero] at e023 e23 e0123
        have hz0 : C {0} = 0 := hz {0} (by decide) (by decide)
        have hz1 : C {1} = 0 := hz {1} (by decide) (by decide)
        have hz01 : C {0, 1} = 0 := hz {0, 1} (by decide) (by decide)
        simp only [hCdef] at *
        linarith [h00, h01, h10, h11, e1111, e023, e23, e0123, hz0, hz1, hz01, hC0]
    · -- x = true, w = false
      rw [if_neg hw]
      have hx' : m (k - 3) = true := by rw [hx_m]; exact hx
      have hz : ∀ S : Finset ℕ, (2 : ℕ) ∉ S → (3 : ℕ) ∉ S → C S = 0 := by
        intro S h2S h3S
        show classSum hn pat m S = 0
        unfold classSum
        apply Finset.sum_eq_zero
        intro idx hidx
        rw [mem_classSet] at hidx
        obtain ⟨hmono, -, huse⟩ := hidx
        have h2 : ¬ UsesTail idx 2 := by
          intro h2u
          exact h2S ((huse 2 (by omega)).mp ((usesTail_iff_usesTail hn idx 2 (by omega)).mpr h2u))
        have h3 : ¬ UsesTail idx 3 := by
          intro h3u
          exact h3S ((huse 3 (by omega)).mp ((usesTail_iff_usesTail hn idx 3 (by omega)).mpr h3u))
        exact tailCoeff_eq_zero hn pat idx hmono h2 h3
      have e1111 : C {0, 1, 2, 3} =
          (classSet m k n {0, 1, 2, 3}).card * patCoeff pat {0, 1, 2, 3} := by
        show classSum hn pat m {0, 1, 2, 3} = _
        have hS4 : ∀ t ∈ ({0, 1, 2, 3} : Finset ℕ), t < 4 := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          omega
        have hcard : ({0, 1, 2, 3} : Finset ℕ).card ≤ k := by
          have h4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
          omega
        exact classSum_eq hn hk hkn pat m {0, 1, 2, 3} hS4 hcard (by decide)
      have e023 : C {0, 2, 3} =
          (classSet m k n {0, 2, 3}).card * patCoeff pat {0, 2, 3} := by
        show classSum hn pat m {0, 2, 3} = _
        have hS4 : ∀ t ∈ ({0, 2, 3} : Finset ℕ), t < 4 := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          omega
        have hcard : ({0, 2, 3} : Finset ℕ).card ≤ k := by
          have h3 : ({0, 2, 3} : Finset ℕ).card = 3 := by decide
          omega
        exact classSum_eq hn hk hkn pat m {0, 2, 3} hS4 hcard (by decide)
      have e23 : C {2, 3} =
          (classSet m k n {2, 3}).card * patCoeff pat {2, 3} := by
        show classSum hn pat m {2, 3} = _
        have hS4 : ∀ t ∈ ({2, 3} : Finset ℕ), t < 4 := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          omega
        have hcard : ({2, 3} : Finset ℕ).card ≤ k := by
          have h2 : ({2, 3} : Finset ℕ).card = 2 := by decide
          omega
        exact classSum_eq hn hk hkn pat m {2, 3} hS4 hcard (by decide)
      have e0123 : C {1, 2, 3} =
          (classSet m k n {1, 2, 3}).card * patCoeff pat {1, 2, 3} := by
        show classSum hn pat m {1, 2, 3} = _
        have hS4 : ∀ t ∈ ({1, 2, 3} : Finset ℕ), t < 4 := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          omega
        have hcard : ({1, 2, 3} : Finset ℕ).card ≤ k := by
          have h3 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
          omega
        exact classSum_eq hn hk hkn pat m {1, 2, 3} hS4 hcard (by decide)
      have hempty0 : (classSet m k n {0, 2, 3}).card = 0 := by
        rw [class1011_card hn hk hkn (m := m), if_pos hx']
      have hempty1 : (classSet m k n {2, 3}).card = 0 := by
        rw [class0011_card hn hk hkn (m := m), if_pos hx']
      have hempty12 : (classSet m k n {1, 2}).card = 0 := by
        rw [class1100_card hn hk hkn (m := m), if_pos hx']
      simp only [hempty0, hempty1] at e023 e23
      simp only [Nat.cast_zero, zero_mul, add_zero] at e023 e23
      have hz0 : C {0} = 0 := hz {0} (by decide) (by decide)
      have hz1 : C {1} = 0 := hz {1} (by decide) (by decide)
      have hz01 : C {0, 1} = 0 := hz {0, 1} (by decide) (by decide)
      by_cases hy : adj ⟨k - 2, by omega⟩ = true
      · rw [if_pos hy]
        have hy' : m (k - 2) = true := by rw [hy_m]; exact hy
        have h00 := hpair00t hy'
        have h01 := hpair01t hy'
        have h10 := hpair10t hy'
        have h11 := hpair11t hy'
        have h3a : C {3} = 0 := classSum_three_eq_zero hn hk hkn pat m hy' ∅ hP0
        have h3b : C {0, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {0} hP0'
          have e3 : insert 3 ({0} : Finset ℕ) = ({0, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        have h3c : C {1, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {1} hP1
          have e3 : insert 3 ({1} : Finset ℕ) = ({1, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        have h3d : C {0, 1, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {0, 1} hP01
          have e3 : insert 3 ({0, 1} : Finset ℕ) = ({0, 1, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        have hC2 : C {2} = 0 := by
          have he : classSet m k n ({2} : Finset ℕ) = ∅ := by
            apply classSet_eq_empty_of_two_not_one_three hn hk m hy'
            · simp
            · simp
            · simp
          show classSum hn pat m {2} = 0
          unfold classSum
          rw [he]
          simp
        have hC02 : C {0, 2} = 0 := by
          have he : classSet m k n ({0, 2} : Finset ℕ) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro idx hidx
            rw [mem_classSet] at hidx
            obtain ⟨hmono, hresp, huse⟩ := hidx
            have h2u : usesTail idx 2 := (huse 2 (by omega)).mpr (by simp)
            have h1u : ¬ usesTail idx 1 := by
              intro h1u'
              have hmem := (huse 1 (by omega)).mp h1u'
              simp at hmem
            have h3u : ¬ usesTail idx 3 := by
              intro h3u'
              have hmem := (huse 3 (by omega)).mp h3u'
              simp at hmem
            have h2u' := h2u
            obtain ⟨a, ha⟩ := h2u
            have hval : (idx a).1 = n - 2 := by omega
            have hlast := last_val_of_usesTail_two hn hk hmono h2u' h3u
            have ha_last : a = ⟨k - 1, by omega⟩ := by
              apply Fin.ext
              have hle : a ≤ ⟨k - 1, by omega⟩ := by
                show a.1 ≤ k - 1
                have := a.2
                omega
              have hlt : (idx a).1 ≤ (idx ⟨k - 1, by omega⟩).1 :=
                hmono.monotone hle
              have hge : (idx ⟨k - 1, by omega⟩).1 ≤ (idx a).1 := by
                rw [hlast, hval]
              have h1 : (idx a).1 = (idx ⟨k - 1, by omega⟩).1 := by omega
              have h2 : idx a = idx ⟨k - 1, by omega⟩ := Fin.ext h1
              have h3 : a.1 = k - 1 := by
                have hv := hmono.injective h2
                have := congrArg Fin.val hv
                exact this
              omega
            have hgap := hresp ⟨k - 2, by omega⟩ hy'
            have hgap2 : (idx ⟨k - 1, by omega⟩).1 = (idx ⟨k - 2, by omega⟩).1 + 1 := by
              have he2 : (⟨(⟨k - 2, by omega⟩ : Fin (k - 1)).1 + 1,
                  by have := (⟨k - 2, by omega⟩ : Fin (k - 1)).2; omega⟩ : Fin k) =
                  ⟨k - 1, by omega⟩ := Fin.ext (by show k - 2 + 1 = k - 1; omega)
              rw [he2] at hgap
              exact hgap
            have h1u' : usesTail idx 1 := ⟨⟨k - 2, by omega⟩, by omega⟩
            exact h1u h1u'
          show classSum hn pat m {0, 2} = 0
          unfold classSum
          rw [he]
          simp
        have hC12 : C {1, 2} = 0 := by
          show classSum hn pat m {1, 2} = 0
          have hS4 : ∀ t ∈ ({1, 2} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({1, 2} : Finset ℕ).card ≤ k := by
            have h2 : ({1, 2} : Finset ℕ).card = 2 := by decide
            omega
          rw [classSum_eq hn hk hkn pat m {1, 2} hS4 hcard (by decide), hempty12]
          simp
        have hC012 : C {0, 1, 2} =
            (classSet m k n {0, 1, 2}).card * patCoeff pat {0, 1, 2} := by
          show classSum hn pat m {0, 1, 2} =
            (classSet m k n {0, 1, 2}).card * patCoeff pat {0, 1, 2}
          have hS4 : ∀ t ∈ ({0, 1, 2} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({0, 1, 2} : Finset ℕ).card ≤ k := by
            have h3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {0, 1, 2} hS4 hcard (by decide)
        simp only [hCdef] at *
        simp only [hy, if_true, mul_one]
        simp only [hempty0, hempty1, hempty12, Nat.cast_zero, zero_mul, add_zero]
        have hC0' : classSum hn pat m ∅ = 0 := hC0
        linarith [h00, h01, h10, h11, h3a, h3b, h3c, h3d, e1111, e023, e23, e0123,
          hz0, hz1, hz01, hC0, hC0', hC2, hC02, hC12, hC012]
      · rw [if_neg hy]
        have hy' : m (k - 2) = false := by
          rw [hy_m]
          cases h : adj ⟨k - 2, by omega⟩ with
          | false => rfl
          | true => exact absurd h hy
        have h00 := hpair00 hy'
        have h01 := hpair01 hy'
        have h10 := hpair10 hy'
        have h11 := hpair11 hy'
        simp only [hCdef] at *
        simp only [hy, if_false, mul_zero, add_zero]
        simp only [hempty0, hempty1, hempty12, Nat.cast_zero, zero_mul, add_zero]
        have hC0' : classSum hn pat m ∅ = 0 := hC0
        linarith [h00, h01, h10, h11, e1111, e023, e23, e0123, hz0, hz1, hz01, hC0, hC0']
  · -- x = false
    rw [if_neg hx]
    have hz : ∀ S : Finset ℕ, (2 : ℕ) ∉ S → (3 : ℕ) ∉ S → C S = 0 := by
      intro S h2S h3S
      show classSum hn pat m S = 0
      unfold classSum
      apply Finset.sum_eq_zero
      intro idx hidx
      rw [mem_classSet] at hidx
      obtain ⟨hmono, -, huse⟩ := hidx
      have h2 : ¬ UsesTail idx 2 := by
        intro h2u
        exact h2S ((huse 2 (by omega)).mp ((usesTail_iff_usesTail hn idx 2 (by omega)).mpr h2u))
      have h3 : ¬ UsesTail idx 3 := by
        intro h3u
        exact h3S ((huse 3 (by omega)).mp ((usesTail_iff_usesTail hn idx 3 (by omega)).mpr h3u))
      exact tailCoeff_eq_zero hn pat idx hmono h2 h3
    have e1111 : C {0, 1, 2, 3} =
        (classSet m k n {0, 1, 2, 3}).card * patCoeff pat {0, 1, 2, 3} := by
      show classSum hn pat m {0, 1, 2, 3} = _
      have hS4 : ∀ t ∈ ({0, 1, 2, 3} : Finset ℕ), t < 4 := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        omega
      have hcard : ({0, 1, 2, 3} : Finset ℕ).card ≤ k := by
        have h4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
        omega
      exact classSum_eq hn hk hkn pat m {0, 1, 2, 3} hS4 hcard (by decide)
    have e023 : C {0, 2, 3} =
        (classSet m k n {0, 2, 3}).card * patCoeff pat {0, 2, 3} := by
      show classSum hn pat m {0, 2, 3} = _
      have hS4 : ∀ t ∈ ({0, 2, 3} : Finset ℕ), t < 4 := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        omega
      have hcard : ({0, 2, 3} : Finset ℕ).card ≤ k := by
        have h3 : ({0, 2, 3} : Finset ℕ).card = 3 := by decide
        omega
      exact classSum_eq hn hk hkn pat m {0, 2, 3} hS4 hcard (by decide)
    have e23 : C {2, 3} =
        (classSet m k n {2, 3}).card * patCoeff pat {2, 3} := by
      show classSum hn pat m {2, 3} = _
      have hS4 : ∀ t ∈ ({2, 3} : Finset ℕ), t < 4 := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        omega
      have hcard : ({2, 3} : Finset ℕ).card ≤ k := by
        have h2 : ({2, 3} : Finset ℕ).card = 2 := by decide
        omega
      exact classSum_eq hn hk hkn pat m {2, 3} hS4 hcard (by decide)
    have e0123 : C {1, 2, 3} =
        (classSet m k n {1, 2, 3}).card * patCoeff pat {1, 2, 3} := by
      show classSum hn pat m {1, 2, 3} = _
      have hS4 : ∀ t ∈ ({1, 2, 3} : Finset ℕ), t < 4 := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        omega
      have hcard : ({1, 2, 3} : Finset ℕ).card ≤ k := by
        have h3 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
        omega
      exact classSum_eq hn hk hkn pat m {1, 2, 3} hS4 hcard (by decide)
    have hz0 : C {0} = 0 := hz {0} (by decide) (by decide)
    have hz1 : C {1} = 0 := hz {1} (by decide) (by decide)
    have hz01 : C {0, 1} = 0 := hz {0, 1} (by decide) (by decide)
    by_cases hw : adj ⟨k - 4, by omega⟩ = true
    · rw [if_pos hw]
      have hw' : m (k - 4) = true := by rw [hw_m]; exact hw
      have hempty3 : (classSet m k n {1, 2, 3}).card = 0 := by
        rw [class0111_card hn hk hkn (m := m), if_pos hw']
      simp only [hempty3] at e0123
      simp only [Nat.cast_zero, zero_mul, add_zero] at e0123
      by_cases hy : adj ⟨k - 2, by omega⟩ = true
      · rw [if_pos hy]
        have hy' : m (k - 2) = true := by rw [hy_m]; exact hy
        have h00 := hpair00t hy'
        have h01 := hpair01t hy'
        have h10 := hpair10t hy'
        have h11 := hpair11t hy'
        have h3a : C {3} = 0 := classSum_three_eq_zero hn hk hkn pat m hy' ∅ hP0
        have h3b : C {0, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {0} hP0'
          have e3 : insert 3 ({0} : Finset ℕ) = ({0, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        have h3c : C {1, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {1} hP1
          have e3 : insert 3 ({1} : Finset ℕ) = ({1, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        have h3d : C {0, 1, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {0, 1} hP01
          have e3 : insert 3 ({0, 1} : Finset ℕ) = ({0, 1, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        have hC2 : C {2} = 0 := by
          have he : classSet m k n ({2} : Finset ℕ) = ∅ := by
            apply classSet_eq_empty_of_two_not_one_three hn hk m hy'
            · simp
            · simp
            · simp
          show classSum hn pat m {2} = 0
          unfold classSum
          rw [he]
          simp
        have hC02 : C {0, 2} = 0 := by
          have he : classSet m k n ({0, 2} : Finset ℕ) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro idx hidx
            rw [mem_classSet] at hidx
            obtain ⟨hmono, hresp, huse⟩ := hidx
            have h2u : usesTail idx 2 := (huse 2 (by omega)).mpr (by simp)
            have h1u : ¬ usesTail idx 1 := by
              intro h1u'
              have hmem := (huse 1 (by omega)).mp h1u'
              simp at hmem
            have h3u : ¬ usesTail idx 3 := by
              intro h3u'
              have hmem := (huse 3 (by omega)).mp h3u'
              simp at hmem
            have h2u' := h2u
            obtain ⟨a, ha⟩ := h2u
            have hval : (idx a).1 = n - 2 := by omega
            have hlast := last_val_of_usesTail_two hn hk hmono h2u' h3u
            have ha_last : a = ⟨k - 1, by omega⟩ := by
              apply Fin.ext
              have hle : a ≤ ⟨k - 1, by omega⟩ := by
                show a.1 ≤ k - 1
                have := a.2
                omega
              have hlt : (idx a).1 ≤ (idx ⟨k - 1, by omega⟩).1 :=
                hmono.monotone hle
              have hge : (idx ⟨k - 1, by omega⟩).1 ≤ (idx a).1 := by
                rw [hlast, hval]
              have h1 : (idx a).1 = (idx ⟨k - 1, by omega⟩).1 := by omega
              have h2 : idx a = idx ⟨k - 1, by omega⟩ := Fin.ext h1
              have h3 : a.1 = k - 1 := by
                have hv := hmono.injective h2
                have := congrArg Fin.val hv
                exact this
              omega
            have hgap := hresp ⟨k - 2, by omega⟩ hy'
            have hgap2 : (idx ⟨k - 1, by omega⟩).1 = (idx ⟨k - 2, by omega⟩).1 + 1 := by
              have he2 : (⟨(⟨k - 2, by omega⟩ : Fin (k - 1)).1 + 1,
                  by have := (⟨k - 2, by omega⟩ : Fin (k - 1)).2; omega⟩ : Fin k) =
                  ⟨k - 1, by omega⟩ := Fin.ext (by show k - 2 + 1 = k - 1; omega)
              rw [he2] at hgap
              exact hgap
            have h1u' : usesTail idx 1 := ⟨⟨k - 2, by omega⟩, by omega⟩
            exact h1u h1u'
          show classSum hn pat m {0, 2} = 0
          unfold classSum
          rw [he]
          simp
        have hC12 : C {1, 2} =
            (classSet m k n {1, 2}).card * patCoeff pat {1, 2} := by
          show classSum hn pat m {1, 2} = _
          have hS4 : ∀ t ∈ ({1, 2} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({1, 2} : Finset ℕ).card ≤ k := by
            have h2 : ({1, 2} : Finset ℕ).card = 2 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {1, 2} hS4 hcard (by decide)
        have hC012 : C {0, 1, 2} =
            (classSet m k n {0, 1, 2}).card * patCoeff pat {0, 1, 2} := by
          show classSum hn pat m {0, 1, 2} =
            (classSet m k n {0, 1, 2}).card * patCoeff pat {0, 1, 2}
          have hS4 : ∀ t ∈ ({0, 1, 2} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({0, 1, 2} : Finset ℕ).card ≤ k := by
            have h3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {0, 1, 2} hS4 hcard (by decide)
        simp only [hCdef] at *
        simp only [hy, if_true, mul_one]
        simp only [hempty3, Nat.cast_zero, zero_mul, add_zero]
        have hC0' : classSum hn pat m ∅ = 0 := hC0
        linarith [h00, h01, h10, h11, h3a, h3b, h3c, h3d, e1111, e023, e23, e0123,
          hz0, hz1, hz01, hC0, hC0', hC2, hC02, hC12, hC012]
      · rw [if_neg hy]
        have hy' : m (k - 2) = false := by
          rw [hy_m]
          cases h : adj ⟨k - 2, by omega⟩ with
          | false => rfl
          | true => exact absurd h hy
        have h00 := hpair00 hy'
        have h01 := hpair01 hy'
        have h10 := hpair10 hy'
        have h11 := hpair11 hy'
        simp only [hCdef] at *
        simp only [hy, if_false, mul_zero, add_zero]
        have hC0' : classSum hn pat m ∅ = 0 := hC0
        linarith [h00, h01, h10, h11, e1111, e023, e23, e0123, hz0, hz1, hz01, hC0, hC0']
    · rw [if_neg hw]
      by_cases hy : adj ⟨k - 2, by omega⟩ = true
      · rw [if_pos hy]
        have hy' : m (k - 2) = true := by rw [hy_m]; exact hy
        have h00 := hpair00t hy'
        have h01 := hpair01t hy'
        have h10 := hpair10t hy'
        have h11 := hpair11t hy'
        have h3a : C {3} = 0 := classSum_three_eq_zero hn hk hkn pat m hy' ∅ hP0
        have h3b : C {0, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {0} hP0'
          have e3 : insert 3 ({0} : Finset ℕ) = ({0, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        have h3c : C {1, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {1} hP1
          have e3 : insert 3 ({1} : Finset ℕ) = ({1, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        have h3d : C {0, 1, 3} = 0 := by
          have h := classSum_three_eq_zero hn hk hkn pat m hy' {0, 1} hP01
          have e3 : insert 3 ({0, 1} : Finset ℕ) = ({0, 1, 3} : Finset ℕ) := by decide
          rw [e3] at h
          exact h
        have hC2 : C {2} = 0 := by
          have he : classSet m k n ({2} : Finset ℕ) = ∅ := by
            apply classSet_eq_empty_of_two_not_one_three hn hk m hy'
            · simp
            · simp
            · simp
          show classSum hn pat m {2} = 0
          unfold classSum
          rw [he]
          simp
        have hC02 : C {0, 2} = 0 := by
          have he : classSet m k n ({0, 2} : Finset ℕ) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro idx hidx
            rw [mem_classSet] at hidx
            obtain ⟨hmono, hresp, huse⟩ := hidx
            have h2u : usesTail idx 2 := (huse 2 (by omega)).mpr (by simp)
            have h1u : ¬ usesTail idx 1 := by
              intro h1u'
              have hmem := (huse 1 (by omega)).mp h1u'
              simp at hmem
            have h3u : ¬ usesTail idx 3 := by
              intro h3u'
              have hmem := (huse 3 (by omega)).mp h3u'
              simp at hmem
            have h2u' := h2u
            obtain ⟨a, ha⟩ := h2u
            have hval : (idx a).1 = n - 2 := by omega
            have hlast := last_val_of_usesTail_two hn hk hmono h2u' h3u
            have ha_last : a = ⟨k - 1, by omega⟩ := by
              apply Fin.ext
              have hle : a ≤ ⟨k - 1, by omega⟩ := by
                show a.1 ≤ k - 1
                have := a.2
                omega
              have hlt : (idx a).1 ≤ (idx ⟨k - 1, by omega⟩).1 :=
                hmono.monotone hle
              have hge : (idx ⟨k - 1, by omega⟩).1 ≤ (idx a).1 := by
                rw [hlast, hval]
              have h1 : (idx a).1 = (idx ⟨k - 1, by omega⟩).1 := by omega
              have h2 : idx a = idx ⟨k - 1, by omega⟩ := Fin.ext h1
              have h3 : a.1 = k - 1 := by
                have hv := hmono.injective h2
                have := congrArg Fin.val hv
                exact this
              omega
            have hgap := hresp ⟨k - 2, by omega⟩ hy'
            have hgap2 : (idx ⟨k - 1, by omega⟩).1 = (idx ⟨k - 2, by omega⟩).1 + 1 := by
              have he2 : (⟨(⟨k - 2, by omega⟩ : Fin (k - 1)).1 + 1,
                  by have := (⟨k - 2, by omega⟩ : Fin (k - 1)).2; omega⟩ : Fin k) =
                  ⟨k - 1, by omega⟩ := Fin.ext (by show k - 2 + 1 = k - 1; omega)
              rw [he2] at hgap
              exact hgap
            have h1u' : usesTail idx 1 := ⟨⟨k - 2, by omega⟩, by omega⟩
            exact h1u h1u'
          show classSum hn pat m {0, 2} = 0
          unfold classSum
          rw [he]
          simp
        have hC12 : C {1, 2} =
            (classSet m k n {1, 2}).card * patCoeff pat {1, 2} := by
          show classSum hn pat m {1, 2} = _
          have hS4 : ∀ t ∈ ({1, 2} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({1, 2} : Finset ℕ).card ≤ k := by
            have h2 : ({1, 2} : Finset ℕ).card = 2 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {1, 2} hS4 hcard (by decide)
        have hC012 : C {0, 1, 2} =
            (classSet m k n {0, 1, 2}).card * patCoeff pat {0, 1, 2} := by
          show classSum hn pat m {0, 1, 2} =
            (classSet m k n {0, 1, 2}).card * patCoeff pat {0, 1, 2}
          have hS4 : ∀ t ∈ ({0, 1, 2} : Finset ℕ), t < 4 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            omega
          have hcard : ({0, 1, 2} : Finset ℕ).card ≤ k := by
            have h3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
            omega
          exact classSum_eq hn hk hkn pat m {0, 1, 2} hS4 hcard (by decide)
        simp only [hCdef] at *
        simp only [hy, if_true, mul_one]
        have hC0' : classSum hn pat m ∅ = 0 := hC0
        linarith [h00, h01, h10, h11, h3a, h3b, h3c, h3d, e1111, e023, e23, e0123,
          hz0, hz1, hz01, hC0, hC0', hC2, hC02, hC12, hC012]
      · rw [if_neg hy]
        have hy' : m (k - 2) = false := by
          rw [hy_m]
          cases h : adj ⟨k - 2, by omega⟩ with
          | false => rfl
          | true => exact absurd h hy
        have h00 := hpair00 hy'
        have h01 := hpair01 hy'
        have h10 := hpair10 hy'
        have h11 := hpair11 hy'
        simp only [hCdef] at *
        simp only [hy, if_false, mul_zero, add_zero]
        have hC0' : classSum hn pat m ∅ = 0 := hC0
        linarith [h00, h01, h10, h11, e1111, e023, e23, e0123, hz0, hz1, hz01, hC0, hC0']

/-! ### Arithmetic helpers for the case analysis -/

/-- At most two zeros: a quadratic over `ℚ` with `c2 ≠ 0` has at most two
(rational) roots, counted without multiplicity. -/
lemma quad_at_most_two {c0 c1 c2 : ℚ} (hc2 : c2 ≠ 0) {x1 x2 x3 : ℚ}
    (h1 : c0 + c1 * x1 + c2 * x1 ^ 2 = 0) (h2 : c0 + c1 * x2 + c2 * x2 ^ 2 = 0)
    (h3 : c0 + c1 * x3 + c2 * x3 ^ 2 = 0)
    (hd : x1 ≠ x2) (he : x2 ≠ x3) (hf : x1 ≠ x3) : False := by
  have e12 : c1 * (x1 - x2) + c2 * (x1 ^ 2 - x2 ^ 2) = 0 := by linarith [h1, h2]
  have e13 : c1 * (x1 - x3) + c2 * (x1 ^ 2 - x3 ^ 2) = 0 := by linarith [h1, h3]
  have e23 : c1 * (x2 - x3) + c2 * (x2 ^ 2 - x3 ^ 2) = 0 := by linarith [h2, h3]
  have hne12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hd
  have hne13 : x1 - x3 ≠ 0 := sub_ne_zero.mpr hf
  have hne23 : x2 - x3 ≠ 0 := sub_ne_zero.mpr he
  have hs12 : c1 + c2 * (x1 + x2) = 0 := by
    have hfact : (x1 - x2) * (c1 + c2 * (x1 + x2)) = 0 := by
      have hexp : (x1 - x2) * (c1 + c2 * (x1 + x2)) =
          c1 * (x1 - x2) + c2 * (x1 ^ 2 - x2 ^ 2) := by ring
      rw [hexp]; exact e12
    exact (mul_eq_zero.mp hfact).resolve_left hne12
  have hs13 : c1 + c2 * (x1 + x3) = 0 := by
    have hfact : (x1 - x3) * (c1 + c2 * (x1 + x3)) = 0 := by
      have hexp : (x1 - x3) * (c1 + c2 * (x1 + x3)) =
          c1 * (x1 - x3) + c2 * (x1 ^ 2 - x3 ^ 2) := by ring
      rw [hexp]; exact e13
    exact (mul_eq_zero.mp hfact).resolve_left hne13
  have hs23 : c1 + c2 * (x2 + x3) = 0 := by
    have hfact : (x2 - x3) * (c1 + c2 * (x2 + x3)) = 0 := by
      have hexp : (x2 - x3) * (c1 + c2 * (x2 + x3)) =
          c1 * (x2 - x3) + c2 * (x2 ^ 2 - x3 ^ 2) := by ring
      rw [hexp]; exact e23
    exact (mul_eq_zero.mp hfact).resolve_left hne23
  have hsum : c2 * (x2 - x3) = 0 := by linarith [hs12, hs13]
  have : x2 - x3 = 0 := by
    rcases mul_eq_zero.mp hsum with h | h
    · exact absurd h hc2
    · exact h
  exact hne23 this

/-- At most one zero of a nonconstant affine function when the constant term
at `0` is nonzero and there are two distinct zeros with distinct slopes:
if `c0 + c1 * x = 0` at two distinct `x` then `c1 = 0` and then `c0 = 0`. -/
lemma lin_at_most_one {c0 c1 : ℚ} {x1 x2 : ℚ}
    (h1 : c0 + c1 * x1 = 0) (h2 : c0 + c1 * x2 = 0) (hd : x1 ≠ x2) : c1 = 0 ∧ c0 = 0 := by
  have e : c1 * (x1 - x2) = 0 := by linarith [h1, h2]
  have hc1 : c1 = 0 := by
    rcases mul_eq_zero.mp e with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hd
  constructor
  · exact hc1
  · rw [hc1] at h1
    simpa using h1

/-! ### Binomial forms of the six class cardinalities -/

/-- `blocksBefore` at `j+2` minus `blocksBefore` at `j`, as a sum of two steps:
used to unify the `E`/`A` branches of `class1111_card` into one binomial. -/
lemma blocksBefore_add_step (m : ℕ → Bool) {j : ℕ} (hj : 1 ≤ j) :
    blocksBefore m (j + 2) = blocksBefore m j +
      (if m (j - 1) = false then 1 else 0) + (if m j = false then 1 else 0) := by
  have h1 := blocksBefore_succ m (j := j) hj
  have h2 := blocksBefore_succ m (j := j + 1) (by omega)
  have h3 : (j + 1) - 1 = j := by omega
  rw [h3] at h2
  have harg : j + 1 + 1 = j + 2 := by omega
  rw [harg] at h2
  rw [h2, h1]

/-- The six class cardinalities in binomial form, for `n ≥ k ≥ 4`, `p = n - 4`,
`mm = n - k`, `b = blocksBefore m (k - 2)`, `b' = blocksBefore m (k - 3)`.
Each is proved from `class*_card` and `A_eq_choose`/`E_eq_choose` together with
the two-step block recurrence; the `E`/`A` branch distinction for `class1111`
disappears after unification. -/
lemma card1111_binom {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) (m : ℕ → Bool)
    (hx : m (k - 3) = true) (hw : m (k - 4) = true) :
    (classSet m k n {0, 1, 2, 3}).card =
      (n - k + blocksBefore m (k - 2) - 1).choose (blocksBefore m (k - 2) - 1) := by
  rw [class1111_card hn hk hkn (m := m)]
  have hpn : n - 4 ≤ n := Nat.sub_le n 4
  have hle : k - 4 ≤ n - 4 := Nat.sub_le_sub_right hkn 4
  have hb2 : blocksBefore m (k - 2) =
      blocksBefore m (k - 4) + (if m (k - 5) = false then 1 else 0) + (if k = 4 then 1 else 0) := by
    by_cases hk4 : k = 4
    · subst hk4
      have h1 : blocksBefore m (4 - 2) = 1 + ((Finset.range 1).filter fun i => m i = false).card := by
        unfold blocksBefore
        rw [if_neg (by norm_num)]
      have h2 : blocksBefore m (4 - 4) = 0 := blocksBefore_zero m
      have hw' : m 0 = true := by
        have := hw
        simpa using this
      rw [h1, h2]
      simp [hw']
    · have hstep := blocksBefore_add_step m (j := k - 4) (by omega)
      have harg : k - 4 - 1 = k - 5 := by omega
      rw [harg, show k - 4 + 2 = k - 2 by omega] at hstep
      have hif2 : (if m (k - 4) = false then (1 : ℕ) else 0) = 0 := by
        rw [if_neg (by simp [hw])]
      rw [hif2] at hstep
      rw [hstep, if_neg hk4]
  by_cases hm5 : 4 < k ∧ m (k - 5) = true
  · rw [if_pos hm5, E_eq_choose m (k - 4) n (n - 4) hpn,
      if_pos (show 1 ≤ k - 4 ∧ k - 4 ≤ n - 4 from ⟨by omega, hle⟩)]
    have hm5f : (if m (k - 5) = false then (1 : ℕ) else 0) = 0 := by
      obtain ⟨hk5, hm5t⟩ := hm5
      rw [if_neg (by simp [hm5t])]
    rw [hm5f] at hb2
    simp only [add_zero] at hb2
    have harg : n - 4 - (k - 4) + blocksBefore m (k - 4) - 1 =
        n - k + blocksBefore m (k - 2) - 1 := by rw [hb2]; split_ifs <;> omega
    have harg2 : blocksBefore m (k - 4) - 1 = blocksBefore m (k - 2) - 1 := by
      rw [hb2]; split_ifs <;> omega
    rw [harg, harg2]
  · rw [if_neg hm5, A_eq_choose m (k - 4) n (n - 4) hpn,
      if_pos hle]
    have hm5f : (if m (k - 5) = false then (1 : ℕ) else 0) = 1 ∨ k = 4 := by
      by_cases hk5 : 4 < k
      · left
        have hmt : m (k - 5) = false := by
          cases h : m (k - 5) <;> simp_all
        rw [if_pos hmt]
      · right
        omega
    rcases hm5f with hm5f | hk4
    · rw [hm5f] at hb2
      have hkne : k ≠ 4 := by
        intro hk4
        subst hk4
        have hw' : m 0 = true := by simpa using hw
        have hmt : m (4 - 5) = false := by
          have h1 : (if m (4 - 5) = false then (1 : ℕ) else 0) = 1 := hm5f
          by_contra hne
          have ht : m (4 - 5) = true := by
            cases h : m (4 - 5) <;> simp_all
          rw [ht] at h1
          simp at h1
        have h2 : (4 - 5 : ℕ) = 0 := by norm_num
        rw [h2, hw'] at hmt
        simp at hmt
      rw [if_neg hkne] at hb2
      have harg : n - 4 - (k - 4) + blocksBefore m (k - 4) =
          n - k + blocksBefore m (k - 2) - 1 := by rw [hb2]; omega
      have harg2 : blocksBefore m (k - 4) = blocksBefore m (k - 2) - 1 := by
        rw [hb2]; omega
      rw [harg, harg2]
    · subst hk4
      have hw' : m 0 = true := by simpa using hw
      have h1 : blocksBefore m (4 - 2) = 1 := by
        unfold blocksBefore
        rw [if_neg (by norm_num)]
        simp [hw']
      have h2 : blocksBefore m (4 - 4) = 0 := blocksBefore_zero m
      have harg : n - 4 - (4 - 4) + blocksBefore m (4 - 4) =
          n - 4 + blocksBefore m (4 - 2) - 1 := by rw [h1, h2]; omega
      have harg2 : blocksBefore m (4 - 4) = blocksBefore m (4 - 2) - 1 := by
        rw [h1, h2]
      rw [harg, harg2]

lemma card023_binom {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) (m : ℕ → Bool)
    (hx : m (k - 3) = false) (hw : m (k - 4) = true)
    (hb : 2 ≤ blocksBefore m (k - 2)) :
    (classSet m k n {0, 2, 3}).card =
      (n - k + blocksBefore m (k - 2) - 2).choose (blocksBefore m (k - 2) - 1) := by
  have hb' : blocksBefore m (k - 2) = blocksBefore m (k - 3) := by
    have h := blocksBefore_succ m (j := k - 3) (by omega)
    rw [show k - 3 + 1 = k - 2 by omega, show k - 3 - 1 = k - 4 by omega,
      if_neg (by simp [hw])] at h
    omega
  rw [class1011_card hn hk hkn (m := m)]
  have hxne : ¬ m (k - 3) = true := by simp [hx]
  rw [if_neg hxne, if_pos hw, E_eq_choose m (k - 3) n (n - 4) (Nat.sub_le n 4)]
  by_cases hmm : 1 ≤ n - k
  · rw [if_pos (show 1 ≤ k - 3 ∧ k - 3 ≤ n - 4 by omega)]
    have harg : n - 4 - (k - 3) + blocksBefore m (k - 3) - 1 =
        n - k + blocksBefore m (k - 2) - 2 := by rw [hb']; omega
    have harg2 : blocksBefore m (k - 3) - 1 = blocksBefore m (k - 2) - 1 := by rw [hb']
    rw [harg, harg2]
  · rw [if_neg (by omega : ¬ (1 ≤ k - 3 ∧ k - 3 ≤ n - 4))]
    have h0 : n - k = 0 := by omega
    rw [h0]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

lemma card1111_binom' {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) (m : ℕ → Bool)
    (hw : m (k - 4) = true) :
    (classSet m k n {0, 1, 2, 3}).card =
      (n - k + blocksBefore m (k - 2) - 1).choose (blocksBefore m (k - 2) - 1) := by
  have hb' : blocksBefore m (k - 2) = blocksBefore m (k - 3) := by
    have h := blocksBefore_succ m (j := k - 3) (by omega)
    rw [show k - 3 + 1 = k - 2 by omega, show k - 3 - 1 = k - 4 by omega,
      if_neg (by simp [hw])] at h
    omega
  rw [class1111_card hn hk hkn (m := m)]
  by_cases hm5 : 4 < k ∧ m (k - 5) = true
  · rw [if_pos hm5, E_eq_choose m (k - 4) n (n - 4) (Nat.sub_le n 4),
      if_pos (show 1 ≤ k - 4 ∧ k - 4 ≤ n - 4 from ⟨by omega, Nat.sub_le_sub_right hkn 4⟩)]
    have hstep : blocksBefore m (k - 2) = blocksBefore m (k - 4) := by
      have h1 := blocksBefore_add_step m (j := k - 4) (by omega)
      rw [show k - 4 + 2 = k - 2 by omega, show k - 4 - 1 = k - 5 by omega,
        if_neg (by simp [hm5.2]), if_neg (by simp [hw])] at h1
      simp only [add_zero] at h1
      omega
    have harg : n - 4 - (k - 4) + blocksBefore m (k - 4) - 1 =
        n - k + blocksBefore m (k - 2) - 1 := by rw [hstep]; omega
    have harg2 : blocksBefore m (k - 4) - 1 = blocksBefore m (k - 2) - 1 := by rw [hstep]
    rw [harg, harg2]
  · rw [if_neg hm5, A_eq_choose m (k - 4) n (n - 4) (Nat.sub_le n 4),
      if_pos (Nat.sub_le_sub_right hkn 4)]
    by_cases hk4 : k = 4
    · subst hk4
      have hw' : m 0 = true := by simpa using hw
      have h1 : blocksBefore m (4 - 2) = 1 := by
        unfold blocksBefore
        rw [if_neg (by norm_num)]
        simp [hw']
      have h2 : blocksBefore m (4 - 4) = 0 := blocksBefore_zero m
      have harg : n - 4 - (4 - 4) + blocksBefore m (4 - 4) =
          n - 4 + blocksBefore m (4 - 2) - 1 := by rw [h1, h2]; omega
      have harg2 : blocksBefore m (4 - 4) = blocksBefore m (4 - 2) - 1 := by rw [h1, h2]
      rw [harg, harg2]
    · have hm5f : m (k - 5) = false := by
        by_cases ht : m (k - 5) = true
        · exfalso; exact hm5 ⟨by omega, ht⟩
        · cases h : m (k - 5) <;> simp_all
      have hstep : blocksBefore m (k - 2) = blocksBefore m (k - 4) + 1 := by
        have h1 := blocksBefore_add_step m (j := k - 4) (by omega)
        rw [show k - 4 + 2 = k - 2 by omega, show k - 4 - 1 = k - 5 by omega,
          if_pos hm5f, if_neg (by simp [hw])] at h1
        omega
      have harg : n - 4 - (k - 4) + blocksBefore m (k - 4) =
          n - k + blocksBefore m (k - 2) - 1 := by rw [hstep]; omega
      have harg2 : blocksBefore m (k - 4) = blocksBefore m (k - 2) - 1 := by rw [hstep]; omega
      rw [harg, harg2]

lemma card1111_binom'' {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) (m : ℕ → Bool)
    (hw : m (k - 4) = false) (hb : 2 ≤ blocksBefore m (k - 2)) :
    (classSet m k n {0, 1, 2, 3}).card =
      (n - k + blocksBefore m (k - 2) - 2).choose (blocksBefore m (k - 2) - 2) := by
  rw [class1111_card hn hk hkn (m := m)]
  have hstep : blocksBefore m (k - 2) = blocksBefore m (k - 4) + 1 +
      (if m (k - 5) = false then 1 else 0) := by
    by_cases hk4 : k = 4
    · subst hk4
      have hw' : m 0 = false := by simpa using hw
      have h1 : blocksBefore m (4 - 2) = 2 := by
        unfold blocksBefore
        rw [if_neg (by norm_num)]
        have hf : ((Finset.range 1).filter fun i => m i = false) = {0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, -⟩; omega
          · intro hx; subst hx; exact ⟨by norm_num, hw'⟩
        rw [hf]
        simp
      have h2 : blocksBefore m (4 - 4) = 0 := blocksBefore_zero m
      have hx : m (4 - 5) = false := by
        have h20 : (4 - 5 : ℕ) = 0 := by norm_num
        rw [h20]; exact hw'
      rw [h1, h2, if_pos hx]
    · have h1 := blocksBefore_add_step m (j := k - 4) (by omega)
      rw [show k - 4 + 2 = k - 2 by omega, show k - 4 - 1 = k - 5 by omega,
        if_pos hw] at h1
      omega
  by_cases hm5 : 4 < k ∧ m (k - 5) = true
  · rw [if_pos hm5, E_eq_choose m (k - 4) n (n - 4) (Nat.sub_le n 4),
      if_pos (show 1 ≤ k - 4 ∧ k - 4 ≤ n - 4 from ⟨by omega, Nat.sub_le_sub_right hkn 4⟩)]
    have hm5f : (if m (k - 5) = false then (1 : ℕ) else 0) = 0 := by
      rw [if_neg (by simp [hm5.2])]
    have harg : n - 4 - (k - 4) + blocksBefore m (k - 4) - 1 =
        n - k + blocksBefore m (k - 2) - 2 := by rw [hm5f] at hstep; omega
    have harg2 : blocksBefore m (k - 4) - 1 = blocksBefore m (k - 2) - 2 := by
      rw [hm5f] at hstep; omega
    rw [harg, harg2]
  · rw [if_neg hm5, A_eq_choose m (k - 4) n (n - 4) (Nat.sub_le n 4),
      if_pos (Nat.sub_le_sub_right hkn 4)]
    by_cases hk4 : k = 4
    · subst hk4
      have hw' : m 0 = false := by simpa using hw
      have hx : m (4 - 5) = false := by
        have h2 : (4 - 5 : ℕ) = 0 := by norm_num
        rw [h2]; exact hw'
      rw [if_pos hx] at hstep
      have h1 : blocksBefore m (4 - 2) = 2 := by
        unfold blocksBefore
        rw [if_neg (by norm_num)]
        have hf : ((Finset.range 1).filter fun i => m i = false) = {0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, -⟩; omega
          · intro hx; subst hx; exact ⟨by norm_num, hw'⟩
        rw [hf]
        simp
      have h2 : blocksBefore m (4 - 4) = 0 := blocksBefore_zero m
      have harg : n - 4 - (4 - 4) + blocksBefore m (4 - 4) =
          n - 4 + blocksBefore m (4 - 2) - 2 := by rw [h1, h2]; omega
      have harg2 : blocksBefore m (4 - 4) = blocksBefore m (4 - 2) - 2 := by rw [h1, h2]
      rw [harg, harg2]
    · have hm5f : m (k - 5) = false := by
        by_cases ht : m (k - 5) = true
        · exfalso; exact hm5 ⟨by omega, ht⟩
        · cases h : m (k - 5) <;> simp_all
      rw [if_pos hm5f] at hstep
      have harg : n - 4 - (k - 4) + blocksBefore m (k - 4) =
          n - k + blocksBefore m (k - 2) - 2 := by omega
      have harg2 : blocksBefore m (k - 4) = blocksBefore m (k - 2) - 2 := by omega
      rw [harg, harg2]

lemma card012_binom_w {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) (m : ℕ → Bool)
    (hw : m (k - 4) = true) (hb : 2 ≤ blocksBefore m (k - 2)) :
    (classSet m k n {0, 1, 2}).card =
      (n - k + blocksBefore m (k - 2) - 2).choose (blocksBefore m (k - 2) - 1) := by
  have hb' : blocksBefore m (k - 2) = blocksBefore m (k - 3) := by
    have h := blocksBefore_succ m (j := k - 3) (by omega)
    rw [show k - 3 + 1 = k - 2 by omega, show k - 3 - 1 = k - 4 by omega,
      if_neg (by simp [hw])] at h
    omega
  rw [class1110_card hn hk hkn (m := m)]
  rw [if_pos hw, E_eq_choose m (k - 3) n (n - 4) (Nat.sub_le n 4)]
  by_cases hmm : 1 ≤ n - k
  · rw [if_pos (show 1 ≤ k - 3 ∧ k - 3 ≤ n - 4 by omega)]
    have harg : n - 4 - (k - 3) + blocksBefore m (k - 3) - 1 =
        n - k + blocksBefore m (k - 2) - 2 := by rw [hb']; omega
    have harg2 : blocksBefore m (k - 3) - 1 = blocksBefore m (k - 2) - 1 := by rw [hb']
    rw [harg, harg2]
  · rw [if_neg (by omega : ¬ (1 ≤ k - 3 ∧ k - 3 ≤ n - 4))]
    have h0 : n - k = 0 := by omega
    rw [h0]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

lemma card010111_binoms {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) (m : ℕ → Bool)
    (hx : m (k - 3) = true) (hw : m (k - 4) = false) :
    (classSet m k n {0, 2, 3}).card = 0 ∧
    (classSet m k n {1, 2, 3}).card =
      (n - k + blocksBefore m (k - 3) - 1).choose (blocksBefore m (k - 3)) ∧
    (classSet m k n {0, 1, 2}).card =
      (n - k + blocksBefore m (k - 3) - 1).choose (blocksBefore m (k - 3)) ∧
    (classSet m k n {0, 1, 2, 3}).card =
      (n - k + blocksBefore m (k - 3) - 1).choose (blocksBefore m (k - 3) - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [class1011_card hn hk hkn (m := m)]
    exact if_pos hx
  · rw [class0111_card hn hk hkn (m := m), if_neg (by simp [hw]),
      A_eq_choose m (k - 3) n (n - 4) (Nat.sub_le n 4)]
    by_cases hmm : 1 ≤ n - k
    · rw [if_pos (show k - 3 ≤ n - 4 by omega)]
      congr 1
      omega
    · rw [if_neg (by omega : ¬ k - 3 ≤ n - 4)]
      have h0 : n - k = 0 := by omega
      have hb1 : 1 ≤ blocksBefore m (k - 3) := blocksBefore_pos (by omega)
      rw [h0]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  · rw [class1110_card hn hk hkn (m := m), if_neg (by simp [hw]),
      A_eq_choose m (k - 3) n (n - 4) (Nat.sub_le n 4)]
    by_cases hmm : 1 ≤ n - k
    · rw [if_pos (show k - 3 ≤ n - 4 by omega)]
      congr 1
      omega
    · rw [if_neg (by omega : ¬ k - 3 ≤ n - 4)]
      have h0 : n - k = 0 := by omega
      have hb1 : 1 ≤ blocksBefore m (k - 3) := blocksBefore_pos (by omega)
      rw [h0]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  · rw [class1111_card hn hk hkn (m := m)]
    by_cases hm5 : 4 < k ∧ m (k - 5) = true
    · rw [if_pos hm5, E_eq_choose m (k - 4) n (n - 4) (Nat.sub_le n 4),
        if_pos (show 1 ≤ k - 4 ∧ k - 4 ≤ n - 4 from ⟨by omega, Nat.sub_le_sub_right hkn 4⟩)]
      have hstep : blocksBefore m (k - 3) = blocksBefore m (k - 4) := by
        have h := blocksBefore_succ m (j := k - 4) (by omega)
        rw [show k - 4 + 1 = k - 3 by omega, show k - 4 - 1 = k - 5 by omega,
          if_neg (by simp [hm5.2])] at h
        omega
      have harg : n - 4 - (k - 4) + blocksBefore m (k - 4) - 1 =
          n - k + blocksBefore m (k - 3) - 1 := by rw [hstep]; omega
      have harg2 : blocksBefore m (k - 4) - 1 = blocksBefore m (k - 3) - 1 := by rw [hstep]
      rw [harg, harg2]
    · rw [if_neg hm5, A_eq_choose m (k - 4) n (n - 4) (Nat.sub_le n 4),
        if_pos (Nat.sub_le_sub_right hkn 4)]
      by_cases hk4 : k = 4
      · subst hk4
        have hw' : m 0 = false := by simpa using hw
        have h1 : blocksBefore m (4 - 3) = 1 := by
          unfold blocksBefore
          rw [if_neg (by norm_num)]
          simp
        have h2 : blocksBefore m (4 - 4) = 0 := blocksBefore_zero m
        have harg : n - 4 - (4 - 4) + blocksBefore m (4 - 4) =
            n - 4 + blocksBefore m (4 - 3) - 1 := by rw [h1, h2]; omega
        have harg2 : blocksBefore m (4 - 4) = blocksBefore m (4 - 3) - 1 := by rw [h1, h2]
        rw [harg, harg2]
      · have hm5f : m (k - 5) = false := by
          by_cases ht : m (k - 5) = true
          · exfalso; exact hm5 ⟨by omega, ht⟩
          · cases h : m (k - 5) <;> simp_all
        have hstep : blocksBefore m (k - 3) = blocksBefore m (k - 4) + 1 := by
          have h := blocksBefore_succ m (j := k - 4) (by omega)
          rw [show k - 4 + 1 = k - 3 by omega, show k - 4 - 1 = k - 5 by omega,
            if_pos hm5f] at h
          omega
        have harg : n - 4 - (k - 4) + blocksBefore m (k - 4) =
            n - k + blocksBefore m (k - 3) - 1 := by rw [hstep]; omega
        have harg2 : blocksBefore m (k - 4) = blocksBefore m (k - 3) - 1 := by rw [hstep]; omega
        rw [harg, harg2]

lemma card23_binom {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) (m : ℕ → Bool)
    (hx : m (k - 3) = false) :
    (classSet m k n {2, 3}).card =
      (n - k + blocksBefore m (k - 2) - 2).choose (blocksBefore m (k - 2)) := by
  rw [class0011_card hn hk hkn (m := m)]
  rw [if_neg (by simp [hx]), A_eq_choose m (k - 2) n (n - 4) (Nat.sub_le n 4)]
  by_cases hmm : 2 ≤ n - k
  · rw [if_pos (show k - 2 ≤ n - 4 by omega)]
    congr 1
    omega
  · rw [if_neg (by omega : ¬ k - 2 ≤ n - 4)]
    have hb1 : 1 ≤ blocksBefore m (k - 2) := blocksBefore_pos (by omega)
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

lemma card12_binom {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) (m : ℕ → Bool)
    (hx : m (k - 3) = false) :
    (classSet m k n {1, 2}).card =
      (n - k + blocksBefore m (k - 2) - 2).choose (blocksBefore m (k - 2)) := by
  rw [class1100_card hn hk hkn (m := m)]
  rw [if_neg (by simp [hx]), A_eq_choose m (k - 2) n (n - 4) (Nat.sub_le n 4)]
  by_cases hmm : 2 ≤ n - k
  · rw [if_pos (show k - 2 ≤ n - 4 by omega)]
    congr 1
    omega
  · rw [if_neg (by omega : ¬ k - 2 ≤ n - 4)]
    have hb1 : 1 ≤ blocksBefore m (k - 2) := blocksBefore_pos (by omega)
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

lemma card123_binom {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) (m : ℕ → Bool)
    (hx : m (k - 3) = false) (hw : m (k - 4) = false) :
    (classSet m k n {1, 2, 3}).card =
      (n - k + blocksBefore m (k - 2) - 2).choose (blocksBefore m (k - 2) - 1) := by
  have hb' : blocksBefore m (k - 2) = blocksBefore m (k - 3) + 1 := by
    have h := blocksBefore_succ m (j := k - 3) (by omega)
    rw [show k - 3 + 1 = k - 2 by omega, show k - 3 - 1 = k - 4 by omega,
      if_pos hw] at h
    omega
  rw [class0111_card hn hk hkn (m := m)]
  rw [if_neg (by simp [hw]), A_eq_choose m (k - 3) n (n - 4) (Nat.sub_le n 4)]
  by_cases hmm : 1 ≤ n - k
  · rw [if_pos (show k - 3 ≤ n - 4 by omega)]
    congr 1 <;> omega
  · rw [if_neg (by omega : ¬ k - 3 ≤ n - 4)]
    have h0 : n - k = 0 := by omega
    rw [h0]
    have hb1 : 1 ≤ blocksBefore m (k - 3) := blocksBefore_pos (by omega)
    have hb2 : 2 ≤ blocksBefore m (k - 2) := by omega
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

lemma card012_binom_nw {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) (m : ℕ → Bool)
    (hx : m (k - 3) = false) (hw : m (k - 4) = false) :
    (classSet m k n {0, 1, 2}).card =
      (n - k + blocksBefore m (k - 2) - 2).choose (blocksBefore m (k - 2) - 1) := by
  have hb' : blocksBefore m (k - 2) = blocksBefore m (k - 3) + 1 := by
    have h := blocksBefore_succ m (j := k - 3) (by omega)
    rw [show k - 3 + 1 = k - 2 by omega, show k - 3 - 1 = k - 4 by omega,
      if_pos hw] at h
    omega
  rw [class1110_card hn hk hkn (m := m)]
  rw [if_neg (by simp [hw]), A_eq_choose m (k - 3) n (n - 4) (Nat.sub_le n 4)]
  by_cases hmm : 1 ≤ n - k
  · rw [if_pos (show k - 3 ≤ n - 4 by omega)]
    congr 1 <;> omega
  · rw [if_neg (by omega : ¬ k - 3 ≤ n - 4)]
    have h0 : n - k = 0 := by omega
    rw [h0]
    have hb1 : 1 ≤ blocksBefore m (k - 3) := blocksBefore_pos (by omega)
    have hb2 : 2 ≤ blocksBefore m (k - 2) := by omega
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm


/-! ### The bridge to homomesicity and the polynomial forms -/

open Classical in
/-- If `occGen pat adj` were homomesic, then `Σ_J tailCoeff = 0` in `ℚ`. -/
lemma sum_tailCoeff_eq_zero_of_homomesic {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
      tailCoeff hn pat idx) = 0 := by
  have hfact : (n.factorial : ℚ) ≠ 0 := by
    have hpos : 0 < n.factorial := Nat.factorial_pos n
    exact_mod_cast hpos.ne'
  have h1 := sum_mul_chi_eq_zero_of_homomesic hn _ hhom
  have h2 := sum_occGen_mul_chi hn pat adj
  rw [h1] at h2
  simp only [Int.cast_zero] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left hfact

/-- The count of `blocksBefore` when the first `k - 2` mask bits are all true
is `1`. -/
lemma blocksBefore_eq_one_of_forall_true {m : ℕ → Bool} {k : ℕ} (hk : 4 ≤ k)
    (hm : ∀ i : ℕ, i < k - 2 → m i = true) :
    blocksBefore m (k - 2) = 1 := by
  unfold blocksBefore
  rw [if_neg (by omega : k - 2 ≠ 0)]
  have hempty : ((Finset.range (k - 2 - 1)).filter fun i => m i = false) = ∅ := by
    rw [Finset.filter_false_of_mem]
    intro i hi
    rw [Finset.mem_range] at hi
    have := hm i (by omega)
    simp [this]
  rw [hempty]
  simp

/-- `blocksBefore m (k - 3)` when the first `k - 3` bits are all true is `1`. -/
lemma blocksBefore_eq_one_of_forall_true' {m : ℕ → Bool} {k : ℕ} (hk : 4 ≤ k)
    (hm : ∀ i : ℕ, i < k - 3 → m i = true) :
    blocksBefore m (k - 3) = 1 := by
  unfold blocksBefore
  rw [if_neg (by omega : k - 3 ≠ 0)]
  have hempty : ((Finset.range (k - 3 - 1)).filter fun i => m i = false) = ∅ := by
    rw [Finset.filter_false_of_mem]
    intro i hi
    rw [Finset.mem_range] at hi
    have := hm i (by omega)
    simp [this]
  rw [hempty]
  simp


open Classical in
/-- Case `x = w = true`: the tail sum in binomial form. -/
lemma sum_eq_xw_true {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hx : adj ⟨k - 3, by omega⟩ = true) (hw : adj ⟨k - 4, by omega⟩ = true) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeff hn pat idx) =
      (n - k + blocksBefore (maskOf adj) (k - 2) - 1).choose (blocksBefore (maskOf adj) (k - 2) - 1) *
          patCoeff pat {0, 1, 2, 3} +
        (if adj ⟨k - 2, by omega⟩ = true then
          (if 1 ≤ n - k then
            (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose
                (blocksBefore (maskOf adj) (k - 2) - 1) * patCoeff pat {0, 1, 2}
          else 0)
        else 0) := by
  classical
  rw [tail_sum_formula hn hk hkn pat adj]
  have hmk3 : maskOf adj (k - 3) = true := by
    rw [maskOf_apply adj (show k - 3 < k - 1 by omega)]; exact hx
  have hmk4 : maskOf adj (k - 4) = true := by
    rw [maskOf_apply adj (show k - 4 < k - 1 by omega)]; exact hw
  rw [if_pos hx, if_pos hw]
  have hb1 : 1 ≤ blocksBefore (maskOf adj) (k - 2) :=
    blocksBefore_pos (by omega)
  rw [card1111_binom' hn hk hkn (maskOf adj) hmk4]
  by_cases hy : adj ⟨k - 2, by omega⟩ = true
  · rw [if_pos hy, if_pos hy]
    have hb' : blocksBefore (maskOf adj) (k - 2) = blocksBefore (maskOf adj) (k - 3) := by
      have h := blocksBefore_succ (maskOf adj) (j := k - 3) (by omega)
      rw [show k - 3 + 1 = k - 2 by omega, show k - 3 - 1 = k - 4 by omega,
        if_neg (by simp [hmk4])] at h
      omega
    rw [class1110_card hn hk hkn (m := maskOf adj), if_pos hmk4,
      E_eq_choose (maskOf adj) (k - 3) n (n - 4) (Nat.sub_le n 4)]
    by_cases hmm : 1 ≤ n - k
    · rw [if_pos (show 1 ≤ k - 3 ∧ k - 3 ≤ n - 4 by omega), if_pos hmm]
      have harg : n - 4 - (k - 3) + blocksBefore (maskOf adj) (k - 3) - 1 =
          n - k + blocksBefore (maskOf adj) (k - 2) - 2 := by rw [hb']; omega
      have harg2 : blocksBefore (maskOf adj) (k - 3) - 1 =
          blocksBefore (maskOf adj) (k - 2) - 1 := by rw [hb']
      rw [harg, harg2]
    · rw [if_neg (by omega : ¬ (1 ≤ k - 3 ∧ k - 3 ≤ n - 4)),
        if_neg (by omega : ¬ 1 ≤ n - k)]
      simp
  · rw [if_neg hy, if_neg hy, add_zero]

open Classical in
/-- Case `x = true`, `w = false`: the tail sum in terms of `b' = blocksBefore m (k - 3)`. -/
lemma sum_eq_x_true_w_false {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hx : adj ⟨k - 3, by omega⟩ = true) (hw : adj ⟨k - 4, by omega⟩ = false) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeff hn pat idx) =
      (n - k + blocksBefore (maskOf adj) (k - 3) - 1).choose
          (blocksBefore (maskOf adj) (k - 3) - 1) * patCoeff pat {0, 1, 2, 3} +
        (n - k + blocksBefore (maskOf adj) (k - 3) - 1).choose
          (blocksBefore (maskOf adj) (k - 3)) * patCoeff pat {1, 2, 3} +
        (n - k + blocksBefore (maskOf adj) (k - 3) - 1).choose
          (blocksBefore (maskOf adj) (k - 3)) *
          (patCoeff pat {0, 1, 2} * (if adj ⟨k - 2, by omega⟩ = true then 1 else 0)) := by
  classical
  rw [tail_sum_formula hn hk hkn pat adj]
  have hmk3 : maskOf adj (k - 3) = true := by
    rw [maskOf_apply adj (show k - 3 < k - 1 by omega)]; exact hx
  have hmk4 : maskOf adj (k - 4) = false := by
    rw [maskOf_apply adj (show k - 4 < k - 1 by omega)]; exact hw
  rw [if_pos hx, if_neg (by simp [hw])]
  obtain ⟨h023, h123, h012, h1111⟩ := card010111_binoms hn hk hkn (maskOf adj) hmk3 hmk4
  rw [h1111, h023, h123, h012]
  simp


open Classical in
/-- Case `x = false`, `w = true`, `b ≥ 2`: the tail sum in binomial form. -/
lemma sum_eq_x_false_w_true {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hx : adj ⟨k - 3, by omega⟩ = false) (hw : adj ⟨k - 4, by omega⟩ = true)
    (hb : 2 ≤ blocksBefore (maskOf adj) (k - 2)) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeff hn pat idx) =
      (n - k + blocksBefore (maskOf adj) (k - 2) - 1).choose (blocksBefore (maskOf adj) (k - 2) - 1) *
          patCoeff pat {0, 1, 2, 3} +
        (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose (blocksBefore (maskOf adj) (k - 2) - 1) *
          patCoeff pat {0, 2, 3} +
        (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose (blocksBefore (maskOf adj) (k - 2) - 1) *
          (patCoeff pat {0, 1, 2} * (if 1 ≤ n - k then (if adj ⟨k - 2, by omega⟩ = true then 1 else 0) else 0)) +
        (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose (blocksBefore (maskOf adj) (k - 2)) *
          patCoeff pat {2, 3} +
        (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose (blocksBefore (maskOf adj) (k - 2)) *
          (patCoeff pat {1, 2} * (if adj ⟨k - 2, by omega⟩ = true then 1 else 0)) := by
  classical
  rw [tail_sum_formula hn hk hkn pat adj]
  have hmk3 : maskOf adj (k - 3) = false := by
    rw [maskOf_apply adj (show k - 3 < k - 1 by omega)]; exact hx
  have hmk4 : maskOf adj (k - 4) = true := by
    rw [maskOf_apply adj (show k - 4 < k - 1 by omega)]; exact hw
  rw [if_neg (by simp [hx]), if_pos hw]
  rw [card1111_binom' hn hk hkn (maskOf adj) hmk4,
    card023_binom hn hk hkn (maskOf adj) hmk3 hmk4 hb,
    card012_binom_w hn hk hkn (maskOf adj) hmk4 hb,
    card23_binom hn hk hkn (maskOf adj) hmk3,
    card12_binom hn hk hkn (maskOf adj) hmk3]
  have h123z : (classSet (maskOf adj) k n {1, 2, 3}).card = 0 := by
    rw [class0111_card hn hk hkn (m := maskOf adj)]
    exact if_pos hmk4
  rw [h123z]
  by_cases hmm : 1 ≤ n - k
  · rw [if_pos hmm]
    by_cases hy : adj ⟨k - 2, by omega⟩ = true
    · simp only [hy, if_true]
      simp
    · simp only [hy, if_false]
      simp
  · rw [if_neg hmm]
    by_cases hy : adj ⟨k - 2, by omega⟩ = true
    · simp only [hy, if_true]
      have h0 : n - k = 0 := by omega
      have hz : (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose
          (blocksBefore (maskOf adj) (k - 2) - 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      simp [hz]
    · simp only [hy, if_false]
      simp


/-- The `{0, 2, 3}` class when `x = w = false`: `A_{k-3}(n-4)`. -/
lemma card023_binom_nw {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) (m : ℕ → Bool)
    (hx : m (k - 3) = false) (hw : m (k - 4) = false) :
    (classSet m k n {0, 2, 3}).card =
      (n - k + blocksBefore m (k - 2) - 2).choose (blocksBefore m (k - 2) - 1) := by
  have hb' : blocksBefore m (k - 2) = blocksBefore m (k - 3) + 1 := by
    have h := blocksBefore_succ m (j := k - 3) (by omega)
    rw [show k - 3 + 1 = k - 2 by omega, show k - 3 - 1 = k - 4 by omega,
      if_pos hw] at h
    omega
  rw [class1011_card hn hk hkn (m := m)]
  rw [if_neg (by simp [hx]), if_neg (by simp [hw]),
    A_eq_choose m (k - 3) n (n - 4) (Nat.sub_le n 4)]
  by_cases hmm : 1 ≤ n - k
  · rw [if_pos (show k - 3 ≤ n - 4 by omega)]
    congr 1 <;> omega
  · rw [if_neg (by omega : ¬ k - 3 ≤ n - 4)]
    have h0 : n - k = 0 := by omega
    rw [h0]
    have hb1 : 1 ≤ blocksBefore m (k - 3) := blocksBefore_pos (by omega)
    have hb2 : 2 ≤ blocksBefore m (k - 2) := by omega
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

open Classical in
/-- Case `x = w = false`, `b ≥ 2`: the tail sum in binomial form. -/
lemma sum_eq_x_false_w_false {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hx : adj ⟨k - 3, by omega⟩ = false) (hw : adj ⟨k - 4, by omega⟩ = false)
    (hb : 2 ≤ blocksBefore (maskOf adj) (k - 2)) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeff hn pat idx) =
      (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose (blocksBefore (maskOf adj) (k - 2) - 2) *
          patCoeff pat {0, 1, 2, 3} +
        (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose (blocksBefore (maskOf adj) (k - 2) - 1) *
          patCoeff pat {1, 2, 3} +
        (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose (blocksBefore (maskOf adj) (k - 2) - 1) *
          patCoeff pat {0, 2, 3} +
        (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose (blocksBefore (maskOf adj) (k - 2) - 1) *
          (patCoeff pat {0, 1, 2} * (if adj ⟨k - 2, by omega⟩ = true then 1 else 0)) +
        (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose (blocksBefore (maskOf adj) (k - 2)) *
          patCoeff pat {2, 3} +
        (n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose (blocksBefore (maskOf adj) (k - 2)) *
          (patCoeff pat {1, 2} * (if adj ⟨k - 2, by omega⟩ = true then 1 else 0)) := by
  classical
  rw [tail_sum_formula hn hk hkn pat adj]
  have hmk3 : maskOf adj (k - 3) = false := by
    rw [maskOf_apply adj (show k - 3 < k - 1 by omega)]; exact hx
  have hmk4 : maskOf adj (k - 4) = false := by
    rw [maskOf_apply adj (show k - 4 < k - 1 by omega)]; exact hw
  rw [if_neg (by simp [hx]), if_neg (by simp [hw])]
  rw [card1111_binom'' hn hk hkn (maskOf adj) hmk4 hb,
    card123_binom hn hk hkn (maskOf adj) hmk3 hmk4,
    card023_binom_nw hn hk hkn (maskOf adj) hmk3 hmk4,
    card012_binom_nw hn hk hkn (maskOf adj) hmk3 hmk4,
    card23_binom hn hk hkn (maskOf adj) hmk3,
    card12_binom hn hk hkn (maskOf adj) hmk3]
  by_cases hy : adj ⟨k - 2, by omega⟩ = true
  · simp only [hy, if_true]
    simp
    ring
  · simp only [hy, if_false]
    simp
    ring


/-! ### Main theorems -/

/-- If the last four letters are required to be adjacent, the pattern is
never homomesic: here `x = w = y = true`, so the sum is
`c11 * C(mm+b-1, b-1) + [mm ≥ 1] * u3 * C(mm+b-2, b-1)` with `|u3| < |c11|` and
`C(mm+b-2, b-1) ≤ C(mm+b-1, b-1)`, hence nonzero. -/
theorem endBlock4_single_not_homomesic {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) (hadj : ∀ i : Fin (k - 1), k ≤ i.1 + 4 → adj i = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  classical
  intro hhom
  have hn4 : 4 ≤ n := by omega
  have hx : adj ⟨k - 3, by omega⟩ = true := hadj _ (show k ≤ (k - 3) + 4 by omega)
  have hw : adj ⟨k - 4, by omega⟩ = true := hadj _ (show k ≤ (k - 4) + 4 by omega)
  have hy : adj ⟨k - 2, by omega⟩ = true := hadj _ (show k ≤ (k - 2) + 4 by omega)
  have hsum := sum_eq_xw_true hn4 hk hn pat adj hx hw
  have hz := sum_tailCoeff_eq_zero_of_homomesic hn4 pat adj hhom
  rw [hsum] at hz
  simp only [hy, if_true] at hz
  set b := blocksBefore (maskOf adj) (k - 2) with hbdef
  set mm := n - k with hmmdef
  have hb1 : 1 ≤ b := blocksBefore_pos (by omega)
  have hfull : |patCoeff pat {0, 1, 2, 3}| = 1 / (k.factorial : ℚ) :=
    abs_patCoeff_full hk pat
  have hlt : |patCoeff pat {0, 1, 2}| < 1 / (k.factorial : ℚ) :=
    abs_patCoeff_012_lt hk pat
  have hc11 : patCoeff pat {0, 1, 2, 3} ≠ 0 := by
    intro h0
    rw [h0] at hfull
    simp only [abs_zero] at hfull
    have hpos : (0 : ℚ) < 1 / (k.factorial : ℚ) := by
      apply div_pos one_pos
      exact_mod_cast Nat.factorial_pos k
    linarith
  have hchoose_le : (mm + b - 2).choose (b - 1) ≤ (mm + b - 1).choose (b - 1) :=
    Nat.choose_le_choose _ (by omega)
  have hCpos : (0 : ℚ) < ((mm + b - 1).choose (b - 1) : ℚ) := by
    have hpos : 0 < (mm + b - 1).choose (b - 1) := by
      apply Nat.choose_pos
      omega
    exact_mod_cast hpos
  have hmain : ((mm + b - 1).choose (b - 1) : ℚ) * patCoeff pat {0, 1, 2, 3} ≠
      -(((mm + b - 2).choose (b - 1) : ℚ)) * patCoeff pat {0, 1, 2} := by
    intro heq
    have habs : ((mm + b - 2).choose (b - 1) : ℚ) * |patCoeff pat {0, 1, 2}| <
        ((mm + b - 1).choose (b - 1) : ℚ) * |patCoeff pat {0, 1, 2, 3}| := by
      have h1 : ((mm + b - 2).choose (b - 1) : ℚ) ≤ ((mm + b - 1).choose (b - 1) : ℚ) := by
        exact_mod_cast hchoose_le
      have h2 : ((mm + b - 2).choose (b - 1) : ℚ) * |patCoeff pat {0, 1, 2}| ≤
          ((mm + b - 1).choose (b - 1) : ℚ) * |patCoeff pat {0, 1, 2}| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have h3 : ((mm + b - 1).choose (b - 1) : ℚ) * |patCoeff pat {0, 1, 2}| <
          ((mm + b - 1).choose (b - 1) : ℚ) * |patCoeff pat {0, 1, 2, 3}| := by
        apply mul_lt_mul_of_pos_left _ hCpos
        rw [hfull]
        exact hlt
      exact lt_of_le_of_lt h2 h3
    have hcontra : ((mm + b - 1).choose (b - 1) : ℚ) * |patCoeff pat {0, 1, 2, 3}| ≤
        ((mm + b - 2).choose (b - 1) : ℚ) * |patCoeff pat {0, 1, 2}| := by
      have hthis := congrArg abs heq
      rw [abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (show (0:ℚ) ≤ ((mm + b - 2).choose (b - 1) : ℚ) by exact_mod_cast Nat.zero_le _),
        abs_of_nonneg (show (0:ℚ) ≤ ((mm + b - 1).choose (b - 1) : ℚ) by exact_mod_cast Nat.zero_le _)] at hthis
      linarith [hthis.le]
    linarith
  by_cases hmm : 1 ≤ mm
  · rw [if_pos hmm] at hz
    apply hmain
    linarith [hz]
  · rw [if_neg hmm] at hz
    simp only [mul_zero, add_zero] at hz
    have hC : ((mm + b - 1).choose (b - 1) : ℚ) ≠ 0 := ne_of_gt hCpos
    exact hc11 ((mul_eq_zero.mp hz).resolve_left hC)


/-- No consecutive pattern of length `k ≥ 4` is homomesic, for any `n ≥ k`:
apply `endBlock4_single_not_homomesic` with `adj ≡ true`. -/
theorem consecutive_single_not_homomesic {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occConsecutive pat σ : ℤ)) := by
  have h := endBlock4_single_not_homomesic hk hn pat (fun _ => true) (fun _ _ => rfl)
  exact h


/-! ### Zero counting: at most two exceptional `n` -/

/-- If a rational function `S n` vanishes at three distinct `n ≥ k` and takes the
form `g (n - k) * (c0 + c1 * (n - k) + c2 * (n - k)^2)` with `g ≠ 0` at those
points, then the quadratic has three roots; exported as the contradiction
extracted from `quad_at_most_two`. -/
lemma at_most_two_of_quad_form {k : ℕ} {c0 c1 c2 : ℚ} (hc2 : c2 ≠ 0)
    {S : ℕ → ℚ} {g : ℕ → ℚ}
    (hform : ∀ n : ℕ, k ≤ n → S n = g n * (c0 + c1 * (n - k : ℚ) + c2 * (n - k : ℚ) ^ 2))
    (hg : ∀ n : ℕ, k ≤ n → g n ≠ 0) :
    ∀ n₁ n₂ n₃ : ℕ, k ≤ n₁ → k ≤ n₂ → k ≤ n₃ → n₁ ≠ n₂ → n₂ ≠ n₃ → n₁ ≠ n₃ →
      ¬ (S n₁ = 0 ∧ S n₂ = 0 ∧ S n₃ = 0) := by
  intro n₁ n₂ n₃ h1 h2 h3 hd he hf hcon
  obtain ⟨hS1, hS2, hS3⟩ := hcon
  rw [hform n₁ h1] at hS1
  rw [hform n₂ h2] at hS2
  rw [hform n₃ h3] at hS3
  have e1 : c0 + c1 * (n₁ - k : ℚ) + c2 * (n₁ - k : ℚ) ^ 2 = 0 :=
    (mul_eq_zero.mp hS1).resolve_left (hg n₁ h1)
  have e2 : c0 + c1 * (n₂ - k : ℚ) + c2 * (n₂ - k : ℚ) ^ 2 = 0 :=
    (mul_eq_zero.mp hS2).resolve_left (hg n₂ h2)
  have e3 : c0 + c1 * (n₃ - k : ℚ) + c2 * (n₃ - k : ℚ) ^ 2 = 0 :=
    (mul_eq_zero.mp hS3).resolve_left (hg n₃ h3)
  have hd' : (n₁ - k : ℚ) ≠ (n₂ - k : ℚ) := by
    intro hcontra
    apply hd
    have h1' : (n₁ : ℚ) = (n₂ : ℚ) := by linarith [hcontra, (show (k : ℚ) ≤ n₁ by exact_mod_cast h1),
      (show (k : ℚ) ≤ n₂ by exact_mod_cast h2)]
    exact_mod_cast h1'
  have he' : (n₂ - k : ℚ) ≠ (n₃ - k : ℚ) := by
    intro hcontra
    apply he
    have h1' : (n₂ : ℚ) = (n₃ : ℚ) := by linarith [hcontra, (show (k : ℚ) ≤ n₂ by exact_mod_cast h2),
      (show (k : ℚ) ≤ n₃ by exact_mod_cast h3)]
    exact_mod_cast h1'
  have hf' : (n₁ - k : ℚ) ≠ (n₃ - k : ℚ) := by
    intro hcontra
    apply hf
    have h1' : (n₁ : ℚ) = (n₃ : ℚ) := by linarith [hcontra, (show (k : ℚ) ≤ n₁ by exact_mod_cast h1),
      (show (k : ℚ) ≤ n₃ by exact_mod_cast h3)]
    exact_mod_cast h1'
  exact quad_at_most_two hc2 e1 e2 e3 hd' he' hf'

open Classical in
/-- From "no three distinct zeros" to an exceptional finset of card `≤ 2`:
take `E` to be the (at most two) zeros found by contradiction, packaged via
`Finset.exists_...`.  Concretely: if the zero set had three distinct elements
we get a contradiction; hence the zero set, intersected with `[k, k + N]` for
large `N`... instead we use the following: the set of zeros is a subset of
`{k, k+1}` union the explicit root bound.  This lemma justifies the pattern
used below: given the at-most-two property for `S`, produce `E`. -/
lemma exists_exc_finset_of_at_most_two {k : ℕ} {S : ℕ → ℚ}
    (h3 : ∀ n₁ n₂ n₃ : ℕ, k ≤ n₁ → k ≤ n₂ → k ≤ n₃ → n₁ ≠ n₂ → n₂ ≠ n₃ → n₁ ≠ n₃ →
      ¬ (S n₁ = 0 ∧ S n₂ = 0 ∧ S n₃ = 0)) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∀ n : ℕ, k ≤ n → n ∉ E → S n ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  -- hcon : ∀ E, E.card ≤ 2 → ∃ n, k ≤ n ∧ n ∉ E ∧ S n = 0
  obtain ⟨n₁, hn₁, -, hS1⟩ := hcon ∅ (by simp)
  obtain ⟨n₂, hn₂, hn₂E, hS2⟩ := hcon {n₁} (by simp)
  obtain ⟨n₃, hn₃, hn₃E, hS3⟩ := hcon {n₁, n₂} (Finset.card_insert_le _ _)
  have hd : n₁ ≠ n₂ := by
    intro h; subst h
    exact hn₂E (Finset.mem_singleton_self _)
  have he : n₂ ≠ n₃ := by
    intro h; subst h
    exact hn₃E (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
  have hf : n₁ ≠ n₃ := by
    intro h; subst h
    exact hn₃E (Finset.mem_insert_self _ _)
  exact h3 n₁ n₂ n₃ hn₁ hn₂ hn₃ hd he hf ⟨hS1, hS2, hS3⟩


/-- The three binomials in the `x = false` cases, as polynomial multiples of
`C(mm + b - 2, b - 2)` (all identities in `ℚ`, `b ≥ 2`): Pascal for the first,
and `choose_mul_pred` twice for the others. -/
lemma choose_three_form (mm b : ℕ) (hb : 2 ≤ b) :
    ((mm + b - 1).choose (b - 1) : ℚ) =
        ((mm + b - 2).choose (b - 2) : ℚ) * (1 + (mm : ℚ) / ((b : ℚ) - 1)) ∧
    ((mm + b - 2).choose (b - 1) : ℚ) =
        ((mm + b - 2).choose (b - 2) : ℚ) * ((mm : ℚ) / ((b : ℚ) - 1)) ∧
    ((mm + b - 2).choose b : ℚ) =
        ((mm + b - 2).choose (b - 2) : ℚ) *
          ((mm : ℚ) * ((mm : ℚ) - 1) / ((b : ℚ) * ((b : ℚ) - 1))) := by
  obtain ⟨t, rfl⟩ : ∃ t, b = t + 2 := ⟨b - 2, by omega⟩
  have ht1 : ((t : ℚ) + 1) ≠ 0 := by positivity
  have ht1' : (1 : ℚ) + (t : ℚ) ≠ 0 := by positivity
  have ht2 : ((t : ℚ) + 2) ≠ 0 := by positivity
  have harg1 : mm + (t + 2) - 1 = mm + t + 1 := by omega
  have harg2 : mm + (t + 2) - 2 = mm + t := by omega
  have harg3 : t + 2 - 1 = t + 1 := by omega
  have harg4 : t + 2 - 2 = t := by omega
  have e1 : ((t : ℚ) + 1) * ((mm + t).choose (t + 1) : ℚ) =
      (mm : ℚ) * ((mm + t).choose t : ℚ) := by
    have h := choose_succ_mul mm t
    have hcast : (((t + 1) * (mm + t).choose (t + 1) : ℕ) : ℚ) =
        ((mm * (mm + t).choose t : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hcast
    linarith [hcast]
  have e2 : ((t : ℚ) + 2) * ((mm + t).choose (t + 2) : ℚ) =
      ((mm : ℚ) - 1) * ((mm + t).choose (t + 1) : ℚ) := by
    by_cases hm : mm = 0
    · subst hm
      simp [Nat.choose_eq_zero_of_lt]
    · have h := choose_mul_pred (N := mm + t) (b := t + 2) (by omega)
      have hcast : (((t + 2) * (mm + t).choose (t + 2) : ℕ) : ℚ) =
          (((mm + t + 1 - (t + 2)) * (mm + t).choose (t + 2 - 1) : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hcast
      have hcast2 : ((mm + t - (t + 1) : ℕ) : ℚ) = (mm : ℚ) - 1 := by
        rw [show mm + t - (t + 1) = mm - 1 by omega,
          Nat.cast_sub (by omega : 1 ≤ mm)]
        simp
      rw [hcast2] at hcast
      linarith [hcast]
  have hN : (mm + (t + 2) - 2).choose (t + 2 - 2) = (mm + t).choose t := by
    rw [harg2, harg4]
  refine ⟨?_, ?_, ?_⟩
  · rw [harg1, harg2, harg3, harg4, Nat.choose_succ_succ']
    have h3 : ((mm + t).choose (t + 1) : ℚ) =
        ((mm + t).choose t : ℚ) * ((mm : ℚ) / ((t : ℚ) + 1)) := by
      field_simp
      have := e1
      linarith [this]
    have hcast : (((mm + t).choose t + (mm + t).choose (t + 1) : ℕ) : ℚ) =
        ((mm + t).choose t : ℚ) + ((mm + t).choose (t + 1) : ℚ) := by push_cast; ring
    rw [hcast, h3]
    have hcast3 : (((t + 2 : ℕ) : ℚ) - 1) = (t : ℚ) + 1 := by push_cast; ring
    rw [hcast3]
    field_simp [ht1]
  · rw [harg2, harg3, harg4]
    have h3 : ((mm + t).choose (t + 1) : ℚ) =
        ((mm + t).choose t : ℚ) * ((mm : ℚ) / ((t : ℚ) + 1)) := by
      field_simp
      have := e1
      linarith [this]
    rw [h3]
    have hcast3 : (((t + 2 : ℕ) : ℚ) - 1) = (t : ℚ) + 1 := by push_cast; ring
    rw [hcast3]
  · rw [harg2, harg4]
    have h3 : ((mm + t).choose (t + 1) : ℚ) =
        ((mm + t).choose t : ℚ) * ((mm : ℚ) / ((t : ℚ) + 1)) := by
      field_simp
      have := e1
      linarith [this]
    have h4 : ((mm + t).choose (t + 2) : ℚ) =
        ((mm + t).choose (t + 1) : ℚ) * (((mm : ℚ) - 1) / ((t : ℚ) + 2)) := by
      field_simp
      have := e2
      linarith [this]
    rw [h4, h3]
    have hcast3 : (((t + 2 : ℕ) : ℚ) - 1) = (t : ℚ) + 1 := by push_cast; ring
    have hcast4 : (((t + 2 : ℕ) : ℚ)) = (t : ℚ) + 2 := by push_cast; ring
    rw [hcast3, hcast4]
    field_simp [ht1, ht2]


/-! ### Quadratic forms for the tail sum -/

/-- For `b ≥ 2`, any combination `A * C(mm+b-1, b-1) + B * C(mm+b-2, b-1) +
C * C(mm+b-2, b)` equals `C(mm+b-2, b-2)` times a quadratic in `mm` with
constant term `A`. -/
lemma quad_form_aux (mm b : ℕ) (hb : 2 ≤ b) (A B C : ℚ) :
    ((mm + b - 1).choose (b - 1) : ℚ) * A + ((mm + b - 2).choose (b - 1) : ℚ) * B +
        ((mm + b - 2).choose b : ℚ) * C =
      ((mm + b - 2).choose (b - 2) : ℚ) *
        (A + (A / ((b : ℚ) - 1) + B / ((b : ℚ) - 1)) * (mm : ℚ) +
          (C / ((b : ℚ) * ((b : ℚ) - 1))) * (mm : ℚ) * ((mm : ℚ) - 1)) := by
  obtain ⟨h1, h2, h3⟩ := choose_three_form mm b hb
  rw [h1, h2, h3]
  field_simp
  ring


/-- “No three zeros” for a quadratic form `g * (c0 + c1 * mm + c2 * mm^2)` with
`c0 ≠ 0`, allowing `c2 = 0` (then it is affine and also has at most one zero
unless identically zero, which `c0 ≠ 0` excludes). -/
lemma no_three_zeros_of_quad {k : ℕ} {c0 c1 c2 : ℚ} (hc0 : c0 ≠ 0)
    {S g : ℕ → ℚ}
    (hform : ∀ n : ℕ, k ≤ n → S n = g n * (c0 + c1 * (n - k : ℚ) + c2 * (n - k : ℚ) ^ 2))
    (hg : ∀ n : ℕ, k ≤ n → g n ≠ 0) :
    ∀ n₁ n₂ n₃ : ℕ, k ≤ n₁ → k ≤ n₂ → k ≤ n₃ → n₁ ≠ n₂ → n₂ ≠ n₃ → n₁ ≠ n₃ →
      ¬ (S n₁ = 0 ∧ S n₂ = 0 ∧ S n₃ = 0) := by
  intro n₁ n₂ n₃ h1 h2 h3 hd he hf hcon
  obtain ⟨hS1, hS2, hS3⟩ := hcon
  rw [hform n₁ h1] at hS1
  rw [hform n₂ h2] at hS2
  rw [hform n₃ h3] at hS3
  have e1 : c0 + c1 * (n₁ - k : ℚ) + c2 * (n₁ - k : ℚ) ^ 2 = 0 :=
    (mul_eq_zero.mp hS1).resolve_left (hg n₁ h1)
  have e2 : c0 + c1 * (n₂ - k : ℚ) + c2 * (n₂ - k : ℚ) ^ 2 = 0 :=
    (mul_eq_zero.mp hS2).resolve_left (hg n₂ h2)
  have e3 : c0 + c1 * (n₃ - k : ℚ) + c2 * (n₃ - k : ℚ) ^ 2 = 0 :=
    (mul_eq_zero.mp hS3).resolve_left (hg n₃ h3)
  have hd' : (n₁ - k : ℚ) ≠ (n₂ - k : ℚ) := by
    intro hcontra
    apply hd
    have h1' : (n₁ : ℚ) = (n₂ : ℚ) := by
      have hk1 : (k : ℚ) ≤ n₁ := by exact_mod_cast h1
      have hk2 : (k : ℚ) ≤ n₂ := by exact_mod_cast h2
      linarith [hcontra, hk1, hk2]
    exact_mod_cast h1'
  have he' : (n₂ - k : ℚ) ≠ (n₃ - k : ℚ) := by
    intro hcontra
    apply he
    have h1' : (n₂ : ℚ) = (n₃ : ℚ) := by
      have hk2 : (k : ℚ) ≤ n₂ := by exact_mod_cast h2
      have hk3 : (k : ℚ) ≤ n₃ := by exact_mod_cast h3
      linarith [hcontra, hk2, hk3]
    exact_mod_cast h1'
  have hf' : (n₁ - k : ℚ) ≠ (n₃ - k : ℚ) := by
    intro hcontra
    apply hf
    have h1' : (n₁ : ℚ) = (n₃ : ℚ) := by
      have hk1 : (k : ℚ) ≤ n₁ := by exact_mod_cast h1
      have hk3 : (k : ℚ) ≤ n₃ := by exact_mod_cast h3
      linarith [hcontra, hk1, hk3]
    exact_mod_cast h1'
  by_cases hc2 : c2 = 0
  · subst hc2
    simp only [zero_mul, add_zero] at e1 e2
    obtain ⟨-, hc0'⟩ := lin_at_most_one e1 e2 hd'
    exact hc0 hc0'
  · exact quad_at_most_two hc2 e1 e2 e3 hd' he' hf'


open Classical in
/-- Case `x = false`, `w = true`, `b = 1` (so `y = false` must hold, excluded
mask otherwise): the tail sum is `c11 + [mm ≥ 1] * (c10 + (mm - 1) * c00)`. -/
lemma sum_eq_x_false_w_true_b1 {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hx : adj ⟨k - 3, by omega⟩ = false) (hw : adj ⟨k - 4, by omega⟩ = true)
    (hy : adj ⟨k - 2, by omega⟩ = false)
    (hb : blocksBefore (maskOf adj) (k - 2) = 1) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeff hn pat idx) =
      patCoeff pat {0, 1, 2, 3} +
        (if 1 ≤ n - k then patCoeff pat {0, 2, 3} +
            ((n - k : ℚ) - 1) * patCoeff pat {2, 3} else 0) := by
  classical
  rw [tail_sum_formula hn hk hkn pat adj]
  have hmk3 : maskOf adj (k - 3) = false := by
    rw [maskOf_apply adj (show k - 3 < k - 1 by omega)]; exact hx
  have hmk4 : maskOf adj (k - 4) = true := by
    rw [maskOf_apply adj (show k - 4 < k - 1 by omega)]; exact hw
  have hb' : blocksBefore (maskOf adj) (k - 3) = 1 := by
    have h := blocksBefore_succ (maskOf adj) (j := k - 3) (by omega)
    rw [show k - 3 + 1 = k - 2 by omega, show k - 3 - 1 = k - 4 by omega,
      if_neg (by simp [hmk4])] at h
    omega
  rw [if_neg (by simp [hx]), if_pos hw]
  simp only [hy, if_false]
  have h1111 : (classSet (maskOf adj) k n {0, 1, 2, 3}).card = 1 := by
    rw [card1111_binom' hn hk hkn (maskOf adj) hmk4, hb]
    simp
  have h023 : (classSet (maskOf adj) k n {0, 2, 3}).card =
      if 1 ≤ n - k then 1 else 0 := by
    rw [class1011_card hn hk hkn (m := maskOf adj), if_neg (by simp [hmk3]), if_pos hmk4,
      E_eq_choose (maskOf adj) (k - 3) n (n - 4) (Nat.sub_le n 4)]
    by_cases hmm : 1 ≤ n - k
    · rw [if_pos hmm, if_pos (show 1 ≤ k - 3 ∧ k - 3 ≤ n - 4 by omega), hb']
      simp
    · rw [if_neg hmm, if_neg (by omega : ¬ (1 ≤ k - 3 ∧ k - 3 ≤ n - 4))]
  have h23 : (classSet (maskOf adj) k n {2, 3}).card =
      if 1 ≤ n - k then n - k - 1 else 0 := by
    rw [class0011_card hn hk hkn (m := maskOf adj), if_neg (by simp [hmk3]),
      A_eq_choose (maskOf adj) (k - 2) n (n - 4) (Nat.sub_le n 4)]
    by_cases hmm : 2 ≤ n - k
    · rw [if_pos (show 1 ≤ n - k by omega), if_pos (show k - 2 ≤ n - 4 by omega), hb]
      rw [Nat.choose_one_right]
      omega
    · rw [if_neg (by omega : ¬ k - 2 ≤ n - 4)]
      by_cases hmm1 : 1 ≤ n - k
      · rw [if_pos hmm1]
        have h0 : n - k = 1 := by omega
        rw [h0]
      · rw [if_neg hmm1]
  rw [h1111, h023, h23]
  by_cases hmm : 1 ≤ n - k
  · rw [if_pos hmm, if_pos hmm, if_pos hmm]
    have hcast : ((n - k - 1 : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n)]
      push_cast
      ring
    rw [hcast]
    simp
    ring
  · rw [if_neg hmm, if_neg hmm, if_neg hmm]
    simp


open Classical in
/-- Packaging: a tail sum of quadratic form with nonzero constant term is
homomesic only for `n` in some finset of card `≤ 2`. -/
lemma exc_finset_of_quad_form {k : ℕ} (hk : 4 ≤ k) {pat : Equiv.Perm (Fin k)} {adj : Fin (k - 1) → Bool}
    {c0 c1 c2 : ℚ} (hc0 : c0 ≠ 0) {g : ℕ → ℚ}
    (hform : ∀ n : ℕ, k ≤ n →
      (if h : 4 ≤ n then
        (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
          tailCoeff h pat idx) else 0) =
        g n * (c0 + c1 * (n - k : ℚ) + c2 * (n - k : ℚ) ^ 2))
    (hg : ∀ n : ℕ, k ≤ n → g n ≠ 0) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∀ n : ℕ, k ≤ n → n ∉ E →
      ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  classical
  obtain ⟨E, hEcard, hE⟩ := exists_exc_finset_of_at_most_two
    (S := fun n => if h : 4 ≤ n then
      (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeff h pat idx) else 0)
    (by
      intro n₁ n₂ n₃ h1 h2 h3 hd he hf hcon
      exact no_three_zeros_of_quad (k := k) (c0 := c0) (c1 := c1) (c2 := c2) hc0
        (S := fun n => if h : 4 ≤ n then
          (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
            tailCoeff h pat idx) else 0)
        (g := g) hform hg n₁ n₂ n₃ h1 h2 h3 hd he hf hcon)
  refine ⟨E, hEcard, ?_⟩
  intro n hn hnE hhom
  have hn4 : 4 ≤ n := by omega
  have hzero := sum_tailCoeff_eq_zero_of_homomesic hn4 pat adj hhom
  apply hE n hn hnE
  rw [dif_pos hn4]
  exact hzero


/-- The full-pattern coefficient is nonzero. -/
lemma patCoeff_full_ne_zero {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) :
    patCoeff pat {0, 1, 2, 3} ≠ 0 := by
  intro h0
  have hfull := abs_patCoeff_full hk pat
  rw [h0] at hfull
  simp only [abs_zero] at hfull
  have hpos : (0 : ℚ) < 1 / (k.factorial : ℚ) := by
    apply div_pos one_pos
    exact_mod_cast Nat.factorial_pos k
  linarith

/-- `c11 + c10 ≠ 0` since `|c10| < |c11|`. -/
lemma patCoeff_full_add_023_ne_zero {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) :
    patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3} ≠ 0 := by
  intro h0
  have hfull := abs_patCoeff_full hk pat
  have hlt := abs_patCoeff_023_lt hk pat
  have heq : patCoeff pat {0, 2, 3} = -patCoeff pat {0, 1, 2, 3} := by linarith [h0]
  rw [heq] at hlt
  simp only [abs_neg] at hlt
  rw [hfull] at hlt
  exact lt_irrefl _ hlt


open Classical in
/-- For every mask except `1…101`, a pattern of length `k ≥ 4` is homomesic
for at most two `n ≥ k`. -/
theorem vincular_single_homomesic_at_most_two {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧ adj ⟨k - 3, by omega⟩ = false ∧
      adj ⟨k - 2, by omega⟩ = true)) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∀ n : ℕ, k ≤ n → n ∉ E →
      ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  classical
  have hc11 : patCoeff pat {0, 1, 2, 3} ≠ 0 := patCoeff_full_ne_zero hk pat
  set m := maskOf adj with hmdef
  set b := blocksBefore m (k - 2) with hbdef
  by_cases hx : adj ⟨k - 3, by omega⟩ = true
  · by_cases hw : adj ⟨k - 4, by omega⟩ = true
    · -- x = w = true
      by_cases hb1 : b = 1
      · -- b = 1: E empty
        refine ⟨∅, by simp, ?_⟩
        intro n hn _ hhom
        have hn4 : 4 ≤ n := by omega
        have hz := sum_tailCoeff_eq_zero_of_homomesic hn4 pat adj hhom
        rw [sum_eq_xw_true hn4 hk hn pat adj hx hw] at hz
        have hfull := abs_patCoeff_full hk pat
        have hlt := abs_patCoeff_012_lt hk pat
        have hb' : blocksBefore (maskOf adj) (k - 2) = 1 := hb1
        rw [hb'] at hz
        by_cases hy : adj ⟨k - 2, by omega⟩ = true
        · rw [if_pos hy] at hz
          by_cases hmm : 1 ≤ n - k
          · rw [if_pos hmm] at hz
            have hch1 : ((n - k + 1 - 1).choose (1 - 1) : ℚ) = 1 := by simp
            have hch2 : ((n - k + 1 - 2).choose (1 - 1) : ℚ) = 1 := by simp
            rw [hch1, hch2] at hz
            simp only [one_mul] at hz
            have habs : |patCoeff pat {0, 1, 2}| < |patCoeff pat {0, 1, 2, 3}| := by
              rw [hfull]; exact hlt
            have hne : patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 1, 2} ≠ 0 := by
              intro h0
              have heq : patCoeff pat {0, 1, 2} = -patCoeff pat {0, 1, 2, 3} := by linarith [h0]
              rw [heq, abs_neg] at habs
              exact lt_irrefl _ habs
            exact hne hz
          · rw [if_neg hmm] at hz
            simp only [mul_zero, add_zero] at hz
            have hch1 : ((n - k + 1 - 1).choose (1 - 1) : ℚ) = 1 := by simp
            rw [hch1] at hz
            simp only [one_mul] at hz
            exact hc11 hz
        · rw [if_neg hy] at hz
          simp only [add_zero] at hz
          have hch1 : ((n - k + 1 - 1).choose (1 - 1) : ℚ) = 1 := by simp
          rw [hch1] at hz
          simp only [one_mul] at hz
          exact hc11 hz
      · -- b ≥ 2: affine form via exc_finset_of_quad_form with c2 = 0
        have hb2 : 2 ≤ b := by
          rw [hbdef]
          have hpos := blocksBefore_pos (m := m) (j := k - 2) (by omega)
          have hb1' : ¬ blocksBefore m (k - 2) = 1 := hb1
          omega
        have hb1q : ((b : ℚ) - 1) ≠ 0 := by
          have h2q : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb2
          linarith
        refine exc_finset_of_quad_form hk hc11
          (g := fun n => (((n - k + b - 2).choose (b - 2) : ℕ) : ℚ))
          (c1 := (patCoeff pat {0, 1, 2, 3} +
            (if adj ⟨k - 2, by omega⟩ = true then patCoeff pat {0, 1, 2} else 0)) /
              ((b : ℚ) - 1))
          (c2 := 0) ?_ ?_
        · intro n hn
          have hn4 : 4 ≤ n := by omega
          have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
            rw [Nat.cast_sub hn]
          rw [dif_pos hn4, sum_eq_xw_true hn4 hk hn pat adj hx hw, ← hmdef, ← hbdef]
          obtain ⟨h1, h2, -⟩ := choose_three_form (n - k) b hb2
          rw [h1, hcast]
          by_cases hy : adj ⟨k - 2, by omega⟩ = true
          · rw [if_pos hy, if_pos hy]
            by_cases hmm : 1 ≤ n - k
            · rw [if_pos hmm, h2, hcast]
              simp only [zero_mul, add_zero]
              field_simp [hb1q]
              ring
            · rw [if_neg hmm]
              have h0 : n - k = 0 := by omega
              have hnk : (n : ℚ) - (k : ℚ) = 0 := by rw [← hcast, h0]; simp
              rw [hnk]
              simp
          · rw [if_neg hy, if_neg hy]
            simp only [add_zero, zero_mul]
            field_simp [hb1q]
        · intro n hn
          have hpos : 0 < (n - k + b - 2).choose (b - 2) := by
            apply Nat.choose_pos
            omega
          exact_mod_cast ne_of_gt hpos
    · -- x = true, w = false: affine form with b' = blocksBefore m (k - 3)
      have hwf : adj ⟨k - 4, by omega⟩ = false := by
        cases h : adj ⟨k - 4, by omega⟩ with
        | false => rfl
        | true => exact absurd h hw
      set b' := blocksBefore m (k - 3) with hb'def
      have hb'1 : 1 ≤ b' := blocksBefore_pos (by omega)
      have hb'q : ((b' : ℚ)) ≠ 0 := by positivity
      refine exc_finset_of_quad_form hk hc11
        (g := fun n => (((n - k + b' - 1).choose (b' - 1) : ℕ) : ℚ))
        (c1 := (patCoeff pat {1, 2, 3} +
          (if adj ⟨k - 2, by omega⟩ = true then patCoeff pat {0, 1, 2} else 0)) / (b' : ℚ))
        (c2 := 0) ?_ ?_
      · intro n hn
        have hn4 : 4 ≤ n := by omega
        have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
          rw [Nat.cast_sub hn]
        rw [dif_pos hn4, sum_eq_x_true_w_false hn4 hk hn pat adj hx hwf, ← hmdef, ← hb'def]
        have hchoose : ((b' : ℚ)) * ((n - k + b' - 1).choose b' : ℚ) =
            ((n - k : ℕ) : ℚ) * ((n - k + b' - 1).choose (b' - 1) : ℚ) := by
          have h := choose_succ_mul (n - k) (b' - 1)
          have e2 : (b' - 1) + 1 = b' := Nat.sub_add_cancel hb'1
          rw [e2] at h
          have e1 : n - k + (b' - 1) = n - k + b' - 1 := by
            rw [show n - k + (b' - 1) = n - k + b' - 1 from by omega]
          rw [e1] at h
          have hcast2 := congrArg (fun x : ℕ => (x : ℚ)) h
          push_cast at hcast2
          exact hcast2
        by_cases hy : adj ⟨k - 2, by omega⟩ = true
        · rw [if_pos hy, if_pos hy]
          have hdiv : ((n - k + b' - 1).choose b' : ℚ) =
              ((n - k + b' - 1).choose (b' - 1) : ℚ) * (((n - k : ℕ) : ℚ) / (b' : ℚ)) := by
            field_simp [hb'q]
            linarith [hchoose]
          rw [hdiv, hcast]
          simp only [zero_mul, add_zero]
          field_simp [hb'q]
          ring
        · rw [if_neg hy, if_neg hy]
          have hdiv : ((n - k + b' - 1).choose b' : ℚ) =
              ((n - k + b' - 1).choose (b' - 1) : ℚ) * (((n - k : ℕ) : ℚ) / (b' : ℚ)) := by
            field_simp [hb'q]
            linarith [hchoose]
          rw [hdiv, hcast]
          simp only [add_zero, zero_mul, mul_zero]
          field_simp [hb'q]
      · intro n hn
        have hpos : 0 < (n - k + b' - 1).choose (b' - 1) := by
          apply Nat.choose_pos
          omega
        exact_mod_cast ne_of_gt hpos
  · -- x = false
    have hxf : adj ⟨k - 3, by omega⟩ = false := by
      cases h : adj ⟨k - 3, by omega⟩ with
      | false => rfl
      | true => exact absurd h hx
    by_cases hw : adj ⟨k - 4, by omega⟩ = true
    · -- x = false, w = true
      by_cases hb1 : b = 1
      · -- b = 1: then y = false by excluded mask, affine in mm ≥ 1
        have hyf : adj ⟨k - 2, by omega⟩ = false := by
          by_contra hne
          have hyt : adj ⟨k - 2, by omega⟩ = true := by
            cases h : adj ⟨k - 2, by omega⟩ <;> simp_all
          apply hadj
          refine ⟨?_, hxf, hyt⟩
          intro i hi
          have hmi : maskOf adj i.1 = true := by
            have hfilter : ((Finset.range (k - 2 - 1)).filter fun j => maskOf adj j = false) = ∅ := by
              have hcard : ((Finset.range (k - 2 - 1)).filter fun j => maskOf adj j = false).card = 0 := by
                have hdef : blocksBefore (maskOf adj) (k - 2) =
                    1 + ((Finset.range (k - 2 - 1)).filter fun j => maskOf adj j = false).card := by
                  unfold blocksBefore
                  rw [if_neg (by omega : k - 2 ≠ 0)]
                have hb1' : blocksBefore (maskOf adj) (k - 2) = 1 := hb1
                omega
              exact Finset.card_eq_zero.mp hcard
            by_contra hcon
            have hne2 : maskOf adj i.1 = false := by
              cases h : maskOf adj i.1 <;> simp_all
            have hmem : i.1 ∈ (Finset.range (k - 2 - 1)).filter (fun j => maskOf adj j = false) := by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_range.mpr (by omega), hne2⟩
            rw [hfilter] at hmem
            exact Finset.notMem_empty _ hmem
          have hma := maskOf_apply adj i.2
          rw [hmi] at hma
          exact hma.symm
        have hc0' : patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3} ≠ 0 :=
          patCoeff_full_add_023_ne_zero hk pat
        obtain ⟨E, hEcard, hE⟩ := exists_exc_finset_of_at_most_two (k := k)
          (S := fun n => if h : 4 ≤ n then
            (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
              tailCoeff h pat idx) else 0)
          (by
            intro n₁ n₂ n₃ h1 h2 h3 hd he hf hcon
            have h4₁ : 4 ≤ n₁ := by omega
            have h4₂ : 4 ≤ n₂ := by omega
            rw [dif_pos h4₁, sum_eq_x_false_w_true_b1 h4₁ hk h1 pat adj hxf hw hyf hb1] at hcon
            obtain ⟨hS1, hS2, -⟩ := hcon
            have hmm1 : 1 ≤ n₁ - k := by
              by_contra hneg
              rw [if_neg hneg] at hS1
              simp only [add_zero] at hS1
              exact hc11 hS1
            rw [if_pos hmm1] at hS1
            rw [dif_pos h4₂, sum_eq_x_false_w_true_b1 h4₂ hk h2 pat adj hxf hw hyf hb1] at hS2
            have hmm2 : 1 ≤ n₂ - k := by
              by_contra hneg
              rw [if_neg hneg] at hS2
              simp only [add_zero] at hS2
              exact hc11 hS2
            rw [if_pos hmm2] at hS2
            have hcc : patCoeff pat {2, 3} = 0 ∧
                patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3} = 0 := by
              have hd' : ((n₁ : ℚ) - (k : ℚ)) ≠ ((n₂ : ℚ) - (k : ℚ)) := by
                intro hcontra
                apply hd
                have h1' : (n₁ : ℚ) = (n₂ : ℚ) := by linarith [hcontra]
                exact_mod_cast h1'
              have e1 : (patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3} -
                  patCoeff pat {2, 3}) + patCoeff pat {2, 3} * ((n₁ : ℚ) - (k : ℚ)) = 0 := by
                linarith [hS1]
              have e2 : (patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3} -
                  patCoeff pat {2, 3}) + patCoeff pat {2, 3} * ((n₂ : ℚ) - (k : ℚ)) = 0 := by
                linarith [hS2]
              have hdiff : patCoeff pat {2, 3} *
                  (((n₁ : ℚ) - (k : ℚ)) - ((n₂ : ℚ) - (k : ℚ))) = 0 := by linarith [e1, e2]
              have hc00 : patCoeff pat {2, 3} = 0 := by
                rcases mul_eq_zero.mp hdiff with h | h
                · exact h
                · exfalso
                  apply hd'
                  linarith [h]
              constructor
              · exact hc00
              · rw [hc00] at e1
                simpa using e1
            exact hc0' hcc.2)
        refine ⟨E, hEcard, ?_⟩
        intro n hn hnE hhom
        have hn4 : 4 ≤ n := by omega
        have hzero := sum_tailCoeff_eq_zero_of_homomesic hn4 pat adj hhom
        apply hE n hn hnE
        rw [dif_pos hn4]
        exact hzero
      · -- x = false, w = true, b ≥ 2: quadratic form
        have hb2 : 2 ≤ b := by
          rw [hbdef]
          have hpos := blocksBefore_pos (m := m) (j := k - 2) (by omega)
          have hb1' : ¬ blocksBefore m (k - 2) = 1 := hb1
          omega
        have hb1q : ((b : ℚ) - 1) ≠ 0 := by
          have h2q : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb2
          linarith
        have hbq : ((b : ℚ)) ≠ 0 := by positivity
        refine exc_finset_of_quad_form hk hc11
          (g := fun n => (((n - k + b - 2).choose (b - 2) : ℕ) : ℚ))
          (c1 := (patCoeff pat {0, 1, 2, 3} +
              (patCoeff pat {0, 2, 3} +
                (if adj ⟨k - 2, by omega⟩ = true then patCoeff pat {0, 1, 2} else 0))) /
                ((b : ℚ) - 1) -
              (patCoeff pat {2, 3} +
                (if adj ⟨k - 2, by omega⟩ = true then patCoeff pat {1, 2} else 0)) /
                ((b : ℚ) * ((b : ℚ) - 1)))
          (c2 := (patCoeff pat {2, 3} +
            (if adj ⟨k - 2, by omega⟩ = true then patCoeff pat {1, 2} else 0)) /
              ((b : ℚ) * ((b : ℚ) - 1))) ?_ ?_
        · intro n hn
          have hn4 : 4 ≤ n := by omega
          have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
            rw [Nat.cast_sub hn]
          have hb2' : 2 ≤ blocksBefore (maskOf adj) (k - 2) := hb2
          rw [dif_pos hn4, sum_eq_x_false_w_true hn4 hk hn pat adj hxf hw hb2', ← hmdef, ← hbdef]
          obtain ⟨h1, h2, h3⟩ := choose_three_form (n - k) b hb2
          rw [h1, h2, h3, hcast]
          by_cases hy : adj ⟨k - 2, by omega⟩ = true
          · rw [if_pos hy, if_pos hy, if_pos hy]
            by_cases hmm : 1 ≤ n - k
            · rw [if_pos hmm]
              field_simp [hb1q, hbq]
              ring_nf
            · rw [if_neg hmm]
              have h0 : n - k = 0 := by omega
              have hnk : (n : ℚ) - (k : ℚ) = 0 := by rw [← hcast, h0]; simp
              rw [hnk]
              simp [h0]
          · rw [if_neg hy, if_neg hy, if_neg hy]
            by_cases hmm : 1 ≤ n - k
            · rw [if_pos hmm]
              simp only [hy, if_false, mul_zero, add_zero]
              field_simp [hb1q, hbq]
              ring_nf
            · rw [if_neg hmm]
              have h0 : n - k = 0 := by omega
              have hnk : (n : ℚ) - (k : ℚ) = 0 := by rw [← hcast, h0]; simp
              rw [hnk]
              simp [h0]
        · intro n hn
          have hpos : 0 < (n - k + b - 2).choose (b - 2) := by
            apply Nat.choose_pos
            omega
          exact_mod_cast ne_of_gt hpos
    · -- x = false, w = false: b ≥ 2 automatically, quadratic form
      have hwf : adj ⟨k - 4, by omega⟩ = false := by
        cases h : adj ⟨k - 4, by omega⟩ with
        | false => rfl
        | true => exact absurd h hw
      have hb2 : 2 ≤ b := by
        rw [hbdef, hmdef]
        have h := blocksBefore_succ (maskOf adj) (j := k - 3) (by omega)
        rw [show k - 3 + 1 = k - 2 by omega, show k - 3 - 1 = k - 4 by omega] at h
        have hmk4 : maskOf adj (k - 4) = false := by
          rw [maskOf_apply adj (show k - 4 < k - 1 by omega)]; exact hwf
        rw [if_pos hmk4] at h
        have hpos := blocksBefore_pos (m := maskOf adj) (j := k - 3) (by omega)
        omega
      have hb1q : ((b : ℚ) - 1) ≠ 0 := by
        have h2q : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb2
        linarith
      have hbq : ((b : ℚ)) ≠ 0 := by positivity
      refine exc_finset_of_quad_form hk hc11
        (g := fun n => (((n - k + b - 2).choose (b - 2) : ℕ) : ℚ))
        (c1 := ((patCoeff pat {1, 2, 3} + patCoeff pat {0, 2, 3} +
              (if adj ⟨k - 2, by omega⟩ = true then patCoeff pat {0, 1, 2} else 0))) /
              ((b : ℚ) - 1) -
            (patCoeff pat {2, 3} +
              (if adj ⟨k - 2, by omega⟩ = true then patCoeff pat {1, 2} else 0)) /
              ((b : ℚ) * ((b : ℚ) - 1)))
        (c2 := (patCoeff pat {2, 3} +
          (if adj ⟨k - 2, by omega⟩ = true then patCoeff pat {1, 2} else 0)) /
            ((b : ℚ) * ((b : ℚ) - 1))) ?_ ?_
      · intro n hn
        have hn4 : 4 ≤ n := by omega
        have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
          rw [Nat.cast_sub hn]
        have hb2' : 2 ≤ blocksBefore (maskOf adj) (k - 2) := hb2
        rw [dif_pos hn4, sum_eq_x_false_w_false hn4 hk hn pat adj hxf hwf hb2', ← hmdef, ← hbdef]
        obtain ⟨h1, h2, h3⟩ := choose_three_form (n - k) b hb2
        rw [h2, h3, hcast]
        by_cases hy : adj ⟨k - 2, by omega⟩ = true
        · simp only [hy, if_true, one_mul]
          field_simp [hb1q, hbq]
          ring
        · simp only [hy, Bool.false_eq_true, if_false, mul_zero, add_zero]
          field_simp [hb1q, hbq]
          ring
      · intro n hn
        have hpos : 0 < (n - k + b - 2).choose (b - 2) := by
          apply Nat.choose_pos
          omega
        exact_mod_cast ne_of_gt hpos

open Classical in
/-- Classical patterns: apply `vincular_single_homomesic_at_most_two` with `adj ≡ false`; the excluded mask
`1…101` does not occur since the last adjacency bit is `false`. -/
theorem classical_single_homomesic_at_most_two {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∀ n : ℕ, k ≤ n → n ∉ E →
      ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) := by
  have h := vincular_single_homomesic_at_most_two hk pat (fun _ => false) (by
    intro hcon
    obtain ⟨-, -, h2⟩ := hcon
    simp at h2)
  obtain ⟨E, hEcard, hE⟩ := h
  refine ⟨E, hEcard, ?_⟩
  intro n hn hnE
  exact hE n hn hnE

end LehmerHomomesy
