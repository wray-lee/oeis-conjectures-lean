import Proofs.GrCode
import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lattice paths, greedy rotations, and the codes of paths

A path is a list of steps, read from the bottom.  The `i`-th north step is numbered from `1`;
it raises the `δ`-altitude by `δ i`, and an east step lowers it by one.
-/

open Relation

namespace Greedy

/-- North and east steps. -/
inductive S
  | N : S
  | E : S
  deriving DecidableEq

open S

variable (δ : ℕ → ℕ)

/-- The `δ`-elevation of a path whose north steps are numbered from `i + 1` on. -/
def elev : ℕ → List S → ℤ
  | _, [] => 0
  | i, N :: w => δ (i + 1) + elev (i + 1) w
  | i, E :: w => -1 + elev i w

/-- `D` is the `δ`-excursion of its first step, the north step number `i + 1`: the shortest path
starting with this step whose elevation is zero. -/
def Exc (i : ℕ) (D : List S) : Prop :=
  (∃ D', D = N :: D') ∧ elev δ i D = 0 ∧ ∀ p, p <+: D → p ≠ [] → p ≠ D → elev δ i p ≠ 0

/-- A union of one or more consecutive `δ`-excursions. -/
inductive Run : ℕ → List S → Prop
  | one {i : ℕ} {D : List S} : Exc δ i D → Run i D
  | cons {i : ℕ} {D D' : List S} : Exc δ i D → Run (i + D.count N) D' → Run i (D ++ D')

/-- A greedy `δ`-rotation: an east step is exchanged with the union of all the consecutive
excursions following it (so what comes next is not a north step). -/
def Rot (w w' : List S) : Prop :=
  ∃ A D B, w = A ++ E :: (D ++ B) ∧ w' = A ++ (D ++ E :: B) ∧ Run δ (A.count N) D ∧
    ∀ B', B ≠ N :: B'

/-- From height `h` the path `w` never goes below `0` and ends at `0`. -/
def Fit : List S → ℕ → ℕ → Prop
  | [], _, h => h = 0
  | N :: w, i, h => Fit w (i + 1) (h + δ (i + 1))
  | E :: _, _, 0 => False
  | E :: w, i, h + 1 => Fit w i h

variable {δ}

@[simp] lemma fit_nil {i h : ℕ} : Fit δ [] i h ↔ h = 0 := Iff.rfl

@[simp] lemma count_N (w : List S) : (N :: w).count N = w.count N + 1 := by simp
@[simp] lemma count_E (w : List S) : (E :: w).count N = w.count N := by simp

lemma fit_append {D X : List S} {i h h' : ℕ} (hD : Fit δ D i h) :
    Fit δ (D ++ X) i (h + h') ↔ Fit δ X (i + D.count N) h' := by
  induction D generalizing i h with
  | nil => obtain rfl : h = 0 := hD; simp
  | cons s D ih =>
    cases s with
    | N =>
      rw [count_N, show i + (D.count N + 1) = i + 1 + D.count N by ring, ← ih hD]
      show Fit δ (D ++ X) (i + 1) (h + h' + δ (i + 1)) ↔ _
      rw [show h + h' + δ (i + 1) = h + δ (i + 1) + h' by ring]
    | E =>
      cases h with
      | zero => exact hD.elim
      | succ h =>
        rw [count_E, ← ih hD, show h + 1 + h' = (h + h') + 1 by ring]
        rfl

/-- A path starting at height `h` whose first return to `0` is its end. -/
lemma fit_of_first {D : List S} {i h : ℕ} (h0 : (h : ℤ) + elev δ i D = 0)
    (hp : ∀ p, p <+: D → p ≠ D → (h : ℤ) + elev δ i p ≠ 0) : Fit δ D i h := by
  induction D generalizing i h with
  | nil => simp only [elev, add_zero, Nat.cast_eq_zero] at h0; exact h0
  | cons s D ih =>
    cases s with
    | N =>
      refine ih (i := i + 1) (h := h + δ (i + 1)) ?_ fun p h1 h2 => ?_
      · rw [elev] at h0; push_cast; linarith
      · have := hp (N :: p) (List.cons_prefix_cons.2 ⟨rfl, h1⟩) (by simpa using h2)
        rw [elev] at this; push_cast; rwa [add_assoc]
    | E =>
      cases h with
      | zero => exact absurd (by simp [elev]) (hp [] List.nil_prefix (by simp))
      | succ h =>
        refine ih (i := i) (h := h) ?_ fun p h1 h2 => ?_
        · rw [elev] at h0; push_cast at h0; linarith
        · have := hp (E :: p) (List.cons_prefix_cons.2 ⟨rfl, h1⟩) (by simpa using h2)
          rw [elev] at this; push_cast at this
          intro h3; exact this (by linarith)

lemma Exc.fit {i : ℕ} {D : List S} (h : Exc δ i D) : Fit δ D i 0 := by
  obtain ⟨⟨D, rfl⟩, h0, hp⟩ := h
  refine fit_of_first (D := D) (i := i + 1) (h := 0 + δ (i + 1)) ?_ fun p h1 h2 => ?_
  · rw [elev] at h0; push_cast; linarith
  · have := hp (N :: p) (List.cons_prefix_cons.2 ⟨rfl, h1⟩) (by simp) (by simpa using h2)
    rw [elev] at this; push_cast; rwa [zero_add]

lemma Run.fit {i : ℕ} {D : List S} (h : Run δ i D) : Fit δ D i 0 ∧ ∃ D', D = N :: D' := by
  induction h with
  | one h => exact ⟨h.fit, h.1⟩
  | cons h _ ih =>
    obtain ⟨D, rfl⟩ := h.1
    exact ⟨(fit_append (h' := 0) h.fit).2 ih.1, _, rfl⟩

/-- Cutting a path at its first return to `0`. -/
lemma first_cut {D : List S} {i h : ℕ} (hD : Fit δ D i h) :
    ∃ D₁ D₂, D = D₁ ++ D₂ ∧ (h : ℤ) + elev δ i D₁ = 0 ∧
      (∀ p, p <+: D₁ → p ≠ D₁ → (h : ℤ) + elev δ i p ≠ 0) ∧ Fit δ D₂ (i + D₁.count N) 0 := by
  induction D generalizing i h with
  | nil => exact ⟨[], [], rfl, by simp [elev, fit_nil.1 hD], by simp, rfl⟩
  | cons s D ih =>
    by_cases h0 : h = 0
    · subst h0
      exact ⟨[], s :: D, rfl, by simp [elev], by simp, hD⟩
    cases s with
    | N =>
      obtain ⟨D₁, D₂, rfl, h1, h2, h3⟩ := ih (i := i + 1) hD
      refine ⟨N :: D₁, D₂, rfl, ?_, fun p hp hne => ?_, ?_⟩
      · rw [elev]; push_cast at h1; linarith
      · cases p with
        | nil => simpa [elev] using h0
        | cons s p =>
          obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.1 hp
          have := h2 p hp' (by simpa using hne)
          rw [elev]; push_cast at this; rwa [← add_assoc]
      · rwa [count_N, show i + (D₁.count N + 1) = i + 1 + D₁.count N by ring]
    | E =>
      cases h with
      | zero => exact absurd rfl h0
      | succ h =>
        obtain ⟨D₁, D₂, rfl, h1, h2, h3⟩ := ih (i := i) (h := h) hD
        refine ⟨E :: D₁, D₂, rfl, ?_, fun p hp hne => ?_, ?_⟩
        · rw [elev]; push_cast; linarith
        · cases p with
          | nil => simp only [elev]; push_cast; omega
          | cons s p =>
            obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.1 hp
            have := h2 p hp' (by simpa using hne)
            rw [elev]; push_cast
            intro h4; exact this (by linarith)
        · rwa [count_E]

lemma run_of_fit {D : List S} {i : ℕ} (hD : Fit δ (N :: D) i 0) : Run δ i (N :: D) := by
  induction hn : D.length using Nat.strong_induction_on generalizing D i with
  | _ n ih =>
    obtain ⟨D₁, D₂, rfl, h1, h2, h3⟩ := first_cut (D := D) (i := i + 1) hD
    have he : Exc δ i (N :: D₁) := by
      refine ⟨⟨_, rfl⟩, ?_, fun p hp h0 hne => ?_⟩
      · rw [elev]; push_cast at h1; linarith
      · cases p with
        | nil => exact absurd rfl h0
        | cons s p =>
          obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.1 hp
          have := h2 p hp' (by simpa using hne)
          rw [elev]; push_cast at this; rwa [zero_add] at this
    cases D₂ with
    | nil => rw [List.append_nil]; exact .one he
    | cons s D₂ =>
      cases s with
      | E => exact h3.elim
      | N =>
        have h4 : Fit δ (N :: D₂) (i + (N :: D₁).count N) 0 := by
          rwa [count_N, show i + (D₁.count N + 1) = i + 1 + D₁.count N by ring]
        exact .cons he (ih D₂.length (by simp at hn; omega) h4 rfl)

/-- Cutting a path at the end of its maximal initial run. -/
lemma run_cut {R : List S} {i h h' : ℕ} (hR : Fit δ R i (h + h')) :
    ∃ D B, R = D ++ B ∧ Fit δ D i h ∧ ∀ B', B ≠ N :: B' := by
  induction R generalizing i h with
  | nil =>
    have : h + h' = 0 := hR
    exact ⟨[], [], rfl, show h = 0 by omega, by simp⟩
  | cons s R ih =>
    cases s with
    | N =>
      have hR' : Fit δ R (i + 1) (h + δ (i + 1) + h') := by
        rw [show h + δ (i + 1) + h' = h + h' + δ (i + 1) by ring]; exact hR
      obtain ⟨D, B, rfl, h1, h2⟩ := ih hR'
      exact ⟨N :: D, B, rfl, h1, h2⟩
    | E =>
      cases h with
      | zero => exact ⟨[], E :: R, rfl, rfl, by simp⟩
      | succ h =>
        have hR' : Fit δ R i (h + h') := by
          rw [show h + 1 + h' = h + h' + 1 by ring] at hR; exact hR
        obtain ⟨D, B, rfl, h1, h2⟩ := ih hR'
        exact ⟨E :: D, B, rfl, h1, h2⟩

end Greedy
