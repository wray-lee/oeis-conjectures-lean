import Proofs.Leaper_DiagEnds
import Proofs.Leaper_DiagBelow
import Proofs.Leaper_Diag2
import Proofs.Leaper_ListCycle
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Family (c) at the threshold `n = 3s = 6a+3`

Two explicit tours `T_turn` / `T_straight` (built by `Leaper_ListCycle` from the
explicit vertex orders), separated by the `a`-edge
`(3a+1, 4a+1)`; and the forcing analysis showing every tour at `n = 6a+3` is one
of them (the four `(φ,ψ)` families, the `(X,X,X)` / `(Y,Y,Y)` rows, and the two
stub-closed disconnected rows). The `a = 3, 4` truncations are isolated in
`diagThresh_a3_*` / `diagThresh_a4_*`. At `n = 6a+3` there are exactly 7 factors
and 2 tours for `a = 3, 4`, the edge `(3a+1,4a+1)` separates them, and the stub
closed sets `[0,4a]\{3a+1}` (XY row) and `[0,2a+1]∪{3a+1}` (YX row) are closed.
-/

namespace Leaper

variable {a : ℕ}

/-! ## The two threshold tours -/

/-- Descending staircase segment `D`: `[5a+1]` followed by the
pairs `(6a+1-k, 5a-k)` for `k = 0, ..., a-2`. -/
def dSeg (a : ℕ) : List ℕ :=
  [5 * a + 1] ++ (List.range (a - 1)).flatMap (fun k => [6 * a + 1 - k, 5 * a - k])

/-- Middle segment `M`: pairs `(3a+j, 2a+j)` for `j = 2, ..., a`,
as `flatMap` over `j - 2 ∈ [0, a-1)`. -/
def mSeg (a : ℕ) : List ℕ :=
  (List.range (a - 1)).flatMap (fun k => [3 * a + (k + 2), 2 * a + (k + 2)])

/-- Left tail `L0`: `[2a]` followed by the pairs `(i, i+a)` for
`i = a-1, ..., 1`, as `flatMap` over `i = a-1-k`. -/
def lSeg (a : ℕ) : List ℕ :=
  [2 * a] ++ (List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a])

/-- `T_turn` vertex values: `U ++ D ++ M ++ L0`. -/
def turnVals (a : ℕ) : List ℕ :=
  [0, a, 2 * a + 1, 3 * a + 1, 4 * a + 1, 5 * a + 2, 6 * a + 2] ++
    dSeg a ++ mSeg a ++ lSeg a

/-- `T_straight` vertex values:
`[0, a, 2a+1] ++ M ++ [4a+1, 5a+2, 6a+2] ++ D ++ [3a+1, 2a] ++ L0tail`. -/
def straightVals (a : ℕ) : List ℕ :=
  [0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
    dSeg a ++ [3 * a + 1, 2 * a] ++
    (List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a])

theorem mem_dSeg {a v : ℕ} : v ∈ dSeg a ↔
    v = 5 * a + 1 ∨ ∃ k, k < a - 1 ∧ (v = 6 * a + 1 - k ∨ v = 5 * a - k) := by
  simp only [dSeg, List.mem_append, List.mem_cons, List.mem_singleton, List.mem_flatMap,
    List.mem_range, not_false_eq_true, or_true, List.mem_nil_iff, or_false]

theorem mem_mSeg {a v : ℕ} : v ∈ mSeg a ↔
    ∃ k, k < a - 1 ∧ (v = 3 * a + (k + 2) ∨ v = 2 * a + (k + 2)) := by
  simp only [mSeg, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
    not_false_eq_true, or_true, List.mem_nil_iff, or_false]

theorem mem_lSeg {a v : ℕ} : v ∈ lSeg a ↔
    v = 2 * a ∨ ∃ k, k < a - 1 ∧ (v = a - 1 - k ∨ v = a - 1 - k + a) := by
  simp only [lSeg, List.mem_append, List.mem_cons, List.mem_singleton, List.mem_flatMap,
    List.mem_range, not_false_eq_true, or_true, List.mem_nil_iff, or_false]

theorem mem_lTail {a v : ℕ} :
    v ∈ (List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a]) ↔
    ∃ k, k < a - 1 ∧ (v = a - 1 - k ∨ v = a - 1 - k + a) := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
    not_false_eq_true, or_true, List.mem_nil_iff, or_false]

theorem turnVals_bound {a : ℕ} (ha : 3 ≤ a) :
    ∀ v ∈ turnVals a, v < 6 * a + 3 := by
  intro v hv
  have hv2 : v ∈ ([0, a, 2 * a + 1, 3 * a + 1, 4 * a + 1, 5 * a + 2, 6 * a + 2] ++
      dSeg a ++ mSeg a ++ lSeg a) := hv
  refine (List.mem_append.mp hv2).elim (fun hv2 => ?_) (fun hL => ?_)
  · refine (List.mem_append.mp hv2).elim (fun hv2 => ?_) (fun hM => ?_)
    · refine (List.mem_append.mp hv2).elim (fun hU => ?_) (fun hD => ?_)
      · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hU
        omega
      · rw [mem_dSeg] at hD
        rcases hD with rfl | ⟨k, hk, rfl | rfl⟩ <;> omega
    · rw [mem_mSeg] at hM
      obtain ⟨k, hk, rfl | rfl⟩ := hM <;> omega
  · rw [mem_lSeg] at hL
    rcases hL with rfl | ⟨k, hk, rfl | rfl⟩ <;> omega

theorem straightVals_bound {a : ℕ} (ha : 3 ≤ a) :
    ∀ v ∈ straightVals a, v < 6 * a + 3 := by
  intro v hv
  have hv2 : v ∈ ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
      dSeg a ++ [3 * a + 1, 2 * a] ++
      (List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a])) := hv
  refine (List.mem_append.mp hv2).elim (fun hv2 => ?_) (fun h5 => ?_)
  · refine (List.mem_append.mp hv2).elim (fun hv2 => ?_) (fun h4 => ?_)
    · refine (List.mem_append.mp hv2).elim (fun hv2 => ?_) (fun hD => ?_)
      · refine (List.mem_append.mp hv2).elim (fun hv2 => ?_) (fun h3 => ?_)
        · refine (List.mem_append.mp hv2).elim (fun h1 => ?_) (fun h2 => ?_)
          · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at h1
            omega
          · rw [mem_mSeg] at h2
            obtain ⟨k, hk, rfl | rfl⟩ := h2 <;> omega
        · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at h3
          omega
      · rw [mem_dSeg] at hD
        rcases hD with rfl | ⟨k, hk, rfl | rfl⟩ <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at h4
      omega
  · rw [mem_lTail] at h5
    obtain ⟨k, hk, rfl | rfl⟩ := h5 <;> omega

/-- `T_turn` as a list of `Fin (6a+3)`. -/
def turnList (a : ℕ) (ha : 3 ≤ a) : List (Fin (6 * a + 3)) :=
  (turnVals a).pmap (fun v hv => ⟨v, hv⟩) (turnVals_bound ha)

/-- `T_straight` as a list of `Fin (6a+3)`. -/
def straightList (a : ℕ) (ha : 3 ≤ a) : List (Fin (6 * a + 3)) :=
  (straightVals a).pmap (fun v hv => ⟨v, hv⟩) (straightVals_bound ha)

/-- Adjacency of values in : differ by  or . -/
def valRel (a x y : ℕ) : Prop :=
  x + a = y ∨ y + a = x ∨ x + (a + 1) = y ∨ y + (a + 1) = x

theorem adj_of_valRel {a : ℕ} {x y : Fin (6 * a + 3)} (h : valRel a x.val y.val)
    (hne : x.val ≠ y.val) : (piGraph a (a + 1) (6 * a + 3)).Adj x y := by
  rw [piGraph_adj]
  exact ⟨fun he => hne (by rw [he]), h⟩

/-- Append with junction relation (Option form, matching ). -/
theorem chain_append {l₁ l₂ : List ℕ} {a : ℕ}
    (h₁ : l₁.IsChain (valRel a)) (h₂ : l₂.IsChain (valRel a))
    (hj : ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, valRel a x y) :
    (l₁ ++ l₂).IsChain (valRel a) :=
  List.IsChain.append h₁ h₂ hj

theorem pairs_head {f g : ℕ → ℕ} :
    ∀ m : ℕ, m ≠ 0 → ((List.range m).flatMap (fun k => [f k, g k])).head? = some (f 0) := by
  intro m
  induction m with
  | zero => intro hm; exact absurd rfl hm
  | succ m ih =>
    intro _
    rw [List.range_succ, List.flatMap_append]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hne : (List.range m).flatMap (fun k => [f k, g k]) ≠ [] := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        simp [List.range_succ, List.flatMap_append]
      rw [List.head?_append_of_ne_nil _ hne, ih hm]

theorem pairs_getLast {f g : ℕ → ℕ} :
    ∀ m : ℕ, m ≠ 0 →
    ((List.range m).flatMap (fun k => [f k, g k])).getLast? = some (g (m - 1)) := by
  intro m
  induction m with
  | zero => intro hm; exact absurd rfl hm
  | succ m ih =>
    intro _
    rw [List.range_succ, List.flatMap_append]
    simp [show m + 1 - 1 = m by omega]

/-- Chain of a pair segment . -/
theorem pairs_chain {a : ℕ} {f g : ℕ → ℕ} :
    ∀ m : ℕ, (∀ k, k < m → valRel a (f k) (g k)) →
    (∀ k, k + 1 < m → valRel a (g k) (f (k + 1))) →
    ((List.range m).flatMap (fun k => [f k, g k])).IsChain (valRel a) := by
  intro m
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro h1 h2
    have hstep : (List.range (m + 1)).flatMap (fun k => [f k, g k]) =
        (List.range m).flatMap (fun k => [f k, g k]) ++ [f m, g m] := by
      rw [List.range_succ, List.flatMap_append]
      simp
    rw [hstep]
    by_cases hm : m = 0
    · subst hm
      simp only [List.range_zero, List.flatMap_nil, List.nil_append]
      exact List.isChain_pair.mpr (h1 0 (by omega))
    · apply chain_append (ih (fun k hk => h1 k (by omega)) (fun k hk => h2 k (by omega)))
      · simp only [List.isChain_pair]
        exact h1 m (by omega)
      · intro x hx y hy
        rw [pairs_getLast m hm] at hx
        rw [show (([f m, g m] : List ℕ).head?) = some (f m) from rfl] at hy
        simp only [Option.mem_some_iff] at hx hy
        rw [← hx, ← hy]
        have hgf := h2 (m - 1) (by omega)
        rwa [show m - 1 + 1 = m by omega] at hgf

theorem pairs_nodup {f g : ℕ → ℕ} :
    ∀ m : ℕ, (∀ k₁ k₂ : ℕ, k₁ < m → k₂ < m → f k₁ = f k₂ → k₁ = k₂) →
    (∀ k₁ k₂ : ℕ, k₁ < m → k₂ < m → g k₁ = g k₂ → k₁ = k₂) →
    (∀ k₁ k₂ : ℕ, k₁ < m → k₂ < m → f k₁ ≠ g k₂) →
    ((List.range m).flatMap (fun k => [f k, g k])).Nodup := by
  intro m
  induction m with
  | zero => intro _ _ _; simp
  | succ m ih =>
    intro hf hg hfg
    have hstep : (List.range (m + 1)).flatMap (fun k => [f k, g k]) =
        (List.range m).flatMap (fun k => [f k, g k]) ++ [f m, g m] := by
      rw [List.range_succ, List.flatMap_append]
      simp
    rw [hstep, List.nodup_append]
    refine ⟨ih (fun k₁ k₂ h1 h2 => hf k₁ k₂ (by omega) (by omega))
      (fun k₁ k₂ h1 h2 => hg k₁ k₂ (by omega) (by omega))
      (fun k₁ k₂ h1 h2 => hfg k₁ k₂ (by omega) (by omega)), ?_, ?_⟩
    · have hne : f m ≠ g m := hfg m m (by omega) (by omega)
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
        and_true]
      exact ⟨hne, fun h => h⟩
    · intro x hx y hy hxy
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
        List.mem_nil_iff, or_false] at hx
      obtain ⟨k, hk, h | h⟩ := hx
      · have hy' : y = f m ∨ y = g m := by simpa using hy
        rcases hy' with h2 | h2
        · have hkm := hf k m (by omega) (by omega) (h.symm.trans (hxy.trans h2))
          omega
        · exact hfg k m (by omega) (by omega) (h.symm.trans (hxy.trans h2))
      · have hy' : y = f m ∨ y = g m := by simpa using hy
        rcases hy' with h2 | h2
        · exact hfg m k (by omega) (by omega) (h2.symm.trans (hxy.symm.trans h))
        · have hkm := hg k m (by omega) (by omega) (h.symm.trans (hxy.trans h2))
          omega

/-- Segment chain for the threshold tour. -/
theorem dSeg_chain {a : ℕ} (ha : 3 ≤ a) : (dSeg a).IsChain (valRel a) := by
  have hp := pairs_chain (a := a) (f := fun k => 6 * a + 1 - k) (g := fun k => 5 * a - k)
    (a - 1) (by intro k hk; exact Or.inr (Or.inr (Or.inr (by omega))))
    (by intro k hk; exact Or.inl (by omega))
  unfold dSeg
  apply chain_append _ hp
  · intro x hx y hy
    simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
    rw [← hx]
    have hhead : ((List.range (a - 1)).flatMap (fun k => [6 * a + 1 - k, 5 * a - k])).head? =
        some (6 * a + 1) := by
      have := pairs_head (f := fun k => 6 * a + 1 - k) (g := fun k => 5 * a - k)
        (a - 1) (by omega)
      simpa using this
    rw [hhead] at hy
    simp only [Option.mem_some_iff] at hy
    rw [← hy]
    exact Or.inl (by omega)
  · exact List.isChain_singleton _

theorem mSeg_chain {a : ℕ} (ha : 3 ≤ a) : (mSeg a).IsChain (valRel a) :=
  pairs_chain (f := fun k => 3 * a + (k + 2)) (g := fun k => 2 * a + (k + 2))
    (a - 1) (by intro k hk; simp only [valRel]; omega)
    (by intro k hk; simp only [valRel]; omega)

theorem lSeg_chain {a : ℕ} (ha : 3 ≤ a) : (lSeg a).IsChain (valRel a) := by
  have hp := pairs_chain (a := a) (f := fun k => a - 1 - k) (g := fun k => a - 1 - k + a)
    (a - 1) (by intro k hk; exact Or.inl (by omega))
    (by intro k hk; exact Or.inr (Or.inr (Or.inr (by omega))))
  unfold lSeg
  apply chain_append _ hp
  · intro x hx y hy
    simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
    rw [← hx]
    have hhead := pairs_head (f := fun k => a - 1 - k) (g := fun k => a - 1 - k + a)
      (a - 1) (by omega)
    rw [hhead] at hy
    simp only [Option.mem_some_iff] at hy
    rw [← hy]
    exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact List.isChain_singleton _

theorem dSeg_nodup {a : ℕ} (ha : 3 ≤ a) : (dSeg a).Nodup := by
  have hp := pairs_nodup (f := fun k => 6 * a + 1 - k) (g := fun k => 5 * a - k) (a - 1)
    (by intro k₁ k₂ h1 h2 he; omega)
    (by intro k₁ k₂ h1 h2 he; omega)
    (by intro k₁ k₂ h1 h2; omega)
  unfold dSeg
  rw [List.nodup_append]
  refine ⟨by simp, hp, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_singleton] at hx
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
    List.mem_nil_iff, or_false] at hy
  obtain ⟨k, hk, h | h⟩ := hy <;> omega

theorem mSeg_nodup {a : ℕ} (ha : 3 ≤ a) : (mSeg a).Nodup := by
  unfold mSeg
  apply pairs_nodup
  · intro k₁ k₂ h1 h2 he; omega
  · intro k₁ k₂ h1 h2 he; omega
  · intro k₁ k₂ h1 h2; omega

theorem lSeg_nodup {a : ℕ} (ha : 3 ≤ a) : (lSeg a).Nodup := by
  have hp := pairs_nodup (f := fun k => a - 1 - k) (g := fun k => a - 1 - k + a) (a - 1)
    (by intro k₁ k₂ h1 h2 he; omega)
    (by intro k₁ k₂ h1 h2 he; omega)
    (by intro k₁ k₂ h1 h2; omega)
  unfold lSeg
  rw [List.nodup_append]
  refine ⟨by simp, hp, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_singleton] at hx
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
    List.mem_nil_iff, or_false] at hy
  obtain ⟨k, hk, h | h⟩ := hy <;> omega

theorem lTail_nodup {a : ℕ} (ha : 3 ≤ a) :
    ((List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a])).Nodup :=
  pairs_nodup (f := fun k => a - 1 - k) (g := fun k => a - 1 - k + a) (a - 1)
    (by intro k₁ k₂ h1 h2 he; omega)
    (by intro k₁ k₂ h1 h2 he; omega)
    (by intro k₁ k₂ h1 h2; omega)

/-- Pairwise disjointness of two value lists from membership characterisations
(the third component form of `List.nodup_append`). -/
theorem disjoint_of_mem {l₁ l₂ : List ℕ} {P Q : ℕ → Prop}
    (h₁ : ∀ v ∈ l₁, P v) (h₂ : ∀ v ∈ l₂, Q v) (hdisj : ∀ v, P v → Q v → False) :
    ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y := by
  intro x hx y hy hxy
  subst hxy
  exact hdisj x (h₁ x hx) (h₂ x hy)

theorem turnVals_nodup {a : ℕ} (ha : 3 ≤ a) : (turnVals a).Nodup := by
  unfold turnVals
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨by
      simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      dSeg_nodup ha, ?_⟩, mSeg_nodup ha, ?_⟩,
    lSeg_nodup ha, ?_⟩
  · -- U disjoint D
    intro x hx y hy hxy
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
    rw [mem_dSeg] at hy
    rcases hy with h | ⟨k, hk, h | h⟩ <;> omega
  · -- (U ++ D) disjoint M
    intro x hx y hy hxy
    rw [List.mem_append] at hx
    rw [mem_mSeg] at hy
    obtain ⟨k, hk, rfl | rfl⟩ := hy
    · rcases hx with hx | hx
      · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
        omega
      · rw [mem_dSeg] at hx
        rcases hx with h | ⟨k', hk', h | h⟩ <;> omega
    · rcases hx with hx | hx
      · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
        omega
      · rw [mem_dSeg] at hx
        rcases hx with h | ⟨k', hk', h | h⟩ <;> omega
  · -- (U ++ D ++ M) disjoint L0
    intro x hx y hy hxy
    rw [List.mem_append, List.mem_append] at hx
    rw [mem_lSeg] at hy
    rcases hy with h | ⟨k, hk, h | h⟩ <;>
      rcases hx with (hx | hx) | hx
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_dSeg] at hx
      rcases hx with h' | ⟨k', hk', h' | h'⟩ <;> omega
    · rw [mem_mSeg] at hx
      obtain ⟨k', hk', rfl | rfl⟩ := hx <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_dSeg] at hx
      rcases hx with h' | ⟨k', hk', h' | h'⟩ <;> omega
    · rw [mem_mSeg] at hx
      obtain ⟨k', hk', rfl | rfl⟩ := hx <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_dSeg] at hx
      rcases hx with h' | ⟨k', hk', h' | h'⟩ <;> omega
    · rw [mem_mSeg] at hx
      obtain ⟨k', hk', rfl | rfl⟩ := hx <;> omega

theorem straightVals_nodup {a : ℕ} (ha : 3 ≤ a) : (straightVals a).Nodup := by
  unfold straightVals
  rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append,
    List.nodup_append]
  refine ⟨⟨⟨⟨⟨by
      simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨by omega, by omega⟩, mSeg_nodup ha, ?_⟩,
    by
      simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨by omega, by omega⟩, ?_⟩,
    dSeg_nodup ha, ?_⟩, by
      simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      omega, ?_⟩,
    lTail_nodup ha, ?_⟩
  · -- U' disjoint M
    intro x hx y hy hxy
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
    rw [mem_mSeg] at hy
    obtain ⟨k, hk, rfl | rfl⟩ := hy <;> omega
  · -- (U' ++ M) disjoint [4a+1, 5a+2, 6a+2]
    intro x hx y hy hxy
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hy
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_mSeg] at hx
      obtain ⟨k, hk, rfl | rfl⟩ := hx <;> omega
  · -- ((U' ++ M) ++ U2) disjoint D
    intro x hx y hy hxy
    rw [List.mem_append, List.mem_append] at hx
    rw [mem_dSeg] at hy
    rcases hy with h | ⟨k, hk, h | h⟩ <;>
      rcases hx with (hx | hx) | hx
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_mSeg] at hx
      obtain ⟨k', hk', rfl | rfl⟩ := hx <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_mSeg] at hx
      obtain ⟨k', hk', rfl | rfl⟩ := hx <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_mSeg] at hx
      obtain ⟨k', hk', rfl | rfl⟩ := hx <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
  · -- (...+D) disjoint [3a+1, 2a]
    intro x hx y hy hxy
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hy
    rw [List.mem_append, List.mem_append, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_mSeg] at hx
      obtain ⟨k, hk, rfl | rfl⟩ := hx <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_dSeg] at hx
      rcases hx with h | ⟨k, hk, h | h⟩ <;> omega
  · -- (...+[3a+1,2a]) disjoint Ltail
    intro x hx y hy hxy
    rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hx
    rw [mem_lTail] at hy
    obtain ⟨k, hk, h | h⟩ := hy <;>
      rcases hx with (((hx | hx) | hx) | hx) | hx
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_mSeg] at hx
      obtain ⟨k', hk', rfl | rfl⟩ := hx <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_dSeg] at hx
      rcases hx with h' | ⟨k', hk', h' | h'⟩ <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_mSeg] at hx
      obtain ⟨k', hk', rfl | rfl⟩ := hx <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega
    · rw [mem_dSeg] at hx
      rcases hx with h' | ⟨k', hk', h' | h'⟩ <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      omega

theorem turnVals_length {a : ℕ} (ha : 3 ≤ a) : (turnVals a).length = 6 * a + 3 := by
  simp only [turnVals, dSeg, mSeg, lSeg, List.length_append, List.length_cons,
    List.length_nil, List.length_flatMap, List.length_range, List.length_cons,
    List.length_singleton]
  simp
  omega

theorem straightVals_length {a : ℕ} (ha : 3 ≤ a) : (straightVals a).length = 6 * a + 3 := by
  simp only [straightVals, dSeg, mSeg, List.length_append, List.length_cons,
    List.length_nil, List.length_flatMap, List.length_range, List.length_cons,
    List.length_singleton]
  simp
  omega

theorem lTail_chain {a : ℕ} (ha : 3 ≤ a) :
    ((List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a])).IsChain
      (valRel a) :=
  pairs_chain (a := a) (f := fun k => a - 1 - k) (g := fun k => a - 1 - k + a) (a - 1)
    (by intro k hk; exact Or.inl (by omega))
    (by intro k hk; exact Or.inr (Or.inr (Or.inr (by omega))))

theorem pairs_ne_nil {f g : ℕ → ℕ} :
    ∀ m : ℕ, m ≠ 0 → ((List.range m).flatMap (fun k => [f k, g k])) ≠ [] := by
  intro m hm
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp [List.range_succ, List.flatMap_append]

theorem mSeg_ne_nil {a : ℕ} (ha : 3 ≤ a) : mSeg a ≠ [] :=
  pairs_ne_nil (a - 1) (by omega)

theorem dSeg_ne_nil {a : ℕ} (ha : 3 ≤ a) : dSeg a ≠ [] := by
  unfold dSeg
  simp

theorem lSeg_ne_nil {a : ℕ} (ha : 3 ≤ a) : lSeg a ≠ [] := by
  unfold lSeg
  simp

theorem turnVals_chain {a : ℕ} (ha : 3 ≤ a) : (turnVals a).IsChain (valRel a) := by
  have hU : ([0, a, 2 * a + 1, 3 * a + 1, 4 * a + 1, 5 * a + 2, 6 * a + 2] : List ℕ).IsChain
      (valRel a) := by
    simp only [List.isChain_cons_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, List.isChain_singleton _⟩ <;> simp only [valRel] <;> omega
  have hDlast : (dSeg a).getLast? = some (5 * a - (a - 2)) := by
    unfold dSeg
    rw [List.getLast?_append_of_ne_nil _ (pairs_ne_nil (a - 1) (by omega)),
      pairs_getLast (f := fun k => 6 * a + 1 - k) (g := fun k => 5 * a - k) (a - 1) (by omega)]
    congr 2
  have hMlast : (mSeg a).getLast? = some (3 * a) := by
    unfold mSeg
    rw [pairs_getLast (f := fun k => 3 * a + (k + 2)) (g := fun k => 2 * a + (k + 2))
      (a - 1) (by omega)]
    congr 2
    omega
  have hMhead : (mSeg a).head? = some (3 * a + 2) := by
    unfold mSeg
    rw [pairs_head (f := fun k => 3 * a + (k + 2)) (g := fun k => 2 * a + (k + 2))
      (a - 1) (by omega)]
  have hDhead : (dSeg a).head? = some (5 * a + 1) := by
    unfold dSeg
    rfl
  unfold turnVals
  refine chain_append (chain_append (chain_append hU (dSeg_chain ha) ?_) (mSeg_chain ha) ?_)
    (lSeg_chain ha) ?_
  · intro x hx y hy
    have hx2 : 6 * a + 2 = x := by
      have h1 : ([0, a, 2 * a + 1, 3 * a + 1, 4 * a + 1, 5 * a + 2, 6 * a + 2] : List ℕ).getLast? =
          some (6 * a + 2) := rfl
      rw [h1] at hx
      simp only [Option.mem_some_iff] at hx
      exact hx
    rw [hDhead] at hy
    have hy2 : 5 * a + 1 = y := by simpa using hy
    subst hx2; subst hy2
    simp only [valRel]
    omega
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ (dSeg_ne_nil ha)] at hx
    rw [hDlast] at hx
    have hx2 : 5 * a - (a - 2) = x := by simpa using hx
    rw [hMhead] at hy
    have hy2 : 3 * a + 2 = y := by simpa using hy
    subst hx2; subst hy2
    simp only [valRel]
    omega
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ (mSeg_ne_nil ha)] at hx
    rw [hMlast] at hx
    have hx2 : 3 * a = x := by simpa using hx
    have hy2 : 2 * a = y := by simpa [lSeg] using hy
    subst hx2; subst hy2
    simp only [valRel]
    omega

theorem straightVals_chain {a : ℕ} (ha : 3 ≤ a) : (straightVals a).IsChain (valRel a) := by
  have hS1 : ([0, a, 2 * a + 1] : List ℕ).IsChain (valRel a) := by
    simp only [List.isChain_cons_cons]
    exact ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega))), List.isChain_singleton _⟩
  have hU2 : ([4 * a + 1, 5 * a + 2, 6 * a + 2] : List ℕ).IsChain (valRel a) := by
    simp only [List.isChain_cons_cons]
    exact ⟨Or.inr (Or.inr (Or.inl (by omega))), Or.inl (by omega), List.isChain_singleton _⟩
  have hmid : ([3 * a + 1, 2 * a] : List ℕ).IsChain (valRel a) := by
    rw [List.isChain_pair]
    exact Or.inr (Or.inr (Or.inr (by omega)))
  have hMlast : (mSeg a).getLast? = some (3 * a) := by
    unfold mSeg
    rw [pairs_getLast (f := fun k => 3 * a + (k + 2)) (g := fun k => 2 * a + (k + 2))
      (a - 1) (by omega)]
    congr 2
    omega
  have hMhead : (mSeg a).head? = some (3 * a + 2) := by
    unfold mSeg
    rw [pairs_head (f := fun k => 3 * a + (k + 2)) (g := fun k => 2 * a + (k + 2))
      (a - 1) (by omega)]
  have hDlast : (dSeg a).getLast? = some (5 * a - (a - 2)) := by
    unfold dSeg
    rw [List.getLast?_append_of_ne_nil _ (pairs_ne_nil (a - 1) (by omega)),
      pairs_getLast (f := fun k => 6 * a + 1 - k) (g := fun k => 5 * a - k) (a - 1) (by omega)]
    congr 2
  have hDhead : (dSeg a).head? = some (5 * a + 1) := by
    unfold dSeg
    rfl
  have hLhead : ((List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a])).head? =
      some (a - 1) := by
    exact pairs_head (f := fun k => a - 1 - k) (g := fun k => a - 1 - k + a) (a - 1) (by omega)
  unfold straightVals
  refine chain_append (chain_append (chain_append (chain_append (chain_append hS1
    (mSeg_chain ha) ?_) hU2 ?_) (dSeg_chain ha) ?_) hmid ?_) (lTail_chain ha) ?_
  · intro x hx y hy
    have hx2 : 2 * a + 1 = x := by
      have h1 : ([0, a, 2 * a + 1] : List ℕ).getLast? = some (2 * a + 1) := rfl
      rw [h1] at hx
      simp only [Option.mem_some_iff] at hx
      exact hx
    rw [hMhead] at hy
    have hy2 : 3 * a + 2 = y := by simpa using hy
    subst hx2; subst hy2
    simp only [valRel]
    omega
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ (mSeg_ne_nil ha)] at hx
    rw [hMlast] at hx
    have hx2 : 3 * a = x := by simpa using hx
    have hy2 : 4 * a + 1 = y := by
      have h1 : ([4 * a + 1, 5 * a + 2, 6 * a + 2] : List ℕ).head? = some (4 * a + 1) := rfl
      rw [h1] at hy
      simp only [Option.mem_some_iff] at hy
      exact hy
    subst hx2; subst hy2
    simp only [valRel]
    omega
  · intro x hx y hy
    have hx2 : 6 * a + 2 = x := by
      have h1 : ([4 * a + 1, 5 * a + 2, 6 * a + 2] : List ℕ).getLast? = some (6 * a + 2) := rfl
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      rw [h1] at hx
      simp only [Option.mem_some_iff] at hx
      exact hx
    rw [hDhead] at hy
    have hy2 : 5 * a + 1 = y := by simpa using hy
    subst hx2; subst hy2
    simp only [valRel]
    omega
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ (dSeg_ne_nil ha)] at hx
    rw [hDlast] at hx
    have hx2 : 5 * a - (a - 2) = x := by simpa using hx
    have hy2 : 3 * a + 1 = y := by simpa using hy
    subst hx2; subst hy2
    simp only [valRel]
    omega
  · intro x hx y hy
    have hx2 : 2 * a = x := by
      have h1 : ([3 * a + 1, 2 * a] : List ℕ).getLast? = some (2 * a) := rfl
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      rw [h1] at hx
      simp only [Option.mem_some_iff] at hx
      exact hx
    rw [hLhead] at hy
    have hy2 : a - 1 = y := by simpa using hy
    subst hx2; subst hy2
    simp only [valRel]
    omega

/-- Nodup transfers along `pmap` to `Fin` (values are the underlying naturals). -/
theorem nodup_pmap_fin {a : ℕ} {l : List ℕ} (hl : l.Nodup)
    (h : ∀ v ∈ l, v < 6 * a + 3) :
    (l.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) h).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.pmap_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun v hv => h v (List.mem_cons_of_mem x hv))⟩
    intro hmem
    rw [List.mem_pmap] at hmem
    obtain ⟨y, hymem, hyeq⟩ := hmem
    have hxy : y = x := congrArg Fin.val hyeq
    exact hl.1 (hxy ▸ hymem)

/-- `pmap` of an append splits (proof-irrelevant bound proofs). -/
theorem pmap_append_fin {a : ℕ} :
    ∀ (l₁ l₂ : List ℕ) (h : ∀ v ∈ l₁ ++ l₂, v < 6 * a + 3),
    ((l₁ ++ l₂).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) h) =
    (l₁.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3)))
      (fun v hv => h v (List.mem_append_left l₂ hv))) ++
    (l₂.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3)))
      (fun v hv => h v (List.mem_append_right l₁ hv))) := by
  intro l₁ l₂ h
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.pmap_cons, List.cons_append]
    congr 1
    exact ih (fun v hv => h v (List.mem_cons_of_mem x hv))

/-- Infix of values transfers to `pmap` (forward direction). -/
theorem infix_pmap_fin_of {a : ℕ} {l : List ℕ} (h : ∀ v ∈ l, v < 6 * a + 3)
    {x y : ℕ} (hx : x < 6 * a + 3) (hy : y < 6 * a + 3)
    (hin : [x, y] <:+: l) :
    [(⟨x, hx⟩ : Fin (6 * a + 3)), ⟨y, hy⟩] <:+:
      l.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) h := by
  obtain ⟨s, t, hst⟩ := hin
  have hs : ∀ v ∈ s, v < 6 * a + 3 := fun v hv => h v (by
    rw [← hst]; exact List.mem_append_left _ (List.mem_append_left _ hv))
  have ht : ∀ v ∈ t, v < 6 * a + 3 := fun v hv => h v (by
    rw [← hst]; exact List.mem_append_right _ hv)
  refine ⟨s.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) hs,
    t.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) ht, ?_⟩
  simp only [← hst, pmap_append_fin, List.pmap_cons, List.pmap_nil, List.nil_append]

/-- Infix of `pmap` transfers back to values (backward direction). -/
theorem infix_pmap_fin {a : ℕ} {l : List ℕ} (h : ∀ v ∈ l, v < 6 * a + 3)
    {u v : Fin (6 * a + 3)}
    (hin : [u, v] <:+: l.pmap (fun w hw => (⟨w, hw⟩ : Fin (6 * a + 3))) h) :
    [u.val, v.val] <:+: l := by
  have hmap : ∀ (l : List ℕ) (h : ∀ v ∈ l, v < 6 * a + 3),
      (l.pmap (fun w hw => (⟨w, hw⟩ : Fin (6 * a + 3))) h).map Fin.val = l := by
    intro l h
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih (fun v hv => h v (List.mem_cons_of_mem x hv))]
  obtain ⟨s, t, hst⟩ := hin
  refine ⟨s.map Fin.val, t.map Fin.val, ?_⟩
  have := congrArg (List.map Fin.val) hst
  simp only [List.map_append, List.map_cons, List.map_singleton, hmap] at this
  exact this

/-- Chain transfers along `pmap` to `Fin` via value adjacency. -/
theorem chain_pmap_fin {a : ℕ} (ha1 : 1 ≤ a) {l : List ℕ} (hchain : l.IsChain (valRel a))
    (h : ∀ v ∈ l, v < 6 * a + 3) :
    (l.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) h).IsChain
      (piGraph a (a + 1) (6 * a + 3)).Adj := by
  rw [List.isChain_iff_getElem] at hchain ⊢
  intro i hi
  rw [List.length_pmap] at hi
  have hlen : (l.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) h).length = l.length :=
    List.length_pmap
  have hrel := hchain i hi
  have hmem1 : (l.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) h)[i]'(by
      rw [List.length_pmap]; exact by omega) =
      ⟨l[i]'(by omega), h _ (List.getElem_mem (by omega))⟩ := by
    rw [List.getElem_pmap]
  have hmem2 : (l.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) h)[i + 1]'(by
      rw [List.length_pmap]; exact by omega) =
      ⟨l[i + 1]'(by omega), h _ (List.getElem_mem (by omega))⟩ := by
    rw [List.getElem_pmap]
  rw [hmem1, hmem2]
  refine adj_of_valRel ?_ ?_
  · simp only [Fin.val_mk]
    exact hrel
  · intro heq
    have hne : l[i] ≠ l[i + 1] := by
      intro hcon
      have hrel' : l[i] + a = l[i + 1] ∨ l[i + 1] + a = l[i] ∨
          l[i] + (a + 1) = l[i + 1] ∨ l[i + 1] + (a + 1) = l[i] := hrel
      have hge : 1 ≤ a := ha1
      have hcon' : l[i] = l[i + 1] := hcon
      rcases hrel' with h | h | h | h
      · rw [hcon'] at h
        have h0 : a = 0 := by omega
        omega
      · rw [← hcon'] at h
        have h0 : a = 0 := by omega
        omega
      · rw [hcon'] at h
        have h0 : a + 1 = 0 := by omega
        omega
      · rw [← hcon'] at h
        have h0 : a + 1 = 0 := by omega
        omega
    exact hne heq

theorem getLast_pmap_fin_val {a : ℕ} :
    ∀ (l : List ℕ) (h : ∀ v ∈ l, v < 6 * a + 3) (hne : l ≠ [])
      (hne' : l.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) h ≠ []),
    ((l.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) h).getLast hne').val =
      l.getLast hne := by
  intro l h hne hne'
  rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
  simp only [List.length_pmap, List.getElem_pmap]

theorem head_pmap_fin_val {a : ℕ} :
    ∀ (l : List ℕ) (h : ∀ v ∈ l, v < 6 * a + 3) (hne : l ≠ [])
      (hne' : l.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) h ≠ []),
    ((l.pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) h).head hne').val =
      l.head hne := by
  intro l h hne hne'
  cases l with
  | nil => exact absurd rfl hne
  | cons x xs => simp [List.pmap_cons]

theorem turnVals_getLast {a : ℕ} (ha : 3 ≤ a) :
    (turnVals a).getLast (by
      simp [turnVals, lSeg, List.flatMap_append, List.range_succ, ha]) = a + 1 := by
  have h1 : (turnVals a).getLast? = some (a + 1) := by
    unfold turnVals lSeg
    rw [List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_append_of_ne_nil _ (pairs_ne_nil (a - 1) (by omega)),
      pairs_getLast (f := fun k => a - 1 - k) (g := fun k => a - 1 - k + a) (a - 1) (by omega)]
    congr 1
    omega
  have h2 := List.getLast?_eq_some_getLast (l := turnVals a) (by
    simp [turnVals, lSeg, List.flatMap_append, List.range_succ, ha])
  rw [h1] at h2
  exact Option.some.inj h2.symm

theorem straightVals_getLast {a : ℕ} (ha : 3 ≤ a) :
    (straightVals a).getLast (by
      simp [straightVals, List.flatMap_append, List.range_succ, ha]) = a + 1 := by
  have h1 : (straightVals a).getLast? = some (a + 1) := by
    unfold straightVals
    rw [List.getLast?_append_of_ne_nil _ (pairs_ne_nil (a - 1) (by omega)),
      pairs_getLast (f := fun k => a - 1 - k) (g := fun k => a - 1 - k + a) (a - 1) (by omega)]
    congr 1
    omega
  have h2 := List.getLast?_eq_some_getLast (l := straightVals a) (by
    simp [straightVals, List.flatMap_append, List.range_succ, ha])
  rw [h1] at h2
  exact Option.some.inj h2.symm

/-- `T_turn` is a tour (permutation, consecutive
differences `a` or `a+1`, closing edge `(a+1,0)`). -/
theorem turn_isTour (ha : 3 ≤ a) :
    ∃ E : Finset (Sym2 (Fin (6 * a + 3))), IsTour (piGraph a (a + 1) (6 * a + 3)) E ∧
      s(⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩) ∈ E := by
  have hne : turnList a ha ≠ [] := by
    intro hnil
    unfold turnList at hnil
    rw [List.pmap_eq_nil_iff] at hnil
    have := turnVals_length ha
    rw [hnil] at this
    simp at this
  have hchain : (turnList a ha).IsChain (piGraph a (a + 1) (6 * a + 3)).Adj :=
    chain_pmap_fin (by omega) (turnVals_chain ha) _
  have hclose : (piGraph a (a + 1) (6 * a + 3)).Adj
      ((turnList a ha).getLast hne) ((turnList a ha).head hne) := by
    have hgl : ((turnList a ha).getLast hne).val = a + 1 := by
      show (((turnVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (turnVals_getLast ha)
    have hhd : ((turnList a ha).head hne).val = 0 := by
      show (((turnVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).head hne).val = 0
      exact (head_pmap_fin_val _ _ (by simp [turnVals]) _).trans (show (turnVals a).head _ = 0 from rfl)
    rw [piGraph_adj]
    refine ⟨?_, Or.inr (Or.inr (Or.inr (by omega)))⟩
    intro heq
    have := congrArg Fin.val heq
    omega
  have hinfix : [⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩] <:+: turnList a ha := by
    have hval : [3 * a + 1, 4 * a + 1] <:+: turnVals a := by
      refine ⟨[0, a, 2 * a + 1], [5 * a + 2, 6 * a + 2] ++ dSeg a ++ mSeg a ++ lSeg a, ?_⟩
      unfold turnVals
      simp only [List.append_assoc]
      rfl
    unfold turnList
    exact infix_pmap_fin_of _ _ _ hval
  refine ⟨cycleEdges (turnList a ha) hne hchain hclose,
    isTour_of_listCycle hne hchain hclose
      (nodup_pmap_fin (turnVals_nodup ha) _)
      (by unfold turnList; rw [List.length_pmap]; exact turnVals_length ha)
      (by omega), ?_⟩
  exact mem_cycleEdges_of_chain hne hchain hclose (Or.inl hinfix)

/-- In the straight vertex order, `3a+1` (occurring once, in the `[3a+1, 2a]`
segment) is never followed by `4a+1`: count of `3a+1` in any infix equation
forces the infix to start exactly at that segment. -/
theorem straightVals_not_infix {a : ℕ} (ha : 3 ≤ a) :
    ¬ ([3 * a + 1, 4 * a + 1] <:+: straightVals a) := by
  intro h
  obtain ⟨s, tt, hst⟩ := h
  have hP : straightVals a = ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
      dSeg a) ++ [3 * a + 1, 2 * a] ++
      (List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a]) := by
    unfold straightVals
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
  have hcountP : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
      dSeg a).count (3 * a + 1) = 0 := by
    have hc1 : ([0, a, 2 * a + 1] : List ℕ).count (3 * a + 1) = 0 := by
      simp only [List.count_cons, List.count_singleton, List.count_nil, beq_iff_eq,
        show ¬(0 = 3 * a + 1) by omega, show ¬(a = 3 * a + 1) by omega,
        show ¬(2 * a + 1 = 3 * a + 1) by omega, if_false]
    have hc2 : (mSeg a).count (3 * a + 1) = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      rw [mem_mSeg] at hmem
      obtain ⟨k, hk, h | h⟩ := hmem <;> omega
    have hc3 : ([4 * a + 1, 5 * a + 2, 6 * a + 2] : List ℕ).count (3 * a + 1) = 0 := by
      simp only [List.count_cons, List.count_singleton, List.count_nil, beq_iff_eq,
        show ¬(4 * a + 1 = 3 * a + 1) by omega, show ¬(5 * a + 2 = 3 * a + 1) by omega,
        show ¬(6 * a + 2 = 3 * a + 1) by omega, if_false]
    have hc4 : (dSeg a).count (3 * a + 1) = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      rw [mem_dSeg] at hmem
      obtain h | ⟨k, hk, h | h⟩ := hmem <;> omega
    simp only [List.count_append, hc1, hc2, hc3, hc4]
  have hcountT : ((List.range (a - 1)).flatMap
      (fun k => [a - 1 - k, a - 1 - k + a])).count (3 * a + 1) = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    rw [mem_lTail] at hmem
    obtain ⟨k, hk, h | h⟩ := hmem <;> omega
  have hcount : (straightVals a).count (3 * a + 1) = 1 := by
    rw [hP]
    simp only [List.count_append, List.count_cons, List.count_singleton, hcountP, hcountT]
    simp only [beq_iff_eq, show ¬(2 * a = 3 * a + 1) by omega, show ¬(0 = 3 * a + 1) by omega,
      show ¬(a = 3 * a + 1) by omega, show ¬(2 * a + 1 = 3 * a + 1) by omega, if_false, if_true,
      List.count_nil]
  have hcountL : (s ++ [3 * a + 1, 4 * a + 1] ++ tt).count (3 * a + 1) =
      s.count (3 * a + 1) + 1 + tt.count (3 * a + 1) := by
    simp only [List.count_append, List.count_cons, List.count_singleton]
    simp only [beq_iff_eq, show ¬(4 * a + 1 = 3 * a + 1) by omega,
      show ¬(2 * a = 3 * a + 1) by omega, if_false, if_true, List.count_nil]
  rw [hst, hcount] at hcountL
  have hcs : s.count (3 * a + 1) = 0 := by omega
  by_cases hlt : s.length < ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
      dSeg a).length
  · have hmem : (straightVals a)[s.length]? = some (3 * a + 1) := by
      have h1 : (s ++ [3 * a + 1, 4 * a + 1] ++ tt)[s.length]? = some (3 * a + 1) := by
        rw [List.append_assoc]
        rw [List.getElem?_append_right (by simp [List.length_append]), Nat.sub_self]
        rfl
      rwa [hst] at h1
    have hmemP : (([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++ dSeg a) ++
        ([3 * a + 1, 2 * a] ++ (List.range (a - 1)).flatMap
        (fun k => [a - 1 - k, a - 1 - k + a])))[s.length]? = some (3 * a + 1) := by
      rw [← List.append_assoc, ← hP]
      exact hmem
    rw [List.getElem?_append_left (by omega)] at hmemP
    have hmem2 : 3 * a + 1 ∈ ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
        dSeg a) := List.mem_of_getElem? hmemP
    rw [List.count_eq_zero] at hcountP
    exact hcountP hmem2
  · by_cases heq : s.length = ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
        dSeg a).length
    · have hmem : (straightVals a)[s.length + 1]? = some (4 * a + 1) := by
        have h1 : (s ++ [3 * a + 1, 4 * a + 1] ++ tt)[s.length + 1]? = some (4 * a + 1) := by
          rw [List.append_assoc]
          rw [List.getElem?_append_right (by simp [List.length_append])]
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
          rfl
        rwa [hst] at h1
      have hmemP : (([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++ dSeg a) ++
          ([3 * a + 1, 2 * a] ++ (List.range (a - 1)).flatMap
          (fun k => [a - 1 - k, a - 1 - k + a])))[s.length + 1]? = some (4 * a + 1) := by
        rw [← List.append_assoc, ← hP]
        exact hmem
      have hle : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
          dSeg a).length ≤ s.length + 1 := by omega
      rw [List.getElem?_append_right hle, heq, Nat.add_sub_cancel_left] at hmemP
      have h2 : ([3 * a + 1, 2 * a] ++ (List.range (a - 1)).flatMap
          (fun k => [a - 1 - k, a - 1 - k + a]))[1]? = some (2 * a) := rfl
      have h3 := Option.some.inj (h2.symm.trans hmemP)
      omega
    · have hmem : (straightVals a)[([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
          dSeg a).length]? = some (3 * a + 1) := by
        rw [hP, List.append_assoc]
        rw [List.getElem?_append_right (by omega), Nat.sub_self]
        rfl
      have hmemS : (s ++ [3 * a + 1, 4 * a + 1] ++ tt)[([0, a, 2 * a + 1] ++ mSeg a ++
          [4 * a + 1, 5 * a + 2, 6 * a + 2] ++ dSeg a).length]? = some (3 * a + 1) := by
        rw [hst]
        exact hmem
      have hlt4 : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
          dSeg a).length < s.length := by omega
      rw [List.append_assoc, List.getElem?_append_left hlt4] at hmemS
      have hmem2 : 3 * a + 1 ∈ s := List.mem_of_getElem? hmemS
      have hpos : 0 < s.count (3 * a + 1) := (List.count_pos_iff).mpr hmem2
      omega

/-- Mirror of `straightVals_not_infix` for the reversed pair. -/
theorem straightVals_not_infix' {a : ℕ} (ha : 3 ≤ a) :
    ¬ ([4 * a + 1, 3 * a + 1] <:+: straightVals a) := by
  intro h
  obtain ⟨s, tt, hst⟩ := h
  have hP : straightVals a = ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
      dSeg a) ++ [3 * a + 1, 2 * a] ++
      (List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a]) := by
    unfold straightVals
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
  have hcountP : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
      dSeg a).count (3 * a + 1) = 0 := by
    have hc1 : ([0, a, 2 * a + 1] : List ℕ).count (3 * a + 1) = 0 := by
      simp only [List.count_cons, List.count_singleton, List.count_nil, beq_iff_eq,
        show ¬(0 = 3 * a + 1) by omega, show ¬(a = 3 * a + 1) by omega,
        show ¬(2 * a + 1 = 3 * a + 1) by omega, if_false]
    have hc2 : (mSeg a).count (3 * a + 1) = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      rw [mem_mSeg] at hmem
      obtain ⟨k, hk, h | h⟩ := hmem <;> omega
    have hc3 : ([4 * a + 1, 5 * a + 2, 6 * a + 2] : List ℕ).count (3 * a + 1) = 0 := by
      simp only [List.count_cons, List.count_singleton, List.count_nil, beq_iff_eq,
        show ¬(4 * a + 1 = 3 * a + 1) by omega, show ¬(5 * a + 2 = 3 * a + 1) by omega,
        show ¬(6 * a + 2 = 3 * a + 1) by omega, if_false]
    have hc4 : (dSeg a).count (3 * a + 1) = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      rw [mem_dSeg] at hmem
      obtain h | ⟨k, hk, h | h⟩ := hmem <;> omega
    simp only [List.count_append, hc1, hc2, hc3, hc4]
  have hcountT : ((List.range (a - 1)).flatMap
      (fun k => [a - 1 - k, a - 1 - k + a])).count (3 * a + 1) = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    rw [mem_lTail] at hmem
    obtain ⟨k, hk, h | h⟩ := hmem <;> omega
  have hcount : (straightVals a).count (3 * a + 1) = 1 := by
    rw [hP]
    simp only [List.count_append, List.count_cons, List.count_singleton, hcountP, hcountT]
    simp only [beq_iff_eq, show ¬(2 * a = 3 * a + 1) by omega, show ¬(0 = 3 * a + 1) by omega,
      show ¬(a = 3 * a + 1) by omega, show ¬(2 * a + 1 = 3 * a + 1) by omega, if_false, if_true,
      List.count_nil]
  have hcountL : (s ++ [4 * a + 1, 3 * a + 1] ++ tt).count (3 * a + 1) =
      s.count (3 * a + 1) + 1 + tt.count (3 * a + 1) := by
    simp only [List.count_append, List.count_cons, List.count_singleton]
    simp only [beq_iff_eq, show ¬(4 * a + 1 = 3 * a + 1) by omega,
      show ¬(2 * a = 3 * a + 1) by omega, if_false, if_true, List.count_nil]
  rw [hst, hcount] at hcountL
  have hcs : s.count (3 * a + 1) = 0 := by omega
  by_cases hlt : s.length + 1 < ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
      dSeg a).length
  · have hmem : (straightVals a)[s.length + 1]? = some (3 * a + 1) := by
      have h1 : (s ++ [4 * a + 1, 3 * a + 1] ++ tt)[s.length + 1]? = some (3 * a + 1) := by
        rw [List.append_assoc]
        rw [List.getElem?_append_right (by simp [List.length_append])]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
        rfl
      rwa [hst] at h1
    have hmemP : (([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++ dSeg a) ++
        ([3 * a + 1, 2 * a] ++ (List.range (a - 1)).flatMap
        (fun k => [a - 1 - k, a - 1 - k + a])))[s.length + 1]? = some (3 * a + 1) := by
      rw [← List.append_assoc, ← hP]
      exact hmem
    have hlt2 : s.length + 1 < ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
        dSeg a).length := by omega
    rw [List.getElem?_append_left hlt2] at hmemP
    have hmem2 : 3 * a + 1 ∈ ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
        dSeg a) := List.mem_of_getElem? hmemP
    rw [List.count_eq_zero] at hcountP
    exact hcountP hmem2
  · by_cases heq : s.length + 1 = ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
        dSeg a).length + 1
    · have hmem : (straightVals a)[s.length + 1]? = some (3 * a + 1) := by
        have h1 : (s ++ [4 * a + 1, 3 * a + 1] ++ tt)[s.length + 1]? = some (3 * a + 1) := by
          rw [List.append_assoc]
          rw [List.getElem?_append_right (by simp [List.length_append])]
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
          rfl
        rwa [hst] at h1
      have hmemP : (([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++ dSeg a) ++
          ([3 * a + 1, 2 * a] ++ (List.range (a - 1)).flatMap
          (fun k => [a - 1 - k, a - 1 - k + a])))[s.length + 1]? = some (3 * a + 1) := by
        rw [← List.append_assoc, ← hP]
        exact hmem
      have hle : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
          dSeg a).length ≤ s.length + 1 := by omega
      rw [List.getElem?_append_right hle, heq, Nat.add_sub_cancel_left] at hmemP
      have h2 : ([3 * a + 1, 2 * a] ++ (List.range (a - 1)).flatMap
          (fun k => [a - 1 - k, a - 1 - k + a]))[1]? = some (2 * a) := rfl
      have h3 := Option.some.inj (h2.symm.trans hmemP)
      omega
    · have hmem : (straightVals a)[([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
          dSeg a).length]? = some (3 * a + 1) := by
        rw [hP, List.append_assoc]
        rw [List.getElem?_append_right (by omega), Nat.sub_self]
        rfl
      have hmemS : (s ++ [4 * a + 1, 3 * a + 1] ++ tt)[([0, a, 2 * a + 1] ++ mSeg a ++
          [4 * a + 1, 5 * a + 2, 6 * a + 2] ++ dSeg a).length]? = some (3 * a + 1) := by
        rw [hst]
        exact hmem
      by_cases hcase : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
          dSeg a).length = s.length + 1
      · have hmem0 : (straightVals a)[s.length]? = some (4 * a + 1) := by
          have h1 : (s ++ [4 * a + 1, 3 * a + 1] ++ tt)[s.length]? = some (4 * a + 1) := by
            rw [List.append_assoc]
            rw [List.getElem?_append_right (by simp [List.length_append]), Nat.sub_self]
            rfl
          rwa [hst] at h1
        rw [hP] at hmem0
        have hlast : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
            dSeg a).getLast? = some (4 * a + 2) := by
          have hdlast : (dSeg a).getLast? = some (4 * a + 2) := by
            unfold dSeg
            rw [List.getLast?_append_of_ne_nil _ (pairs_ne_nil (a - 1) (by omega)),
              pairs_getLast (f := fun k => 6 * a + 1 - k) (g := fun k => 5 * a - k) (a - 1) (by omega)]
            congr 1
            omega
          rw [List.getLast?_append_of_ne_nil _ (dSeg_ne_nil ha)]
          exact hdlast
        have hge : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
            dSeg a)[s.length]? = some (4 * a + 1) := by
          have h4 : (([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a) ++ ([3 * a + 1, 2 * a] ++ (List.range (a - 1)).flatMap
              (fun k => [a - 1 - k, a - 1 - k + a])))[s.length]? =
              ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a)[s.length]? :=
List.getElem?_append_left (i := s.length) (by
              have hlen2 : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
                  dSeg a).length = s.length + 1 := hcase
              omega)
          rw [List.append_assoc] at hmem0
          rw [h4] at hmem0
          exact hmem0
        have hidx : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
            dSeg a)[s.length]? = some (4 * a + 2) := by
          have h3 : s.length = ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).length - 1 := by omega
          have hne : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a) ≠ [] := by
            simp only [ne_eq, List.append_eq_nil_iff]
            rintro ⟨⟨h1, -⟩, -, -⟩
          have h2 : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).getLast? = some (([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).getLast hne) := List.getLast?_eq_some_getLast hne
          rw [hlast] at h2
          have h5 : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).getLast hne = 4 * a + 2 := Option.some.inj h2.symm
          have hposlen : 0 < ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).length := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          have hlt9 : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).length - 1 < ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).length := by omega
          have h6 : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a)[([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).length - 1]'hlt9 =
              ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).getLast hne :=
            (List.getLast_eq_getElem (l := ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++ dSeg a)) hne).symm
          have h8 : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a)[([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).length - 1]'hlt9 = 4 * a + 2 := by
            rw [h6, h5]
          rw [h3]
          rw [List.getElem?_eq_getElem (h := hlt9)]
          rw [h8]
        have h10 : (4 * a + 1 : ℕ) = 4 * a + 2 := Option.some.inj (hge.symm.trans hidx)
        exact absurd h10 (by omega)
      · have hlt4 : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
            dSeg a).length < s.length := by
          have hle1 : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).length ≤ s.length + 1 := Nat.le_of_not_lt hlt
          have hne1 : ([0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++
              dSeg a).length ≠ s.length := by
            intro hcon
            exact heq (congrArg (· + 1) hcon.symm)
          omega
        rw [List.append_assoc, List.getElem?_append_left hlt4] at hmemS
        have hmem2 : 3 * a + 1 ∈ s := List.mem_of_getElem? hmemS
        have hpos : 0 < s.count (3 * a + 1) := (List.count_pos_iff).mpr hmem2
        omega

/-- `T_straight` is a tour not using the edge `(3a+1, 4a+1)`
(vertex `3a+1` has neighbours `4a+2` and `2a`). -/
theorem straight_isTour_notMem (ha : 3 ≤ a) :
    ∃ E : Finset (Sym2 (Fin (6 * a + 3))), IsTour (piGraph a (a + 1) (6 * a + 3)) E ∧
      s(⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩) ∉ E := by
  have hne : straightList a ha ≠ [] := by
    intro hnil
    unfold straightList at hnil
    rw [List.pmap_eq_nil_iff] at hnil
    have := straightVals_length ha
    rw [hnil] at this
    simp at this
  have hchain : (straightList a ha).IsChain (piGraph a (a + 1) (6 * a + 3)).Adj :=
    chain_pmap_fin (by omega) (straightVals_chain ha) _
  have hclose : (piGraph a (a + 1) (6 * a + 3)).Adj
      ((straightList a ha).getLast hne) ((straightList a ha).head hne) := by
    have hgl : ((straightList a ha).getLast hne).val = a + 1 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (straightVals_getLast ha)
    have hhd : ((straightList a ha).head hne).val = 0 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).head hne).val = 0
      exact (head_pmap_fin_val _ _ (by simp [straightVals]) _).trans (show (straightVals a).head _ = 0 from rfl)
    rw [piGraph_adj]
    refine ⟨?_, Or.inr (Or.inr (Or.inr (by omega)))⟩
    intro heq
    have := congrArg Fin.val heq
    omega
  refine ⟨cycleEdges (straightList a ha) hne hchain hclose,
    isTour_of_listCycle hne hchain hclose
      (nodup_pmap_fin (straightVals_nodup ha) _)
      (by unfold straightList; rw [List.length_pmap]; exact straightVals_length ha)
      (by omega), ?_⟩
  apply notMem_cycleEdges hne hchain hclose
  · intro hin
    have hval := infix_pmap_fin _ hin
    exact straightVals_not_infix ha hval
  · intro hin
    have hval := infix_pmap_fin _ hin
    exact straightVals_not_infix' ha hval
  · intro hcon
    have hgl : ((straightList a ha).getLast hne).val = a + 1 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (straightVals_getLast ha)
    have h1 : 3 * a + 1 = ((straightList a ha).getLast hne).val := congrArg Fin.val hcon.1
    omega
  · intro hcon
    have hgl : ((straightList a ha).getLast hne).val = a + 1 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (straightVals_getLast ha)
    have h1 : 4 * a + 1 = ((straightList a ha).getLast hne).val := congrArg Fin.val hcon.1
    omega

/-- Threshold existence for `a = 2` is in `Leaper_Diag2.diag2_two_at`; the
uniform statement for `a ≥ 3` is the pair above. -/
theorem diag_two_at_threshold (ha : 3 ≤ a) :
    ∃ E₁ E₂ : Finset (Sym2 (Fin (6 * a + 3))),
      IsTour (piGraph a (a + 1) (6 * a + 3)) E₁ ∧
      IsTour (piGraph a (a + 1) (6 * a + 3)) E₂ ∧ E₁ ≠ E₂ := by
  obtain ⟨E₁, h₁, hmem₁⟩ := turn_isTour ha
  obtain ⟨E₂, h₂, hmem₂⟩ := straight_isTour_notMem ha
  refine ⟨E₁, E₂, h₁, h₂, ?_⟩
  intro heq
  exact hmem₂ (heq ▸ hmem₁)

/-! ## Forcing at the threshold -/

/-- Family `(X,X)` forcing: the two equations (E1), (E2)
leave only `(X,X,X)` (→ `T_turn`, a tour) and `(Y,Y,Y)` (killed by `(T3s)`).
Conclusion used downstream: a tour in family `(X,X)` equals `T_turn`'s edge set. -/
theorem diagThresh_XX_tour {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (hdeg : ∀ v : Fin (6 * a + 3), degIn E v = 2)
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) (ha : 3 ≤ a)
    (hphi : indA E a (2 * a) = 1 ∧ indB E (a + 1) (2 * a) = 0)
    (hpsi : indA E a (2 * a + 1) = 1 ∧ indB E (a + 1) (2 * a + 1) = 0) :
    s(⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩) ∈ E := by
  have hsub := tour_subset_edgeFinset htour
  have hleft := diag_tour_left_end hdeg htour (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
  have hB3 := diag_B3_XX hdeg hsub ha (by omega) hzero hphi hpsi hrun
  obtain ⟨hbin, hrun3⟩ := hB3
  have hsum0 := hbin 0 (by rw [Finset.mem_range]; omega)
  have hsum1 := hbin 1 (by rw [Finset.mem_range]; omega)
  have hsum2 := hbin 2 (by rw [Finset.mem_range]; omega)
  simp only [Nat.add_zero] at hsum0
  have hW'c := diag_Wprime_cases hdeg hsub (by omega) (by omega)
  have hW'v := diag_Wprime_tour_values hdeg htour (by omega) (by omega)
  obtain ⟨hy1, hx0, hy2, hx3⟩ := hW'v
  have hx41 : indA E a (4 * a + 1) = 0 := by
    rcases hW'c with ⟨-, hA⟩ | ⟨-, -, -, -, h41⟩
    · omega
    · rwa [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at h41
  rw [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at hy1
  rw [show 6 * a + 3 - 2 * a - 1 = 4 * a + 2 by omega] at hx0 hy2
  rw [show 6 * a + 3 - 2 * a = 4 * a + 3 by omega] at hx3
  have hy3am1 : indB E (a + 1) (3 * a - 1) = 1 := by
    have h1 := (hrun (a - 1) (by rw [Finset.mem_Ico]; omega)).2
    rwa [show 2 * a + (a - 1) = 3 * a - 1 by omega] at h1
  have hle : ∀ i : ℕ, indA E a i ≤ 1 ∧ indB E (a + 1) i ≤ 1 :=
    fun i => ⟨indA_le_one a i, indB_le_one (a + 1) i⟩
  have hs4a : indA E a (3 * a) + indB E (a + 1) (3 * a - 1) +
      indA E a (4 * a) + indB E (a + 1) (4 * a) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a), show 4 * a - a = 3 * a by omega,
      if_pos (by omega : a + 1 ≤ 4 * a),
      show 4 * a - (a + 1) = 3 * a - 1 by omega] at hs
    exact hs
  have hs4a1 : indA E a (3 * a + 1) + indB E (a + 1) (3 * a) +
      indA E a (4 * a + 1) + indB E (a + 1) (4 * a + 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 1), show 4 * a + 1 - a = 3 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 1),
      show 4 * a + 1 - (a + 1) = 3 * a by omega] at hs
    exact hs
  have hs4a2 : indA E a (3 * a + 2) + indB E (a + 1) (3 * a + 1) +
      indA E a (4 * a + 2) + indB E (a + 1) (4 * a + 2) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 2) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 2), show 4 * a + 2 - a = 3 * a + 2 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 2),
      show 4 * a + 2 - (a + 1) = 3 * a + 1 by omega] at hs
    exact hs
  have hs4a3 : indA E a (3 * a + 3) + indB E (a + 1) (3 * a + 2) +
      indA E a (4 * a + 3) + indB E (a + 1) (4 * a + 3) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 3) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 3), show 4 * a + 3 - a = 3 * a + 3 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 3),
      show 4 * a + 3 - (a + 1) = 3 * a + 2 by omega] at hs
    exact hs
  have hs5am1 : indA E a (4 * a - 1) + indB E (a + 1) (4 * a - 2) +
      indA E a (5 * a - 1) + indB E (a + 1) (5 * a - 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a - 1) (by omega)
    rw [if_pos (by omega : a ≤ 5 * a - 1), show 5 * a - 1 - a = 4 * a - 1 by omega,
      if_pos (by omega : a + 1 ≤ 5 * a - 1),
      show 5 * a - 1 - (a + 1) = 4 * a - 2 by omega] at hs
    exact hs
  have hs5a : indA E a (4 * a) + indB E (a + 1) (4 * a - 1) +
      indA E a (5 * a) + indB E (a + 1) (5 * a) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a) (by omega)
    rw [if_pos (by omega : a ≤ 5 * a), show 5 * a - a = 4 * a by omega,
      if_pos (by omega : a + 1 ≤ 5 * a),
      show 5 * a - (a + 1) = 4 * a - 1 by omega] at hs
    exact hs
  have hs5a1 : indA E a (4 * a + 1) + indB E (a + 1) (4 * a) +
      indA E a (5 * a + 1) + indB E (a + 1) (5 * a + 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 5 * a + 1), show 5 * a + 1 - a = 4 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 5 * a + 1),
      show 5 * a + 1 - (a + 1) = 4 * a by omega] at hs
    exact hs
  have ht6a : indA E a (5 * a) + indB E (a + 1) (5 * a - 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 6 * a) (by omega)
    rw [if_pos (by omega : a ≤ 6 * a), show 6 * a - a = 5 * a by omega,
      if_pos (by omega : a + 1 ≤ 6 * a),
      show 6 * a - (a + 1) = 5 * a - 1 by omega] at hs
    have hxout : indA E a (6 * a) = 0 := by
      unfold indA
      rw [dif_neg (by omega : ¬ 6 * a + a < 6 * a + 3)]
    have hyout : indB E (a + 1) (6 * a) = 0 := by
      unfold indB
      rw [dif_neg (by omega : ¬ 6 * a + (a + 1) < 6 * a + 3)]
    omega
  have ht6a1 : indA E a (5 * a + 1) + indB E (a + 1) (5 * a) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 6 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 6 * a + 1), show 6 * a + 1 - a = 5 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 6 * a + 1),
      show 6 * a + 1 - (a + 1) = 5 * a by omega] at hs
    have hxout : indA E a (6 * a + 1) = 0 := by
      unfold indA
      rw [dif_neg (by omega : ¬ 6 * a + 1 + a < 6 * a + 3)]
    have hyout : indB E (a + 1) (6 * a + 1) = 0 := by
      unfold indB
      rw [dif_neg (by omega : ¬ 6 * a + 1 + (a + 1) < 6 * a + 3)]
    omega
  have ht6a2 : indA E a (5 * a + 2) + indB E (a + 1) (5 * a + 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 6 * a + 2) (by omega)
    rw [if_pos (by omega : a ≤ 6 * a + 2), show 6 * a + 2 - a = 5 * a + 2 by omega,
      if_pos (by omega : a + 1 ≤ 6 * a + 2),
      show 6 * a + 2 - (a + 1) = 5 * a + 1 by omega] at hs
    have hxout : indA E a (6 * a + 2) = 0 := by
      unfold indA
      rw [dif_neg (by omega : ¬ 6 * a + 2 + a < 6 * a + 3)]
    have hyout : indB E (a + 1) (6 * a + 2) = 0 := by
      unfold indB
      rw [dif_neg (by omega : ¬ 6 * a + 2 + (a + 1) < 6 * a + 3)]
    omega
  -- Bounds for every atom appearing below.
  have hb : ∀ i : ℕ, indA E a i ≤ 1 ∧ indB E (a + 1) i ≤ 1 := hle
  -- `y_{5a-1} = 1` for `a ≥ 5` (run past `0` at `5a-1`) and `a = 3`
  -- (`5a-1 = 4a+2`, the W′ pair). At `a = 4` it is `0` in row `(Y,Y,Y)`
  -- (handled in the kill branch below via `hs5am1`).
  have hy5am1 : 5 ≤ a ∨ a = 3 → indB E (a + 1) (5 * a - 1) = 1 := by
    intro hcase
    by_cases ha5 : 5 ≤ a
    · have hx1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).1
      have hy2 := (hrun3 (a - 2) (by rw [Finset.mem_Ico]; omega)).2
      rw [show 3 * a + (a - 1) = 4 * a - 1 by omega] at hx1
      rw [show 3 * a + (a - 2) = 4 * a - 2 by omega] at hy2
      have hb1 : indA E a (5 * a - 1) ≤ 1 := (hb _).1
      have hb2 : indB E (a + 1) (5 * a - 1) ≤ 1 := (hb _).2
      omega
    · have ha3 : a = 3 := by omega
      subst ha3
      have hidx : (5 * (3 : ℕ) - 1) = 4 * 3 + 2 := by omega
      rwa [hidx]
  by_cases htheta0 : indA E a (3 * a) = 1
  · -- θ₀ = X: (E2) forces θ₁ = X, i.e. `x_{3a+1} = 1`.
    have hx31 : indA E a (3 * a + 1) = 1 := by
      have hb1 : indA E a (4 * a + 1) ≤ 1 := (hb _).1
      have hb2 : indB E (a + 1) (4 * a + 1) ≤ 1 := (hb _).2
      have hb3 : indA E a (3 * a + 1) ≤ 1 := (hb _).1
      have hb4 : indB E (a + 1) (3 * a) ≤ 1 := (hb _).2
      omega
    have hmem := (indA_eq_one_iff (n := 6 * a + 3) (show 3 * a + 1 + a < 6 * a + 3 by omega)).mp hx31
    have heq : (⟨3 * a + 1, by omega⟩ : Fin (6 * a + 3)) =
        ⟨3 * a + 1, by omega⟩ := rfl
    have heq2 : (⟨3 * a + 1 + a, by omega⟩ : Fin (6 * a + 3)) =
        ⟨4 * a + 1, by omega⟩ := by
      congr 1
      omega
    rw [heq2] at hmem
    exact hmem
  · -- θ₀ = Y: (E1),(E2) force (Y,Y,Y), killed by (T3s).
    exfalso
    have hb5a : indA E a (5 * a) ≤ 1 := (hb _).1
    have hb5a1x : indA E a (5 * a + 1) ≤ 1 := (hb _).1
    have hb5a1y : indB E (a + 1) (5 * a + 1) ≤ 1 := (hb _).2
    have hb5a2x : indA E a (5 * a + 2) ≤ 1 := (hb _).1
    have hb4ax : indA E a (4 * a) ≤ 1 := (hb _).1
    have hb4ay : indB E (a + 1) (4 * a) ≤ 1 := (hb _).2
    have hb4a1x : indA E a (4 * a + 1) ≤ 1 := (hb _).1
    have hb4a1y : indB E (a + 1) (4 * a + 1) ≤ 1 := (hb _).2
    have hb4a2x : indA E a (4 * a + 2) ≤ 1 := (hb _).1
    have hb4a2y : indB E (a + 1) (4 * a + 2) ≤ 1 := (hb _).2
    have hb4a3x : indA E a (4 * a + 3) ≤ 1 := (hb _).1
    have hb4a3y : indB E (a + 1) (4 * a + 3) ≤ 1 := (hb _).2
    have hb5am1x : indA E a (5 * a - 1) ≤ 1 := (hb _).1
    have hb3ax : indA E a (3 * a) ≤ 1 := (hb _).1
    have hb3ay : indB E (a + 1) (3 * a) ≤ 1 := (hb _).2
    have hb3a1x : indA E a (3 * a + 1) ≤ 1 := (hb _).1
    have hb3a1y : indB E (a + 1) (3 * a + 1) ≤ 1 := (hb _).2
    have hb3a2x : indA E a (3 * a + 2) ≤ 1 := (hb _).1
    have hb3a2y : indB E (a + 1) (3 * a + 2) ≤ 1 := (hb _).2
    have hb3a3y : indB E (a + 1) (3 * a + 3) ≤ 1 := (hb _).2
    have hy4am1v : indB E (a + 1) (4 * a - 1) ≤ 1 := (hb _).2
    have hx3a3m1 : indA E a (4 * a - 1) ≤ 1 := (hb _).1
    have hy4am2 : indB E (a + 1) (4 * a - 2) ≤ 1 := (hb _).2
    by_cases ha5 : 5 ≤ a
    · -- (Y,Y,Y), a ≥ 5: run pasts force B₄=(b4,Y,Y,X,11...); (T3s) kills.
      have hy5 := hy5am1 (Or.inl ha5)
      have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
        have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
        rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
      have hx3a3 : indA E a (3 * a + 3) = 0 := by
        have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).1
        simpa using h1
      by_cases hx4a : indA E a (4 * a) = 1
      · omega
      · omega
    · by_cases ha4 : a = 4
      · -- (Y,Y,Y), a = 4: `y_{19} = 0` by the X choice at `4a+3` kills (T3s) at `6a`.
        subst ha4
        have hy4am1 : indB E (4 + 1) (4 * 4 - 1) = 0 := by
          have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).2
          simpa using h1
        have hx3a3 : indA E 4 (3 * 4 + 3) = 0 := by
          have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).1
          simpa using h1
        have hx15 : indA E 4 (4 * 4 - 1) = 0 := hx3a3
        have hx19 : indA E 4 (5 * 4 - 1) = 1 := hx3
        by_cases hx4a : indA E 4 (4 * 4) = 1
        · omega
        · omega
      · have ha3 : a = 3 := by omega
        subst ha3
        have hy5 := hy5am1 (Or.inr rfl)
        by_cases hx4a : indA E 3 (4 * 3) = 1
        · omega
        · omega

/-- Family `(Y,Y)` forcing: `θ = X` contradicts (`*`)
(mirror (A), disconnected); `θ = Y` gives `T_straight`. -/
theorem diagThresh_YY_tour {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (hdeg : ∀ v : Fin (6 * a + 3), degIn E v = 2)
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) (ha : 3 ≤ a)
    (hphi : indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1)
    (hpsi : indA E a (2 * a + 1) = 0 ∧ indB E (a + 1) (2 * a + 1) = 1) :
    s(⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩) ∉ E := by
  have hsub := tour_subset_edgeFinset htour
  have hleft := diag_tour_left_end hdeg htour (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
  have hB3 := diag_B3_YY hdeg hsub ha (by omega) hzero hphi hpsi hrun
  obtain ⟨hx3a, hy3a, htheta, hrun3⟩ := hB3
  have hW' := diag_Wprime_tour_values hdeg htour (by omega) (by omega)
  obtain ⟨hy1, hx0, hy2, hx3⟩ := hW'
  rw [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at hy1
  rw [show 6 * a + 3 - 2 * a - 1 = 4 * a + 2 by omega] at hx0 hy2
  have hy3am1 : indB E (a + 1) (3 * a - 1) = 1 := by
    have h1 := (hrun (a - 1) (by rw [Finset.mem_Ico]; omega)).2
    rwa [show 2 * a + (a - 1) = 3 * a - 1 by omega] at h1
  have hs4a1 : indA E a (3 * a + 1) + indB E (a + 1) (3 * a) +
      indA E a (4 * a + 1) + indB E (a + 1) (4 * a + 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 1), show 4 * a + 1 - a = 3 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 1),
      show 4 * a + 1 - (a + 1) = 3 * a by omega] at hs
    exact hs
  rcases htheta with ⟨hth1, hth2⟩ | ⟨hth1, hth2⟩
  · -- θ = X contradicts `y_{4a+1} = 1` from W′.
    exfalso
    have hb : indA E a (4 * a + 1) ≤ 1 := indA_le_one a _
    omega
  · -- θ = Y: `x_{3a+1} = 0`, so the edge is absent.
    intro hmem
    have hx31 : indA E a (3 * a + 1) = 1 := by
      rw [(indA_eq_one_iff (n := 6 * a + 3) (show 3 * a + 1 + a < 6 * a + 3 by omega))]
      have heq2 : (⟨3 * a + 1 + a, by omega⟩ : Fin (6 * a + 3)) =
          ⟨4 * a + 1, by omega⟩ := by
        congr 1
        omega
      rw [heq2]
      exact hmem
    omega

/-- Family `(X,Y)` stub closure: the component of `0` is
exactly `[0,4a] \ {3a+1}`, proper, hence this row is never a tour. -/
theorem diagThresh_XY_not_tour {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (hdeg : ∀ v : Fin (6 * a + 3), degIn E v = 2)
    (ha : 3 ≤ a)
    (hsub : E ⊆ (piGraph a (a + 1) (6 * a + 3)).edgeFinset)
    (hphi : indA E a (2 * a) = 1 ∧ indB E (a + 1) (2 * a) = 0)
    (hpsi : indA E a (2 * a + 1) = 0 ∧ indB E (a + 1) (2 * a + 1) = 1)
    (htheta : indA E a (3 * a) = 1) :
    ∃ S : Finset (Fin (6 * a + 3)), S.Nonempty ∧ (∃ v, v ∉ S) ∧
      ∀ u ∈ S, ∀ v, s(u, v) ∈ E → v ∈ S := by
  have hW := diag_W_cases hdeg hsub (by omega) (by omega)
  obtain ⟨hxB, hyB, hzero⟩ : indA E a a = 0 ∧ indB E (a + 1) a = 1 ∧
      (∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0) := by
    rcases hW with ⟨-, -, -, hx2a, -⟩ | ⟨h1, h2, h3⟩
    · omega
    · exact ⟨h1, h2, h3⟩
  have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
  have hB3 := diag_B3_XY hdeg hsub ha (by omega) hzero hphi hpsi hrun
  obtain ⟨hth, hx31, hy31, hrun3⟩ := hB3
  have hy3a : indB E (a + 1) (3 * a) = 0 := by
    rcases hth with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hx4a0 : indA E a (4 * a) = 0 ∧ indB E (a + 1) (4 * a) = 0 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a) (by omega)
    have hy3am1 : indB E (a + 1) (3 * a - 1) = 1 := by
      have h1 := (hrun (a - 1) (by rw [Finset.mem_Ico]; omega)).2
      rwa [show 2 * a + (a - 1) = 3 * a - 1 by omega] at h1
    rw [if_pos (by omega : a ≤ 4 * a), show 4 * a - a = 3 * a by omega,
      if_pos (by omega : a + 1 ≤ 4 * a),
      show 4 * a - (a + 1) = 3 * a - 1 by omega, hy3am1, htheta] at hs
    have h1 := indA_le_one (E := E) a (4 * a)
    have h2 := indB_le_one (E := E) (a + 1) (4 * a)
    omega
  refine ⟨Finset.univ.filter (fun v => v.val ≤ 4 * a ∧ v.val ≠ 3 * a + 1), ?_, ?_, ?_⟩
  · exact ⟨⟨0, by omega⟩, by simp⟩
  · refine ⟨⟨3 * a + 1, by omega⟩, ?_⟩
    simp
  · intro u hu v hv
    rw [Finset.mem_filter] at hu ⊢
    obtain ⟨-, hu1, hu2⟩ := hu
    have hedges := hsub hv
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hedges
    rw [piGraph_adj] at hedges
    obtain ⟨-, hdiff⟩ := hedges
    -- Each of the four val relations: target in S by bounds, or impossible by
    -- an indicator value (converted via indA/indB_eq_one_iff).
    have hmemS : ∀ w : Fin (6 * a + 3), w.val ≤ 4 * a → w.val ≠ 3 * a + 1 →
        w ∈ Finset.univ.filter (fun v => v.val ≤ 4 * a ∧ v.val ≠ 3 * a + 1) := by
      intro w h1 h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1, h2⟩
    -- indicator value from an edge in E (forward direction)
    have hI : s(u, v) ∈ E →
        (u.val + a = v.val → indA E a u.val = 1) ∧
        (u.val + (a + 1) = v.val → indB E (a + 1) u.val = 1) ∧
        (v.val + a = u.val → indA E a v.val = 1) ∧
        (v.val + (a + 1) = u.val → indB E (a + 1) v.val = 1) := by
      intro _
      have hvlt := v.isLt
      have hult := u.isLt
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hrel
        rw [indA_eq_one_iff (show u.val + a < 6 * a + 3 by omega)]
        convert hv using 2
        · exact Fin.ext hrel
      · intro hrel
        rw [indB_eq_one_iff (show u.val + (a + 1) < 6 * a + 3 by omega)]
        convert hv using 2
        · exact Fin.ext hrel
      · intro hrel
        rw [indA_eq_one_iff (show v.val + a < 6 * a + 3 by omega)]
        have hv2 : s(v, u) ∈ E := by
          rw [Sym2.eq_swap]
          exact hv
        convert hv2 using 2
        · exact Fin.ext hrel
      · intro hrel
        rw [indB_eq_one_iff (show v.val + (a + 1) < 6 * a + 3 by omega)]
        have hv2 : s(v, u) ∈ E := by
          rw [Sym2.eq_swap]
          exact hv
        convert hv2 using 2
        · exact Fin.ext hrel
    obtain ⟨hI1, hI2, hI3, hI4⟩ := hI hv
    rcases hdiff with h | h | h | h
    · -- v = u + a, x_u = 1
      have h1 : indA E a u.val = 1 := hI1 h
      by_cases hbad : v.val = 3 * a + 1
      · have huval : u.val = 2 * a + 1 := by omega
        have : indA E a (2 * a + 1) = 1 := by rwa [huval] at h1
        omega
      · by_cases hbig : 4 * a < v.val
        · by_cases hu3 : u.val = 3 * a + 1
          · omega
          · by_cases hu4 : u.val = 4 * a
            · have : indA E a (4 * a) = 1 := by rwa [hu4] at h1
              omega
            · have hrun31 := (hrun3 (u.val - 3 * a)
                (by rw [Finset.mem_Ico]; omega)).1
              rw [show 3 * a + (u.val - 3 * a) = u.val by omega] at hrun31
              omega
        · exact ⟨Finset.mem_univ v, by omega, hbad⟩
    · -- u = v + a, x_v = 1
      have h1 : indA E a v.val = 1 := hI3 h
      by_cases hbad : v.val = 3 * a + 1
      · omega
      · exact ⟨Finset.mem_univ v, by omega, hbad⟩
    · -- v = u + (a+1), y_u = 1
      have h1 : indB E (a + 1) u.val = 1 := hI2 h
      by_cases hbad : v.val = 3 * a + 1
      · have huval : u.val = 2 * a := by omega
        have : indB E (a + 1) (2 * a) = 1 := by rwa [huval] at h1
        omega
      · by_cases hbig : 4 * a < v.val
        · by_cases hu3 : u.val = 3 * a
          · have : indB E (a + 1) (3 * a) = 1 := by rwa [hu3] at h1
            omega
          · by_cases hu4 : u.val = 4 * a
            · have : indB E (a + 1) (4 * a) = 1 := by rwa [hu4] at h1
              omega
            · have hrun31 := (hrun3 (u.val - 3 * a)
                (by rw [Finset.mem_Ico]; omega)).2
              rw [show 3 * a + (u.val - 3 * a) = u.val by omega] at hrun31
              omega
        · exact ⟨Finset.mem_univ v, by omega, hbad⟩
    · -- u = v + (a+1), y_v = 1
      have h1 : indB E (a + 1) v.val = 1 := hI4 h
      by_cases hbad : v.val = 3 * a + 1
      · omega
      · exact ⟨Finset.mem_univ v, by omega, hbad⟩

/-- Family `(Y,X)` stub closure: the component of `0` is
exactly `[0,2a+1] ∪ {3a+1}`, proper, hence never a tour. -/
theorem diagThresh_YX_not_tour {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (hdeg : ∀ v : Fin (6 * a + 3), degIn E v = 2)
    (ha : 3 ≤ a)
    (hsub : E ⊆ (piGraph a (a + 1) (6 * a + 3)).edgeFinset)
    (hphi : indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1)
    (hpsi : indA E a (2 * a + 1) = 1 ∧ indB E (a + 1) (2 * a + 1) = 0) :
    ∃ S : Finset (Fin (6 * a + 3)), S.Nonempty ∧ (∃ v, v ∉ S) ∧
      ∀ u ∈ S, ∀ v, s(u, v) ∈ E → v ∈ S := by
  have hW := diag_W_cases hdeg hsub (by omega) (by omega)
  obtain ⟨hxB, hyB, hzero⟩ : indA E a a = 0 ∧ indB E (a + 1) a = 1 ∧
      (∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0) := by
    rcases hW with ⟨-, -, -, hx2a, hy2a⟩ | ⟨h1, h2, h3⟩
    · omega
    · exact ⟨h1, h2, h3⟩
  refine ⟨Finset.univ.filter (fun v => v.val ≤ 2 * a + 1 ∨ v.val = 3 * a + 1), ?_, ?_, ?_⟩
  · exact ⟨⟨0, by omega⟩, by simp⟩
  · refine ⟨⟨2 * a + 2, by omega⟩, ?_⟩
    simp
    omega
  · intro u hu v hv
    rw [Finset.mem_filter] at hu ⊢
    obtain ⟨-, huS⟩ := hu
    have hedges := hsub hv
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hedges
    rw [piGraph_adj] at hedges
    obtain ⟨-, hdiff⟩ := hedges
    have hmemS : ∀ w : Fin (6 * a + 3), w.val ≤ 2 * a + 1 ∨ w.val = 3 * a + 1 →
        w ∈ Finset.univ.filter (fun v => v.val ≤ 2 * a + 1 ∨ v.val = 3 * a + 1) := by
      intro w h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩
    have hI : s(u, v) ∈ E →
        (u.val + a = v.val → indA E a u.val = 1) ∧
        (u.val + (a + 1) = v.val → indB E (a + 1) u.val = 1) ∧
        (v.val + a = u.val → indA E a v.val = 1) ∧
        (v.val + (a + 1) = u.val → indB E (a + 1) v.val = 1) := by
      intro _
      have hvlt := v.isLt
      have hult := u.isLt
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hrel
        rw [indA_eq_one_iff (show u.val + a < 6 * a + 3 by omega)]
        convert hv using 2
        · exact Fin.ext hrel
      · intro hrel
        rw [indB_eq_one_iff (show u.val + (a + 1) < 6 * a + 3 by omega)]
        convert hv using 2
        · exact Fin.ext hrel
      · intro hrel
        rw [indA_eq_one_iff (show v.val + a < 6 * a + 3 by omega)]
        have hv2 : s(v, u) ∈ E := by
          rw [Sym2.eq_swap]
          exact hv
        convert hv2 using 2
        · exact Fin.ext hrel
      · intro hrel
        rw [indB_eq_one_iff (show v.val + (a + 1) < 6 * a + 3 by omega)]
        have hv2 : s(v, u) ∈ E := by
          rw [Sym2.eq_swap]
          exact hv
        convert hv2 using 2
        · exact Fin.ext hrel
    obtain ⟨hI1, hI2, hI3, hI4⟩ := hI hv
    have hB3 := diag_B3_YX hdeg hsub ha (by omega) hzero hphi hpsi
      (diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero)
    obtain ⟨hx3a, hy3a, hx31, hy31, hrun3⟩ := hB3
    rcases hdiff with h | h | h | h
    · -- v = u + a, x_u = 1
      have h1 : indA E a u.val = 1 := hI1 h
      by_cases hbad : v.val ≤ 2 * a + 1 ∨ v.val = 3 * a + 1
      · exact ⟨Finset.mem_univ v, hbad⟩
      · exfalso
        by_cases hu1 : u.val ≤ 2 * a + 1
        · by_cases hu2 : u.val = 2 * a
          · have : indA E a (2 * a) = 1 := by rwa [hu2] at h1
            omega
          · by_cases hu3 : u.val = 2 * a + 1
            · have : indA E a (2 * a + 1) = 1 := by rwa [hu3] at h1
              omega
            · have hz := (hzero u.val (by rw [Finset.mem_Ico]; omega)).1
              omega
        · have hu3 : u.val = 3 * a + 1 := by omega
          have : indA E a (3 * a + 1) = 1 := by rwa [hu3] at h1
          omega
    · -- u = v + a, x_v = 1: v < u so v in the low range
      have h1 : indA E a v.val = 1 := hI3 h
      by_cases hbad : v.val ≤ 2 * a + 1 ∨ v.val = 3 * a + 1
      · exact ⟨Finset.mem_univ v, hbad⟩
      · exfalso
        have hv1 : v.val ≤ 2 * a + 1 := by omega
        by_cases hv2 : v.val = 2 * a
        · have : indA E a (2 * a) = 1 := by rwa [hv2] at h1
          omega
        · by_cases hv3 : v.val = 2 * a + 1
          · have : indA E a (2 * a + 1) = 1 := by rwa [hv3] at h1
            omega
          · have hz := (hzero v.val (by rw [Finset.mem_Ico]; omega)).1
            omega
    · -- v = u + (a+1), y_u = 1
      have h1 : indB E (a + 1) u.val = 1 := hI2 h
      by_cases hbad : v.val ≤ 2 * a + 1 ∨ v.val = 3 * a + 1
      · exact ⟨Finset.mem_univ v, hbad⟩
      · exfalso
        by_cases hu1 : u.val ≤ 2 * a + 1
        · by_cases hu2 : u.val = 2 * a
          · omega
          · by_cases hu25 : u.val = 2 * a + 1
            · have : indB E (a + 1) (2 * a + 1) = 1 := by rwa [hu25] at h1
              omega
            · have hz := (hzero u.val (by rw [Finset.mem_Ico]; omega)).2
              omega
        · have hu3 : u.val = 3 * a + 1 := by omega
          have : indB E (a + 1) (3 * a + 1) = 1 := by rwa [hu3] at h1
          omega
    · -- u = v + (a+1), y_v = 1
      have h1 : indB E (a + 1) v.val = 1 := hI4 h
      by_cases hbad : v.val ≤ 2 * a + 1 ∨ v.val = 3 * a + 1
      · exact ⟨Finset.mem_univ v, hbad⟩
      · exfalso
        have hv1 : v.val ≤ 2 * a + 1 := by omega
        by_cases hv2 : v.val = 2 * a
        · omega
        · have hz := (hzero v.val (by rw [Finset.mem_Ico]; omega)).2
          omega

/-- `a = 3` threshold truncation: `5a-1 = 14 = 4a+2`,
so `y₁₄ = 1` comes from (`*`) directly, no run needed. -/
theorem diagThresh_a3_top :
    ∀ E : Finset (Sym2 (Fin 21)), (∀ v : Fin 21, degIn E v = 2) →
      E ⊆ (piGraph 3 4 21).edgeFinset →
      indA E 3 11 + indB E 4 10 = 0 → indA E 3 14 = 0 → indB E 4 14 = 1 := by
  intro E hdeg hsub hpast hx14
  have hs := diag_sweep_eq (a := 3) (n := 21) (E := E) (by omega) hdeg hsub 14 (by omega)
  rw [if_pos (by omega : (3:ℕ) ≤ 14), show 14 - 3 = 11 by omega,
    if_pos (by omega : (4:ℕ) ≤ 14), show 14 - 4 = 10 by omega,
    show (3 + 1 : ℕ) = 4 by omega] at hs
  have hy14le := indB_le_one (E := E) 4 14
  rw [hpast, hx14] at hs
  have hy2 : indB E 4 14 = 2 := by omega
  omega

/-- `a = 4` threshold truncation: `5a-1 = 19 = 4a+3`;
in row `(Y,Y,Y)` the `X` choice at `4a+3` gives `y₁₉ = 0`, killing `(T3s)` at
`6a` immediately. -/
theorem diagThresh_a4_top :
    ∀ E : Finset (Sym2 (Fin 27)), (∀ v : Fin 27, degIn E v = 2) →
      E ⊆ (piGraph 4 5 27).edgeFinset →
      indA E 4 15 + indB E 5 14 = 1 → indA E 4 19 = 1 → indB E 5 19 = 0 := by
  intro E hdeg hsub hpast hx19
  have hs := diag_sweep_eq (a := 4) (n := 27) (E := E) (by omega) hdeg hsub 19 (by omega)
  rw [if_pos (by omega : (4:ℕ) ≤ 19), show 19 - 4 = 15 by omega,
    if_pos (by omega : (5:ℕ) ≤ 19), show 19 - 5 = 14 by omega,
    show (4 + 1 : ℕ) = 5 by omega] at hs
  have hy19le := indB_le_one (E := E) 5 19
  omega

/-- Threshold classification, `a ≥ 3`: every tour at
`n = 6a+3` is `T_turn` or `T_straight`; in particular any two tours are separated
by the membership of `(3a+1, 4a+1)`. -/
theorem diagThresh_classify (ha : 3 ≤ a)
    {E₁ E₂ : Finset (Sym2 (Fin (6 * a + 3)))}
    (h₁ : IsTour (piGraph a (a + 1) (6 * a + 3)) E₁)
    (h₂ : IsTour (piGraph a (a + 1) (6 * a + 3)) E₂) :
    (s(⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩) ∈ E₁ ↔
     s(⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩) ∈ E₂) ∨ E₁ ≠ E₂ := by
  -- Family extraction for a tour: φ/ψ binary choices from sweeps at `2a, 2a+1`.
  have hfam : ∀ {E : Finset (Sym2 (Fin (6 * a + 3)))},
      IsTour (piGraph a (a + 1) (6 * a + 3)) E →
      (indA E a (2 * a) = 1 ∧ indB E (a + 1) (2 * a) = 0) ∨
      (indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1) := by
    intro E htour
    have hdeg := degEqTwo_of_tour htour
    have hsub := tour_subset_edgeFinset htour
    have hleft := diag_tour_left_end hdeg htour (by omega)
    obtain ⟨hxB, hyB, hzero⟩ := hleft
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a) (by omega)
    have hf := diag_forced_block hdeg hsub (by omega) (by omega)
    rw [if_pos (by omega : a ≤ 2 * a), show 2 * a - a = a by omega,
      if_pos (by omega : a + 1 ≤ 2 * a),
      show 2 * a - (a + 1) = a - 1 by omega, hxB, (hf (a - 1) (by omega)).2] at hs
    have h1 := indA_le_one (E := E) a (2 * a)
    have h2 := indB_le_one (E := E) (a + 1) (2 * a)
    by_cases hc : indA E a (2 * a) = 1
    · exact Or.inl ⟨hc, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have hfam2 : ∀ {E : Finset (Sym2 (Fin (6 * a + 3)))},
      IsTour (piGraph a (a + 1) (6 * a + 3)) E →
      (indA E a (2 * a + 1) = 1 ∧ indB E (a + 1) (2 * a + 1) = 0) ∨
      (indA E a (2 * a + 1) = 0 ∧ indB E (a + 1) (2 * a + 1) = 1) := by
    intro E htour
    have hdeg := degEqTwo_of_tour htour
    have hsub := tour_subset_edgeFinset htour
    have hleft := diag_tour_left_end hdeg htour (by omega)
    obtain ⟨hxB, hyB, hzero⟩ := hleft
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 2 * a + 1), show 2 * a + 1 - a = a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 2 * a + 1),
      show 2 * a + 1 - (a + 1) = a by omega, hyB,
      (hzero (a + 1) (by rw [Finset.mem_Ico]; omega)).1] at hs
    have h1 := indA_le_one (E := E) a (2 * a + 1)
    have h2 := indB_le_one (E := E) (a + 1) (2 * a + 1)
    by_cases hc : indA E a (2 * a + 1) = 1
    · exact Or.inl ⟨hc, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  -- Membership determination per tour.
  have hmem : ∀ {E : Finset (Sym2 (Fin (6 * a + 3)))},
      IsTour (piGraph a (a + 1) (6 * a + 3)) E →
      (s(⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩) ∈ E) ∨
      (s(⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩) ∉ E) := by
    intro E htour
    rcases hfam htour with hphi | hphi <;> rcases hfam2 htour with hpsi | hpsi
    · exact Or.inl (diagThresh_XX_tour (degEqTwo_of_tour htour) htour ha hphi hpsi)
    · -- (X,Y): derive θ = X, then the stub-closed set contradicts the tour.
      exfalso
      have hdeg := degEqTwo_of_tour htour
      have hsub := tour_subset_edgeFinset htour
      have hleft := diag_tour_left_end hdeg htour (by omega)
      obtain ⟨hxB, hyB, hzero⟩ := hleft
      have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
      have hB3 := diag_B3_XY hdeg hsub ha (by omega) hzero hphi hpsi hrun
      obtain ⟨hth, hx31, hy31, hrun3⟩ := hB3
      have hW' := diag_Wprime_tour_values hdeg htour (by omega) (by omega)
      obtain ⟨hy1, hx0, hy2, hx3⟩ := hW'
      rw [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at hy1
      have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 1) (by omega)
      rw [if_pos (by omega : a ≤ 4 * a + 1), show 4 * a + 1 - a = 3 * a + 1 by omega,
        if_pos (by omega : a + 1 ≤ 4 * a + 1),
        show 4 * a + 1 - (a + 1) = 3 * a by omega, hx31, hy1] at hs
      have hb1 := indA_le_one (E := E) a (4 * a + 1)
      have htheta : indA E a (3 * a) = 1 := by
        rcases hth with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      obtain ⟨S, hne, hproper, hclosed⟩ :=
        diagThresh_XY_not_tour hdeg ha hsub hphi hpsi htheta
      exact not_closed_of_tour htour hne hproper hclosed
    · -- (Y,X): stub-closed set contradicts the tour.
      exfalso
      have hdeg := degEqTwo_of_tour htour
      have hsub := tour_subset_edgeFinset htour
      obtain ⟨S, hne, hproper, hclosed⟩ :=
        diagThresh_YX_not_tour hdeg ha hsub hphi hpsi
      exact not_closed_of_tour htour hne hproper hclosed
    · exact Or.inr (diagThresh_YY_tour (degEqTwo_of_tour htour) htour ha hphi hpsi)
  rcases hmem h₁ with hm1 | hm1 <;> rcases hmem h₂ with hm2 | hm2
  · exact Or.inl ⟨fun _ => hm2, fun _ => hm1⟩
  · exact Or.inr (fun heq => hm2 (heq ▸ hm1))
  · exact Or.inr (fun heq => hm1 (heq.symm ▸ hm2))
  · exact Or.inl ⟨fun h => absurd h hm1, fun h => absurd h hm2⟩

/-- Family (c) conclusion, `a ≥ 3`: `muVar a (a+1) = 3(2a+1)`, assembled from
`diag_unique_below` (lower bound) and `diag_two_at_threshold` (upper bound)
via the `Leaper_Bridge` interfaces. -/
theorem muVar_diag_aux (a : ℕ) (ha : 3 ≤ a) :
    muVar a (a + 1) = ((3 * (2 * a + 1) : ℕ) : WithTop ℕ) := by
  have hN : 3 * (2 * a + 1) = 6 * a + 3 := by omega
  obtain ⟨E₁, E₂, h₁, h₂, hne⟩ := diag_two_at_threshold (a := a) ha
  have hup : muVar a (a + 1) ≤ ((6 * a + 3 : ℕ) : WithTop ℕ) :=
    muVar_le_of_two_tours h₁ h₂ hne
  have huniq : ∀ m < 6 * a + 3, ∀ F₁ F₂ : Finset (Sym2 (Fin m)),
      IsTour (piGraph a (a + 1) m) F₁ → IsTour (piGraph a (a + 1) m) F₂ → F₁ = F₂ := by
    intro m hm F₁ F₂ hF₁ hF₂
    exact diag_unique_below ha hm hF₁ hF₂
  have hlow : ((6 * a + 3 : ℕ) : WithTop ℕ) ≤ muVar a (a + 1) :=
    le_muVar_of_unique_below huniq
  rw [hN]
  exact le_antisymm hup hlow

end Leaper
