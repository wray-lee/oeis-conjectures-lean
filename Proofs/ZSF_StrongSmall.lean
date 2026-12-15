import Proofs.ZSF_StrongBig
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Strong product at `p = 2`, `p = 3`: the 36-class tables

`classOf` reads off the row `E0/M0/E1/M1`, the canonical cycle step
the eq/plus/minus cycle step and the eq/lt/gt k-comparison. `smallG` evaluates the
class tables below. Vertex sums are proved by block decomposition: the
same-`i` triple (pure-`K` block plus the two cycle blocks) is the constant
`+2` (`E0`) / `+4` (`M0`) at `p = 3` and `+5` / `+10` at `p = 2`, while every
cross-i triple is -2 resp. -5, for every vertex and every `k`.
-/

namespace ZSFlow

open Finset SimpleGraph

/-- Displacement row of a canonical edge: `0 = E0`, `1 = M0`, `2 = E1`,
`3 = M1` (endpoint/interior at the two ends). -/
def rowOf (n i₁ i₂ : ℕ) : ℕ :=
  if i₁ = i₂ then (if i₁ = 0 ∨ i₁ + 1 = n then 0 else 1)
  else if i₁ = 0 ∨ i₂ + 1 = n then 2 else 3

/-- Canonical cycle step: `0 =` (equal), `1 = +` (step up), `2 = -` (step
down / wrap in the direction `0 → m-1`). -/
def cjOf (m j₁ j₂ : ℕ) : ℕ :=
  if j₁ = j₂ then 0 else if (j₂ + m - j₁) % m = 1 then 1 else 2

/-- Canonical `k`-comparison: `0 = =`, `1 = <` (second smaller), `2 = >`. -/
def krOf (k₁ k₂ : ℕ) : ℕ :=
  if k₁ = k₂ then 0 else if k₂ < k₁ then 1 else 2

/-- The class of a canonical edge, as the triple `(row, cj, kr)`. -/
def classOf {n m q : ℕ} (a b : Fin n × Fin m × Fin q) : ℕ × ℕ × ℕ :=
  (rowOf n a.1.val b.1.val, cjOf m a.2.1.val b.2.1.val, krOf a.2.2.val b.2.2.val)

/-- The `p = 3` class table, indexed by `(row, cj, kr)`. -/
def tableP3 (r c k : ℕ) : ℤ :=
  if r = 0 then
    if c = 0 then (if k = 0 then -1 else if k = 1 then -1 else 1)
    else if c = 1 then (if k = 0 then 1 else if k = 1 then -2 else 1)
    else (if k = 0 then -1 else if k = 1 then 2 else -1)
  else if r = 1 then
    if c = 0 then (if k = 0 then -1 else if k = 1 then -1 else 1)
    else if c = 1 then (if k = 0 then 1 else if k = 1 then -2 else 2)
    else (if k = 0 then 1 else if k = 1 then 2 else -2)
  else if r = 2 then
    if c = 0 then (if k = 0 then 1 else if k = 1 then -2 else 2)
    else if c = 1 then (if k = 0 then 1 else if k = 1 then 2 else -2)
    else (if k = 0 then -2 else if k = 1 then -1 else -1)
  else
    if c = 0 then (if k = 0 then 2 else if k = 1 then -2 else -2)
    else if c = 1 then (if k = 0 then -2 else if k = 1 then 2 else -2)
    else (if k = 0 then 2 else if k = 1 then -2 else 2)

/-- The `p = 2` class table, indexed by `(row, cj, kr)`. -/
def tableP2 (r c k : ℕ) : ℤ :=
  if r = 0 then
    if c = 0 then (if k = 0 then 1 else if k = 1 then -1 else -2)
    else if c = 1 then (if k = 0 then 2 else if k = 1 then 2 else 1)
    else (if k = 0 then 2 else if k = 1 then 1 else 2)
  else if r = 1 then
    if c = 0 then (if k = 0 then -2 else if k = 1 then -2 else 2)
    else if c = 1 then (if k = 0 then 2 else if k = 1 then 2 else 2)
    else (if k = 0 then 2 else if k = 1 then 2 else 2)
  else if r = 2 then
    if c = 0 then (if k = 0 then 1 else if k = 1 then 2 else 2)
    else if c = 1 then (if k = 0 then -2 else if k = 1 then -2 else -2)
    else (if k = 0 then -2 else if k = 1 then -2 else -2)
  else
    if c = 0 then (if k = 0 then 2 else if k = 1 then -2 else -2)
    else if c = 1 then (if k = 0 then -2 else if k = 1 then -2 else -2)
    else (if k = 0 then -2 else if k = 1 then 1 else 1)

/-- The class of a canonical strong edge at `p = 3`, table value. -/
def smallG3 {n m : ℕ} (v w : Fin n × Fin m × Fin 3) : ℤ :=
  let a := canon v w
  let b := if lexLe v w then w else v
  let cls := classOf a b
  tableP3 cls.1 cls.2.1 cls.2.2

/-- The class of a canonical strong edge at `p = 2`, table value. -/
def smallG2 {n m : ℕ} (v w : Fin n × Fin m × Fin 2) : ℤ :=
  let a := canon v w
  let b := if lexLe v w then w else v
  let cls := classOf a b
  tableP2 cls.1 cls.2.1 cls.2.2

/-- `smallG3` is symmetric: `canon_swap` gives the same ordered pair. -/
theorem smallG3_symm {n m : ℕ} (v w : Fin n × Fin m × Fin 3) :
    smallG3 v w = smallG3 w v := by
  obtain ⟨hcanon, hother⟩ := canon_swap v w
  unfold smallG3
  rw [hcanon, hother]

/-- `smallG2` is symmetric: `canon_swap` gives the same ordered pair. -/
theorem smallG2_symm {n m : ℕ} (v w : Fin n × Fin m × Fin 2) :
    smallG2 v w = smallG2 w v := by
  obtain ⟨hcanon, hother⟩ := canon_swap v w
  unfold smallG2
  rw [hcanon, hother]

/-- The `p = 3` class-table flow on unordered edges. -/
noncomputable def smallFlow3 {n m : ℕ} : Sym2 (Fin n × Fin m × Fin 3) → ℤ :=
  Sym2.lift ⟨smallG3, smallG3_symm⟩

/-- The `p = 2` class-table flow on unordered edges. -/
noncomputable def smallFlow2 {n m : ℕ} : Sym2 (Fin n × Fin m × Fin 2) → ℤ :=
  Sym2.lift ⟨smallG2, smallG2_symm⟩

/-- `smallFlow3` agrees with `smallG3` on ordered edges. -/
theorem smallFlow3_mk {n m : ℕ} (v w : Fin n × Fin m × Fin 3) :
    smallFlow3 s(v, w) = smallG3 v w := by
  rw [smallFlow3, Sym2.lift_mk]

/-- `smallFlow2` agrees with `smallG2` on ordered edges. -/
theorem smallFlow2_mk {n m : ℕ} (v w : Fin n × Fin m × Fin 2) :
    smallFlow2 s(v, w) = smallG2 v w := by
  rw [smallFlow2, Sym2.lift_mk]

/-- Every class-table value lies in `{±1, ±2}` (finite `decide` over the
`4 × 3 × 3` table). -/
theorem tableP3_mem (r c k : ℕ) (hr : r < 4) (hc : c < 3) (hk : k < 3) :
    tableP3 r c k = 1 ∨ tableP3 r c k = -1 ∨
      tableP3 r c k = 2 ∨ tableP3 r c k = -2 := by
  interval_cases r <;> interval_cases c <;> interval_cases k <;> simp [tableP3]

/-- Every `p = 2` class-table value lies in `{±1, ±2}`. -/
theorem tableP2_mem (r c k : ℕ) (hr : r < 4) (hc : c < 3) (hk : k < 3) :
    tableP2 r c k = 1 ∨ tableP2 r c k = -1 ∨
      tableP2 r c k = 2 ∨ tableP2 r c k = -2 := by
  interval_cases r <;> interval_cases c <;> interval_cases k <;> simp [tableP2]

/-- `lexLe` decided by first-coordinate comparison. -/
theorem lexLe_of_fst_lt {n m p : ℕ} {v w : Fin n × Fin m × Fin p}
    (h : v.1.val < w.1.val) : lexLe v w :=
  Or.inl h

theorem not_lexLe_of_fst_gt {n m p : ℕ} {v w : Fin n × Fin m × Fin p}
    (h : w.1.val < v.1.val) : ¬lexLe v w := by
  unfold lexLe
  omega

theorem lexLe_of_fst_eq_snd_lt {n m p : ℕ} {v w : Fin n × Fin m × Fin p}
    (h1 : v.1.val = w.1.val) (h2 : v.2.1.val < w.2.1.val) : lexLe v w := by
  unfold lexLe
  exact Or.inr ⟨h1, Or.inl h2⟩

theorem lexLe_of_all_eq_third_le {n m p : ℕ} {v w : Fin n × Fin m × Fin p}
    (h1 : v.1.val = w.1.val) (h2 : v.2.1.val = w.2.1.val)
    (h3 : v.2.2.val ≤ w.2.2.val) : lexLe v w := by
  unfold lexLe
  exact Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩

theorem not_lexLe_of_third_gt {n m p : ℕ} {v w : Fin n × Fin m × Fin p}
    (h1 : v.1.val = w.1.val) (h2 : v.2.1.val = w.2.1.val)
    (h3 : w.2.2.val < v.2.2.val) : ¬lexLe v w := by
  unfold lexLe
  omega

/-- The cycle successor of `j` in `Fin m` (`j+1 mod m`). -/
def upFin {m : ℕ} (j : Fin m) : Fin m :=
  ⟨if j.val + 1 = m then 0 else j.val + 1, by
    by_cases h : j.val + 1 = m
    · rw [if_pos h]; omega
    · rw [if_neg h]; have hj := j.isLt; omega⟩

/-- The cycle predecessor of `j` in `Fin m` (`j-1 mod m`). -/
def dnFin {m : ℕ} (j : Fin m) : Fin m :=
  ⟨if j.val = 0 then m - 1 else j.val - 1, by
    by_cases h : j.val = 0
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega⟩

theorem upFin_val {m : ℕ} (j : Fin m) :
    (upFin j).val = (j.val + 1) % m := by
  unfold upFin
  simp only
  by_cases h : j.val + 1 = m
  · rw [if_pos h, h]
    exact (Nat.mod_self m).symm
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega : j.val + 1 < m)]

theorem dnFin_val {m : ℕ} (j : Fin m) :
    (dnFin j).val = (j.val + m - 1) % m := by
  unfold dnFin
  simp only
  by_cases h : j.val = 0
  · rw [if_pos h, h]
    have e : (0 + m - 1) % m = m - 1 := by
      have e2 : (0 : ℕ) + m - 1 = m - 1 := by omega
      rw [e2]; exact Nat.mod_eq_of_lt (by omega)
    exact e.symm
  · rw [if_neg h]
    have e : j.val + m - 1 = (j.val - 1) + m := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < m)]

theorem upFin_adj {m : ℕ} (hm : 3 ≤ m) (j : Fin m) : (cycleG m).Adj j (upFin j) := by
  rw [cycleG_adj]
  have hne : j ≠ upFin j := by
    intro he
    have hv := congrArg Fin.val he
    rw [upFin_val] at hv
    by_cases hj : j.val + 1 = m
    · have e : (j.val + 1) % m = 0 := by rw [hj]; exact Nat.mod_self m
      rw [e] at hv; omega
    · have e : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [e] at hv; omega
  refine ⟨hne, ?_⟩
  by_cases hj : j.val + 1 = m
  · right; right; right
    have e : (upFin j).val = 0 := by
      rw [upFin_val, hj]; exact Nat.mod_self m
    exact ⟨e, hj⟩
  · left
    rw [upFin_val, Nat.mod_eq_of_lt (by omega : j.val + 1 < m)]

theorem dnFin_adj {m : ℕ} (hm : 3 ≤ m) (j : Fin m) : (cycleG m).Adj j (dnFin j) := by
  rw [cycleG_adj]
  have hne : j ≠ dnFin j := by
    intro he
    have hv := congrArg Fin.val he
    rw [dnFin_val] at hv
    by_cases hj : j.val = 0
    · have e : (j.val + m - 1) % m = m - 1 := by
        have e2 : (0 : ℕ) + m - 1 = m - 1 := by omega
        conv_lhs => rw [hj]
        rw [e2]; exact Nat.mod_eq_of_lt (by omega)
      rw [e] at hv; omega
    · have heq : j.val + m - 1 = (j.val - 1) + m := by omega
      have e : (j.val + m - 1) % m = j.val - 1 := by
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < m)]
      rw [e] at hv; omega
  refine ⟨hne, ?_⟩
  by_cases hj : j.val = 0
  · right; right; left
    have e : (dnFin j).val = m - 1 := by
      rw [dnFin_val]
      have e2 : (0 : ℕ) + m - 1 = m - 1 := by omega
      conv_lhs => rw [hj]
      rw [e2]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨hj, ?_⟩
    rw [e]; omega
  · right; left
    rw [dnFin_val]
    have heq : j.val + m - 1 = (j.val - 1) + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < m)]
    omega

theorem upFin_ne_dnFin {m : ℕ} (hm : 3 ≤ m) (j : Fin m) : upFin j ≠ dnFin j := by
  intro he
  have hv := congrArg Fin.val he
  rw [upFin_val, dnFin_val] at hv
  by_cases hj0 : j.val = 0
  · have e1 : (j.val + 1) % m = 1 := by
      rw [hj0]
      simp
      exact Nat.mod_eq_of_lt (by omega)
    have e2 : (j.val + m - 1) % m = m - 1 := by
      conv_lhs => rw [hj0]
      have e3 : (0 : ℕ) + m - 1 = m - 1 := by omega
      rw [e3]; exact Nat.mod_eq_of_lt (by omega)
    rw [e1, e2] at hv; omega
  · by_cases hjm : j.val + 1 = m
    · have e1 : (j.val + 1) % m = 0 := by rw [hjm]; exact Nat.mod_self m
      have heq : j.val + m - 1 = (j.val - 1) + m := by omega
      have e2 : (j.val + m - 1) % m = j.val - 1 := by
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < m)]
      rw [e1, e2] at hv; omega
    · have e1 : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have heq : j.val + m - 1 = (j.val - 1) + m := by omega
      have e2 : (j.val + m - 1) % m = j.val - 1 := by
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < m)]
      rw [e1, e2] at hv; omega

theorem cycle_nbrs_eq {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    Finset.univ.filter ((cycleG m).Adj j) = {upFin j, dnFin j} := by
  classical
  apply Finset.Subset.antisymm
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [cycleG_adj] at hx
    have hxval : x.val = (j.val + 1) % m ∨ x.val = (j.val + m - 1) % m := by
      rcases hx.2 with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        by_cases hc : j.val + 1 = m
        · rw [hc, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < m)]; exact h.symm
      · right
        have heq : j.val + m - 1 = (j.val - 1) + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < m)]
        omega
      · right
        rw [h1]
        have e2 : (0 : ℕ) + m - 1 = m - 1 := by omega
        rw [e2, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        omega
      · left
        rw [h2, Nat.mod_self]
        omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hxval with hv | hv
    · exact Or.inl (Fin.eq_of_val_eq (by rw [hv, upFin_val]))
    · exact Or.inr (Fin.eq_of_val_eq (by rw [hv, dnFin_val]))
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact upFin_adj hm j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact dnFin_adj hm j

theorem j_ne_up {m : ℕ} (hm : 3 ≤ m) (j : Fin m) : j ≠ upFin j := by
  intro he
  have hv := congrArg Fin.val he
  rw [upFin_val] at hv
  by_cases hj : j.val + 1 = m
  · rw [hj, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < m)] at hv; omega

theorem j_ne_dn {m : ℕ} (hm : 3 ≤ m) (j : Fin m) : j ≠ dnFin j := by
  intro he
  have hv := congrArg Fin.val he
  rw [dnFin_val] at hv
  by_cases hj : j.val = 0
  · have e : (j.val + m - 1) % m = m - 1 := by
      conv_lhs => rw [hj]
      have e2 : (0 : ℕ) + m - 1 = m - 1 := by omega
      rw [e2]; exact Nat.mod_eq_of_lt (by omega)
    rw [e] at hv; omega
  · have heq : j.val + m - 1 = (j.val - 1) + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < m)] at hv
    omega

theorem cycle_closed_eq {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    Finset.univ.filter (AdjOrEq (cycleG m) j) = {j, upFin j, dnFin j} := by
  classical
  have hnot : j ∉ Finset.univ.filter ((cycleG m).Adj j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cycleG_adj]
    exact fun h => h.1 rfl
  have heq : Finset.univ.filter (AdjOrEq (cycleG m) j) =
      insert j (Finset.univ.filter ((cycleG m).Adj j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  rw [heq, cycle_nbrs_eq hm j]

theorem cjOf_self (m j : ℕ) : cjOf m j j = 0 := by
  unfold cjOf; rw [if_pos rfl]

theorem cjOf_up {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    cjOf m j.val (upFin j).val = 1 := by
  unfold cjOf
  rw [upFin_val]
  by_cases hj : j.val + 1 = m
  · have hne : ¬ j.val = (j.val + 1) % m := by
      rw [hj, Nat.mod_self]; omega
    rw [if_neg hne, if_pos]
    rw [show (j.val + 1) % m = 0 by rw [hj]; exact Nat.mod_self m]
    have e : (0 + m - j.val) % m = 1 := by
      have h1 : m - j.val = 1 := by omega
      rw [Nat.zero_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    exact e
  · have hne : ¬ j.val = (j.val + 1) % m := by
      rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < m)]; omega
    rw [if_neg hne, if_pos]
    have h1 : (j.val + 1 + m - j.val) % m = 1 := by
      have e : j.val + 1 + m - j.val = m + 1 := by omega
      rw [e, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : ((j.val + 1) % m + m - j.val) % m = 1 := by
      rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < m)]
      exact h1
    exact h2

theorem cjOf_dn_from_dn {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    cjOf m (dnFin j).val j.val = 1 := by
  unfold cjOf
  have hne : ¬ (dnFin j).val = j.val := by
    intro h; exact j_ne_dn hm j (Fin.eq_of_val_eq h.symm)
  rw [if_neg hne, if_pos]
  by_cases hj0 : j.val = 0
  · have e1 : (j.val + m - 1) % m = m - 1 := by
      conv_lhs => rw [hj0]
      have e2 : (0 : ℕ) + m - 1 = m - 1 := by omega
      rw [e2]; exact Nat.mod_eq_of_lt (by omega)
    have hd : (dnFin j).val = m - 1 := by rw [dnFin_val]; exact e1
    rw [hd, hj0]
    have e : (0 + m - (m - 1)) % m = 1 := by
      have h1 : m - (m - 1) = 1 := by omega
      rw [Nat.zero_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    exact e
  · have e1 : (j.val + m - 1) % m = j.val - 1 := by
      have heq : j.val + m - 1 = (j.val - 1) + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < m)]
    have hd : (dnFin j).val = j.val - 1 := by rw [dnFin_val]; exact e1
    rw [hd]
    have e : (j.val + m - (j.val - 1)) % m = 1 := by
      have h1 : m - (j.val - 1) = m - j.val + 1 := by omega
      have h2 : j.val + (m - j.val + 1) = m + 1 := by omega
      rw [show j.val + m - (j.val - 1) = j.val + (m - (j.val - 1)) by omega, h1,
        show j.val + (m - j.val + 1) = m + 1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    exact e

theorem cjOf_up_from_up {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    cjOf m (upFin j).val j.val = 2 := by
  unfold cjOf
  have hne : ¬ (upFin j).val = j.val := by
    intro h; exact j_ne_up hm j (Fin.eq_of_val_eq h.symm)
  rw [if_neg hne, if_neg]
  by_cases hj : j.val + 1 = m
  · have h1 : (j.val + 1) % m = 0 := by rw [hj]; exact Nat.mod_self m
    have hu : (upFin j).val = 0 := by rw [upFin_val]; exact h1
    rw [hu]
    intro hcon
    have e : (j.val + m - 0) % m = m - 1 := by
      have h2 : j.val + m - 0 = (m - 1) + m := by omega
      rw [h2, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e] at hcon; omega
  · have h1 : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hu : (upFin j).val = j.val + 1 := by rw [upFin_val]; exact h1
    rw [hu]
    intro hcon
    have e : (j.val + m - (j.val + 1)) % m = m - 1 := by
      have h2 : j.val + m - (j.val + 1) = m - 1 := by omega
      rw [h2]; exact Nat.mod_eq_of_lt (by omega)
    rw [e] at hcon; omega

theorem cjOf_j_dn {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    cjOf m j.val (dnFin j).val = 2 := by
  unfold cjOf
  have hne : ¬ j.val = (dnFin j).val := by
    intro h; exact j_ne_dn hm j (Fin.eq_of_val_eq h)
  rw [if_neg hne, if_neg]
  by_cases hj0 : j.val = 0
  · have e1 : (j.val + m - 1) % m = m - 1 := by
      conv_lhs => rw [hj0]
      have e2 : (0 : ℕ) + m - 1 = m - 1 := by omega
      rw [e2]; exact Nat.mod_eq_of_lt (by omega)
    have hd : (dnFin j).val = m - 1 := by rw [dnFin_val]; exact e1
    rw [hd, hj0]
    intro hcon
    have e : (m - 1 + m - 0) % m = m - 1 := by
      have h2 : (m - 1) + m - 0 = (m - 1) + m := by omega
      rw [h2, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e] at hcon; omega
  · have e1 : (j.val + m - 1) % m = j.val - 1 := by
      have heq : j.val + m - 1 = (j.val - 1) + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < m)]
    have hd : (dnFin j).val = j.val - 1 := by rw [dnFin_val]; exact e1
    rw [hd]
    intro hcon
    have e : (j.val - 1 + m - j.val) % m = m - 1 := by
      have h2 : j.val - 1 + m - j.val = m - 1 := by omega
      rw [h2]; exact Nat.mod_eq_of_lt (by omega)
    rw [e] at hcon; omega

/-- `smallG3` at a pure-`K` edge `v → (v.1, v.2.1, k')` with `k' ≠ k`: the
canonical direction is `v` first exactly when `k ≤ k'`, so the class is
`(row, =, krOf k k')` read from `v`. -/
theorem smallG3_pure {n m : ℕ} (v : Fin n × Fin m × Fin 3) (k' : Fin 3)
    (hkk : v.2.2.val ≤ k'.val) :
    smallG3 v (v.1, v.2.1, k') =
      tableP3 (rowOf n v.1.val v.1.val) 0 (krOf v.2.2.val k'.val) := by
  have hlex : lexLe v (v.1, v.2.1, k') :=
    lexLe_of_all_eq_third_le rfl rfl hkk
  unfold smallG3 canon classOf
  rw [if_pos hlex, if_pos hlex]
  simp only [Prod.fst, Prod.snd]
  rw [cjOf_self]

theorem smallG3_pure' {n m : ℕ} (v : Fin n × Fin m × Fin 3) (k' : Fin 3)
    (hkk : k'.val < v.2.2.val) :
    smallG3 v (v.1, v.2.1, k') =
      tableP3 (rowOf n v.1.val v.1.val) 0 (krOf k'.val v.2.2.val) := by
  have hlex : ¬lexLe v (v.1, v.2.1, k') :=
    not_lexLe_of_third_gt rfl rfl hkk
  unfold smallG3 canon classOf
  rw [if_neg hlex, if_neg hlex]
  simp only [Prod.fst, Prod.snd]
  rw [cjOf_self]

theorem smallG2_pure {n m : ℕ} (v : Fin n × Fin m × Fin 2) (k' : Fin 2)
    (hkk : v.2.2.val ≤ k'.val) :
    smallG2 v (v.1, v.2.1, k') =
      tableP2 (rowOf n v.1.val v.1.val) 0 (krOf v.2.2.val k'.val) := by
  have hlex : lexLe v (v.1, v.2.1, k') :=
    lexLe_of_all_eq_third_le rfl rfl hkk
  unfold smallG2 canon classOf
  rw [if_pos hlex, if_pos hlex]
  simp only [Prod.fst, Prod.snd]
  rw [cjOf_self]

theorem smallG2_pure' {n m : ℕ} (v : Fin n × Fin m × Fin 2) (k' : Fin 2)
    (hkk : k'.val < v.2.2.val) :
    smallG2 v (v.1, v.2.1, k') =
      tableP2 (rowOf n v.1.val v.1.val) 0 (krOf k'.val v.2.2.val) := by
  have hlex : ¬lexLe v (v.1, v.2.1, k') :=
    not_lexLe_of_third_gt rfl rfl hkk
  unfold smallG2 canon classOf
  rw [if_neg hlex, if_neg hlex]
  simp only [Prod.fst, Prod.snd]
  rw [cjOf_self]

/-- The two `k'`-values different from `k : Fin 3` are the other two, and
the pure-`K` sum is `2 · table(row, =, >)` read as `2`. -/
theorem pureK3 {n m : ℕ} (v : Fin n × Fin m × Fin 3) :
    ∑ k' ∈ Finset.univ.filter ((completeG 3).Adj v.2.2),
      smallFlow3 s(v, (v.1, v.2.1, k')) =
      if rowOf n v.1.val v.1.val = 0 then 2 else 2 := by
  classical
  have hk3 : v.2.2.val < 3 := v.2.2.isLt
  -- The filter is the two other points of `Fin 3`.
  have hfilter : Finset.univ.filter ((completeG 3).Adj v.2.2) =
      Finset.univ \ {v.2.2} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, completeG_adj]
    constructor <;> intro h <;> exact Ne.symm h
  rw [hfilter]
  -- Enumerate the three possible values of v.2.2.val.
  set r := rowOf n v.1.val v.1.val with hr
  have hr01 : r = 0 ∨ r = 1 := by
    unfold rowOf at hr
    rw [if_pos rfl] at hr
    by_cases h : v.1.val = 0 ∨ v.1.val + 1 = n
    · rw [if_pos h] at hr; exact Or.inl hr
    · rw [if_neg h] at hr; exact Or.inr hr
  interval_cases hkv : v.2.2.val
  · -- k = 0: others are 1, 2, both ≥ k, kr = 2 each.
    have hsum : ∑ k' ∈ Finset.univ \ {(⟨0, by norm_num⟩ : Fin 3)},
        smallFlow3 s(v, (v.1, v.2.1, k')) =
        smallFlow3 s(v, (v.1, v.2.1, ⟨1, by norm_num⟩)) +
        smallFlow3 s(v, (v.1, v.2.1, ⟨2, by norm_num⟩)) := by
      have heq : (Finset.univ \ {(⟨0, by norm_num⟩ : Fin 3)} : Finset (Fin 3)) =
          {⟨1, by norm_num⟩, ⟨2, by norm_num⟩} := by decide
      rw [heq, Finset.sum_pair (by decide : (⟨1, by norm_num⟩ : Fin 3) ≠ ⟨2, by norm_num⟩)]
    have hv0 : v.2.2 = ⟨0, by norm_num⟩ := Fin.eq_of_val_eq hkv
    rw [hv0]
    rw [hsum, smallFlow3_mk, smallFlow3_mk,
      smallG3_pure _ _ (by rw [hkv]; decide),
      smallG3_pure _ _ (by rw [hkv]; decide)]
    rcases hr01 with hrr | hrr <;> simp only [← hr, hrr] <;> norm_num [tableP3, krOf, hkv]
  · -- k = 1: others are 0 (else-branch, krOf 0 1 = 1) and 2 (krOf 1 2 = 2)
    have hsum : ∑ k' ∈ Finset.univ \ {(⟨1, by norm_num⟩ : Fin 3)},
        smallFlow3 s(v, (v.1, v.2.1, k')) =
        smallFlow3 s(v, (v.1, v.2.1, ⟨0, by norm_num⟩)) +
        smallFlow3 s(v, (v.1, v.2.1, ⟨2, by norm_num⟩)) := by
      have heq : (Finset.univ \ {(⟨1, by norm_num⟩ : Fin 3)} : Finset (Fin 3)) =
          {⟨0, by norm_num⟩, ⟨2, by norm_num⟩} := by decide
      rw [heq, Finset.sum_pair (by decide : (⟨0, by norm_num⟩ : Fin 3) ≠ ⟨2, by norm_num⟩)]
    have hv1 : v.2.2 = ⟨1, by norm_num⟩ := Fin.eq_of_val_eq hkv
    rw [hv1]
    rw [hsum, smallFlow3_mk, smallFlow3_mk,
      smallG3_pure' _ _ (by rw [hkv]; decide),
      smallG3_pure _ _ (by rw [hkv]; decide)]
    rcases hr01 with hrr | hrr <;> simp only [← hr, hrr] <;> norm_num [tableP3, krOf, hkv]
  · -- k = 2: others are 0 and 1, both else-branch with krOf _ 2 = 1.
    have hsum : ∑ k' ∈ Finset.univ \ {(⟨2, by norm_num⟩ : Fin 3)},
        smallFlow3 s(v, (v.1, v.2.1, k')) =
        smallFlow3 s(v, (v.1, v.2.1, ⟨0, by norm_num⟩)) +
        smallFlow3 s(v, (v.1, v.2.1, ⟨1, by norm_num⟩)) := by
      have heq : (Finset.univ \ {(⟨2, by norm_num⟩ : Fin 3)} : Finset (Fin 3)) =
          {⟨0, by norm_num⟩, ⟨1, by norm_num⟩} := by decide
      rw [heq, Finset.sum_pair (by decide : (⟨0, by norm_num⟩ : Fin 3) ≠ ⟨1, by norm_num⟩)]
    have hv2 : v.2.2 = ⟨2, by norm_num⟩ := Fin.eq_of_val_eq hkv
    rw [hv2]
    rw [hsum, smallFlow3_mk, smallFlow3_mk,
      smallG3_pure' _ _ (by rw [hkv]; decide),
      smallG3_pure' _ _ (by rw [hkv]; decide)]
    rcases hr01 with hrr | hrr <;> simp only [← hr, hrr] <;> norm_num [tableP3, krOf, hkv]

/-- Pure-`K` block at `p = 2`: `1 · table(row, =, >)`. -/
theorem pureK2 {n m : ℕ} (v : Fin n × Fin m × Fin 2) :
    ∑ k' ∈ Finset.univ.filter ((completeG 2).Adj v.2.2),
      smallFlow2 s(v, (v.1, v.2.1, k')) =
      (if rowOf n v.1.val v.1.val = 0 then -2 else 2) := by
  classical
  have hk2 : v.2.2.val < 2 := v.2.2.isLt
  have hfilter : Finset.univ.filter ((completeG 2).Adj v.2.2) =
      Finset.univ \ {v.2.2} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, completeG_adj]
    constructor <;> intro h <;> exact Ne.symm h
  rw [hfilter]
  set r := rowOf n v.1.val v.1.val with hr
  have hr01 : r = 0 ∨ r = 1 := by
    unfold rowOf at hr
    rw [if_pos rfl] at hr
    by_cases h : v.1.val = 0 ∨ v.1.val + 1 = n
    · rw [if_pos h] at hr; exact Or.inl hr
    · rw [if_neg h] at hr; exact Or.inr hr
  interval_cases hkv : v.2.2.val
  · have hsum : ∑ k' ∈ Finset.univ \ {(⟨0, by norm_num⟩ : Fin 2)},
        smallFlow2 s(v, (v.1, v.2.1, k')) =
        smallFlow2 s(v, (v.1, v.2.1, ⟨1, by norm_num⟩)) := by
      have heq : (Finset.univ \ {(⟨0, by norm_num⟩ : Fin 2)} : Finset (Fin 2)) =
          {⟨1, by norm_num⟩} := by decide
      rw [heq, Finset.sum_singleton]
    have hv0 : v.2.2 = ⟨0, by norm_num⟩ := Fin.eq_of_val_eq hkv
    rw [hv0]
    rw [hsum, smallFlow2_mk,
      smallG2_pure _ _ (by rw [hkv]; decide)]
    rcases hr01 with hrr | hrr <;> simp only [← hr, hrr] <;> norm_num [tableP2, krOf, hkv]
  · have hsum : ∑ k' ∈ Finset.univ \ {(⟨1, by norm_num⟩ : Fin 2)},
        smallFlow2 s(v, (v.1, v.2.1, k')) =
        smallFlow2 s(v, (v.1, v.2.1, ⟨0, by norm_num⟩)) := by
      have heq : (Finset.univ \ {(⟨1, by norm_num⟩ : Fin 2)} : Finset (Fin 2)) =
          {⟨0, by norm_num⟩} := by decide
      rw [heq, Finset.sum_singleton]
    have hv1 : v.2.2 = ⟨1, by norm_num⟩ := Fin.eq_of_val_eq hkv
    rw [hv1]
    rw [hsum, smallFlow2_mk,
      smallG2_pure' _ _ (by rw [hkv]; decide)]
    rcases hr01 with hrr | hrr <;> simp only [← hr, hrr] <;> norm_num [tableP2, krOf, hkv]

/-- `smallG3` read in the `v`-first canonical direction. -/
theorem smallG3_vfirst {n m : ℕ} (v w : Fin n × Fin m × Fin 3)
    (hlex : lexLe v w) :
    smallG3 v w =
      tableP3 (rowOf n v.1.val w.1.val) (cjOf m v.2.1.val w.2.1.val)
        (krOf v.2.2.val w.2.2.val) := by
  unfold smallG3 canon classOf
  rw [if_pos hlex, if_pos hlex]

theorem smallG3_wfirst {n m : ℕ} (v w : Fin n × Fin m × Fin 3)
    (hlex : ¬lexLe v w) :
    smallG3 v w =
      tableP3 (rowOf n w.1.val v.1.val) (cjOf m w.2.1.val v.2.1.val)
        (krOf w.2.2.val v.2.2.val) := by
  unfold smallG3 canon classOf
  rw [if_neg hlex, if_neg hlex]

theorem smallG2_vfirst {n m : ℕ} (v w : Fin n × Fin m × Fin 2)
    (hlex : lexLe v w) :
    smallG2 v w =
      tableP2 (rowOf n v.1.val w.1.val) (cjOf m v.2.1.val w.2.1.val)
        (krOf v.2.2.val w.2.2.val) := by
  unfold smallG2 canon classOf
  rw [if_pos hlex, if_pos hlex]

theorem smallG2_wfirst {n m : ℕ} (v w : Fin n × Fin m × Fin 2)
    (hlex : ¬lexLe v w) :
    smallG2 v w =
      tableP2 (rowOf n w.1.val v.1.val) (cjOf m w.2.1.val v.2.1.val)
        (krOf w.2.2.val v.2.2.val) := by
  unfold smallG2 canon classOf
  rw [if_neg hlex, if_neg hlex]

/-- `v`-first block sum at `p = 3` over all `k'`: a finite table row sum. -/
theorem natV3 (r c k : ℕ) (hr : r < 4) (hc : c < 3) (hk : k < 3) :
    ∑ kk : Fin 3, tableP3 r c (krOf k kk.val) =
      match r, c, k with
      | 0, 0, 0 => 1 | 0, 0, 1 => -1 | 0, 0, _ => -3
      | 0, 1, 0 => 3 | 0, 1, 1 => 0 | 0, 1, _ => -3
      | 0, _, 0 => -3 | 0, _, 1 => 0 | 0, _, _ => 3
      | 1, 0, 0 => 1 | 1, 0, 1 => -1 | 1, 0, _ => -3
      | 1, 1, 0 => 5 | 1, 1, 1 => 1 | 1, 1, _ => -3
      | 1, _, 0 => -3 | 1, _, 1 => 1 | 1, _, _ => 5
      | 2, 0, 0 => 5 | 2, 0, 1 => 1 | 2, 0, _ => -3
      | 2, 1, 0 => -3 | 2, 1, 1 => 1 | 2, 1, _ => 5
      | 2, _, _ => -4
      | 3, 0, _ => -2
      | 3, 1, 0 => -6 | 3, 1, 1 => -2 | 3, 1, _ => 2
      | 3, _, 0 => 6 | 3, _, 1 => 2 | 3, _, _ => -2 := by
  interval_cases r <;> interval_cases c <;> interval_cases k <;>
    simp [Fin.sum_univ_three, tableP3, krOf]

theorem natW3 (r c k : ℕ) (hr : r < 4) (hc : c < 3) (hk : k < 3) :
    ∑ kk : Fin 3, tableP3 r c (krOf kk.val k) =
      match r, c, k with
      | 0, 0, 0 => -3 | 0, 0, 1 => -1 | 0, 0, _ => 1
      | 0, 1, 0 => -3 | 0, 1, 1 => 0 | 0, 1, _ => 3
      | 0, _, 0 => 3 | 0, _, 1 => 0 | 0, _, _ => -3
      | 1, 0, 0 => -3 | 1, 0, 1 => -1 | 1, 0, _ => 1
      | 1, 1, 0 => -3 | 1, 1, 1 => 1 | 1, 1, _ => 5
      | 1, _, 0 => 5 | 1, _, 1 => 1 | 1, _, _ => -3
      | 2, 0, 0 => -3 | 2, 0, 1 => 1 | 2, 0, _ => 5
      | 2, 1, 0 => 5 | 2, 1, 1 => 1 | 2, 1, _ => -3
      | 2, _, _ => -4
      | 3, 0, _ => -2
      | 3, 1, 0 => 2 | 3, 1, 1 => -2 | 3, 1, _ => -6
      | 3, _, 0 => -2 | 3, _, 1 => 2 | 3, _, _ => 6 := by
  interval_cases r <;> interval_cases c <;> interval_cases k <;>
    simp [Fin.sum_univ_three, tableP3, krOf]

theorem natV2 (r c k : ℕ) (hr : r < 4) (hc : c < 3) (hk : k < 2) :
    ∑ kk : Fin 2, tableP2 r c (krOf k kk.val) =
      match r, c, k with
      | 0, 0, 0 => -1 | 0, 0, _ => 0
      | 0, 1, 0 => 3 | 0, 1, _ => 4
      | 0, _, 0 => 4 | 0, _, _ => 3
      | 1, 0, 0 => 0 | 1, 0, _ => -4
      | 1, _, _ => 4
      | 2, 0, _ => 3
      | 2, _, _ => -4
      | 3, 0, _ => 0
      | 3, 1, _ => -4
      | 3, _, _ => -1 := by
  interval_cases r <;> interval_cases c <;> interval_cases k <;>
    simp [Fin.sum_univ_two, tableP2, krOf]

theorem natW2 (r c k : ℕ) (hr : r < 4) (hc : c < 3) (hk : k < 2) :
    ∑ kk : Fin 2, tableP2 r c (krOf kk.val k) =
      match r, c, k with
      | 0, 0, 0 => 0 | 0, 0, _ => -1
      | 0, 1, 0 => 4 | 0, 1, _ => 3
      | 0, _, 0 => 3 | 0, _, _ => 4
      | 1, 0, 0 => -4 | 1, 0, _ => 0
      | 1, _, _ => 4
      | 2, 0, _ => 3
      | 2, _, _ => -4
      | 3, 0, _ => 0
      | 3, 1, _ => -4
      | 3, _, _ => -1 := by
  interval_cases r <;> interval_cases c <;> interval_cases k <;>
    simp [Fin.sum_univ_two, tableP2, krOf]

/-- Same-`i` block triple at `p = 3` (pure-`K` plus both cycle blocks):
`+2` at endpoints, `+4` inside, for every `k` and every `j`-type
Needs `hm : 3 ≤ m`: the closed cycle factors' three
`cj` classes are all present only then, and at `m < 3` the statement is
false. No `hn` is needed: the identity
holds also at `n = 1` (only the E0 row occurs). -/
theorem same3 {n m : ℕ} (hm : 3 ≤ m) (v : Fin n × Fin m × Fin 3) :
    (∑ k' ∈ Finset.univ.filter ((completeG 3).Adj v.2.2),
      smallFlow3 s(v, (v.1, v.2.1, k'))) +
    (∑ j' ∈ Finset.univ.filter ((cycleG m).Adj v.2.1), ∑ k' : Fin 3,
      smallFlow3 s(v, (v.1, j', k'))) =
      if rowOf n v.1.val v.1.val = 0 then 2 else 4 := by
  classical
  rw [pureK3 v, cycle_nbrs_eq hm v.2.1,
    Finset.sum_pair (upFin_ne_dnFin hm v.2.1)]
  set r := rowOf n v.1.val v.1.val with hr
  set k := v.2.2.val with hk
  have hk3 : k < 3 := v.2.2.isLt
  have hr01 : r = 0 ∨ r = 1 := by
    unfold rowOf at hr
    rw [if_pos rfl] at hr
    by_cases h : v.1.val = 0 ∨ v.1.val + 1 = n
    · rw [if_pos h] at hr; exact Or.inl hr
    · rw [if_neg h] at hr; exact Or.inr hr
  have hupblock : (∑ k' : Fin 3, smallFlow3 s(v, (v.1, upFin v.2.1, k'))) =
      if v.2.1.val + 1 = m then
        ∑ kk : Fin 3, tableP3 r 2 (krOf kk.val k)
      else
        ∑ kk : Fin 3, tableP3 r 1 (krOf k kk.val) := by
    by_cases hj : v.2.1.val + 1 = m
    · rw [if_pos hj]
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow3_mk]
      have hlex : ¬lexLe v (v.1, upFin v.2.1, kk) := by
        have h1 : v.1.val = (v.1, upFin v.2.1, kk).1.val := rfl
        have h2 : (upFin v.2.1).val = 0 := by
          rw [upFin_val, hj]; exact Nat.mod_self m
        unfold lexLe
        simp only [Prod.fst, Prod.snd]
        omega
      rw [smallG3_wfirst _ _ hlex, cjOf_up_from_up hm v.2.1]
    · rw [if_neg hj]
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow3_mk]
      have hlex : lexLe v (v.1, upFin v.2.1, kk) := by
        have hh : v.2.1.val < (upFin v.2.1).val := by
          rw [upFin_val, Nat.mod_eq_of_lt (by omega : v.2.1.val + 1 < m)]; omega
        exact lexLe_of_fst_eq_snd_lt rfl hh
      rw [smallG3_vfirst _ _ hlex, cjOf_up hm v.2.1]
  have hdnblock : (∑ k' : Fin 3, smallFlow3 s(v, (v.1, dnFin v.2.1, k'))) =
      if v.2.1.val = 0 then
        ∑ kk : Fin 3, tableP3 r 2 (krOf k kk.val)
      else
        ∑ kk : Fin 3, tableP3 r 1 (krOf kk.val k) := by
    by_cases hj : v.2.1.val = 0
    · rw [if_pos hj]
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow3_mk]
      have hlex : lexLe v (v.1, dnFin v.2.1, kk) := by
        have hh : v.2.1.val < (dnFin v.2.1).val := by
          have h2 : (dnFin v.2.1).val = m - 1 := by
            rw [dnFin_val]
            have e2 : (0 : ℕ) + m - 1 = m - 1 := by omega
            conv_lhs => rw [hj]
            rw [e2]; exact Nat.mod_eq_of_lt (by omega)
          rw [hj, h2]; omega
        exact lexLe_of_fst_eq_snd_lt rfl hh
      rw [smallG3_vfirst _ _ hlex, cjOf_j_dn hm v.2.1]
    · rw [if_neg hj]
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow3_mk]
      have hlex : ¬lexLe v (v.1, dnFin v.2.1, kk) := by
        have h2 : (dnFin v.2.1).val < v.2.1.val := by
          rw [dnFin_val]
          have heq : v.2.1.val + m - 1 = (v.2.1.val - 1) + m := by omega
          rw [heq, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : v.2.1.val - 1 < m)]
          omega
        unfold lexLe
        simp only [Prod.fst, Prod.snd]
        omega
      rw [smallG3_wfirst _ _ hlex, cjOf_dn_from_dn hm v.2.1]
  rw [hupblock, hdnblock]
  by_cases hj1 : v.2.1.val + 1 = m
  · by_cases hj0 : v.2.1.val = 0
    · omega
    · rcases hr01 with hrr | hrr <;> simp only [hrr] <;>
        rw [if_pos hj1, if_neg hj0,
          natW3 _ 2 k (by omega) (by norm_num) hk3,
          natW3 _ 1 k (by omega) (by norm_num) hk3] <;>
        interval_cases k <;> rfl
  · by_cases hj0 : v.2.1.val = 0
    · rcases hr01 with hrr | hrr <;> simp only [hrr] <;>
        rw [if_neg hj1, if_pos hj0,
          natV3 _ 1 k (by omega) (by norm_num) hk3,
          natV3 _ 2 k (by omega) (by norm_num) hk3] <;>
        interval_cases k <;> rfl
    · rcases hr01 with hrr | hrr <;> simp only [hrr] <;>
        rw [if_neg hj1, if_neg hj0,
          natV3 _ 1 k (by omega) (by norm_num) hk3,
          natW3 _ 1 k (by omega) (by norm_num) hk3] <;>
        interval_cases k <;> rfl

/-- Same-`i` block triple at `p = 2`: `+5` at endpoints, `+10` inside.
Needs `hm : 3 ≤ m` (same reason as `same3`); no `hn` needed. -/
theorem same2 {n m : ℕ} (hm : 3 ≤ m) (v : Fin n × Fin m × Fin 2) :
    (∑ k' ∈ Finset.univ.filter ((completeG 2).Adj v.2.2),
      smallFlow2 s(v, (v.1, v.2.1, k'))) +
    (∑ j' ∈ Finset.univ.filter ((cycleG m).Adj v.2.1), ∑ k' : Fin 2,
      smallFlow2 s(v, (v.1, j', k'))) =
      if rowOf n v.1.val v.1.val = 0 then 5 else 10 := by
  classical
  rw [pureK2 v, cycle_nbrs_eq hm v.2.1,
    Finset.sum_pair (upFin_ne_dnFin hm v.2.1)]
  set r := rowOf n v.1.val v.1.val with hr
  set k := v.2.2.val with hk
  have hk2 : k < 2 := v.2.2.isLt
  have hr01 : r = 0 ∨ r = 1 := by
    unfold rowOf at hr
    rw [if_pos rfl] at hr
    by_cases h : v.1.val = 0 ∨ v.1.val + 1 = n
    · rw [if_pos h] at hr; exact Or.inl hr
    · rw [if_neg h] at hr; exact Or.inr hr
  have hupblock : (∑ k' : Fin 2, smallFlow2 s(v, (v.1, upFin v.2.1, k'))) =
      if v.2.1.val + 1 = m then
        ∑ kk : Fin 2, tableP2 r 2 (krOf kk.val k)
      else
        ∑ kk : Fin 2, tableP2 r 1 (krOf k kk.val) := by
    by_cases hj : v.2.1.val + 1 = m
    · rw [if_pos hj]
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow2_mk]
      have hlex : ¬lexLe v (v.1, upFin v.2.1, kk) := by
        have h2 : (upFin v.2.1).val = 0 := by
          rw [upFin_val, hj]; exact Nat.mod_self m
        unfold lexLe
        simp only [Prod.fst, Prod.snd]
        omega
      rw [smallG2_wfirst _ _ hlex, cjOf_up_from_up hm v.2.1]
    · rw [if_neg hj]
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow2_mk]
      have hlex : lexLe v (v.1, upFin v.2.1, kk) := by
        have hh : v.2.1.val < (upFin v.2.1).val := by
          rw [upFin_val, Nat.mod_eq_of_lt (by omega : v.2.1.val + 1 < m)]; omega
        exact lexLe_of_fst_eq_snd_lt rfl hh
      rw [smallG2_vfirst _ _ hlex, cjOf_up hm v.2.1]
  have hdnblock : (∑ k' : Fin 2, smallFlow2 s(v, (v.1, dnFin v.2.1, k'))) =
      if v.2.1.val = 0 then
        ∑ kk : Fin 2, tableP2 r 2 (krOf k kk.val)
      else
        ∑ kk : Fin 2, tableP2 r 1 (krOf kk.val k) := by
    by_cases hj : v.2.1.val = 0
    · rw [if_pos hj]
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow2_mk]
      have hlex : lexLe v (v.1, dnFin v.2.1, kk) := by
        have hh : v.2.1.val < (dnFin v.2.1).val := by
          have h2 : (dnFin v.2.1).val = m - 1 := by
            rw [dnFin_val]
            have e2 : (0 : ℕ) + m - 1 = m - 1 := by omega
            conv_lhs => rw [hj]
            rw [e2]; exact Nat.mod_eq_of_lt (by omega)
          rw [hj, h2]; omega
        exact lexLe_of_fst_eq_snd_lt rfl hh
      rw [smallG2_vfirst _ _ hlex, cjOf_j_dn hm v.2.1]
    · rw [if_neg hj]
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow2_mk]
      have hlex : ¬lexLe v (v.1, dnFin v.2.1, kk) := by
        have h2 : (dnFin v.2.1).val < v.2.1.val := by
          rw [dnFin_val]
          have heq : v.2.1.val + m - 1 = (v.2.1.val - 1) + m := by omega
          rw [heq, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : v.2.1.val - 1 < m)]
          omega
        unfold lexLe
        simp only [Prod.fst, Prod.snd]
        omega
      rw [smallG2_wfirst _ _ hlex, cjOf_dn_from_dn hm v.2.1]
  rw [hupblock, hdnblock]
  by_cases hj1 : v.2.1.val + 1 = m
  · by_cases hj0 : v.2.1.val = 0
    · omega
    · rcases hr01 with hrr | hrr <;> simp only [hrr] <;>
        rw [if_pos hj1, if_neg hj0,
          natW2 _ 2 k (by omega) (by norm_num) hk2,
          natW2 _ 1 k (by omega) (by norm_num) hk2] <;>
        interval_cases k <;> rfl
  · by_cases hj0 : v.2.1.val = 0
    · rcases hr01 with hrr | hrr <;> simp only [hrr] <;>
        rw [if_neg hj1, if_pos hj0,
          natV2 _ 1 k (by omega) (by norm_num) hk2,
          natV2 _ 2 k (by omega) (by norm_num) hk2] <;>
        interval_cases k <;> rfl
    · rcases hr01 with hrr | hrr <;> simp only [hrr] <;>
        rw [if_neg hj1, if_neg hj0,
          natV2 _ 1 k (by omega) (by norm_num) hk2,
          natW2 _ 1 k (by omega) (by norm_num) hk2] <;>
        interval_cases k <;> rfl

/-- Cross-`i` block triple at `p = 3`: summing over `j' ∈ {j-1, j, j+1}` and
all `k'` from a neighbouring slice `i'` gives `-2`.
Needs `hm : 3 ≤ m` so that the closed cycle neighbourhood has all three
`cj ∈ {=, +, -}` classes. -/
theorem cross3 {n m : ℕ} (hm : 3 ≤ m) (v : Fin n × Fin m × Fin 3) (i' : Fin n)
    (hi' : (pathG n).Adj v.1 i') :
    (∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1), ∑ k' : Fin 3,
      smallFlow3 s(v, (i', j', k'))) = -2 := by
  classical
  rw [pathG_adj] at hi'
  obtain ⟨-, hdisj⟩ := hi'
  rw [cycle_closed_eq hm v.2.1]
  have hne1 : v.2.1 ≠ upFin v.2.1 := j_ne_up hm v.2.1
  have hne2 : v.2.1 ≠ dnFin v.2.1 := j_ne_dn hm v.2.1
  have hne3 : upFin v.2.1 ≠ dnFin v.2.1 := upFin_ne_dnFin hm v.2.1
  rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
  set k := v.2.2.val with hk
  have hk3 : k < 3 := v.2.2.isLt
  rcases hdisj with hup | hdn
  · -- i' = i+1: v-first mode for all three blocks.
    have hrow : rowOf n v.1.val i'.val = 2 ∨ rowOf n v.1.val i'.val = 3 := by
      unfold rowOf
      rw [if_neg (by omega : ¬ v.1.val = i'.val)]
      by_cases h : v.1.val = 0 ∨ i'.val + 1 = n
      · rw [if_pos h]; exact Or.inl rfl
      · rw [if_neg h]; exact Or.inr rfl
    have hb0 : (∑ k' : Fin 3, smallFlow3 s(v, (i', v.2.1, k'))) =
        ∑ kk : Fin 3, tableP3 (rowOf n v.1.val i'.val) 0 (krOf k kk.val) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow3_mk]
      have hlex : lexLe v (i', v.2.1, kk) :=
        lexLe_of_fst_lt (show v.1.val < i'.val by omega)
      rw [smallG3_vfirst _ _ hlex, cjOf_self]
    have hb1 : (∑ k' : Fin 3, smallFlow3 s(v, (i', upFin v.2.1, k'))) =
        ∑ kk : Fin 3, tableP3 (rowOf n v.1.val i'.val) 1 (krOf k kk.val) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow3_mk]
      have hlex : lexLe v (i', upFin v.2.1, kk) :=
        lexLe_of_fst_lt (show v.1.val < i'.val by omega)
      rw [smallG3_vfirst _ _ hlex, cjOf_up hm v.2.1]
    have hb2 : (∑ k' : Fin 3, smallFlow3 s(v, (i', dnFin v.2.1, k'))) =
        ∑ kk : Fin 3, tableP3 (rowOf n v.1.val i'.val) 2 (krOf k kk.val) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow3_mk]
      have hlex : lexLe v (i', dnFin v.2.1, kk) :=
        lexLe_of_fst_lt (show v.1.val < i'.val by omega)
      rw [smallG3_vfirst _ _ hlex, cjOf_j_dn hm v.2.1]
    rw [hb0, hb1, hb2]
    rcases hrow with hrr | hrr <;> simp only [hrr] <;>
      rw [natV3 _ 0 k (by norm_num) (by norm_num) hk3,
        natV3 _ 1 k (by norm_num) (by norm_num) hk3,
        natV3 _ 2 k (by norm_num) (by norm_num) hk3] <;>
      interval_cases k <;> rfl
  · -- i'.val + 1 = i.val: w-first mode for all three blocks.
    have hrow : rowOf n i'.val v.1.val = 2 ∨ rowOf n i'.val v.1.val = 3 := by
      unfold rowOf
      rw [if_neg (by omega : ¬ i'.val = v.1.val)]
      by_cases h : i'.val = 0 ∨ v.1.val + 1 = n
      · rw [if_pos h]; exact Or.inl rfl
      · rw [if_neg h]; exact Or.inr rfl
    have hb0 : (∑ k' : Fin 3, smallFlow3 s(v, (i', v.2.1, k'))) =
        ∑ kk : Fin 3, tableP3 (rowOf n i'.val v.1.val) 0 (krOf kk.val k) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow3_mk]
      have hlex : ¬lexLe v (i', v.2.1, kk) :=
        not_lexLe_of_fst_gt (show i'.val < v.1.val by omega)
      rw [smallG3_wfirst _ _ hlex, cjOf_self]
    have hb1 : (∑ k' : Fin 3, smallFlow3 s(v, (i', upFin v.2.1, k'))) =
        ∑ kk : Fin 3, tableP3 (rowOf n i'.val v.1.val) 2 (krOf kk.val k) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow3_mk]
      have hlex : ¬lexLe v (i', upFin v.2.1, kk) :=
        not_lexLe_of_fst_gt (show i'.val < v.1.val by omega)
      rw [smallG3_wfirst _ _ hlex, cjOf_up_from_up hm v.2.1]
    have hb2 : (∑ k' : Fin 3, smallFlow3 s(v, (i', dnFin v.2.1, k'))) =
        ∑ kk : Fin 3, tableP3 (rowOf n i'.val v.1.val) 1 (krOf kk.val k) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow3_mk]
      have hlex : ¬lexLe v (i', dnFin v.2.1, kk) :=
        not_lexLe_of_fst_gt (show i'.val < v.1.val by omega)
      rw [smallG3_wfirst _ _ hlex, cjOf_dn_from_dn hm v.2.1]
    rw [hb0, hb1, hb2]
    rcases hrow with hrr | hrr <;> simp only [hrr] <;>
      rw [natW3 _ 0 k (by norm_num) (by norm_num) hk3,
        natW3 _ 2 k (by norm_num) (by norm_num) hk3,
        natW3 _ 1 k (by norm_num) (by norm_num) hk3] <;>
      interval_cases k <;> rfl

/-- Cross-`i` block triple at `p = 2`: `-5`. Needs `hm : 3 ≤ m`. -/
theorem cross2 {n m : ℕ} (hm : 3 ≤ m) (v : Fin n × Fin m × Fin 2) (i' : Fin n)
    (hi' : (pathG n).Adj v.1 i') :
    (∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1), ∑ k' : Fin 2,
      smallFlow2 s(v, (i', j', k'))) = -5 := by
  classical
  rw [pathG_adj] at hi'
  obtain ⟨-, hdisj⟩ := hi'
  rw [cycle_closed_eq hm v.2.1]
  have hne1 : v.2.1 ≠ upFin v.2.1 := j_ne_up hm v.2.1
  have hne2 : v.2.1 ≠ dnFin v.2.1 := j_ne_dn hm v.2.1
  have hne3 : upFin v.2.1 ≠ dnFin v.2.1 := upFin_ne_dnFin hm v.2.1
  rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
  set k := v.2.2.val with hk
  have hk2 : k < 2 := v.2.2.isLt
  rcases hdisj with hup | hdn
  · -- i' = i+1: v-first mode for all three blocks.
    have hrow : rowOf n v.1.val i'.val = 2 ∨ rowOf n v.1.val i'.val = 3 := by
      unfold rowOf
      rw [if_neg (by omega : ¬ v.1.val = i'.val)]
      by_cases h : v.1.val = 0 ∨ i'.val + 1 = n
      · rw [if_pos h]; exact Or.inl rfl
      · rw [if_neg h]; exact Or.inr rfl
    have hb0 : (∑ k' : Fin 2, smallFlow2 s(v, (i', v.2.1, k'))) =
        ∑ kk : Fin 2, tableP2 (rowOf n v.1.val i'.val) 0 (krOf k kk.val) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow2_mk]
      have hlex : lexLe v (i', v.2.1, kk) :=
        lexLe_of_fst_lt (show v.1.val < i'.val by omega)
      rw [smallG2_vfirst _ _ hlex, cjOf_self]
    have hb1 : (∑ k' : Fin 2, smallFlow2 s(v, (i', upFin v.2.1, k'))) =
        ∑ kk : Fin 2, tableP2 (rowOf n v.1.val i'.val) 1 (krOf k kk.val) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow2_mk]
      have hlex : lexLe v (i', upFin v.2.1, kk) :=
        lexLe_of_fst_lt (show v.1.val < i'.val by omega)
      rw [smallG2_vfirst _ _ hlex, cjOf_up hm v.2.1]
    have hb2 : (∑ k' : Fin 2, smallFlow2 s(v, (i', dnFin v.2.1, k'))) =
        ∑ kk : Fin 2, tableP2 (rowOf n v.1.val i'.val) 2 (krOf k kk.val) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow2_mk]
      have hlex : lexLe v (i', dnFin v.2.1, kk) :=
        lexLe_of_fst_lt (show v.1.val < i'.val by omega)
      rw [smallG2_vfirst _ _ hlex, cjOf_j_dn hm v.2.1]
    rw [hb0, hb1, hb2]
    rcases hrow with hrr | hrr <;> simp only [hrr] <;>
      rw [natV2 _ 0 k (by norm_num) (by norm_num) hk2,
        natV2 _ 1 k (by norm_num) (by norm_num) hk2,
        natV2 _ 2 k (by norm_num) (by norm_num) hk2] <;>
      interval_cases k <;> rfl
  · -- i'.val + 1 = i.val: w-first mode for all three blocks.
    have hrow : rowOf n i'.val v.1.val = 2 ∨ rowOf n i'.val v.1.val = 3 := by
      unfold rowOf
      rw [if_neg (by omega : ¬ i'.val = v.1.val)]
      by_cases h : i'.val = 0 ∨ v.1.val + 1 = n
      · rw [if_pos h]; exact Or.inl rfl
      · rw [if_neg h]; exact Or.inr rfl
    have hb0 : (∑ k' : Fin 2, smallFlow2 s(v, (i', v.2.1, k'))) =
        ∑ kk : Fin 2, tableP2 (rowOf n i'.val v.1.val) 0 (krOf kk.val k) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow2_mk]
      have hlex : ¬lexLe v (i', v.2.1, kk) :=
        not_lexLe_of_fst_gt (show i'.val < v.1.val by omega)
      rw [smallG2_wfirst _ _ hlex, cjOf_self]
    have hb1 : (∑ k' : Fin 2, smallFlow2 s(v, (i', upFin v.2.1, k'))) =
        ∑ kk : Fin 2, tableP2 (rowOf n i'.val v.1.val) 2 (krOf kk.val k) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow2_mk]
      have hlex : ¬lexLe v (i', upFin v.2.1, kk) :=
        not_lexLe_of_fst_gt (show i'.val < v.1.val by omega)
      rw [smallG2_wfirst _ _ hlex, cjOf_up_from_up hm v.2.1]
    have hb2 : (∑ k' : Fin 2, smallFlow2 s(v, (i', dnFin v.2.1, k'))) =
        ∑ kk : Fin 2, tableP2 (rowOf n i'.val v.1.val) 1 (krOf kk.val k) := by
      apply Finset.sum_congr rfl
      intro kk _
      rw [smallFlow2_mk]
      have hlex : ¬lexLe v (i', dnFin v.2.1, kk) :=
        not_lexLe_of_fst_gt (show i'.val < v.1.val by omega)
      rw [smallG2_wfirst _ _ hlex, cjOf_dn_from_dn hm v.2.1]
    rw [hb0, hb1, hb2]
    rcases hrow with hrr | hrr <;> simp only [hrr] <;>
      rw [natW2 _ 0 k (by norm_num) (by norm_num) hk2,
        natW2 _ 2 k (by norm_num) (by norm_num) hk2,
        natW2 _ 1 k (by norm_num) (by norm_num) hk2] <;>
      interval_cases k <;> rfl



/-- Vertex-sum assembly for `smallFlow3`: the neighbour sum splits by the
first coordinate (`i' = i` gives `same3`, path neighbours give `cross3`).
The closed product sum is grouped by `i'`; the diagonal term `f(v, v)`
appears on both sides (product sum and the removed singleton) and cancels. -/
theorem small3_vertex_sum {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m)
    (v : Fin n × Fin m × Fin 3) :
    ∑ u ∈ Finset.univ.filter ((strongProd n m 3).Adj v),
      smallFlow3 s(v, u) = 0 := by
  classical
  -- Closed path neighbourhood as `insert i (open neighbours)`.
  have hnotP : v.1 ∉ Finset.univ.filter ((pathG n).Adj v.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pathG_adj]
    exact fun h => h.1 rfl
  have heqP : Finset.univ.filter (AdjOrEq (pathG n) v.1) =
      insert v.1 (Finset.univ.filter ((pathG n).Adj v.1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  -- Closed cycle neighbourhood as `insert j (open neighbours)`.
  have hnotC : v.2.1 ∉ Finset.univ.filter ((cycleG m).Adj v.2.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cycleG_adj]
    exact fun h => h.1 rfl
  have heqC : Finset.univ.filter (AdjOrEq (cycleG m) v.2.1) =
      insert v.2.1 (Finset.univ.filter ((cycleG m).Adj v.2.1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  -- Complete closed neighbourhood is all of `Fin 3`.
  have heqK : Finset.univ.filter (AdjOrEq (completeG 3) v.2.2) =
      (Finset.univ : Finset (Fin 3)) := by
    apply Finset.eq_univ_of_forall
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x = v.2.2
    · exact Or.inl hx.symm
    · right
      rw [completeG_adj]
      exact fun he => hx he.symm
  -- The diagonal block `i' = i, j' = j` over all `k'` splits off the self term.
  have hdiag : (∑ k' : Fin 3, smallFlow3 s(v, (v.1, v.2.1, k'))) =
      (∑ k' ∈ Finset.univ.filter ((completeG 3).Adj v.2.2),
        smallFlow3 s(v, (v.1, v.2.1, k'))) + smallFlow3 s(v, v) := by
    have hfilter : Finset.univ.filter ((completeG 3).Adj v.2.2) =
        Finset.univ \ {v.2.2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_singleton, completeG_adj]
      constructor <;> intro h <;> exact Ne.symm h
    rw [hfilter]
    have h2 := Finset.add_sum_erase Finset.univ
      (fun k' => smallFlow3 s(v, (v.1, v.2.1, k'))) (Finset.mem_univ v.2.2)
    have herase : Finset.univ.erase v.2.2 = Finset.univ \ {v.2.2} := by
      ext x
      simp [Finset.mem_erase]
    rw [herase] at h2
    linarith [h2]
  have hmem : v ∈ (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
      ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
        (Finset.univ.filter (AdjOrEq (completeG 3) v.2.2))) := by
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  have hsplit := Finset.sum_sdiff (s₁ := ({v} : Finset (Fin n × Fin m × Fin 3)))
    (s₂ := (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
      ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
        (Finset.univ.filter (AdjOrEq (completeG 3) v.2.2)))) (f := fun u => smallFlow3 s(v, u))
    (Finset.singleton_subset_iff.mpr hmem)
  rw [strong_ne_filter]
  rw [Finset.sum_singleton] at hsplit
  have hgoal : (∑ u ∈ (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
        ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
          (Finset.univ.filter (AdjOrEq (completeG 3) v.2.2))) \ {v},
      smallFlow3 s(v, u)) =
      (∑ u ∈ (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
        ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
          (Finset.univ.filter (AdjOrEq (completeG 3) v.2.2))),
        smallFlow3 s(v, u)) - smallFlow3 s(v, v) := by
    linarith [hsplit]
  rw [hgoal, Finset.sum_product]
  -- expand inner product sums
  have hinner : ∀ i' : Fin n, (∑ y ∈ (Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
        (Finset.univ.filter (AdjOrEq (completeG 3) v.2.2)), smallFlow3 s(v, (i', y))) =
      ∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1),
        ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG 3) v.2.2),
          smallFlow3 s(v, (i', j', k')) := by
    intro i'
    rw [Finset.sum_product]
  rw [Finset.sum_congr rfl (fun i' _ => hinner i')]
  rw [heqP, Finset.sum_insert hnotP]
  -- The `i' = v.1` block: split `j'` closed into `j` itself plus cycle neighbours.
  have hblock_self : (∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1),
        ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG 3) v.2.2),
          smallFlow3 s(v, (v.1, j', k'))) =
      (∑ k' ∈ Finset.univ.filter ((completeG 3).Adj v.2.2),
        smallFlow3 s(v, (v.1, v.2.1, k'))) +
      (∑ j' ∈ Finset.univ.filter ((cycleG m).Adj v.2.1), ∑ k' : Fin 3,
        smallFlow3 s(v, (v.1, j', k'))) + smallFlow3 s(v, v) := by
    rw [heqC, Finset.sum_insert hnotC, heqK, hdiag]
    ring
  have hblock_cross : ∀ i' ∈ Finset.univ.filter ((pathG n).Adj v.1),
      (∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1),
        ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG 3) v.2.2),
          smallFlow3 s(v, (i', j', k'))) = -2 := by
    intro i' hi'
    have hi'' : (pathG n).Adj v.1 i' := by
      simpa using hi'
    rw [heqK]
    exact cross3 hm v i' hi''
  rw [hblock_self]
  have hsumcross : (∑ i' ∈ Finset.univ.filter ((pathG n).Adj v.1),
        ∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1),
          ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG 3) v.2.2),
            smallFlow3 s(v, (i', j', k'))) =
      ((Finset.univ.filter ((pathG n).Adj v.1)).card : ℤ) * (-2) := by
    rw [Finset.sum_congr rfl (fun i' hi' => hblock_cross i' hi')]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsame := same3 hm v
  have hcard : (Finset.univ.filter ((pathG n).Adj v.1)).card = degP n v.1.val :=
    card_path_nbrs v.1
  by_cases hend : v.1.val = 0 ∨ v.1.val + 1 = n
  · have hdeg : degP n v.1.val = 1 := by
      unfold degP
      rcases hend with h | h
      · rw [h]
        simp
        omega
      · have h1 : 0 < v.1.val := by omega
        rw [if_pos h1, if_neg (by omega : ¬ v.1.val + 1 < n)]
    have hrow : rowOf n v.1.val v.1.val = 0 := by
      unfold rowOf
      rw [if_pos rfl, if_pos hend]
    rw [hsumcross, hcard, hdeg] at *
    simp [hrow] at hsame ⊢
    linarith [hsame]
  · have hdeg : degP n v.1.val = 2 := by
      unfold degP
      have h1 : 0 < v.1.val := by omega
      have h2 : v.1.val + 1 < n := by omega
      rw [if_pos h1, if_pos h2]
    have hrow : rowOf n v.1.val v.1.val = 1 := by
      unfold rowOf
      rw [if_pos rfl, if_neg hend]
    rw [hsumcross, hcard, hdeg] at *
    simp [hrow] at hsame ⊢
    linarith [hsame]

/-- Vertex-sum assembly for `smallFlow2` (same decomposition as `small3`). -/
theorem small2_vertex_sum {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m)
    (v : Fin n × Fin m × Fin 2) :
    ∑ u ∈ Finset.univ.filter ((strongProd n m 2).Adj v),
      smallFlow2 s(v, u) = 0 := by
  classical
  have hnotP : v.1 ∉ Finset.univ.filter ((pathG n).Adj v.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pathG_adj]
    exact fun h => h.1 rfl
  have heqP : Finset.univ.filter (AdjOrEq (pathG n) v.1) =
      insert v.1 (Finset.univ.filter ((pathG n).Adj v.1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  have hnotC : v.2.1 ∉ Finset.univ.filter ((cycleG m).Adj v.2.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cycleG_adj]
    exact fun h => h.1 rfl
  have heqC : Finset.univ.filter (AdjOrEq (cycleG m) v.2.1) =
      insert v.2.1 (Finset.univ.filter ((cycleG m).Adj v.2.1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  have heqK : Finset.univ.filter (AdjOrEq (completeG 2) v.2.2) =
      (Finset.univ : Finset (Fin 2)) := by
    apply Finset.eq_univ_of_forall
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x = v.2.2
    · exact Or.inl hx.symm
    · right
      rw [completeG_adj]
      exact fun he => hx he.symm
  have hdiag : (∑ k' : Fin 2, smallFlow2 s(v, (v.1, v.2.1, k'))) =
      (∑ k' ∈ Finset.univ.filter ((completeG 2).Adj v.2.2),
        smallFlow2 s(v, (v.1, v.2.1, k'))) + smallFlow2 s(v, v) := by
    have hfilter : Finset.univ.filter ((completeG 2).Adj v.2.2) =
        Finset.univ \ {v.2.2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_singleton, completeG_adj]
      constructor <;> intro h <;> exact Ne.symm h
    rw [hfilter]
    have h2 := Finset.add_sum_erase Finset.univ
      (fun k' => smallFlow2 s(v, (v.1, v.2.1, k'))) (Finset.mem_univ v.2.2)
    have herase : Finset.univ.erase v.2.2 = Finset.univ \ {v.2.2} := by
      ext x
      simp [Finset.mem_erase]
    rw [herase] at h2
    linarith [h2]
  have hmem : v ∈ (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
      ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
        (Finset.univ.filter (AdjOrEq (completeG 2) v.2.2))) := by
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  have hsplit := Finset.sum_sdiff (s₁ := ({v} : Finset (Fin n × Fin m × Fin 2)))
    (s₂ := (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
      ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
        (Finset.univ.filter (AdjOrEq (completeG 2) v.2.2)))) (f := fun u => smallFlow2 s(v, u))
    (Finset.singleton_subset_iff.mpr hmem)
  rw [strong_ne_filter]
  rw [Finset.sum_singleton] at hsplit
  have hgoal : (∑ u ∈ (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
        ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
          (Finset.univ.filter (AdjOrEq (completeG 2) v.2.2))) \ {v},
      smallFlow2 s(v, u)) =
      (∑ u ∈ (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
        ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
          (Finset.univ.filter (AdjOrEq (completeG 2) v.2.2))),
        smallFlow2 s(v, u)) - smallFlow2 s(v, v) := by
    linarith [hsplit]
  rw [hgoal, Finset.sum_product]
  have hinner : ∀ i' : Fin n, (∑ y ∈ (Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
        (Finset.univ.filter (AdjOrEq (completeG 2) v.2.2)), smallFlow2 s(v, (i', y))) =
      ∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1),
        ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG 2) v.2.2),
          smallFlow2 s(v, (i', j', k')) := by
    intro i'
    rw [Finset.sum_product]
  rw [Finset.sum_congr rfl (fun i' _ => hinner i')]
  rw [heqP, Finset.sum_insert hnotP]
  have hblock_self : (∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1),
        ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG 2) v.2.2),
          smallFlow2 s(v, (v.1, j', k'))) =
      (∑ k' ∈ Finset.univ.filter ((completeG 2).Adj v.2.2),
        smallFlow2 s(v, (v.1, v.2.1, k'))) +
      (∑ j' ∈ Finset.univ.filter ((cycleG m).Adj v.2.1), ∑ k' : Fin 2,
        smallFlow2 s(v, (v.1, j', k'))) + smallFlow2 s(v, v) := by
    rw [heqC, Finset.sum_insert hnotC, heqK, hdiag]
    ring
  have hblock_cross : ∀ i' ∈ Finset.univ.filter ((pathG n).Adj v.1),
      (∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1),
        ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG 2) v.2.2),
          smallFlow2 s(v, (i', j', k'))) = -5 := by
    intro i' hi'
    have hi'' : (pathG n).Adj v.1 i' := by
      simpa using hi'
    rw [heqK]
    exact cross2 hm v i' hi''
  rw [hblock_self]
  have hsumcross : (∑ i' ∈ Finset.univ.filter ((pathG n).Adj v.1),
        ∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1),
          ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG 2) v.2.2),
            smallFlow2 s(v, (i', j', k'))) =
      ((Finset.univ.filter ((pathG n).Adj v.1)).card : ℤ) * (-5) := by
    rw [Finset.sum_congr rfl (fun i' hi' => hblock_cross i' hi')]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsame := same2 hm v
  have hcard : (Finset.univ.filter ((pathG n).Adj v.1)).card = degP n v.1.val :=
    card_path_nbrs v.1
  by_cases hend : v.1.val = 0 ∨ v.1.val + 1 = n
  · have hdeg : degP n v.1.val = 1 := by
      unfold degP
      rcases hend with h | h
      · rw [h]
        simp
        omega
      · have h1 : 0 < v.1.val := by omega
        rw [if_pos h1, if_neg (by omega : ¬ v.1.val + 1 < n)]
    have hrow : rowOf n v.1.val v.1.val = 0 := by
      unfold rowOf
      rw [if_pos rfl, if_pos hend]
    rw [hsumcross, hcard, hdeg] at *
    simp [hrow] at hsame ⊢
    linarith [hsame]
  · have hdeg : degP n v.1.val = 2 := by
      unfold degP
      have h1 : 0 < v.1.val := by omega
      have h2 : v.1.val + 1 < n := by omega
      rw [if_pos h1, if_pos h2]
    have hrow : rowOf n v.1.val v.1.val = 1 := by
      unfold rowOf
      rw [if_pos rfl, if_neg hend]
    rw [hsumcross, hcard, hdeg] at *
    simp [hrow] at hsame ⊢
    linarith [hsame]

/-- The `p = 3` class-table construction is a zero-sum 3-flow
: `same3 hm + cross3 hm` at endpoints, `same3 + 2 · cross3`
inside. -/
theorem small3_isFlow {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) :
    IsZeroSumFlow (strongProd n m 3) 3 smallFlow3 := by
  constructor
  · intro a b _
    rw [smallFlow3_mk]
    have hmem := tableP3_mem (classOf (canon a b) (if lexLe a b then b else a)).1
      (classOf (canon a b) (if lexLe a b then b else a)).2.1
      (classOf (canon a b) (if lexLe a b then b else a)).2.2
      (by unfold classOf rowOf; split_ifs <;> omega)
      (by simp only [classOf]; unfold cjOf; split_ifs <;> omega)
      (by simp only [classOf]; unfold krOf; split_ifs <;> omega)
    have hval : smallG3 a b =
        tableP3 (classOf (canon a b) (if lexLe a b then b else a)).1
          (classOf (canon a b) (if lexLe a b then b else a)).2.1
          (classOf (canon a b) (if lexLe a b then b else a)).2.2 := rfl
    rw [hval]
    rcases hmem with h | h | h | h <;> rw [h] <;> norm_num
  · intro v
    exact small3_vertex_sum hn hm v

/-- The `p = 2` class-table construction is a zero-sum 3-flow (`same2 hm`,
`cross2 hm` likewise). -/
theorem small2_isFlow {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) :
    IsZeroSumFlow (strongProd n m 2) 3 smallFlow2 := by
  constructor
  · intro a b _
    rw [smallFlow2_mk]
    have hmem := tableP2_mem (classOf (canon a b) (if lexLe a b then b else a)).1
      (classOf (canon a b) (if lexLe a b then b else a)).2.1
      (classOf (canon a b) (if lexLe a b then b else a)).2.2
      (by unfold classOf rowOf; split_ifs <;> omega)
      (by simp only [classOf]; unfold cjOf; split_ifs <;> omega)
      (by simp only [classOf]; unfold krOf; split_ifs <;> omega)
    have hval : smallG2 a b =
        tableP2 (classOf (canon a b) (if lexLe a b then b else a)).1
          (classOf (canon a b) (if lexLe a b then b else a)).2.1
          (classOf (canon a b) (if lexLe a b then b else a)).2.2 := rfl
    rw [hval]
    rcases hmem with h | h | h | h <;> rw [h] <;> norm_num
  · intro v
    exact small2_vertex_sum hn hm v

end ZSFlow
