import Proofs.ZSF_Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

/-!
# Neighbourhoods of the three-factor products

The neighbour finset of every vertex is rewritten coordinate-wise so that
vertex sums factor. `degP` counts the path-neighbours of `i` (1 at the two
endpoints, 2 inside); every cycle vertex has exactly two neighbours when
`m ≥ 3`. The degree formulas below follow.
-/

namespace ZSFlow

open Finset SimpleGraph

/-- Number of neighbours of `i` in `pathG n`: `1` at an endpoint, `2`
inside. Written as a sum of two boundary indicators so that the value at
`n = 1` is `0` (the sole vertex has no neighbours); the older if-form
`if i = 0 ∨ i + 1 = n then 1 else 2` wrongly gave `1` there. The two forms
agree for `2 ≤ n`. -/
def degP (n i : ℕ) : ℕ := (if 0 < i then 1 else 0) + (if i + 1 < n then 1 else 0)

/-- Categorical neighbours of `v`: the cartesian product of the factor
neighbour sets (`catProd_adj`). -/
theorem cat_ne_filter {n m p : ℕ} (v : Fin n × Fin m × Fin p) :
    Finset.univ.filter ((catProd n m p).Adj v) =
      (Finset.univ.filter ((pathG n).Adj v.1)) ×ˢ
        ((Finset.univ.filter ((cycleG m).Adj v.2.1)) ×ˢ
          (Finset.univ.filter ((completeG p).Adj v.2.2))) := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  rw [catProd_adj]
  constructor
  · rintro ⟨hne, h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1, h2, h3⟩
    intro he
    have e1 : v.1 = w.1 := congrArg Prod.fst he
    rw [pathG_adj] at h1
    exact h1.1 e1

/-- Strong neighbours of `v`: the closed-factor-neighbourhood product minus
`{v}` itself (`strongProd_adj`). -/
theorem strong_ne_filter {n m p : ℕ} (v : Fin n × Fin m × Fin p) :
    Finset.univ.filter ((strongProd n m p).Adj v) =
      ((Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
        ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
          (Finset.univ.filter (AdjOrEq (completeG p) v.2.2)))) \ {v} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Finset.mem_product, Finset.mem_singleton]
  rw [strongProd_adj]
  constructor
  · rintro ⟨hne, h1, h2, h3⟩
    exact ⟨⟨h1, h2, h3⟩, fun he => hne he.symm⟩
  · rintro ⟨⟨h1, h2, h3⟩, hne⟩
    exact ⟨fun he => hne he.symm, h1, h2, h3⟩

/-- The cycle neighbours of a vertex, as finset cardinal `2` when `m ≥ 3`
(the two neighbours `j ± 1` are distinct). -/
theorem card_cycle_nbrs {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    (Finset.univ.filter ((cycleG m).Adj j)).card = 2 := by
  classical
  have hjm := j.isLt
  -- The two neighbours as plain Nat values.
  set a : ℕ := if j.val + 1 = m then 0 else j.val + 1 with ha
  set b : ℕ := if j.val = 0 then m - 1 else j.val - 1 with hb
  have ha_lt : a < m := by
    by_cases hc : j.val + 1 = m <;> simp [ha, hc] <;> omega
  have hb_lt : b < m := by
    by_cases hc : j.val = 0 <;> simp [hb, hc] <;> omega
  have ha_mod : (j.val + 1) % m = a := by
    by_cases hc : j.val + 1 = m
    · rw [ha, if_pos hc, hc]
      exact Nat.mod_self m
    · rw [ha, if_neg hc]
      exact Nat.mod_eq_of_lt (by omega)
  have hb_mod : (j.val + m - 1) % m = b := by
    by_cases hc : j.val = 0
    · have h2 : (0 + m - 1) % m = m - 1 := by
        have heq : (0 : ℕ) + m - 1 = m - 1 := by omega
        rw [heq]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hb, if_pos hc, hc]
      exact h2
    · have heq : j.val + m - 1 = (j.val - 1) + m := by omega
      have hlt : j.val - 1 < m := by omega
      have h2 : (j.val + m - 1) % m = j.val - 1 := by
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hb, if_neg hc]
      exact h2
  set up : Fin m := ⟨a, ha_lt⟩ with hup
  set dn : Fin m := ⟨b, hb_lt⟩ with hdn
  have hup_adj : (cycleG m).Adj j up := by
    rw [cycleG_adj]
    by_cases hj : j.val + 1 = m
    · have haval : up.val = 0 := by
        simp only [hup, ha]
        rw [if_pos hj]
      refine ⟨?_, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
      · intro he
        have hv := congrArg Fin.val he
        rw [haval] at hv
        omega
      · exact haval
      · exact hj
    · have haval : up.val = j.val + 1 := by
        simp only [hup, ha]
        rw [if_neg hj]
      refine ⟨?_, Or.inl ?_⟩
      · intro he
        have hv := congrArg Fin.val he
        rw [haval] at hv
        omega
      · rw [haval]
  have hdn_adj : (cycleG m).Adj j dn := by
    rw [cycleG_adj]
    by_cases hj : j.val = 0
    · have hbval : dn.val = m - 1 := by
        simp only [hdn, hb]
        rw [if_pos hj]
      refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
      · intro he
        have hv := congrArg Fin.val he
        rw [hbval] at hv
        omega
      · exact hj
      · rw [hbval]; omega
    · have hbval : dn.val = j.val - 1 := by
        simp only [hdn, hb]
        rw [if_neg hj]
      refine ⟨?_, Or.inr (Or.inl ?_)⟩
      · intro he
        have hv := congrArg Fin.val he
        rw [hbval] at hv
        omega
      · rw [hbval]
        omega
  have hne : up ≠ dn := by
    intro he
    have hv := congrArg Fin.val he
    simp only [hup, hdn] at hv
    by_cases hj0 : j.val = 0
    · have hbv : b = m - 1 := by
        rw [hb, if_pos hj0]
      have hav : a = j.val + 1 := by
        rw [ha, if_neg (by omega : ¬ j.val + 1 = m)]
      rw [hbv, hav, hj0] at hv
      omega
    · have hbv : b = j.val - 1 := by
        rw [hb, if_neg hj0]
      by_cases hjm1 : j.val + 1 = m
      · have hav : a = 0 := by
          rw [ha, if_pos hjm1]
        rw [hbv, hav] at hv
        omega
      · have hav : a = j.val + 1 := by
          rw [ha, if_neg hjm1]
        rw [hbv, hav] at hv
        omega
  have hsup : ({up, dn} : Finset (Fin m)) ⊆ Finset.univ.filter ((cycleG m).Adj j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hup_adj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdn_adj
  have hsub : Finset.univ.filter ((cycleG m).Adj j) ⊆ ({up, dn} : Finset (Fin m)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [cycleG_adj] at hx
    obtain ⟨-, hdisj⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hxval : x.val = a ∨ x.val = b := by
      rcases hdisj with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        by_cases hc : j.val + 1 = m
        · rw [ha, if_pos hc]
          omega
        · rw [ha, if_neg hc]
          omega
      · right
        by_cases hc : j.val = 0
        · rw [hb, if_pos hc]
          omega
        · rw [hb, if_neg hc]
          omega
      · right
        by_cases hc : j.val = 0
        · rw [hb, if_pos hc]
          omega
        · rw [hb, if_neg hc] at *
          omega
      · left
        by_cases hc : j.val + 1 = m
        · rw [ha, if_pos hc]
          omega
        · rw [ha, if_neg hc] at *
          omega
    rcases hxval with hv | hv
    · exact Or.inl (Fin.eq_of_val_eq hv)
    · exact Or.inr (Fin.eq_of_val_eq hv)
  have heq : Finset.univ.filter ((cycleG m).Adj j) = ({up, dn} : Finset (Fin m)) :=
    Finset.Subset.antisymm hsub hsup
  rw [heq, Finset.card_pair hne]

/-- The path neighbours of `i < n`: `degP n i`, as `1` at an endpoint and
`2` inside. -/
theorem card_path_nbrs {n : ℕ} (i : Fin n) :
    (Finset.univ.filter ((pathG n).Adj i)).card = degP n i.val := by
  have hin := i.isLt
  by_cases hn1 : n = 1
  · have hi0 : i.val = 0 := by omega
    have hempty : Finset.univ.filter ((pathG n).Adj i) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [pathG_adj] at hx
      rcases hx.2 with h | h <;> omega
    rw [hempty]
    simp [degP, hi0, hn1]
  · by_cases hleft : 0 < i.val
    · by_cases hright : i.val + 1 < n
      · -- interior: two neighbours
        have hup : (⟨i.val + 1, by omega⟩ : Fin n) ∈ Finset.univ.filter ((pathG n).Adj i) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [pathG_adj]
          exact ⟨by intro he; have := congrArg Fin.val he; simp only at this; omega, Or.inl rfl⟩
        have hdn : (⟨i.val - 1, by omega⟩ : Fin n) ∈ Finset.univ.filter ((pathG n).Adj i) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [pathG_adj]
          refine ⟨by intro he; have := congrArg Fin.val he; simp only at this; omega, Or.inr ?_⟩
          simp only
          omega
        have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val - 1, by omega⟩ := by
          intro he
          have := congrArg Fin.val he
          simp only at this
          omega
        have hsub : Finset.univ.filter ((pathG n).Adj i) ⊆
            ({⟨i.val + 1, by omega⟩, ⟨i.val - 1, by omega⟩} : Finset (Fin n)) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hx ⊢
          rw [pathG_adj] at hx
          rcases hx.2 with h | h
          · exact Or.inl (Fin.eq_of_val_eq h.symm)
          · have hx2 : x.val = i.val - 1 := by omega
            exact Or.inr (Fin.eq_of_val_eq hx2)
        have hsup : ({⟨i.val + 1, by omega⟩, ⟨i.val - 1, by omega⟩} : Finset (Fin n)) ⊆
            Finset.univ.filter ((pathG n).Adj i) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hup
          · exact hdn
        have heq : Finset.univ.filter ((pathG n).Adj i) =
            ({⟨i.val + 1, by omega⟩, ⟨i.val - 1, by omega⟩} : Finset (Fin n)) :=
          Finset.Subset.antisymm hsub hsup
        rw [heq, Finset.card_pair hne]
        unfold degP
        rw [if_pos hleft, if_pos hright]
      · -- right endpoint: one neighbour below
        have hdn : (⟨i.val - 1, by omega⟩ : Fin n) ∈ Finset.univ.filter ((pathG n).Adj i) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [pathG_adj]
          refine ⟨by intro he; have := congrArg Fin.val he; simp only at this; omega, Or.inr ?_⟩
          simp only
          omega
        have hsub : Finset.univ.filter ((pathG n).Adj i) ⊆
            ({⟨i.val - 1, by omega⟩} : Finset (Fin n)) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
          rw [pathG_adj] at hx
          rcases hx.2 with h | h
          · omega
          · have hx2 : x.val = i.val - 1 := by omega
            exact Fin.eq_of_val_eq hx2
        have hsup : ({⟨i.val - 1, by omega⟩} : Finset (Fin n)) ⊆
            Finset.univ.filter ((pathG n).Adj i) := by
          intro x hx
          simp only [Finset.mem_singleton] at hx
          rw [hx]
          exact hdn
        have heq : Finset.univ.filter ((pathG n).Adj i) =
            ({⟨i.val - 1, by omega⟩} : Finset (Fin n)) :=
          Finset.Subset.antisymm hsub hsup
        rw [heq, Finset.card_singleton]
        unfold degP
        rw [if_pos hleft, if_neg hright]
    · -- left endpoint (i = 0), n ≥ 2: one neighbour above
      have hi0 : i.val = 0 := by omega
      have hup : (⟨i.val + 1, by omega⟩ : Fin n) ∈ Finset.univ.filter ((pathG n).Adj i) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [pathG_adj]
        exact ⟨by intro he; have := congrArg Fin.val he; simp only at this; omega, Or.inl rfl⟩
      have hsub : Finset.univ.filter ((pathG n).Adj i) ⊆
          ({⟨i.val + 1, by omega⟩} : Finset (Fin n)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
        rw [pathG_adj] at hx
        rcases hx.2 with h | h
        · exact Fin.eq_of_val_eq h.symm
        · omega
      have hsup : ({⟨i.val + 1, by omega⟩} : Finset (Fin n)) ⊆
          Finset.univ.filter ((pathG n).Adj i) := by
        intro x hx
        simp only [Finset.mem_singleton] at hx
        rw [hx]
        exact hup
      have heq : Finset.univ.filter ((pathG n).Adj i) =
          ({⟨i.val + 1, by omega⟩} : Finset (Fin n)) :=
        Finset.Subset.antisymm hsub hsup
      rw [heq, Finset.card_singleton]
      unfold degP
      rw [if_neg (by omega : ¬ 0 < i.val), if_pos (by omega : i.val + 1 < n), zero_add]

/-- Cardinal of the categorical closed factor on `K_p`: `p - 1`. -/
theorem card_complete_nbrs {p : ℕ} (k : Fin p) :
    (Finset.univ.filter ((completeG p).Adj k)).card = p - 1 := by
  have heq : Finset.univ.filter ((completeG p).Adj k) = Finset.univ \ {k} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [completeG_adj]
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ, true_and]
    constructor
    · intro h; exact Ne.symm h
    · intro h; exact Ne.symm h
  rw [heq, Finset.card_sdiff, Finset.card_univ,
    Finset.singleton_inter_of_mem (Finset.mem_univ k), Finset.card_singleton]
  simp [Fintype.card_fin]

/-- Cardinal of the equal-or-adjacent factor on `K_p`: `p`. -/
theorem card_complete_closed {p : ℕ} (k : Fin p) :
    (Finset.univ.filter (AdjOrEq (completeG p) k)).card = p := by
  have heq : Finset.univ.filter (AdjOrEq (completeG p) k) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold AdjOrEq
    by_cases hx : x = k
    · exact Or.inl hx.symm
    · right
      rw [completeG_adj]
      exact fun he => hx he.symm
  rw [heq, Finset.card_univ]
  simp [Fintype.card_fin]

/-- Cardinal of the equal-or-adjacent factor on `C_m`: `3` when `m ≥ 3`
(itself and its two neighbours, all distinct). -/
theorem card_cycle_closed {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    (Finset.univ.filter (AdjOrEq (cycleG m) j)).card = 3 := by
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
  rw [heq, Finset.card_insert_of_notMem hnot, card_cycle_nbrs hm j]

/-- Cardinal of the equal-or-adjacent factor on `P_n`: `degP n i + 1`. -/
theorem card_path_closed {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (AdjOrEq (pathG n) i)).card = degP n i.val + 1 := by
  have hnot : i ∉ Finset.univ.filter ((pathG n).Adj i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pathG_adj]
    exact fun h => h.1 rfl
  have heq : Finset.univ.filter (AdjOrEq (pathG n) i) =
      insert i (Finset.univ.filter ((pathG n).Adj i)) := by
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
  rw [heq, Finset.card_insert_of_notMem hnot, card_path_nbrs i]

/-- `degP` at a path endpoint with `2 ≤ n`: exactly `1` (the `if`-form
value; the two forms agree once `2 ≤ n`). -/
theorem degP_endpoint {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (hi : i.val = 0) :
    degP n i.val = 1 := by
  unfold degP
  rw [hi]
  simp
  omega

/-- Degree in the categorical product: `degP · 2 · (p-1)` -
always even. -/
theorem cat_degree {n m p : ℕ} (hm : 3 ≤ m) (v : Fin n × Fin m × Fin p) :
    (Finset.univ.filter ((catProd n m p).Adj v)).card =
      degP n v.1.val * 2 * (p - 1) := by
  rw [cat_ne_filter, Finset.card_product, Finset.card_product,
    card_path_nbrs, card_cycle_nbrs hm, card_complete_nbrs]
  ring

/-- Degree in the strong product: `(degP + 1) · 3 · p - 1`. -/
theorem strong_degree {n m p : ℕ} (hm : 3 ≤ m) (v : Fin n × Fin m × Fin p) :
    (Finset.univ.filter ((strongProd n m p).Adj v)).card =
      (degP n v.1.val + 1) * 3 * p - 1 := by
  have hmem : v ∈ (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
      ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
        (Finset.univ.filter (AdjOrEq (completeG p) v.2.2))) := by
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  rw [strong_ne_filter, Finset.card_sdiff,
    Finset.card_product, Finset.card_product, card_path_closed, card_cycle_closed hm,
    card_complete_closed,
    Finset.singleton_inter_of_mem hmem, Finset.card_singleton]
  ring_nf

/-- Strong degree at a path endpoint (`v.1.val = 0`): `6p - 1`, odd for
every `p`. -/
theorem strong_degree_endpoint {n m p : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (v : Fin n × Fin m × Fin p) (hv : v.1.val = 0) :
    (Finset.univ.filter ((strongProd n m p).Adj v)).card = 6 * p - 1 := by
  rw [strong_degree hm, degP_endpoint hn v.1 hv]

/-- The endpoint degree `6p - 1` is odd for `1 ≤ p`. (Without the bound the
statement is false at `p = 0`: Nat truncation gives `6 * 0 - 1 = 0`, even.
The call site in `ZSF_Main` has `2 ≤ p`.) -/
theorem endpoint_degree_odd {p : ℕ} (hp : 1 ≤ p) : Odd (6 * p - 1) := by
  use 3 * p - 1
  omega

/-- A vertex with an odd number of neighbours admits no zero-sum 2-flow
through it: values `±1` at an odd count of edges cannot sum to zero
-/
theorem no_two_flow_of_odd_degree {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hodd : Odd (Finset.univ.filter (G.Adj v)).card)
    {f : Sym2 V → ℤ} (hf : IsZeroSumFlow G 2 f) : False := by
  classical
  set S := Finset.univ.filter (G.Adj v) with hS
  have hsum := hf.2 v
  have hodd1 : ∀ u ∈ S, f s(v, u) = 1 ∨ f s(v, u) = -1 := by
    intro u hu
    have hadj : G.Adj v u := by
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hu
    obtain ⟨hne, hlt⟩ := hf.1 v u hadj
    have hlt' : |f s(v, u)| < 2 := by
      have h10 : ((2 : ℕ) : ℤ) = 2 := by norm_num
      rw [← h10]
      exact hlt
    have habs := abs_lt.mp hlt'
    omega
  have hcast : ((∑ u ∈ S, f s(v, u) : ℤ) : ZMod 2) = 0 := by
    rw [hsum]
    exact Int.cast_zero
  have h2 : ∀ u ∈ S, ((f s(v, u) : ℤ) : ZMod 2) = 1 := by
    intro u hu
    rcases hodd1 u hu with h | h
    · rw [h]; simp
    · rw [h]
      have hneg : (((-1 : ℤ)) : ZMod 2) = 1 := by decide
      exact hneg
  have hsum2 : (∑ u ∈ S, ((f s(v, u) : ℤ) : ZMod 2)) = (S.card : ZMod 2) := by
    rw [Finset.sum_congr rfl h2]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcast2 : ((∑ u ∈ S, f s(v, u) : ℤ) : ZMod 2) =
      ∑ u ∈ S, ((f s(v, u) : ℤ) : ZMod 2) := by
    exact map_sum (Int.castRingHom (ZMod 2)) _ S
  rw [hcast2, hsum2] at hcast
  obtain ⟨k, hk⟩ := hodd
  rw [hk] at hcast
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
  have hkk : (2 : ZMod 2) * (k : ZMod 2) = 0 := by
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
    simp only [Nat.cast_ofNat] at h2z
    rw [h2z]; exact zero_mul _
  rw [hkk] at hcast
  simp at hcast

end ZSFlow
