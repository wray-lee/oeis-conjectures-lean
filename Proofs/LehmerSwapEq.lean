import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Interval.Finset.Fin
import Proofs.LehmerSwap

/-! # Lower bound: counting functions lie in and span the swap space

For parameters `r`, `a b : Fin r → ℕ` (no condition on `b` is needed for the
membership lemma), the counting function `c_{a,b}` counts labelings of the
slots of `π` by letters `A_i, P_i, B_i` (free otherwise), with `|A_i| = a i`
all left of the distinguished slot `P_i`, and `|B_i| = b i` all right of
`P_i` with a smaller letter.  These functions satisfy (S): swapping the
adjacent letters `π i = π s + 1` only affects configurations with
`i = P_t`, `s ∈ B_t`, and pulling back along `move s s'` moves the letter
at `s` to `s'` for every configuration, so the count is independent of `s`.

As `A` ranges over subsets of the slots `2, …, m+1` with `ω(A)` read off
the block decomposition of `A`, the values of `c_{ω(A)}` on extremal
permutations are triangular for the tail-count order (a configuration for
`ω(A)` on the extremal permutation of `B` forces
`|B ∩ (s, k]| ≥ |A ∩ (s, k]|` for every `s`, and the standard configuration
exists on `A` itself).  Hence the `c_{ω(A)}`, as elements of `swapSpace`,
are linearly independent over a field of characteristic zero, giving
`2^m ≤ finrank`; together with `card_extremal` they are a basis.
-/

namespace LehmerSwap

open Finset Equiv

variable {m : ℕ} {K : Type*} [Field K]

/-- Labels for slots in a configuration: `none` is free,
`some (i, 0) = A_i`, `some (i, 1) = P_i`, `some (i, 2) = B_i`. -/
abbrev Lab (r : ℕ) := Option (Fin r × Fin 3)

def labA (i : Fin r) : Lab r := some (i, 0)
def labP (i : Fin r) : Lab r := some (i, 1)
def labB (i : Fin r) : Lab r := some (i, 2)

/-- A labeling of the slots is a configuration for `(a, b)` and `π` when the
label counts match, the `P`-slots increase with the index, each `A_i` slot is
left of `P_i`, and each `B_i` slot is right of `P_i` with a smaller letter. -/
def IsCfg (r : ℕ) (a b : Fin r → ℕ) (π : Equiv.Perm (Fin (m + 1)))
    (f : Fin (m + 1) → Lab r) : Prop :=
  (∀ i, (Finset.univ.filter (fun x => f x = labA i)).card = a i) ∧
  (∀ i, (Finset.univ.filter (fun x => f x = labB i)).card = b i) ∧
  (∀ i, (Finset.univ.filter (fun x => f x = labP i)).card = 1) ∧
  (∀ i x, f x = labA i → ∀ y, f y = labP i → x.val < y.val) ∧
  (∀ i x y, f x = labB i → f y = labP i → y.val < x.val ∧ π x < π y) ∧
  (∀ i j x y, i < j → f x = labP i → f y = labP j → x.val < y.val)

open Classical in
/-- Decidability instance for configuration predicates, via classical logic. -/
noncomputable instance (priority := 100) decidableIsCfg (π : Equiv.Perm (Fin (m + 1)))
    (f : Fin (m + 1) → Lab r) : Decidable (IsCfg r a b π f) :=
  Classical.propDecidable _

/-- The counting function `c_{a,b}` (as a natural number). -/
noncomputable def countCfg (r : ℕ) (a b : Fin r → ℕ) (π : Equiv.Perm (Fin (m + 1))) : ℕ :=
  (Finset.univ.filter (fun f : Fin (m + 1) → Lab r => IsCfg r a b π f)).card

/-- The counting function as a `K`-valued function on permutations. -/
noncomputable def cntFun (r : ℕ) (a b : Fin r → ℕ) : Equiv.Perm (Fin (m + 1)) → K :=
  fun π => (countCfg r a b π : K)

theorem filter_pull_label_card (σ : Equiv.Perm (Fin (m + 1)))
    (f : Fin (m + 1) → Lab r) (l : Lab r) :
    (Finset.univ.filter (fun x => f (σ x) = l)).card =
      (Finset.univ.filter (fun x => f x = l)).card := by
  have h : Finset.univ.filter (fun x => f (σ x) = l) =
      (Finset.univ.filter (fun x => f x = l)).image σ.symm := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      exact ⟨σ x, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [h, card_image_of_injective _ σ.symm.injective]

/-- The moved slot `s'` maps to `s` under `move s s'`. -/
theorem move_s' {s s' : Fin (m + 1)} : move s s' s' = s := by
  have h := move_at (1 : Equiv.Perm (Fin (m + 1))) s s'
  simpa [Equiv.Perm.mul_apply] using h

/-- `move s s'` preserves the order of slots below `s'`: if `x < s'` then
`move s s' x ≤ x`, with equality when also `x < s`. -/
theorem move_val_le {s s' x : Fin (m + 1)} (hx : x.val < s'.val) :
    (move s s' x).val ≤ x.val + 1 ∧ ((move s s' x).val = x.val ∨ (move s s' x).val = x.val + 1) := by
  have hv : (move s s' x).val =
      if x = s' then s.val
      else if x.val < s'.val then (if x.val < s.val then x.val else x.val + 1)
      else (if x.val ≤ s.val then x.val - 1 else x.val) := move_val s s' x
  have hxs' : x ≠ s' := by
    intro h
    rw [h] at hx
    exact lt_irrefl _ hx
  rw [if_neg hxs', if_pos hx] at hv
  by_cases hxs : x.val < s.val
  · rw [hv, if_pos hxs]
    omega
  · rw [hv, if_neg hxs]
    omega

theorem move_eq_of_lt {s s' x : Fin (m + 1)} (h1 : x.val < s.val) (h2 : x.val < s'.val) :
    move s s' x = x := move_eq_self_of_lt h2 h1

theorem move_order_mono {s s' : Fin (m + 1)} {x y : Fin (m + 1)}
    (hx : (move s s' x).val < (move s s' y).val) (hyne : y ≠ s') :
    x.val < y.val ∨ x = s' := by
  have hvx : (move s s' x).val =
      if x = s' then s.val
      else if x.val < s'.val then (if x.val < s.val then x.val else x.val + 1)
      else (if x.val ≤ s.val then x.val - 1 else x.val) := move_val s s' x
  have hvy : (move s s' y).val =
      if y = s' then s.val
      else if y.val < s'.val then (if y.val < s.val then y.val else y.val + 1)
      else (if y.val ≤ s.val then y.val - 1 else y.val) := move_val s s' y
  rw [hvx, hvy] at hx
  by_cases hxs' : x = s'
  · exact Or.inr hxs'
  · left
    rw [if_neg hxs'] at hx
    by_cases hys' : y = s'
    · exact absurd hys' hyne
    · rw [if_neg hys'] at hx
      by_cases hx2 : x.val < s'.val <;> by_cases hy2 : y.val < s'.val <;>
        by_cases hxs : x.val < s.val <;> by_cases hys : y.val < s.val <;>
        by_cases hxs2 : x.val ≤ s.val <;> by_cases hys2 : y.val ≤ s.val <;>
        simp only [hx2, hy2, hxs, hys, hxs2, hys2, if_true, if_false] at hx <;> omega

/-- Pulling a configuration back along `move s s'` gives a configuration for
the moved permutation, provided the `P`-slots in question are preserved:
we only need this on the exceptional set, where the distinguished `P`-slot
is the fixed slot `i < s, s'`.  In general the pullback works when `move`
preserves `<` on all slot pairs that occur; here we prove the needed
special case directly for exceptional configurations. -/
theorem exc_pullback {π : Equiv.Perm (Fin (m + 1))} {i s s' : Fin (m + 1)}
    (his : i.val < s.val) (his' : i.val < s'.val)
    {f : Fin (m + 1) → Lab r}
    (hf : IsCfg r a b π f ∧ ∃ t, f i = labP t ∧ f s = labB t) :
    IsCfg r a b (π * move s s') (f ∘ move s s') ∧
      ∃ t, (f ∘ move s s') i = labP t ∧ (f ∘ move s s') s' = labB t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf.1
  obtain ⟨t₀, hiP, hsB⟩ := hf.2
  have hfix : move s s' i = i := move_eq_self_of_lt his' his
  -- key order facts about move
  have hle_all : ∀ z : Fin (m + 1), (move s s' z).val ≤ z.val + 1 ∨ z = s' := by
    intro z
    have hv : (move s s' z).val =
        if z = s' then s.val
        else if z.val < s'.val then (if z.val < s.val then z.val else z.val + 1)
        else (if z.val ≤ s.val then z.val - 1 else z.val) := move_val s s' z
    by_cases hz' : z = s'
    · right; exact hz'
    · left
      rw [if_neg hz'] at hv
      rw [hv]
      by_cases hz2 : z.val < s'.val
      · rw [if_pos hz2]
        by_cases hzs : z.val < s.val
        · rw [if_pos hzs]; omega
        · rw [if_neg hzs]
      · rw [if_neg hz2]
        by_cases hzs : z.val ≤ s.val
        · rw [if_pos hzs]; omega
        · rw [if_neg hzs]; omega
  have hmv_lt : ∀ {y x : Fin (m + 1)}, y.val < x.val → x ≠ s' → y ≠ s' →
      (move s s' y).val < (move s s' x).val := by
    intro y x hyx hxne hyne
    by_contra hcon
    push_neg at hcon
    have hlt_or_eq : (move s s' x).val < (move s s' y).val ∨ (move s s' x).val = (move s s' y).val := by omega
    rcases hlt_or_eq with hlt | heq
    · rcases move_order_mono hlt hyne with h | hx3
      · omega
      · exact hxne hx3
    · have : move s s' x = move s s' y := Fin.ext heq
      have hxy : x = y := (move s s').injective this
      omega
  refine ⟨⟨fun j => by simpa [filter_pull_label_card (move s s') f (labA j)] using h1 j,
    fun j => by simpa [filter_pull_label_card (move s s') f (labB j)] using h2 j,
    fun j => by simpa [filter_pull_label_card (move s s') f (labP j)] using h3 j, ?_, ?_, ?_⟩,
    t₀, ?_, ?_⟩
  · intro j x hx y hy
    have hx' : f (move s s' x) = labA j := hx
    have hy' : f (move s s' y) = labP j := hy
    have hlt : (move s s' x).val < (move s s' y).val := h4 j _ hx' _ hy'
    by_cases hy_eq : y = s'
    · exfalso
      have hfP : f s = labP j := by
        have h1 : f (move s s' y) = labP j := hy'
        rw [hy_eq, move_s'] at h1
        exact h1
      have hne : labP j ≠ labB t₀ := by
        intro hcon
        have h3 := congrArg (fun l => l.map Prod.snd) hcon
        simp [labP, labB] at h3
      exact hne (hfP.symm.trans hsB)
    rcases move_order_mono hlt hy_eq with h | hx_eq
    · exact h
    · exfalso
      have h1A : f s = labA j := by
        have h2eq : f (move s s' x) = labA j := hx'
        rw [hx_eq, move_s'] at h2eq
        exact h2eq
      have hne : labA j ≠ labB t₀ := by
        intro hcon
        have h3 := congrArg (fun l => l.map Prod.snd) hcon
        simp [labA, labB] at h3
      exact hne (h1A.symm.trans hsB)
  · intro j x y hx hy
    have hx' : f (move s s' x) = labB j := hx
    have hy' : f (move s s' y) = labP j := hy
    have h := h5 j (move s s' x) (move s s' y) hx' hy'
    refine ⟨?_, ?_⟩
    · -- position component: `move` preserves the order `y < x` on exceptional configs
      have hne_y : y ≠ s' := by
        intro hy_eq
        have hfP : f s = labP j := by
          have h1 : f (move s s' y) = labP j := hy'
          rw [hy_eq, move_s'] at h1
          exact h1
        have hne : labP j ≠ labB t₀ := by
          intro hcon
          have h3 := congrArg (fun l => l.map Prod.snd) hcon
          simp [labP, labB] at h3
        exact hne (hfP.symm.trans hsB)
      by_cases hx_eq : x = s'
      · -- `x = s'` is the moved slot: `move s s' x = s` carries `labB t₀`, so
        -- `j = t₀` and `move s s' y = i`, whence `y = i` by injectivity
        -- (since `move s s' i = i`), and `i.val < s'.val`.
        have hj : j = t₀ := by
          have hBs : f s = labB j := by
            have h1 : f (move s s' x) = labB j := hx'
            rw [hx_eq, move_s'] at h1
            exact h1
          rw [hsB] at hBs
          have hfst : (labB t₀).map Prod.fst = (labB j).map Prod.fst :=
            congrArg (fun l => l.map Prod.fst) hBs
          simp only [labB, Option.map_some, Prod.fst] at hfst
          exact (Option.some.inj hfst).symm
        have hyi : move s s' y = i := by
          have hy'2 : f (move s s' y) = labP t₀ := by rw [← hj]; exact hy'
          have huniq : (Finset.univ.filter (fun z => f z = labP t₀)).card = 1 := h3 t₀
          have hmem : move s s' y ∈ Finset.univ.filter (fun z => f z = labP t₀) := by
            rw [mem_filter]
            exact ⟨mem_univ _, hy'2⟩
          have hmem2 : i ∈ Finset.univ.filter (fun z => f z = labP t₀) := by
            rw [mem_filter]
            exact ⟨mem_univ _, hiP⟩
          have hsing : Finset.univ.filter (fun z => f z = labP t₀) = {i} := by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp huniq
            rw [ha] at hmem hmem2
            simp only [mem_singleton] at hmem hmem2
            rw [ha, hmem2]
          rw [hsing] at hmem
          simpa using hmem
        have hy_eq_i : y = i := by
          apply (move s s').injective
          rw [hyi, hfix]
        rw [hy_eq_i, hx_eq]
        exact his'
      · rcases move_order_mono (x := y) (y := x) h.1 hx_eq with hh | hy_eq
        · exact hh
        · exact absurd hy_eq hne_y
    · simpa [Equiv.Perm.mul_apply] using h.2
  · intro i' j' x y hij hx hy
    have hx' : f (move s s' x) = labP i' := hx
    have hy' : f (move s s' y) = labP j' := hy
    have hlt : (move s s' x).val < (move s s' y).val := h6 i' j' _ _ hij hx' hy'
    rcases move_order_mono hlt (fun h => by
      rw [h, move_s'] at hy'
      have hne : labP j' ≠ labB t₀ := by
        intro hcon
        have h3 := congrArg (fun l => l.map Prod.snd) hcon
        simp [labP, labB] at h3
      exact hne (hy'.symm.trans hsB)) with h | hx_eq
    · exact h
    · exfalso
      rw [hx_eq, move_s'] at hx'
      have hne : labP i' ≠ labB t₀ := by
        intro hcon
        have h3 := congrArg (fun l => l.map Prod.snd) hcon
        simp [labP, labB] at h3
      exact hne (hx'.symm.trans hsB)
  · change f (move s s' i) = labP t₀
    rw [hfix]; exact hiP
  · change f (move s s' s') = labB t₀
    rw [move_s']; exact hsB

/-- Swapping the consecutive values `π i = π s + 1` preserves every letter
comparison except the pair `(s, i)`, where it reverses the strict inequality. -/
theorem swap_lt_iff {π : Equiv.Perm (Fin (m + 1))} {i s : Fin (m + 1)}
    (hadj : (π i).val = (π s).val + 1) {x y : Fin (m + 1)}
    (hxy : ¬ (x = s ∧ y = i) ∧ ¬ (x = i ∧ y = s)) :
    ((Equiv.swap (π i) (π s) * π) x < (Equiv.swap (π i) (π s) * π) y) ↔ π x < π y := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hne : π i ≠ π s := by
    intro h
    have := congrArg Fin.val h
    omega
  have hva : ∀ a : Fin (m + 1), (Equiv.swap (π i) (π s) a).val =
      if a = π i then (π s).val else if a = π s then (π i).val else a.val := by
    intro a
    by_cases h1 : a = π i
    · rw [if_pos h1, h1, Equiv.swap_apply_left]
    · rw [if_neg h1]
      by_cases h2 : a = π s
      · rw [if_pos h2, h2, Equiv.swap_apply_right]
      · rw [if_neg h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hcongr : ∀ a : Fin (m + 1), a = π i → (Equiv.swap (π i) (π s) a).val = (π s).val ∧ a.val = (π i).val := by
    intro a ha
    rw [ha, Equiv.swap_apply_left]
    exact ⟨rfl, rfl⟩
  rw [Fin.lt_iff_val_lt_val, Fin.lt_iff_val_lt_val, hva (π x), hva (π y)]
  have hval : ∀ {a b : Fin (m + 1)}, a.val = b.val ↔ a = b := fun {a b} =>
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  by_cases hx1 : π x = π i <;> by_cases hx2 : π x = π s <;>
    by_cases hy1 : π y = π i <;> by_cases hy2 : π y = π s <;>
    simp only [hx1, hx2, hy1, hy2, if_true, if_false] <;>
    first
      | (exfalso; exact hxy.1 ⟨π.injective hx2, π.injective hy1⟩)
      | (exfalso; exact hxy.2 ⟨π.injective hx1, π.injective hy2⟩)
      | omega
      | (rw [if_neg (show ¬ (π s = π i) from fun h => hne h.symm)] at *;
         rw [if_neg (show ¬ (π i = π s) from hne)] at *; omega)
      | (rw [if_neg (show ¬ (π s = π i) from fun h => hne h.symm)]; omega)
      | (rw [if_neg (show ¬ (π i = π s) from hne)]; omega)

/-- A labeling is a configuration for the value-swapped permutation iff it is
one for `π` and does not have `i` as a `P`-slot with `s` in the matching
`B`-class (the only comparison that the swap reverses). -/
theorem IsCfg.swap_iff {π : Equiv.Perm (Fin (m + 1))} {i s : Fin (m + 1)}
    (his : i.val < s.val) (hadj : (π i).val = (π s).val + 1)
    {f : Fin (m + 1) → Lab r} :
    IsCfg r a b (Equiv.swap (π i) (π s) * π) f ↔
      IsCfg r a b π f ∧ ¬ ∃ t, f i = labP t ∧ f s = labB t := by
  have hexcl : ∀ t, f i = labP t → f s = labB t →
      ¬ ((Equiv.swap (π i) (π s) * π) s < (Equiv.swap (π i) (π s) * π) i) := by
    intro t _ _
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_right, Equiv.swap_apply_left,
      Fin.lt_iff_val_lt_val]
    omega
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨⟨h1, h2, h3, h4, ?_, h6⟩, ?_⟩
    · intro t x y hx hy
      have h := h5 t x y hx hy
      refine ⟨h.1, ?_⟩
      by_cases hex : x = s ∧ y = i
      · exfalso
        rw [hex.1] at hx
        rw [hex.2] at hy
        have h2v := h.2
        rw [hex.1, hex.2] at h2v
        exact hexcl t hy hx h2v
      by_cases hex2 : x = i ∧ y = s
      · exfalso
        rw [hex2.1] at hx
        rw [hex2.2] at hy
        omega
      · exact (swap_lt_iff hadj ⟨hex, hex2⟩).mp h.2
    · rintro ⟨t, hiP, hsB⟩
      exact hexcl t hiP hsB (h5 t s i hsB hiP).2
  · intro h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hnot⟩ := h
    refine ⟨h1, h2, h3, h4, ?_, h6⟩
    intro t x y hx hy
    have h := h5 t x y hx hy
    refine ⟨h.1, ?_⟩
    by_cases hex : x = s ∧ y = i
    · exfalso
      rw [hex.1] at hx
      rw [hex.2] at hy
      exact hnot ⟨t, hy, hx⟩
    by_cases hex2 : x = i ∧ y = s
    · exfalso
      have h1v : y.val < x.val := h.1
      rw [hex2.1, hex2.2] at h1v
      omega
    · exact (swap_lt_iff hadj ⟨hex, hex2⟩).mpr h.2

/-- The difference `c(π) - c(swap π)` is the number of configurations with
`i` a `P`-slot whose matching `B`-class contains `s`. -/
theorem countCfg_sub_swap {π : Equiv.Perm (Fin (m + 1))} {i s : Fin (m + 1)}
    (his : i.val < s.val) (hadj : (π i).val = (π s).val + 1) :
    countCfg r a b π =
      countCfg r a b (Equiv.swap (π i) (π s) * π) +
        (Finset.univ.filter (fun f : Fin (m + 1) → Lab r =>
          IsCfg r a b π f ∧ ∃ t, f i = labP t ∧ f s = labB t)).card := by
  classical
  set S1 := Finset.univ.filter (fun f : Fin (m + 1) → Lab r => IsCfg r a b π f)
  set S2 := Finset.univ.filter (fun f : Fin (m + 1) → Lab r =>
    IsCfg r a b (Equiv.swap (π i) (π s) * π) f)
  set E := Finset.univ.filter (fun f : Fin (m + 1) → Lab r =>
    IsCfg r a b π f ∧ ∃ t, f i = labP t ∧ f s = labB t)
  have hsub : S2 ⊆ S1 := by
    intro f hf
    rw [mem_filter] at hf ⊢
    exact ⟨hf.1, ((IsCfg.swap_iff his hadj).mp hf.2).1⟩
  have hdiff : S1 \ S2 = E := by
    ext f
    simp only [S1, S2, E, mem_sdiff, mem_filter, mem_univ, true_and]
    rw [IsCfg.swap_iff his hadj]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hnone
      exact h2 ⟨h1, hnone⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      intro h
      exact h.2 h2
  have hcard : #S1 = #S2 + #E := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [hdiff] at h
    omega
  exact hcard

/-- The `move` pullback sends the exceptional configurations for `s` to those
for `s'`: the moved letter's slot is carried along, and slots below both
`s` and `s'` (in particular `i`) are fixed. -/
theorem exc_move {π : Equiv.Perm (Fin (m + 1))} {i s s' : Fin (m + 1)}
    (his : i.val < s.val) (his' : i.val < s'.val)
    {f : Fin (m + 1) → Lab r}
    (hf : IsCfg r a b π f ∧ ∃ t, f i = labP t ∧ f s = labB t) :
    IsCfg r a b (π * move s s') (f ∘ move s s') ∧
      ∃ t, (f ∘ move s s') i = labP t ∧ (f ∘ move s s') s' = labB t := by
  obtain ⟨t, hiP, hsB⟩ := hf.2
  have hfix : move s s' i = i :=
    move_eq_self_of_lt his' his
  have hmove : move s s' s' = s := move_s'
  refine ⟨(exc_pullback his his' hf).1, t, ?_, ?_⟩
  · change f (move s s' i) = labP t
    rw [hfix]; exact hiP
  · change f (move s s' s') = labB t
    rw [hmove]; exact hsB

/-- The exceptional counts for `s` and `s'` agree; hence `c_{a,b}` satisfies (S). -/
theorem mem_swapSpace_cntFun (r : ℕ) (a b : Fin r → ℕ) :
    cntFun r a b ∈ swapSpace K m := by
  intro π i s s' his his' hadj
  have hisv : i.val < s.val := Fin.lt_iff_val_lt_val.mp his
  have his'v : i.val < s'.val := Fin.lt_iff_val_lt_val.mp his'
  have hEq : ∀ (x : Fin (m + 1)) (hx : i.val < x.val),
      (Finset.univ.filter (fun f : Fin (m + 1) → Lab r =>
        IsCfg r a b π f ∧ ∃ t, f i = labP t ∧ f s = labB t)).card =
      (Finset.univ.filter (fun f : Fin (m + 1) → Lab r =>
        IsCfg r a b (π * move s x) f ∧ ∃ t, f i = labP t ∧ f x = labB t)).card := by
    intro x hx
    classical
    have hbad : (Finset.univ.filter (fun f : Fin (m + 1) → Lab r =>
        IsCfg r a b (π * move s x) f ∧ ∃ t, f i = labP t ∧ f x = labB t)) =
        (Finset.univ.filter (fun f : Fin (m + 1) → Lab r =>
          IsCfg r a b π f ∧ ∃ t, f i = labP t ∧ f s = labB t)).image
            (fun f => f ∘ move s x) := by
      ext g
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hg
        have h := exc_pullback (π := π * move s x) (i := i) (s := x) (s' := s)
          hx hisv hg
        obtain ⟨hcfg, t', hiP', hsB'⟩ := h
        have eperm : π * move s x * move x s = π := by
          rw [← move_symm s x, mul_assoc,
            show move s x * Equiv.symm (move s x) = 1 from by
              rw [← Equiv.Perm.inv_def]; exact mul_inv_cancel _, mul_one]
        have efun : ⇑(move x s) = ⇑(move s x).symm := by rw [← move_symm s x]
        rw [eperm, efun] at hcfg
        have hexc : IsCfg r a b π (g ∘ (move s x).symm) ∧
            ∃ t, (g ∘ (move s x).symm) i = labP t ∧ (g ∘ (move s x).symm) s = labB t := by
          refine ⟨hcfg, t', ?_, ?_⟩
          · change g ((move s x).symm i) = labP t'
            have hfix : (move s x).symm i = i := by
              rw [move_symm]; exact move_eq_self_of_lt hisv hx
            rw [hfix]
            change g (move x s i) = labP t' at hiP'
            rw [move_eq_self_of_lt hisv hx] at hiP'
            exact hiP'
          · change g ((move s x).symm s) = labB t'
            have hms : (move s x).symm s = x := by rw [move_symm]; exact move_s'
            rw [hms]
            change g (move x s s) = labB t' at hsB'
            rw [move_s'] at hsB'
            exact hsB'
        exact ⟨g ∘ (move s x).symm, hexc, by ext y; simp [Function.comp_apply]⟩
      · rintro ⟨f, hf, hfg⟩
        subst hfg
        exact exc_move hisv hx hf
    rw [hbad, card_image_of_injective _ (fun f g h => by
      funext y
      have hy := congrFun h ((move s x).symm y)
      simpa [Function.comp_apply] using hy)]
  have h1 := countCfg_sub_swap (r := r) (a := a) (b := b) hisv hadj
  have hadj' : ((π * move s s') i).val = ((π * move s s') s').val + 1 := by
    have hmovei : move s s' i = i := move_eq_self_of_lt his'v hisv
    have h1' : (π * move s s') i = π i := by
      rw [Equiv.Perm.mul_apply, hmovei]
    have h2' : (π * move s s') s' = π s := move_at π s s'
    rw [h1', h2']
    exact hadj
  have h2 := countCfg_sub_swap (r := r) (a := a) (b := b) (π := π * move s s')
    (i := i) (s := s') his'v hadj'
  have hswapvals : (π * move s s') i = π i ∧ (π * move s s') s' = π s := by
    constructor
    · rw [Equiv.Perm.mul_apply, move_eq_self_of_lt his'v hisv]
    · exact move_at π s s'
  obtain ⟨hvi, hvs⟩ := hswapvals
  have hswap_eq : Equiv.swap ((π * move s s') i) ((π * move s s') s') =
      Equiv.swap (π i) (π s) := by rw [hvi, hvs]
  rw [hswap_eq] at h2
  have hswapmul : Equiv.swap (π i) (π s) * (π * move s s') =
      (Equiv.swap (π i) (π s) * π) * move s s' := by rw [mul_assoc]
  rw [hswapmul] at h2
  have hEqs := hEq s' his'v
  show cntFun r a b π - cntFun r a b (Equiv.swap (π i) (π s) * π) =
    cntFun r a b (π * move s s') -
      cntFun r a b (Equiv.swap (π i) (π s) * (π * move s s'))
  unfold cntFun
  have e1 : (countCfg r a b π : K) =
      (countCfg r a b (Equiv.swap (π i) (π s) * π) : K) +
        ((Finset.univ.filter (fun f : Fin (m + 1) → Lab r =>
          IsCfg r a b π f ∧ ∃ t, f i = labP t ∧ f s = labB t)).card : K) := by
    rw [← Nat.cast_add, h1]
  have e2 : (countCfg r a b (π * move s s') : K) =
      (countCfg r a b ((Equiv.swap (π i) (π s) * π) * move s s') : K) +
        ((Finset.univ.filter (fun f : Fin (m + 1) → Lab r =>
          IsCfg r a b (π * move s s') f ∧ ∃ t, f i = labP t ∧ f s' = labB t)).card : K) := by
    rw [← Nat.cast_add, h2]
  have eexc : ((Finset.univ.filter (fun f : Fin (m + 1) → Lab r =>
        IsCfg r a b (π * move s s') f ∧ ∃ t, f i = labP t ∧ f s' = labB t)).card : K) =
      ((Finset.univ.filter (fun f : Fin (m + 1) → Lab r =>
        IsCfg r a b π f ∧ ∃ t, f i = labP t ∧ f s = labB t)).card : K) := by
    rw [hEqs.symm]
  rw [e1, e2, eexc, hswapmul]
  ring

/-- Existence of the extremal permutation attached to a subset `S` of
`{1, …, m}` (slots that take a new minimum): for slots `t < u` with `u ≥ 1`,
`π u < π t` holds iff `u ∈ S`.  Built by recursion on `m` via `exists_extend`. -/
theorem exists_extPermOf : ∀ (m : ℕ) (S : Finset (Fin m)),
    ∃ π : Equiv.Perm (Fin (m + 1)), Extremal π ∧
      ∀ (t u : Fin (m + 1)), t.val < u.val → 1 ≤ u.val →
        (π u < π t ↔ ∃ j ∈ S, j.val + 1 = u.val) := by
  intro m
  induction m with
  | zero =>
    intro S
    refine ⟨1, fun j => Or.inl (fun t _ => ?_), fun t u _ hu => ?_⟩
    · have ht : t = j := by
        apply Fin.ext
        have h1 := t.isLt
        have h2 := j.isLt
        omega
      rw [ht]
    · have h1 := u.isLt
      omega
  | succ m ih =>
    intro S
    classical
    set S' : Finset (Fin m) := Finset.univ.filter (fun j => j.castSucc ∈ S) with hS'
    obtain ⟨σ, hσext, hσchar⟩ := ih S'
    set b : Bool := decide (Fin.last m ∉ S) with hb
    obtain ⟨π, hπext, hπval, hπlast⟩ := exists_extend hσext b
    refine ⟨π, hπext, ?_⟩
    intro t u htu hu
    by_cases hlast : u.val = m + 1
    · have hu_eq : u = Fin.last (m + 1) := by
        apply Fin.ext
        simp only [Fin.val_last]
        exact hlast
      have htlt : t.val ≤ m := by omega
      obtain ⟨t', ht'v⟩ : ∃ t' : Fin (m + 1), t'.val = t.val := ⟨⟨t.val, by omega⟩, rfl⟩
      have hteq : t = t'.castSucc := Fin.ext ht'v.symm
      have hπtlt : (π t).val < m + 2 := (π t).isLt
      by_cases hmem : Fin.last m ∈ S
      · have hbv : b = false := by simp [hb, hmem]
        rw [hbv] at hπlast
        simp only [Bool.false_eq_true, ↓reduceIte] at hπlast
        constructor
        · intro _
          exact ⟨Fin.last m, hmem, by simp only [Fin.val_last]; exact hlast.symm⟩
        · intro _
          have e := hπval t'
          rw [hbv] at e
          simp only [Bool.false_eq_true, ↓reduceIte] at e
          have h0v : ((0 : Fin (m + 2))).val = 0 := by simp
          rw [hu_eq, hπlast, Fin.lt_iff_val_lt_val, hteq, h0v]
          omega
      · have hbv : b = true := by simp [hb, hmem]
        rw [hbv] at hπlast
        simp only [↓reduceIte] at hπlast
        constructor
        · intro h
          exfalso
          rw [hu_eq, hπlast, Fin.lt_iff_val_lt_val, Fin.val_last] at h
          omega
        · rintro ⟨j, hjS, hjv⟩
          have hjeq : j = Fin.last m := by
            apply Fin.ext
            simp only [Fin.val_last]
            omega
          subst hjeq
          exact absurd hjS hmem
    · have hum : u.val ≤ m := by
        have h1 := u.isLt
        omega
      obtain ⟨u', hu'v⟩ : ∃ u' : Fin (m + 1), u'.val = u.val := ⟨⟨u.val, by omega⟩, rfl⟩
      obtain ⟨t', ht'v⟩ : ∃ t' : Fin (m + 1), t'.val = t.val := ⟨⟨t.val, by omega⟩, rfl⟩
      have hueq : u = u'.castSucc := Fin.ext hu'v.symm
      have hteq : t = t'.castSucc := Fin.ext ht'v.symm
      have hcomp : (π u < π t) ↔ σ u' < σ t' := by
        rw [hueq, hteq, Fin.lt_iff_val_lt_val, Fin.lt_iff_val_lt_val]
        have e1 := hπval u'
        have e2 := hπval t'
        by_cases hbm : b = true <;> simp [hbm] at e1 e2 <;>
          constructor <;> intro h <;> omega
      rw [hcomp, hσchar t' u' (by rw [ht'v, hu'v]; exact htu) (by rw [hu'v]; exact hu)]
      constructor
      · rintro ⟨j, hj, hjv⟩
        simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.castSucc, hj, by simp only [Fin.val_castSucc]; rw [hu'v] at hjv; exact hjv⟩
      · rintro ⟨j, hjS, hjv⟩
        have hjm : j.val < m := by omega
        obtain ⟨j', hj'v⟩ : ∃ j' : Fin m, j'.val = j.val := ⟨⟨j.val, hjm⟩, rfl⟩
        have hjeq : j = j'.castSucc := Fin.ext hj'v.symm
        refine ⟨j', ?_, by rw [hj'v, hu'v]; exact hjv⟩
        simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hjeq]
        exact hjS

/-- The chosen extremal permutation attached to `S`. -/
noncomputable def extPermOf (m : ℕ) (S : Finset (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Classical.choose (exists_extPermOf m S)

/-- `extPermOf S` is extremal. -/
theorem extPermOf_extremal (m : ℕ) (S : Finset (Fin m)) :
    Extremal (extPermOf m S) :=
  (Classical.choose_spec (exists_extPermOf m S)).1

/-- Comparison characterization of `extPermOf S`. -/
theorem extPermOf_char (m : ℕ) (S : Finset (Fin m)) (t u : Fin (m + 1))
    (htu : t.val < u.val) (hu : 1 ≤ u.val) :
    (extPermOf m S u < extPermOf m S t ↔ ∃ j ∈ S, j.val + 1 = u.val) :=
  (Classical.choose_spec (exists_extPermOf m S)).2 t u htu hu

/-- Number of elements of `S` whose slot is at or above `s` (tail count). -/
def tailCard (m : ℕ) (S : Finset (Fin m)) (s : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => s.val ≤ j.val + 1 ∧ j ∈ S)).card

/-- Tail preorder on subsets: `A ≼ B` iff every tail count of `A` is at most
the corresponding tail count of `B`. -/
def TailLE (m : ℕ) (A B : Finset (Fin m)) : Prop :=
  ∀ s : Fin (m + 1), tailCard m A s ≤ tailCard m B s

/-- The block decomposition of `A`: slot `u ≥ 1` is a new block start if its
predecessor `u - 1` is not in `A` (with slot `0` never in `A`).  The number of
blocks is the number of runs of consecutive elements of `A`. -/
def blockStarts (m : ℕ) (A : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => j ∈ A ∧ ∀ i : Fin m, i.val + 1 = j.val → i ∉ A)

/-- Number of blocks of `A`. -/
def blockCount (m : ℕ) (A : Finset (Fin m)) : ℕ := (blockStarts m A).card

/-- The `i`-th block start slot (1-based slot number), via `orderEmbOfFin`. -/
noncomputable def blockStart (m : ℕ) (A : Finset (Fin m)) (i : Fin (blockCount m A)) :
    Fin m :=
  (blockStarts m A).orderEmbOfFin rfl i

/-- The `i`-th `P`-slot of the standard configuration for `A`: the slot just
before the `i`-th block. -/
noncomputable def stdP (m : ℕ) (A : Finset (Fin m)) (i : Fin (blockCount m A)) :
    Fin (m + 1) :=
  ⟨(blockStart m A i).val, Nat.lt_succ_of_lt (blockStart m A i).isLt⟩

/-- The `b`-parameter of `ω(A)`: size of the `i`-th block of `A`. -/
noncomputable def omegaB (m : ℕ) (A : Finset (Fin m)) (i : Fin (blockCount m A)) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => (blockStart m A i).val ≤ j.val ∧ j ∈ A ∧
    (∀ k : Fin (blockCount m A), k.val = i.val + 1 →
      (blockStart m A k).val > j.val))).card

/-- Predecessor index of a block index (junk at `0`). -/
def prevFin {r : ℕ} (i : Fin r) : Fin r :=
  ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- The `a`-parameter of `ω(A)`: number of `A_i` slots, i.e. the gap before
the block minus one. -/
noncomputable def omegaA (m : ℕ) (A : Finset (Fin m)) (i : Fin (blockCount m A)) : ℕ :=
  (stdP m A i).val -
    (if h : i.val = 0 then 0
     else (blockStart m A (prevFin i)).val +
       omegaB m A (prevFin i) + 1)

/-- The slot determined by a natural label index: `some l ∈ A` means the
`(l.val + 1)`-th slot (1-based). -/
theorem mem_blockStarts_iff {m : ℕ} {A : Finset (Fin m)} {j : Fin m} :
    j ∈ blockStarts m A ↔ j ∈ A ∧ ∀ i : Fin m, i.val + 1 = j.val → i ∉ A := by
  simp only [blockStarts, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Block starts are exactly the elements of `A` whose predecessor is absent. -/
theorem blockStart_mem {m : ℕ} {A : Finset (Fin m)} (i : Fin (blockCount m A)) :
    blockStart m A i ∈ blockStarts m A :=
  Finset.orderEmbOfFin_mem _ _ i

/-- Block starts are listed in increasing order. -/
theorem blockStart_strictMono {m : ℕ} {A : Finset (Fin m)} :
    StrictMono (blockStart m A) :=
  ((blockStarts m A).orderEmbOfFin rfl).strictMono

/-- Every element of `A` lies in the block of the last block start not above it. -/
theorem exists_blockStart_le {m : ℕ} {A : Finset (Fin m)} {j : Fin m} (hj : j ∈ A) :
    ∃ i : Fin (blockCount m A), (blockStart m A i).val ≤ j.val ∧
      (∀ k : Fin (blockCount m A), (blockStart m A i).val < (blockStart m A k).val →
        j.val < (blockStart m A k).val) := by
  classical
  set S := (blockStarts m A).filter (fun t => t.val ≤ j.val) with hSdef
  have hSne : S.Nonempty := by
    -- the block start at or below j: descend from j while predecessor in A
    have hdesc : ∀ n : ℕ, ∀ x : Fin m, x.val = n → x ∈ A →
        ∃ t ∈ blockStarts m A, t.val ≤ x.val := by
      intro n
      induction n with
      | zero =>
        intro x hx hxA
        refine ⟨x, ?_, le_refl _⟩
        rw [mem_blockStarts_iff]
        exact ⟨hxA, fun i hi => by have := i.isLt; omega⟩
      | succ n ih =>
        intro x hx hxA
        by_cases hpre : ∃ i : Fin m, i.val + 1 = x.val ∧ i ∈ A
        · obtain ⟨i, hi1, hiA⟩ := hpre
          have hiv : i.val = n := by omega
          obtain ⟨t, ht, htv⟩ := ih i hiv hiA
          exact ⟨t, ht, by omega⟩
        · refine ⟨x, ?_, le_refl _⟩
          rw [mem_blockStarts_iff]
          exact ⟨hxA, fun i hi hiA => hpre ⟨i, hi, hiA⟩⟩
    obtain ⟨t, ht, htv⟩ := hdesc j.val j rfl hj
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, by simpa [hSdef] using htv⟩⟩
  obtain ⟨t, htS, hmax⟩ := S.exists_max_image (fun x : Fin m => x.val) hSne
  have htmem := (Finset.mem_filter.mp htS).1
  have htlev := (Finset.mem_filter.mp htS).2
  obtain ⟨i, hi⟩ : ∃ i : Fin (blockCount m A), blockStart m A i = t := by
    have hrng : Set.range (blockStart m A) = (blockStarts m A : Set (Fin m)) := by
      have h := Finset.range_orderEmbOfFin (blockStarts m A) (k := blockCount m A) rfl
      exact h
    have htset : t ∈ Set.range (blockStart m A) := by
      rw [hrng]
      exact htmem
    obtain ⟨i, hi⟩ := htset
    exact ⟨i, hi⟩
  refine ⟨i, ?_, ?_⟩
  · rw [hi]; exact htlev
  · intro k hk
    by_contra hcon
    push Not at hcon
    have hkS : blockStart m A k ∈ S := by
      rw [hSdef, Finset.mem_filter]
      exact ⟨blockStart_mem k, by rw [hi] at hk; omega⟩
    have hle := hmax (blockStart m A k) hkS
    rw [hi] at hk
    omega

/-- The predicate `x ∈ A` for a slot index, written on 1-based positions. -/
theorem omegaB_eq_card_filter {m : ℕ} {A : Finset (Fin m)} (i : Fin (blockCount m A)) :
    omegaB m A i =
      (Finset.univ.filter (fun j : Fin m => (blockStart m A i).val ≤ j.val ∧ j ∈ A ∧
        (∀ k : Fin (blockCount m A), k.val = i.val + 1 →
          (blockStart m A k).val > j.val))).card := rfl

/-- A `B`-slot of the standard configuration for block `i` is exactly an
element of `A` in that block. -/
theorem mem_omegaB_filter {m : ℕ} {A : Finset (Fin m)} (i : Fin (blockCount m A)) (j : Fin m) :
    j ∈ Finset.univ.filter (fun j : Fin m => (blockStart m A i).val ≤ j.val ∧ j ∈ A ∧
      (∀ k : Fin (blockCount m A), k.val = i.val + 1 →
        (blockStart m A k).val > j.val)) ↔
    (blockStart m A i).val ≤ j.val ∧ j ∈ A ∧
      (∀ k : Fin (blockCount m A), k.val = i.val + 1 →
        (blockStart m A k).val > j.val) := by
  simp [Finset.mem_filter]

/-- The blocks of `A` partition `A`: each element of `A` lies in exactly one
block filter. -/
theorem omegaB_partition {m : ℕ} {A : Finset (Fin m)} :
    (Finset.univ.filter (fun j : Fin m => j ∈ A)).card =
      ∑ i : Fin (blockCount m A), omegaB m A i := by
  classical
  have hdisj : ((Finset.univ : Finset (Fin (blockCount m A))) : Set (Fin (blockCount m A))).PairwiseDisjoint
      (fun i => Finset.univ.filter (fun j : Fin m => (blockStart m A i).val ≤ j.val ∧ j ∈ A ∧
        (∀ k : Fin (blockCount m A), k.val = i.val + 1 →
          (blockStart m A k).val > j.val))) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2
    obtain ⟨hgei, -, hnexti⟩ := hx
    obtain ⟨hgej, -, hnextj⟩ := hx2
    have hmono := blockStart_strictMono (m := m) (A := A)
    rcases lt_trichotomy i.val j.val with h | h | h
    · have hlt : i < j := by
        rw [Fin.lt_iff_val_lt_val]; exact h
      have h1 : (blockStart m A j).val ≤ x.val := hgej
      have h2i : (blockStart m A i).val < (blockStart m A j).val := hmono hlt
      have h3 : j.val = i.val + 1 ∨ i.val + 1 < j.val := by omega
      rcases h3 with h3 | h3
      · have := hnexti j h3
        omega
      · obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = i.val + 1 :=
          ⟨⟨i.val + 1, by omega⟩, rfl⟩
        have hik : i < k' := by
          rw [Fin.lt_iff_val_lt_val]; omega
        have hkj : k' < j := by
          rw [Fin.lt_iff_val_lt_val]; omega
        have h4 := hnexti k' hk'
        have h5 := hmono hik
        have h6 := hmono hkj
        omega
    · exact hij (Fin.ext h)
    · have hlt : j < i := by
        rw [Fin.lt_iff_val_lt_val]; exact h
      have h1 : (blockStart m A i).val ≤ x.val := hgei
      have h2j : (blockStart m A j).val < (blockStart m A i).val := hmono hlt
      have h3 : i.val = j.val + 1 ∨ j.val + 1 < i.val := by omega
      rcases h3 with h3 | h3
      · have := hnextj i h3
        omega
      · obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = j.val + 1 :=
          ⟨⟨j.val + 1, by omega⟩, rfl⟩
        have hjk : j < k' := by
          rw [Fin.lt_iff_val_lt_val]; omega
        have hki : k' < i := by
          rw [Fin.lt_iff_val_lt_val]; omega
        have h4 := hnextj k' hk'
        have h5 := hmono hjk
        have h6 := hmono hki
        omega
  have hbi : Finset.biUnion Finset.univ
      (fun i => Finset.univ.filter (fun j : Fin m => (blockStart m A i).val ≤ j.val ∧ j ∈ A ∧
        (∀ k : Fin (blockCount m A), k.val = i.val + 1 →
          (blockStart m A k).val > j.val))) =
      Finset.univ.filter (fun j : Fin m => j ∈ A) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hj
      obtain ⟨i, hge, hjA, hnext'⟩ := hj
      exact hjA
    · intro hjA
      obtain ⟨i, hge, hnext⟩ := exists_blockStart_le (m := m) (A := A) (j := j) hjA
      refine ⟨i, hge, hjA, ?_⟩
      intro k hk
      by_contra hcon
      push Not at hcon
      have hlt : (blockStart m A i).val < (blockStart m A k).val := by
        have hmono := blockStart_strictMono (m := m) (A := A)
        have hlt2 : i < k := by
          rw [Fin.lt_iff_val_lt_val]; omega
        exact hmono hlt2
      exact absurd (hnext k hlt) (by omega)
  have hsum : ∑ i : Fin (blockCount m A), omegaB m A i =
      (Finset.univ.filter (fun j : Fin m => j ∈ A)).card := by
    rw [← hbi, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  exact hsum.symm

/-- Every `B`-slot of a configuration for `ω(A)` on `extPermOf B` lies in `B`
(positions at least `1` are new minima, exactly the elements of `B`). -/
theorem Bslot_mem {m : ℕ} {A B : Finset (Fin m)} {f : Fin (m + 1) → Lab (blockCount m A)}
    (hf : IsCfg (blockCount m A) (omegaA m A) (omegaB m A) (extPermOf m B) f)
    {x : Fin (m + 1)} {i : Fin (blockCount m A)} (hx : f x = labB i) :
    ∃ j ∈ B, j.val + 1 = x.val := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  have hcard : (Finset.univ.filter (fun z => f z = labP i)).card = 1 := h3 i
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  have hyP : f y = labP i := by
    have hmem : y ∈ Finset.univ.filter (fun z => f z = labP i) := by
      rw [hy]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hpos : y.val < x.val := (h5 i x y hx hyP).1
  have hlt : extPermOf m B x < extPermOf m B y := (h5 i x y hx hyP).2
  have hx1 : 1 ≤ x.val := by omega
  exact (extPermOf_char m B y x hpos hx1).mp hlt

/-- Blocks are intervals: elements of `A` between a block start and a later
element of the same block all lie in `A`. -/
theorem mem_of_between {m : ℕ} {A : Finset (Fin m)} {k : Fin (blockCount m A)}
    {j x : Fin m} (hjA : j ∈ A) (hxge : (blockStart m A k).val ≤ x.val)
    (hxle : x.val ≤ j.val)
    (hnext : ∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
      j.val < (blockStart m A k').val) :
    x ∈ A := by
  -- descent: every predecessor of `j` down to `x` is in `A`
  have hdesc : ∀ n : ℕ, ∀ y : Fin m, y.val = n → y ∈ A → x.val ≤ y.val →
      (∀ t ∈ blockStarts m A, ¬ (x.val < t.val ∧ t.val ≤ y.val)) → y ∈ A ∧
      ∀ z : Fin m, x.val ≤ z.val → z.val ≤ y.val → z ∈ A := by
    intro n
    induction n with
    | zero =>
      intro y hy hyA hxle' _
      refine ⟨hyA, fun z hz1 hz2 => ?_⟩
      have hzy : z = y := by
        apply Fin.ext
        omega
      rw [hzy]; exact hyA
    | succ n ih =>
      intro y hy hyA hxle' hno
      by_cases hyx : y = x
      · exact ⟨hyA, fun z hz1 hz2 => by
          have hzy : z = y := by apply Fin.ext; omega
          rw [hzy]; exact hyA⟩
      · -- predecessor of `y` is in `A`, else `y` would be a block start above `x`
        have hpre : ∃ i : Fin m, i.val + 1 = y.val ∧ i ∈ A := by
          by_contra hcon
          push Not at hcon
          have hybs : y ∈ blockStarts m A := by
            rw [mem_blockStarts_iff]
            exact ⟨hyA, fun i hi hiA => hcon i hi hiA⟩
          exact hno y hybs ⟨by omega, le_refl _⟩
        obtain ⟨i, hi1, hiA⟩ := hpre
        obtain ⟨-, hseg⟩ := ih i (by omega) hiA (by omega) (fun t ht hxt => hno t ht ⟨hxt.1, by omega⟩)
        refine ⟨hyA, fun z hz1 hz2 => ?_⟩
        by_cases hzy : z = y
        · rw [hzy]; exact hyA
        · exact hseg z hz1 (by omega)
  have hno : ∀ t ∈ blockStarts m A, ¬ (x.val < t.val ∧ t.val ≤ j.val) := by
    intro t ht ht'
    obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), blockStart m A k' = t := by
      have hrng : Set.range (blockStart m A) = (blockStarts m A : Set (Fin m)) :=
        Finset.range_orderEmbOfFin _ rfl
      have htset : t ∈ Set.range (blockStart m A) := by rw [hrng]; exact ht
      obtain ⟨k', hk'⟩ := htset
      exact ⟨k', hk'⟩
    have hmono := blockStart_strictMono (m := m) (A := A)
    have hle : (blockStart m A k).val ≤ t.val := by omega
    have hkk : k < k' := by
      rw [Fin.lt_iff_val_lt_val]
      by_contra hcon
      push Not at hcon
      have h1 : (blockStart m A k').val ≤ (blockStart m A k).val := by
        rcases eq_or_lt_of_le hcon with h | h
        · have h2 : k' = k := Fin.ext h
          rw [h2]
        · have := hmono h
          omega
      omega
    have hk'ge : k.val ≤ k'.val := by
      by_contra hcon
      push Not at hcon
      have hlt : k' < k := by rw [Fin.lt_iff_val_lt_val]; omega
      have h1 := hmono hlt
      omega
    by_cases hcc : k'.val = k.val + 1
    · have h2 := hnext k' hcc
      omega
    · have h2 : k.val + 1 < k'.val := by omega
      obtain ⟨k'', hk''⟩ : ∃ k'' : Fin (blockCount m A), k''.val = k.val + 1 :=
        ⟨⟨k.val + 1, by omega⟩, rfl⟩
      have h3 : (blockStart m A k'').val ≤ t.val := by
        rw [← hk']
        have hkk : k'' < k' := by rw [Fin.lt_iff_val_lt_val]; omega
        have := hmono hkk
        omega
      have h4 := hnext k'' hk''
      omega
  exact (hdesc j.val j rfl hjA hxle hno).2 x (le_refl _) hxle


/-- Cardinality of a val-interval in `Fin m`. -/
theorem interval_card {m lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < m) :
    (Finset.univ.filter (fun j : Fin m => lo ≤ j.val ∧ j.val ≤ hi)).card = hi - lo + 1 := by
  classical
  have hbij : (Finset.univ.filter (fun j : Fin m => lo ≤ j.val ∧ j.val ≤ hi)).card =
      (Finset.Icc lo hi).card := by
    refine Finset.card_bij' (fun j _ => j.val)
      (fun n hn => ⟨n, by
        simp only [Finset.mem_Icc] at hn
        omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Icc]
      exact hj
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hn.1, hn.2⟩
    · intro j _
      apply Fin.ext
      rfl
    · intro n _
      rfl
  rw [hbij, Nat.card_Icc]
  omega




/-- The largest element of block `k`'s filter has `val + 1 = blockStart k +
omegaB k`. -/
theorem blk_top {m : ℕ} {A : Finset (Fin m)} (k : Fin (blockCount m A)) :
    ∃ e ∈ Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
      (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
        (blockStart m A k').val > j.val)),
      e.val + 1 = (blockStart m A k).val + omegaB m A k ∧
      ∀ j ∈ Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
        (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
          (blockStart m A k').val > j.val)), j.val ≤ e.val := by
  classical
  set F := Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
    (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
      (blockStart m A k').val > j.val)) with hFdef
  have hFne : F.Nonempty := by
    refine ⟨blockStart m A k, ?_⟩
    simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨h1, -⟩ := (mem_blockStarts_iff).mp (blockStart_mem k)
    exact ⟨le_refl _, h1, fun k' hk' => blockStart_strictMono (by
      rw [Fin.lt_iff_val_lt_val]; omega)⟩
  obtain ⟨e, heF, hemax⟩ := F.exists_max_image (fun j : Fin m => j.val) hFne
  refine ⟨e, heF, ?_, hemax⟩
  have heF' : (blockStart m A k).val ≤ e.val ∧ e ∈ A ∧
      (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
        (blockStart m A k').val > e.val) := by
    simpa only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and] using heF
  have hFint : F = Finset.univ.filter (fun j : Fin m =>
      (blockStart m A k).val ≤ j.val ∧ j.val ≤ e.val) := by
    ext j
    simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, hjA, h3⟩
      refine ⟨h1, hemax j ?_⟩
      simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, hjA, h3⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, ?_⟩
      · exact mem_of_between (k := k) (j := e) (x := j) heF'.2.1 h1 h2 heF'.2.2
      · intro k' hk'
        have h1e := heF'.2.2 k' hk'
        omega
  have hcard : omegaB m A k = e.val - (blockStart m A k).val + 1 := by
    have h1 : omegaB m A k = F.card := rfl
    rw [h1, hFint, interval_card (by omega : (blockStart m A k).val ≤ e.val) e.isLt]
  omega

/-- The block filter is the full interval from the block start to its
largest element. -/
theorem omegaB_filter_eq {m : ℕ} {A : Finset (Fin m)} (k : Fin (blockCount m A)) :
    (Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
      (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
        (blockStart m A k').val > j.val))) =
    Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧
      j.val ≤ (blockStart m A k).val + omegaB m A k - 1) := by
  classical
  set F := Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
    (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
      (blockStart m A k').val > j.val)) with hFdef
  have hFne : F.Nonempty := by
    refine ⟨blockStart m A k, ?_⟩
    simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨h1, -⟩ := (mem_blockStarts_iff).mp (blockStart_mem k)
    exact ⟨le_refl _, h1, fun k' hk' => blockStart_strictMono (by
      rw [Fin.lt_iff_val_lt_val]; omega)⟩
  obtain ⟨e, heF, hemax⟩ := F.exists_max_image (fun j : Fin m => j.val) hFne
  have heF' : (blockStart m A k).val ≤ e.val ∧ e ∈ A ∧
      (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
        (blockStart m A k').val > e.val) := by
    simpa only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and] using heF
  have hFint : F = Finset.univ.filter (fun j : Fin m =>
      (blockStart m A k).val ≤ j.val ∧ j.val ≤ e.val) := by
    ext j
    simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, hjA, h3⟩
      refine ⟨h1, hemax j ?_⟩
      simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, hjA, h3⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, ?_⟩
      · exact mem_of_between (k := k) (j := e) (x := j) heF'.2.1 h1 h2 heF'.2.2
      · intro k' hk'
        have h1e := heF'.2.2 k' hk'
        omega
  have hcard : omegaB m A k = e.val - (blockStart m A k).val + 1 := by
    have h1 : omegaB m A k = F.card := rfl
    rw [h1, hFint, interval_card (by omega : (blockStart m A k).val ≤ e.val) e.isLt]
  rw [hFint]
  congr 1
  have h2 : (blockStart m A k).val + omegaB m A k - 1 = e.val := by omega
  rw [h2]

/-- Every element of block `k` has `val ≤ blockStart k + omegaB k - 1`. -/
theorem blk_end {m : ℕ} {A : Finset (Fin m)} (k : Fin (blockCount m A)) {j : Fin m}
    (hj : j ∈ Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
      (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
        (blockStart m A k').val > j.val))) :
    j.val ≤ (blockStart m A k).val + omegaB m A k - 1 := by
  have h1 : j ∈ Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧
      j.val ≤ (blockStart m A k).val + omegaB m A k - 1) := by
    rw [← omegaB_filter_eq k]
    exact hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  exact h1.2

theorem tailCard_stdP {m : ℕ} {A : Finset (Fin m)} (i : Fin (blockCount m A)) :
    tailCard m A (stdP m A i) = ∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val),
      omegaB m A k := by
  classical
  have hmono := blockStart_strictMono (m := m) (A := A)
  have hfilter : (Finset.univ.filter (fun j : Fin m =>
        (stdP m A i).val ≤ j.val + 1 ∧ j ∈ A)) =
      Finset.biUnion (Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val))
        (fun k => Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
          (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
            (blockStart m A k').val > j.val))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hj
      obtain ⟨hj1, hjA⟩ := hj
      obtain ⟨k, hkge, hknext⟩ := exists_blockStart_le (m := m) (A := A) (j := j) hjA
      refine ⟨k, ?_, hkge, hjA, ?_⟩
      · by_contra hcon
        push Not at hcon
        have hki : k < i := by
          rw [Fin.lt_iff_val_lt_val]; exact hcon
        have h1 : (blockStart m A k).val < (blockStart m A i).val := hmono hki
        have h2 := hknext i h1
        obtain ⟨e, heF, he_top, hemax⟩ := blk_top k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
        have hjle : j.val ≤ e.val := hemax j (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hkge, hjA, fun k' hk' => ?_⟩
          by_cases hk'k : k' = k
          · omega
          · apply hknext k'
            have hlt : k < k' := by
              rw [Fin.lt_iff_val_lt_val]
              omega
            exact hmono hlt)
        have h1' : e.val < (blockStart m A i).val := by
          by_cases hik : i.val = k.val + 1
          · have h1'' : e.val < (blockStart m A i).val := heF.2.2 i hik
            have h2'' : (blockStart m A i).val ≠ e.val + 1 := by
              intro hcon2
              have hmem := blockStart_mem i
              rw [mem_blockStarts_iff] at hmem
              exact hmem.2 e hcon2.symm heF.2.1
            omega
          · obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = k.val + 1 :=
              ⟨⟨k.val + 1, by omega⟩, rfl⟩
            have hkk : k < k' := by rw [Fin.lt_iff_val_lt_val]; omega
            have hki' : k' < i := by rw [Fin.lt_iff_val_lt_val]; omega
            have h1'' : e.val < (blockStart m A k').val := heF.2.2 k' hk'
            have h2'' := hmono hki'
            have h3'' : (blockStart m A k').val ≤ (blockStart m A i).val := le_of_lt h2''
            omega
        have hj1' : (blockStart m A i).val ≤ j.val + 1 := by
          have h := hj1
          simp only [stdP, Fin.val_mk] at h
          exact h
        have hne1 : (blockStart m A i).val ≠ e.val + 1 := by
          intro hcon2
          have hmem := blockStart_mem i
          rw [mem_blockStarts_iff] at hmem
          exact hmem.2 e hcon2.symm heF.2.1
        omega
      · intro k' hk'
        by_cases hk'k : k' = k
        · omega
        · apply hknext k'
          have hlt : k < k' := by
            rw [Fin.lt_iff_val_lt_val]
            have := hk'
            omega
          exact hmono hlt
    · rintro ⟨k, hk, hkge, hjA, -⟩
      have hk' : i.val ≤ k.val := hk
      refine ⟨?_, hjA⟩
      simp only [stdP]
      have hki : i < k ∨ i = k := by
        rw [Fin.lt_iff_val_lt_val]
        omega
      rcases hki with h | h
      · have h1 : (blockStart m A i).val < (blockStart m A k).val := hmono h
        omega
      · rw [h]
        omega
  have hdisj : ((Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val) :
        Finset (Fin (blockCount m A))) : Set (Fin (blockCount m A))).PairwiseDisjoint
      (fun k => Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
        (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
          (blockStart m A k').val > j.val))) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2
    obtain ⟨hgea, -, hnexta⟩ := hx
    obtain ⟨hgeb, -, hnextb⟩ := hx2
    rcases lt_trichotomy a.val b.val with h | h | h
    · have hlt : a < b := by rw [Fin.lt_iff_val_lt_val]; exact h
      have h1 : (blockStart m A b).val ≤ x.val := hgeb
      have h2 : (blockStart m A a).val < (blockStart m A b).val := hmono hlt
      have h3 : b.val = a.val + 1 ∨ a.val + 1 < b.val := by omega
      rcases h3 with h3 | h3
      · have := hnexta b h3
        omega
      · obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = a.val + 1 :=
          ⟨⟨a.val + 1, by omega⟩, rfl⟩
        have hak : a < k' := by rw [Fin.lt_iff_val_lt_val]; omega
        have hkb : k' < b := by rw [Fin.lt_iff_val_lt_val]; omega
        have h4 := hnexta k' hk'
        have h5 := hmono hak
        have h6 := hmono hkb
        omega
    · exact hab (Fin.ext h)
    · have hlt : b < a := by rw [Fin.lt_iff_val_lt_val]; exact h
      have h1 : (blockStart m A a).val ≤ x.val := hgea
      have h2 : (blockStart m A b).val < (blockStart m A a).val := hmono hlt
      have h3 : a.val = b.val + 1 ∨ b.val + 1 < a.val := by omega
      rcases h3 with h3 | h3
      · have := hnextb a h3
        omega
      · obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = b.val + 1 :=
          ⟨⟨b.val + 1, by omega⟩, rfl⟩
        have hbk : b < k' := by rw [Fin.lt_iff_val_lt_val]; omega
        have hka : k' < a := by rw [Fin.lt_iff_val_lt_val]; omega
        have h4 := hnextb k' hk'
        have h5 := hmono hbk
        have h6 := hmono hka
        omega
  unfold tailCard
  rw [hfilter, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro k _
  rfl

/-- The `B`-slots of a configuration above `s` inject into `B ∩ (s, ·]`: each
`B`-slot `x` determines the element `x.val - 1 ∈ B` above `s`. -/
theorem Bslots_le_tail {m : ℕ} {A B : Finset (Fin m)}
    {f : Fin (m + 1) → Lab (blockCount m A)}
    (hf : IsCfg (blockCount m A) (omegaA m A) (omegaB m A) (extPermOf m B) f)
    (s : Fin (m + 1)) :
    (Finset.univ.filter (fun x => s.val ≤ x.val ∧ ∃ i, f x = labB i)).card ≤
      tailCard m B s := by
  classical
  set T := Finset.univ.filter (fun x : Fin (m + 1) => s.val ≤ x.val ∧ ∃ i, f x = labB i)
  have hT : ∀ x ∈ T, 1 ≤ x.val := by
    intro x hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx.2
    obtain ⟨j, -, hjx⟩ := Bslot_mem hf hi
    omega
  by_cases hm0 : m = 0
  · subst hm0
    have hempty : T = ∅ := by
      ext x
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, i, -⟩
      have hbc : blockCount 0 A = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem (fun j => Fin.elim0 j))
      have := i.isLt
      omega
    rw [hempty]
    simp
  set g : Fin (m + 1) → Fin m := fun x => ⟨x.val - 1, by
    have hlt := x.isLt
    omega⟩
  have hmaps : Set.MapsTo g (T : Set (Fin (m + 1)))
      ((Finset.univ.filter (fun j : Fin m => s.val ≤ j.val + 1 ∧ j ∈ B)) : Set (Fin m)) := by
    intro x hx
    simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    obtain ⟨h1, i, hi⟩ := hx
    obtain ⟨j, hjB, hjx⟩ := Bslot_mem hf hi
    have hgx : g x = j := by
      apply Fin.ext
      show x.val - 1 = j.val
      omega
    rw [hgx]
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, by omega, hjB⟩)
  have hinj : Set.InjOn g (T : Set (Fin (m + 1))) := by
    intro x hx y hy hxy
    simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
    obtain ⟨i1, hi1⟩ := hx.2
    obtain ⟨j1, -, hj1⟩ := Bslot_mem hf hi1
    obtain ⟨i2, hi2⟩ := hy.2
    obtain ⟨j2, -, hj2⟩ := Bslot_mem hf hi2
    have hx1 : 1 ≤ x.val := by omega
    have hy1 : 1 ≤ y.val := by omega
    apply Fin.ext
    have h : x.val - 1 = y.val - 1 := congrArg Fin.val hxy
    omega
  have hle := Finset.card_le_card_of_injOn g hmaps hinj
  exact hle

/-- Telescoping sum of `omegaA + omegaB + 1` over blocks before `i`. -/
theorem sum_omegaAB {m : ℕ} {A : Finset (Fin m)} :
    ∀ (n : ℕ) (hn : n < blockCount m A),
      ∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < n),
        (omegaA m A k + omegaB m A k + 1) =
      (blockStart m A ⟨n, hn⟩).val - omegaA m A ⟨n, hn⟩ := by
  intro n
  induction n with
  | zero =>
    intro hn
    have hempty : Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < 0) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      omega
    rw [hempty, Finset.sum_empty]
    have h0 : omegaA m A ⟨0, hn⟩ = (blockStart m A ⟨0, hn⟩).val := by
      unfold omegaA stdP
      simp
    rw [h0]
    omega
  | succ n ih =>
    intro hn
    have hn' : n < blockCount m A := by omega
    have ih' := ih hn'
    have hfilter : Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < n + 1) =
        insert ⟨n, hn'⟩ (Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < n)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hk
        by_cases hkn : k.val = n
        · exact Or.inl (Fin.ext hkn)
        · exact Or.inr (by omega)
      · rintro (rfl | hk)
        · show n < n + 1
          omega
        · omega
    have hnotmem : (⟨n, hn'⟩ : Fin (blockCount m A)) ∉
        Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < n) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfilter, Finset.sum_insert hnotmem, ih']
    have hexp : ∀ i : Fin (blockCount m A), i.val ≠ 0 →
        omegaA m A i = (blockStart m A i).val -
          ((blockStart m A (prevFin i)).val +
            omegaB m A (prevFin i) + 1) := by
      intro i hi
      unfold omegaA stdP
      rw [dif_neg hi]
    have hsucc_ne : (⟨n + 1, hn⟩ : Fin (blockCount m A)).val ≠ 0 := by
      show n + 1 ≠ 0
      omega
    have hprev : prevFin (⟨n + 1, hn⟩ : Fin (blockCount m A)) = ⟨n, hn'⟩ :=
      Fin.ext (by show n + 1 - 1 = n; omega)
    rw [hexp ⟨n + 1, hn⟩ hsucc_ne, hprev]
    have hle1 : (blockStart m A ⟨n, hn'⟩).val +
        omegaB m A ⟨n, hn'⟩ + 1 ≤ (blockStart m A ⟨n + 1, hn⟩).val := by
      obtain ⟨e, heF, he_top, -⟩ := blk_top ⟨n, hn'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
      have h1 : e.val < (blockStart m A ⟨n + 1, hn⟩).val :=
        heF.2.2 ⟨n + 1, hn⟩ rfl
      have h2 : (blockStart m A ⟨n + 1, hn⟩).val ≠ e.val + 1 := by
        intro hcon
        have hmem := blockStart_mem ⟨n + 1, hn⟩
        rw [mem_blockStarts_iff] at hmem
        exact hmem.2 e hcon.symm heF.2.1
      omega
    have hleA' : omegaA m A ⟨n + 1, hn⟩ ≤ (blockStart m A ⟨n + 1, hn⟩).val := by
      unfold omegaA stdP
      exact Nat.sub_le _ _
    have hleA'' : omegaA m A ⟨n, hn'⟩ ≤ (blockStart m A ⟨n, hn'⟩).val := by
      unfold omegaA stdP
      exact Nat.sub_le _ _
    omega

/-- The total number of `B`-slots of a configuration equals `∑ omegaB`. -/
theorem card_Bslots {m : ℕ} {A : Finset (Fin m)}
    {f : Fin (m + 1) → Lab (blockCount m A)}
    (h2 : ∀ i, (Finset.univ.filter (fun x => f x = labB i)).card = omegaB m A i) :
    (Finset.univ.filter (fun x => ∃ i, f x = labB i)).card =
      ∑ i : Fin (blockCount m A), omegaB m A i := by
  classical
  have hdisj : ((Finset.univ : Finset (Fin (blockCount m A))) :
      Set (Fin (blockCount m A))).PairwiseDisjoint
      (fun i => Finset.univ.filter (fun x => f x = labB i)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2
    apply hij
    have h3 : (labB i).map Prod.fst = (labB j).map Prod.fst :=
      congrArg (fun l => l.map Prod.fst) (hx.symm.trans hx2)
    simp only [labB, Option.map_some, Prod.fst] at h3
    exact Option.some.inj h3
  have hbi : Finset.biUnion Finset.univ
      (fun i => Finset.univ.filter (fun x => f x = labB i)) =
      Finset.univ.filter (fun x => ∃ i, f x = labB i) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  rw [← hbi, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro i _
  exact h2 i

/-- Tail count decomposed over blocks. -/
theorem tailCard_eq_sum {m : ℕ} {A : Finset (Fin m)} (s : Fin (m + 1)) :
    tailCard m A s = ∑ k : Fin (blockCount m A),
      ((Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
        (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
          (blockStart m A k').val > j.val))).filter (fun j => s.val ≤ j.val + 1)).card := by
  classical
  have hdisj : ((Finset.univ : Finset (Fin (blockCount m A))) :
      Set (Fin (blockCount m A))).PairwiseDisjoint
      (fun k => (Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
        (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
          (blockStart m A k').val > j.val))).filter (fun j => s.val ≤ j.val + 1)) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2
    obtain ⟨⟨hgea, hag, hnexta⟩, -⟩ := hx
    obtain ⟨⟨hgeb, -, hnextb⟩, -⟩ := hx2
    have hmono := blockStart_strictMono (m := m) (A := A)
    rcases lt_trichotomy a.val b.val with h | h | h
    · have hlt : a < b := by rw [Fin.lt_iff_val_lt_val]; exact h
      have h1 : (blockStart m A b).val ≤ x.val := hgeb
      have h2 : (blockStart m A a).val < (blockStart m A b).val := hmono hlt
      have h3 : b.val = a.val + 1 ∨ a.val + 1 < b.val := by omega
      rcases h3 with h3 | h3
      · have := hnexta b h3
        omega
      · obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = a.val + 1 :=
          ⟨⟨a.val + 1, by omega⟩, rfl⟩
        have hak : a < k' := by rw [Fin.lt_iff_val_lt_val]; omega
        have hkb : k' < b := by rw [Fin.lt_iff_val_lt_val]; omega
        have h4 := hnexta k' hk'
        have h5 := hmono hak
        have h6 := hmono hkb
        omega
    · exact hab (Fin.ext h)
    · have hlt : b < a := by rw [Fin.lt_iff_val_lt_val]; exact h
      have h1 : (blockStart m A a).val ≤ x.val := hgea
      have h2 : (blockStart m A b).val < (blockStart m A a).val := hmono hlt
      have h3 : a.val = b.val + 1 ∨ b.val + 1 < a.val := by omega
      rcases h3 with h3 | h3
      · have := hnextb a h3
        omega
      · obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = b.val + 1 :=
          ⟨⟨b.val + 1, by omega⟩, rfl⟩
        have hbk : b < k' := by rw [Fin.lt_iff_val_lt_val]; omega
        have hka : k' < a := by rw [Fin.lt_iff_val_lt_val]; omega
        have h4 := hnextb k' hk'
        have h5 := hmono hbk
        have h6 := hmono hka
        omega
  have hbi : Finset.biUnion Finset.univ
      (fun k => (Finset.univ.filter (fun j : Fin m => (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
        (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
          (blockStart m A k').val > j.val))).filter (fun j => s.val ≤ j.val + 1)) =
      Finset.univ.filter (fun j : Fin m => s.val ≤ j.val + 1 ∧ j ∈ A) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨-, hj, -⟩, hj'⟩
      exact ⟨hj', hj⟩
    · rintro ⟨hj', hjA⟩
      obtain ⟨k, hkge, hknext⟩ := exists_blockStart_le (m := m) (A := A) (j := j) hjA
      refine ⟨k, ⟨hkge, hjA, ?_⟩, hj'⟩
      intro k' hk'
      by_cases hk'k : k' = k
      · omega
      · apply hknext k'
        have hlt : k < k' := by
          rw [Fin.lt_iff_val_lt_val]
          omega
        exact blockStart_strictMono hlt
  unfold tailCard
  rw [← hbi, Finset.card_biUnion hdisj]

/-- Existence of a configuration for `ω(A)` on `extPermOf B` forces the tail
inequality `TailLE A B`. -/
theorem tail_of_cfg {m : ℕ} {A B : Finset (Fin m)}
    {f : Fin (m + 1) → Lab (blockCount m A)}
    (hf : IsCfg (blockCount m A) (omegaA m A) (omegaB m A) (extPermOf m B) f) :
    TailLE m A B := by
  classical
  have hf' := hf
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  intro s
  -- the `P`-slots of `f`, as a strictly monotone function
  set p : Fin (blockCount m A) → Fin (m + 1) := fun i =>
    Classical.choose (Finset.card_eq_one.mp (h3 i)) with hp_def
  have hpP : ∀ i, f (p i) = labP i := by
    intro i
    have hspec : Finset.univ.filter (fun z => f z = labP i) = {p i} :=
      Classical.choose_spec (Finset.card_eq_one.mp (h3 i))
    have hmem : p i ∈ Finset.univ.filter (fun z => f z = labP i) := by
      rw [hspec]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hp_strict : ∀ i j : Fin (blockCount m A), i < j → (p i).val < (p j).val := by
    intro i j hij
    exact h6 i j (p i) (p j) hij (hpP i) (hpP j)
  -- key counting: B-slots above `s` number at least the tail count of `A`
  have hB_above : tailCard m A s ≤
      (Finset.univ.filter (fun x => s.val ≤ x.val ∧ ∃ i, f x = labB i)).card := by
    classical
    by_cases htc : tailCard m A s = 0
    · omega
    -- block tops, and the least block whose top exceeds `s`
    have hmono := blockStart_strictMono (m := m) (A := A)
    set T := Finset.univ.filter (fun k : Fin (blockCount m A) =>
      s.val ≤ (blockStart m A k).val + omegaB m A k) with hTdef
    have hmono' := blockStart_strictMono (m := m) (A := A)
    have hTne : T.Nonempty := by
      have hpos : 0 < tailCard m A s := by omega
      unfold tailCard at hpos
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨k, hkge, hknext⟩ := exists_blockStart_le (m := m) (A := A) hj.2
      have hknext' : ∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
          (blockStart m A k').val > j.val := by
        intro k' hk'
        apply hknext k'
        have hlt : k < k' := by rw [Fin.lt_iff_val_lt_val]; omega
        exact hmono' hlt
      refine ⟨k, ?_⟩
      simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨e, heF, he_top, hemax⟩ := blk_top k
      have h3 : j.val ≤ e.val := hemax j (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hkge, hj.2, hknext'⟩)
      omega
    obtain ⟨i, hiT, himin⟩ := T.exists_min_image (fun k : Fin (blockCount m A) => k.val) hTne
    have hiT' : s.val ≤ (blockStart m A i).val + omegaB m A i := by
      simpa only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] using hiT
    -- tail count only involves blocks `≥ i`
    have htail_le : tailCard m A s ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val),
          omegaB m A k := by
      rw [tailCard_eq_sum]
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (blockCount m A) => i.val ≤ k.val)
        (fun k => ((Finset.univ.filter (fun j : Fin m =>
          (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
          (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
            (blockStart m A k').val > j.val))).filter
          (fun j => s.val ≤ j.val + 1)).card)
      rw [← hsplit]
      have hzero : (∑ k ∈ Finset.univ.filter
          (fun k : Fin (blockCount m A) => ¬ i.val ≤ k.val),
          ((Finset.univ.filter (fun j : Fin m =>
            (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
            (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
              (blockStart m A k').val > j.val))).filter
            (fun j => s.val ≤ j.val + 1)).card) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        push Not at hk
        -- block `k < i` does not meet T, so its top is `< s.val`
        have hkT : k ∉ T := by
          intro hkT
          have := himin k hkT
          omega
        have htop_le : (blockStart m A k).val + omegaB m A k < s.val := by
          by_contra hcon
          push Not at hcon
          apply hkT
          simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        obtain ⟨e, heF, he_top, hemax⟩ := blk_top k
        have hempty : (Finset.univ.filter (fun j : Fin m =>
            (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
            (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
              (blockStart m A k').val > j.val))).filter
            (fun j => s.val ≤ j.val + 1) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have h1 : j.val ≤ e.val := hemax j (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hj.1)
          omega
        rw [hempty]
        simp
      rw [hzero, add_zero]
      apply Finset.sum_le_sum
      intro k _
      exact Finset.card_filter_le _ _
    by_cases hpi : (p i).val ≤ s.val
    · -- capacity counting
      classical
      -- total `B`-slots split above/below `s`
      have hsplitB := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun x => ∃ i', f x = labB i'))
        (fun x => s.val ≤ x.val)
      have htot : (Finset.univ.filter (fun x => ∃ i', f x = labB i')).card =
          ∑ k : Fin (blockCount m A), omegaB m A k := card_Bslots h2
      -- slots occupied by `A_k`, `P_k` for `k ≤ i` are `≤ s` and disjoint from `B`-slots `≤ s`
      have hocc_le : ∀ k : Fin (blockCount m A), k.val ≤ i.val →
          (Finset.univ.filter (fun x => f x = labA k ∨ f x = labP k)).card =
            omegaA m A k + 1 := by
        intro k _
        have h1 : (Finset.univ.filter (fun x => f x = labA k)).card = omegaA m A k := h1 k
        have h2' : (Finset.univ.filter (fun x => f x = labP k)).card = 1 := h3 k
        have hempty : ∀ x, ¬ (f x = labA k ∧ f x = labP k) := by
          intro x hx
          have h3' := congrArg (fun l => l.map Prod.snd) (hx.1.symm.trans hx.2)
          simp [labA, labP] at h3'
        have hdisj : Disjoint (Finset.univ.filter (fun x => f x = labA k))
            (Finset.univ.filter (fun x => f x = labP k)) := by
          rw [Finset.disjoint_left]
          intro x hx hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2
          exact hempty x ⟨hx, hx2⟩
        have huni : Finset.univ.filter (fun x => f x = labA k ∨ f x = labP k) =
            (Finset.univ.filter (fun x => f x = labA k)) ∪
              (Finset.univ.filter (fun x => f x = labP k)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rw [huni, Finset.card_union_of_disjoint hdisj, h1, h2']
      -- occupied slots for `k ≤ i`
      set K := Finset.univ.filter (fun k : Fin (blockCount m A) => k.val ≤ i.val) with hKdef
      set O := Finset.biUnion K (fun k =>
        Finset.univ.filter (fun x => f x = labA k ∨ f x = labP k)) with hOdef
      have hdisjO : ((K : Finset (Fin (blockCount m A))) : Set (Fin (blockCount m A))).PairwiseDisjoint
          (fun k => Finset.univ.filter (fun x => f x = labA k ∨ f x = labP k)) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2
        apply hab
        have hfst : ∀ {u v : Fin (blockCount m A)} {c d : Fin 3},
            (some (u, c) : Lab (blockCount m A)) = some (v, d) → u = v := by
          intro u v c d h
          have h3 := congrArg (fun l => l.map Prod.fst) h
          simp only [Option.map_some, Prod.fst] at h3
          exact Option.some.inj h3
        rcases hx with hx | hx <;> rcases hx2 with hx2 | hx2 <;>
          simp only [labA, labP] at hx hx2
        · exact hfst (hx.symm.trans hx2)
        · exact hfst (hx.symm.trans hx2)
        · exact hfst (hx.symm.trans hx2)
        · exact hfst (hx.symm.trans hx2)
      have hOcard : O.card = ∑ k ∈ K, (omegaA m A k + 1) := by
        rw [hOdef, Finset.card_biUnion hdisjO]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k.val ≤ i.val := by
          simpa only [hKdef, Finset.mem_filter, Finset.mem_univ, true_and] using hk
        exact hocc_le k hk'
      -- occupied slots are `≤ s`
      have hOsub : O ⊆ Finset.univ.filter (fun x : Fin (m + 1) => x.val ≤ (p i).val) := by
        intro x hx
        simp only [hOdef, Finset.mem_biUnion, hKdef, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx
        obtain ⟨k, hk_i, hxk⟩ := hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hpk : (p k).val ≤ (p i).val := by
          by_cases hik : k = i
          · rw [hik]
          · have hlt : k < i := by
              rw [Fin.lt_iff_val_lt_val]
              omega
            have := hp_strict k i hlt
            omega
        rcases hxk with hxk | hxk
        · have := h4 k x hxk (p k) (hpP k)
          omega
        · have hpx : x = p k := by
            have hcard : (Finset.univ.filter (fun z => f z = labP k)).card = 1 := h3 k
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
            have hmem1 : x ∈ Finset.univ.filter (fun z => f z = labP k) := by
              rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hxk⟩
            have hmem2 : p k ∈ Finset.univ.filter (fun z => f z = labP k) := by
              rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hpP k⟩
            rw [ha] at hmem1 hmem2
            simp only [Finset.mem_singleton] at hmem1 hmem2
            rw [hmem1, hmem2]
          rw [hpx]
          omega
      -- `B`-slots below `s`
      set Blow := (Finset.univ.filter (fun x => ∃ i', f x = labB i')).filter
        (fun x => ¬ s.val ≤ x.val) with hBlowdef
      have hBsub : Blow ⊆ Finset.univ.filter (fun x : Fin (m + 1) => x.val < s.val) := by
        intro x hx
        simp only [hBlowdef, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        omega
      have hdisjOB : Disjoint O Blow := by
        rw [Finset.disjoint_left]
        intro x hxO hxB
        simp only [hOdef, Finset.mem_biUnion, hKdef, Finset.mem_filter,
          Finset.mem_univ, true_and] at hxO
        obtain ⟨k, -, hxk⟩ := hxO
        simp only [hBlowdef, Finset.mem_filter, Finset.mem_univ, true_and] at hxB
        obtain ⟨⟨j, hjB⟩, -⟩ := hxB
        rcases hxk with hxk | hxk
        · have h3' := congrArg (fun l => l.map Prod.snd) (hxk.symm.trans hjB)
          simp [labA, labB] at h3'
        · have h3' := congrArg (fun l => l.map Prod.snd) (hxk.symm.trans hjB)
          simp [labP, labB] at h3'
      have hcap : O.card + Blow.card ≤ s.val + 1 := by
        have hOsub' : O ⊆ Finset.univ.filter (fun x : Fin (m + 1) => x.val ≤ s.val) := by
          intro x hx
          have hx2 := hOsub hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2 ⊢
          omega
        have hBsub' : Blow ⊆ Finset.univ.filter (fun x : Fin (m + 1) => x.val ≤ s.val) := by
          intro x hx
          have hx2 := hBsub hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2 ⊢
          omega
        have h1 : O ∪ Blow ⊆ Finset.univ.filter (fun x : Fin (m + 1) => x.val ≤ s.val) :=
          Finset.union_subset hOsub' hBsub'
        have h2' := Finset.card_le_card h1
        rw [Finset.card_union_of_disjoint hdisjOB] at h2'
        have h3' : (Finset.univ.filter (fun x : Fin (m + 1) => x.val ≤ s.val)).card =
            s.val + 1 := by
          have h4' := interval_card (m := m + 1) (lo := 0) (hi := s.val) (Nat.zero_le _) s.isLt
          have h5' : Finset.univ.filter (fun x : Fin (m + 1) => x.val ≤ s.val) =
              Finset.univ.filter (fun x : Fin (m + 1) => 0 ≤ x.val ∧ x.val ≤ s.val) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [h5', h4']
          simp
        rw [h3'] at h2'
        exact h2'
      -- `∑_{k ≤ i} (a_k + 1) = s_i + i + 1 - ∑_{k < i} b_k`
      have hsumA : (∑ k ∈ K, (omegaA m A k + 1)) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < i.val),
            omegaB m A k) =
          (blockStart m A i).val + 1 := by
        have h1 := sum_omegaAB (m := m) (A := A) i.val i.isLt
        have hEta : (⟨i.val, i.isLt⟩ : Fin (blockCount m A)) = i := Fin.eta i i.isLt
        rw [hEta] at h1
        have hcardlt : (Finset.univ.filter
            (fun k : Fin (blockCount m A) => k.val < i.val)).card = i.val := by
          have hIio : Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < i.val) =
              Finset.Iio i := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
            exact Fin.lt_iff_val_lt_val.symm
          rw [hIio, Fin.card_Iio]
        have h2'' : (∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < i.val),
            (omegaA m A k + omegaB m A k + 1)) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < i.val),
              omegaA m A k) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < i.val),
              omegaB m A k) +
            i.val := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_const, hcardlt]
          simp
        have hKlt : K = insert i (Finset.univ.filter
            (fun k : Fin (blockCount m A) => k.val < i.val)) := by
          ext k
          simp only [hKdef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hk
            by_cases hki : k = i
            · exact Or.inl hki
            · refine Or.inr ?_
              have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
              omega
          · rintro (rfl | hk)
            · exact le_refl _
            · omega
        have hnotmem : i ∉ Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < i.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hKlt, Finset.sum_insert hnotmem]
        have hsumlt : (∑ k ∈ Finset.univ.filter
            (fun k : Fin (blockCount m A) => k.val < i.val), (omegaA m A k + 1)) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < i.val),
              omegaB m A k) =
            (blockStart m A i).val - omegaA m A i := by
          have h3'' : (∑ k ∈ Finset.univ.filter
              (fun k : Fin (blockCount m A) => k.val < i.val), (omegaA m A k + 1)) =
              (∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < i.val),
                omegaA m A k) + i.val := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_const, hcardlt]
            simp
          rw [h3'']
          have h4'' : (∑ k ∈ Finset.univ.filter
              (fun k : Fin (blockCount m A) => k.val < i.val), omegaB m A k) =
              (∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < i.val),
                omegaB m A k) := rfl
          omega
        have hle3' : omegaA m A i + 1 ≤ (blockStart m A i).val + 1 := by
          unfold omegaA stdP
          by_cases hi0 : i.val = 0
          · rw [dif_pos hi0]
            simp only [Fin.val_mk]
            omega
          · rw [dif_neg hi0]
            simp only [Fin.val_mk]
            have hpf : (stdP m A i).val = (blockStart m A i).val := rfl
            obtain ⟨e, heF, he_top, -⟩ := blk_top (prevFin i)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
            have h1 : e.val < (blockStart m A i).val :=
              heF.2.2 i (by
                show i.val = (prevFin i).val + 1
                rw [prevFin]
                simp only [Fin.val_mk]
                have := i.isLt
                omega)
            have h2 : (blockStart m A i).val ≠ e.val + 1 := by
              intro hcon
              have hmem := blockStart_mem i
              rw [mem_blockStarts_iff] at hmem
              exact hmem.2 e hcon.symm heF.2.1
            omega
        omega
      -- refined tail bound in the `p_i ≤ s` case
      obtain ⟨e_i, heF_i, he_top_i, hemax_i⟩ := blk_top i
      have htail2 : tailCard m A s + (s.val - 1 - (blockStart m A i).val) ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val),
            omegaB m A k := by
        rw [tailCard_eq_sum]
        have hsplit2 := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin (blockCount m A) => i.val ≤ k.val)
          (fun k => ((Finset.univ.filter (fun j : Fin m =>
            (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
            (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
              (blockStart m A k').val > j.val))).filter
            (fun j => s.val ≤ j.val + 1)).card)
        rw [← hsplit2]
        have hzero2 : (∑ k ∈ Finset.univ.filter
            (fun k : Fin (blockCount m A) => ¬ i.val ≤ k.val),
            ((Finset.univ.filter (fun j : Fin m =>
              (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
              (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
                (blockStart m A k').val > j.val))).filter
              (fun j => s.val ≤ j.val + 1)).card) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          push Not at hk
          have hkT : k ∉ T := by
            intro hkT
            have := himin k hkT
            omega
          have htop_le : (blockStart m A k).val + omegaB m A k < s.val := by
            by_contra hcon
            push Not at hcon
            apply hkT
            simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          obtain ⟨e, heF, he_top, hemax⟩ := blk_top k
          have hempty : (Finset.univ.filter (fun j : Fin m =>
              (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
              (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
                (blockStart m A k').val > j.val))).filter
              (fun j => s.val ≤ j.val + 1) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have h1 : j.val ≤ e.val := hemax j (by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hj.1)
            omega
          rw [hempty]
          simp
        rw [hzero2, add_zero]
        -- split off block `i`
        have hsplit_i : Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val) =
            insert i (Finset.univ.filter (fun k : Fin (blockCount m A) => i.val < k.val)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hk
            by_cases hki : k = i
            · exact Or.inl hki
            · exact Or.inr (by omega)
          · rintro (rfl | hk)
            · exact le_refl _
            · omega
        have hnotmem_i : i ∉ Finset.univ.filter
            (fun k : Fin (blockCount m A) => i.val < k.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hsplit_i, Finset.sum_insert hnotmem_i, Finset.sum_insert hnotmem_i]
        have hterm_i : ((Finset.univ.filter (fun j : Fin m =>
            (blockStart m A i).val ≤ j.val ∧ j ∈ A ∧
            (∀ k' : Fin (blockCount m A), k'.val = i.val + 1 →
              (blockStart m A k').val > j.val))).filter
            (fun j => s.val ≤ j.val + 1)).card + (s.val - 1 - (blockStart m A i).val) ≤
            omegaB m A i := by
          rw [omegaB_filter_eq i]
          have h1 : ((Finset.univ.filter (fun j : Fin m =>
              (blockStart m A i).val ≤ j.val ∧
              j.val ≤ (blockStart m A i).val + omegaB m A i - 1)).filter
              (fun j => s.val ≤ j.val + 1)).card =
              ((Finset.univ.filter (fun j : Fin m =>
                max (s.val - 1) (blockStart m A i).val ≤ j.val ∧
                j.val ≤ (blockStart m A i).val + omegaB m A i - 1))).card := by
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have hb1 : 1 ≤ omegaB m A i := by
            obtain ⟨e, heF, he_top, -⟩ := blk_top i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
            omega
          have h4 : max (s.val - 1) (blockStart m A i).val ≤
              (blockStart m A i).val + omegaB m A i - 1 :=
            max_le (by omega) (by omega)
          rw [h1, interval_card h4 (by
            have h3 : (blockStart m A i).val + omegaB m A i - 1 < m := by
              obtain ⟨e, heF, he_top, -⟩ := blk_top i
              have := e.isLt
              omega
            exact h3)]
          by_cases hcase : s.val - 1 ≤ (blockStart m A i).val
          · have hmax : max (s.val - 1) (blockStart m A i).val = (blockStart m A i).val :=
              max_eq_right hcase
            rw [hmax]
            omega
          · have hmax : max (s.val - 1) (blockStart m A i).val = s.val - 1 :=
              max_eq_left (by omega)
            rw [hmax]
            omega
        have hterm_gt : ∀ k ∈ Finset.univ.filter
            (fun k : Fin (blockCount m A) => i.val < k.val),
            ((Finset.univ.filter (fun j : Fin m =>
              (blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
              (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
                (blockStart m A k').val > j.val))).filter
              (fun j => s.val ≤ j.val + 1)).card ≤ omegaB m A k := fun k _ =>
          Finset.card_filter_le _ _
        have := Finset.sum_le_sum hterm_gt
        omega
      -- arithmetic closure of the capacity case
      have hsplit_filter : (Finset.univ.filter
          (fun x => s.val ≤ x.val ∧ ∃ i', f x = labB i')).card =
          ((Finset.univ.filter (fun x => ∃ i', f x = labB i')).filter
            (fun x => s.val ≤ x.val)).card := by
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have htot_split : (∑ k : Fin (blockCount m A), omegaB m A k) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < i.val),
            omegaB m A k) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val),
            omegaB m A k) := by
        have h := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin (blockCount m A) => i.val ≤ k.val) (fun k => omegaB m A k)
        have hnot : Finset.univ.filter (fun k : Fin (blockCount m A) => ¬ i.val ≤ k.val) =
            Finset.univ.filter (fun k : Fin (blockCount m A) => k.val < i.val) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact not_le
        rw [hnot] at h
        omega
      -- if the `P_i` slot equals `s`, all later `B` slots are at least `s`;
      -- otherwise capacity counting on `[0, s)` closes the bound
      by_cases hpe : (p i).val = s.val
      · have hBge : ∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val),
              omegaB m A k ≤
            (Finset.univ.filter (fun x => s.val ≤ x.val ∧ ∃ i', f x = labB i')).card := by
          have hsub : Finset.biUnion (Finset.univ.filter
              (fun k : Fin (blockCount m A) => i.val ≤ k.val))
              (fun k => Finset.univ.filter (fun x => f x = labB k)) ⊆
              Finset.univ.filter (fun x => s.val ≤ x.val ∧ ∃ i', f x = labB i') := by
            intro x hx
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            obtain ⟨k, hk_i, hxk⟩ := hx
            refine ⟨?_, k, hxk⟩
            have hpos : (p k).val < x.val := (h5 k x (p k) hxk (hpP k)).1
            have hpk : (p i).val ≤ (p k).val := by
              by_cases hik : i = k
              · rw [hik]
              · have hlt : i < k := by
                  rw [Fin.lt_iff_val_lt_val]
                  omega
                have := hp_strict i k hlt
                omega
            omega
          have hdisj : ((Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val) :
              Finset (Fin (blockCount m A))) : Set (Fin (blockCount m A))).PairwiseDisjoint
              (fun k => Finset.univ.filter (fun x => f x = labB k)) := by
            intro a _ b _ hab
            rw [Function.onFun, Finset.disjoint_left]
            intro x hx hx2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2
            apply hab
            have h3 : (labB a).map Prod.fst = (labB b).map Prod.fst :=
              congrArg (fun l => l.map Prod.fst) (hx.symm.trans hx2)
            simp only [labB, Option.map_some] at h3
            exact Option.some.inj h3
          calc ∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val),
                  omegaB m A k
              = ∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val),
                  (Finset.univ.filter (fun x => f x = labB k)).card := by
                apply Finset.sum_congr rfl
                intro k _
                exact (h2 k).symm
            _ = (Finset.biUnion (Finset.univ.filter
                  (fun k : Fin (blockCount m A) => i.val ≤ k.val))
                  (fun k => Finset.univ.filter (fun x => f x = labB k))).card :=
                (Finset.card_biUnion hdisj).symm
            _ ≤ (Finset.univ.filter (fun x => s.val ≤ x.val ∧ ∃ i', f x = labB i')).card :=
                Finset.card_le_card hsub
        have htailY : tailCard m A s ≤
            ∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val),
              omegaB m A k := htail_le
        omega
      · have hpi_lt : (p i).val < s.val := by omega
        have hspos : 1 ≤ s.val := by omega
        have hcap_lt : O.card + Blow.card ≤ s.val := by
          have hOsub_lt : O ⊆ Finset.univ.filter (fun x : Fin (m + 1) => x.val < s.val) := by
            intro x hx
            have hx2 := hOsub hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2 ⊢
            omega
          have h1 : O ∪ Blow ⊆ Finset.univ.filter (fun x : Fin (m + 1) => x.val ≤ s.val - 1) :=
            Finset.union_subset
              (fun x hx => by
                have hx2 := hOsub_lt hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2 ⊢
                omega)
              (fun x hx => by
                have hx2 := hBsub hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2 ⊢
                omega)
          have h2' := Finset.card_le_card h1
          rw [Finset.card_union_of_disjoint hdisjOB] at h2'
          have h3' : (Finset.univ.filter (fun x : Fin (m + 1) => x.val ≤ s.val - 1)).card =
              s.val := by
            have h5' : Finset.univ.filter (fun x : Fin (m + 1) => x.val ≤ s.val - 1) =
                Finset.univ.filter (fun x : Fin (m + 1) =>
                  0 ≤ x.val ∧ x.val ≤ s.val - 1) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            rw [h5', interval_card (by omega) (by have := s.isLt; omega)]
            omega
          omega
        omega
    · -- every `B_k` slot with `k ≥ i` lies above `s`
      push Not at hpi
      have hBge : ∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val),
            omegaB m A k ≤
          (Finset.univ.filter (fun x => s.val ≤ x.val ∧ ∃ i', f x = labB i')).card := by
        have hsub : Finset.biUnion (Finset.univ.filter
            (fun k : Fin (blockCount m A) => i.val ≤ k.val))
            (fun k => Finset.univ.filter (fun x => f x = labB k)) ⊆
            Finset.univ.filter (fun x => s.val ≤ x.val ∧ ∃ i', f x = labB i') := by
          intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨k, hk_i, hxk⟩ := hx
          refine ⟨?_, k, hxk⟩
          have hpos : (p k).val < x.val := (h5 k x (p k) hxk (hpP k)).1
          have hpk : (p i).val ≤ (p k).val := by
            by_cases hik : i = k
            · rw [hik]
            · have hlt : i < k := by
                rw [Fin.lt_iff_val_lt_val]
                omega
              have := hp_strict i k hlt
              omega
          omega
        have hdisj : ((Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val) :
            Finset (Fin (blockCount m A))) : Set (Fin (blockCount m A))).PairwiseDisjoint
            (fun k => Finset.univ.filter (fun x => f x = labB k)) := by
          intro a _ b _ hab
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2
          apply hab
          have h3 : (labB a).map Prod.fst = (labB b).map Prod.fst :=
            congrArg (fun l => l.map Prod.fst) (hx.symm.trans hx2)
          simp only [labB, Option.map_some] at h3
          exact Option.some.inj h3
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val),
                omegaB m A k
            = ∑ k ∈ Finset.univ.filter (fun k : Fin (blockCount m A) => i.val ≤ k.val),
                (Finset.univ.filter (fun x => f x = labB k)).card := by
              apply Finset.sum_congr rfl
              intro k _
              exact (h2 k).symm
          _ = (Finset.biUnion (Finset.univ.filter
                (fun k : Fin (blockCount m A) => i.val ≤ k.val))
                (fun k => Finset.univ.filter (fun x => f x = labB k))).card :=
              (Finset.card_biUnion hdisj).symm
          _ ≤ (Finset.univ.filter (fun x => s.val ≤ x.val ∧ ∃ i', f x = labB i')).card :=
              Finset.card_le_card hsub
      exact le_trans htail_le hBge
  exact le_trans hB_above (Bslots_le_tail hf' s)

/-- Descent to a block start: from any element of `A`, descending through
predecessors stays in `A` until reaching a block start. -/
theorem exists_blockStart_le_of_mem {m : ℕ} {A : Finset (Fin m)} {c : Fin m}
    (hc : c ∈ A) :
    ∃ t ∈ blockStarts m A, t.val ≤ c.val := by
  have hdesc : ∀ n : ℕ, ∀ x : Fin m, x.val = n → x ∈ A →
      ∃ t ∈ blockStarts m A, t.val ≤ x.val := by
    intro n
    induction n with
    | zero =>
      intro x hx hxA
      refine ⟨x, ?_, le_refl _⟩
      rw [mem_blockStarts_iff]
      exact ⟨hxA, fun i hi => by have := i.isLt; omega⟩
    | succ n ih =>
      intro x hx hxA
      by_cases hpre : ∃ i : Fin m, i.val + 1 = x.val ∧ i ∈ A
      · obtain ⟨i, hi1, hiA⟩ := hpre
        have hiv : i.val = n := by omega
        obtain ⟨t, ht, htv⟩ := ih i hiv hiA
        exact ⟨t, ht, by omega⟩
      · refine ⟨x, ?_, le_refl _⟩
        rw [mem_blockStarts_iff]
        exact ⟨hxA, fun i hi hiA => hpre ⟨i, hi, hiA⟩⟩
  exact hdesc c.val c rfl hc

/-- The gap before block `i` starts at this slot value. -/
noncomputable def gapStart (m : ℕ) (A : Finset (Fin m)) (i : Fin (blockCount m A)) : ℕ :=
  if h : i.val = 0 then 0
  else (blockStart m A (prevFin i)).val +
    omegaB m A (prevFin i)

/-- The standard configuration for `A`: `P_i` at `stdP i`, `B_i` on block `i`,
`A_i` on the gap before block `i`, free elsewhere. -/
noncomputable def stdCfg (m : ℕ) (A : Finset (Fin m)) :
    Fin (m + 1) → Lab (blockCount m A) := fun x =>
  if hP : ∃ i, x = stdP m A i then
    labP (Classical.choose hP)
  else if hB : ∃ i, ∃ j ∈ Finset.univ.filter (fun j : Fin m =>
      ((blockStart m A i).val ≤ j.val ∧ j ∈ A ∧
      (∀ k' : Fin (blockCount m A), k'.val = i.val + 1 →
        (blockStart m A k').val > j.val))), j.val + 1 = x.val then
    labB (Classical.choose hB)
  else if hA : ∃ i, gapStart m A i ≤ x.val ∧ x.val < (stdP m A i).val ∧
      (i.val = 0 ∨ gapStart m A i < x.val) then
    labA (Classical.choose hA)
  else
    none

/-- Block filters are disjoint: an element determines its block. -/
theorem blk_unique {m : ℕ} {A : Finset (Fin m)} {a b : Fin (blockCount m A)}
    {j : Fin m}
    (ha : j ∈ Finset.univ.filter (fun j : Fin m =>
      ((blockStart m A a).val ≤ j.val ∧ j ∈ A ∧
      (∀ k' : Fin (blockCount m A), k'.val = a.val + 1 →
        (blockStart m A k').val > j.val))))
    (hb : j ∈ Finset.univ.filter (fun j : Fin m =>
      ((blockStart m A b).val ≤ j.val ∧ j ∈ A ∧
      (∀ k' : Fin (blockCount m A), k'.val = b.val + 1 →
        (blockStart m A k').val > j.val)))) :
    a = b := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨hgea, -, hanext⟩ := ha
  obtain ⟨hgeb, -, hbnext⟩ := hb
  have hmono := blockStart_strictMono (m := m) (A := A)
  by_contra hne
  rcases lt_trichotomy a.val b.val with h | h | h
  · have hlt : a < b := by rw [Fin.lt_iff_val_lt_val]; exact h
    have h1 : (blockStart m A b).val ≤ j.val := hgeb
    have h2' : (blockStart m A a).val < (blockStart m A b).val := hmono hlt
    have h3 : b.val = a.val + 1 ∨ a.val + 1 < b.val := by omega
    rcases h3 with h3 | h3
    · have := hanext b h3
      omega
    · obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = a.val + 1 :=
        ⟨⟨a.val + 1, by omega⟩, rfl⟩
      have hak : a < k' := by rw [Fin.lt_iff_val_lt_val]; omega
      have hkb : k' < b := by rw [Fin.lt_iff_val_lt_val]; omega
      have h4 := hanext k' hk'
      have h5 := hmono hak
      have h6 := hmono hkb
      omega
  · exact hne (Fin.ext h)
  · have hlt : b < a := by rw [Fin.lt_iff_val_lt_val]; exact h
    have h1 : (blockStart m A a).val ≤ j.val := hgea
    have h2' : (blockStart m A b).val < (blockStart m A a).val := hmono hlt
    have h3 : a.val = b.val + 1 ∨ b.val + 1 < a.val := by omega
    rcases h3 with h3 | h3
    · have := hbnext a h3
      omega
    · obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = b.val + 1 :=
        ⟨⟨b.val + 1, by omega⟩, rfl⟩
      have hbk : b < k' := by rw [Fin.lt_iff_val_lt_val]; omega
      have hka : k' < a := by rw [Fin.lt_iff_val_lt_val]; omega
      have h4 := hbnext k' hk'
      have h5 := hmono hbk
      have h6 := hmono hka
      omega

/-- The standard configuration is a configuration for `ω(A)` on
`extPermOf A`. -/
theorem stdCfg_isCfg {m : ℕ} {A : Finset (Fin m)} :
    IsCfg (blockCount m A) (omegaA m A) (omegaB m A) (extPermOf m A) (stdCfg m A) := by
  classical
  have hmono := blockStart_strictMono (m := m) (A := A)
  -- a block slot `j + 1` is never a `stdP` slot with smaller index, and
  -- `stdP` slots are pairwise distinct
  have hstdP_inj : ∀ i j : Fin (blockCount m A), stdP m A i = stdP m A j → i = j := by
    intro i j hij
    apply Fin.ext
    have := congrArg Fin.val hij
    simp only [stdP] at this
    by_contra hcon
    rcases lt_trichotomy i.val j.val with h | h | h
    · have hlt : i < j := by rw [Fin.lt_iff_val_lt_val]; exact h
      have := hmono hlt
      omega
    · exact hcon h
    · have hlt : j < i := by rw [Fin.lt_iff_val_lt_val]; exact h
      have := hmono hlt
      omega
  -- characterizations of the three label classes
  have hP : ∀ (x : Fin (m + 1)) (i : Fin (blockCount m A)),
      stdCfg m A x = labP i ↔ x = stdP m A i := by
    intro x i
    unfold stdCfg
    by_cases hPx : ∃ k, x = stdP m A k
    · rw [dif_pos hPx]
      constructor
      · intro h
        have h2 : (Classical.choose hPx) = i := by
          have h3 := congrArg (fun l => l.map Prod.fst) h
          simp only [labP, Option.map_some, Prod.fst] at h3
          exact Option.some.inj h3
        rw [← h2]
        exact Classical.choose_spec hPx
      · intro hx
        have hspec : x = stdP m A (Classical.choose hPx) := Classical.choose_spec hPx
        have h2 : Classical.choose hPx = i :=
          hstdP_inj _ i (hspec.symm.trans hx)
        rw [h2]
    · rw [dif_neg hPx]
      constructor
      · intro h
        by_cases hBx : ∃ k, ∃ j ∈ Finset.univ.filter (fun j : Fin m =>
            ((blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
            (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
              (blockStart m A k').val > j.val))), j.val + 1 = x.val
        · rw [dif_pos hBx] at h
          have h3 := congrArg (fun l => l.map Prod.snd) h
          simp [labB, labP] at h3
        · rw [dif_neg hBx] at h
          by_cases hAx : ∃ k, gapStart m A k ≤ x.val ∧ x.val < (stdP m A k).val ∧
              (k.val = 0 ∨ gapStart m A k < x.val)
          · rw [dif_pos hAx] at h
            have h3 := congrArg (fun l => l.map Prod.snd) h
            simp [labA, labP] at h3
          · rw [dif_neg hAx] at h
            exact absurd h (by simp [labP])
      · intro hx
        exact absurd ⟨i, hx⟩ hPx
  have hB : ∀ (x : Fin (m + 1)) (i : Fin (blockCount m A)),
      stdCfg m A x = labB i ↔
        (∃ j ∈ Finset.univ.filter (fun j : Fin m =>
          ((blockStart m A i).val ≤ j.val ∧ j ∈ A ∧
          (∀ k' : Fin (blockCount m A), k'.val = i.val + 1 →
            (blockStart m A k').val > j.val))), j.val + 1 = x.val) ∧
        (∀ k, x ≠ stdP m A k) := by
    intro x i
    unfold stdCfg
    by_cases hPx : ∃ k, x = stdP m A k
    · rw [dif_pos hPx]
      constructor
      · intro h
        have h3 := congrArg (fun l => l.map Prod.snd) h
        simp [labP, labB] at h3
      · rintro ⟨-, hne⟩
        obtain ⟨k, hk⟩ := hPx
        exact absurd hk (hne k)
    · rw [dif_neg hPx]
      by_cases hBx : ∃ k, ∃ j ∈ Finset.univ.filter (fun j : Fin m =>
          ((blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
          (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
            (blockStart m A k').val > j.val))), j.val + 1 = x.val
      · rw [dif_pos hBx]
        constructor
        · intro h
          have h2 : Classical.choose hBx = i := by
            have h3 := congrArg (fun l => l.map Prod.fst) h
            simp only [labB, Option.map_some, Prod.fst] at h3
            exact Option.some.inj h3
          refine ⟨?_, fun k hk => hPx ⟨k, hk⟩⟩
          have hspec := Classical.choose_spec hBx
          obtain ⟨j, hjF, hjx⟩ := hspec
          exact ⟨j, by rwa [h2] at hjF, hjx⟩
        · rintro ⟨⟨j, hjF, hjx⟩, -⟩
          have hspec := Classical.choose_spec hBx
          obtain ⟨j', hj'F, hj'x⟩ := hspec
          have h2 : Classical.choose hBx = i := by
            have hj'val : j'.val = j.val := by omega
            have hj'eq : j' = j := Fin.ext hj'val
            rw [hj'eq] at hj'F
            exact blk_unique hj'F hjF
          rw [h2]
      · rw [dif_neg hBx]
        constructor
        · intro h
          by_cases hAx : ∃ k, gapStart m A k ≤ x.val ∧ x.val < (stdP m A k).val ∧
              (k.val = 0 ∨ gapStart m A k < x.val)
          · rw [dif_pos hAx] at h
            have h3 := congrArg (fun l => l.map Prod.snd) h
            simp [labA, labB] at h3
          · rw [dif_neg hAx] at h
            exact absurd h (by simp [labB])
        · rintro ⟨⟨j, hjF, hjx⟩, -⟩
          exact absurd ⟨i, j, hjF, hjx⟩ hBx
  -- gap slots of distinct blocks are disjoint, with the stated endpoints
  have hgap_disj : ∀ {a b : Fin (blockCount m A)} {x : Fin (m + 1)},
      gapStart m A a ≤ x.val → x.val < (stdP m A a).val →
      (a.val = 0 ∨ gapStart m A a < x.val) →
      gapStart m A b ≤ x.val → x.val < (stdP m A b).val →
      (b.val = 0 ∨ gapStart m A b < x.val) → a = b := by
    intro a b x ha1 ha2 ha3 hb1 hb2 hb3
    by_contra hne
    rcases lt_trichotomy a.val b.val with h | h | h
    · have hlt : a < b := by rw [Fin.lt_iff_val_lt_val]; exact h
      have hbv : b.val ≠ 0 := by omega
      have hprevge : a.val ≤ (prevFin b).val := by
        rw [prevFin]; simp only [Fin.val_mk]; omega
      have hmono1 : (blockStart m A a).val ≤ (blockStart m A (prevFin b)).val := by
        by_cases heq : a = prevFin b
        · rw [heq]
        · have hlt2 : a < prevFin b := by
            rw [Fin.lt_iff_val_lt_val]
            have hne2 : a.val ≠ (prevFin b).val := fun hv => heq (Fin.ext hv)
            omega
          exact le_of_lt (hmono hlt2)
      have hgap_b : gapStart m A b =
          (blockStart m A (prevFin b)).val + omegaB m A (prevFin b) := by
        unfold gapStart
        rw [dif_neg hbv]
      obtain ⟨e, heF, he_top, -⟩ := blk_top (prevFin b)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
      have hstd_a : (stdP m A a).val = (blockStart m A a).val := rfl
      omega
    · exact hne (Fin.ext h)
    · have hlt : b < a := by rw [Fin.lt_iff_val_lt_val]; exact h
      have hav : a.val ≠ 0 := by omega
      have hprevge : b.val ≤ (prevFin a).val := by
        rw [prevFin]; simp only [Fin.val_mk]; omega
      have hmono1 : (blockStart m A b).val ≤ (blockStart m A (prevFin a)).val := by
        by_cases heq : b = prevFin a
        · rw [heq]
        · have hlt2 : b < prevFin a := by
            rw [Fin.lt_iff_val_lt_val]
            have hne2 : b.val ≠ (prevFin a).val := fun hv => heq (Fin.ext hv)
            omega
          exact le_of_lt (hmono hlt2)
      have hgap_a : gapStart m A a =
          (blockStart m A (prevFin a)).val + omegaB m A (prevFin a) := by
        unfold gapStart
        rw [dif_neg hav]
      obtain ⟨e, heF, he_top, -⟩ := blk_top (prevFin a)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
      have hstd_b : (stdP m A b).val = (blockStart m A b).val := rfl
      omega
  have hA : ∀ (x : Fin (m + 1)) (i : Fin (blockCount m A)),
      stdCfg m A x = labA i ↔
        (gapStart m A i ≤ x.val ∧ x.val < (stdP m A i).val ∧
          (i.val = 0 ∨ gapStart m A i < x.val)) ∧
        (∀ k, x ≠ stdP m A k) ∧
        ¬ ∃ k, ∃ j ∈ Finset.univ.filter (fun j : Fin m =>
          ((blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
          (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
            (blockStart m A k').val > j.val))), j.val + 1 = x.val := by
    intro x i
    unfold stdCfg
    by_cases hPx : ∃ k, x = stdP m A k
    · rw [dif_pos hPx]
      constructor
      · intro h
        have h3 := congrArg (fun l => l.map Prod.snd) h
        simp [labP, labA] at h3
      · rintro ⟨-, hne, -⟩
        obtain ⟨k, hk⟩ := hPx
        exact absurd hk (hne k)
    · rw [dif_neg hPx]
      by_cases hBx : ∃ k, ∃ j ∈ Finset.univ.filter (fun j : Fin m =>
          ((blockStart m A k).val ≤ j.val ∧ j ∈ A ∧
          (∀ k' : Fin (blockCount m A), k'.val = k.val + 1 →
            (blockStart m A k').val > j.val))), j.val + 1 = x.val
      · rw [dif_pos hBx]
        constructor
        · intro h
          have h3 := congrArg (fun l => l.map Prod.snd) h
          simp [labB, labA] at h3
        · rintro ⟨-, -, hnot⟩
          exact absurd hBx hnot
      · rw [dif_neg hBx]
        by_cases hAx : ∃ k, gapStart m A k ≤ x.val ∧ x.val < (stdP m A k).val ∧
            (k.val = 0 ∨ gapStart m A k < x.val)
        · rw [dif_pos hAx]
          constructor
          · intro h
            have h2 : Classical.choose hAx = i := by
              have h3 := congrArg (fun l => l.map Prod.fst) h
              simp only [labA, Option.map_some, Prod.fst] at h3
              exact Option.some.inj h3
            have hspec := Classical.choose_spec hAx
            obtain ⟨h1', h2', h3'⟩ := hspec
            rw [h2] at h1' h2' h3'
            exact ⟨⟨h1', h2', h3'⟩, fun k hk => hPx ⟨k, hk⟩, hBx⟩
          · rintro ⟨⟨h1i, h2i, h3i⟩, -, -⟩
            have hspec := Classical.choose_spec hAx
            obtain ⟨h1', h2', h3'⟩ := hspec
            have h2 : Classical.choose hAx = i :=
              hgap_disj h1' h2' h3' h1i h2i h3i
            rw [h2]
        · rw [dif_neg hAx]
          constructor
          · intro h
            exact absurd h (by simp [labA])
          · rintro ⟨⟨h1i, h2i, h3i⟩, -, -⟩
            exact absurd ⟨i, h1i, h2i, h3i⟩ hAx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) A-slab counts: gap slots form an interval of length `omegaA i`
    intro i
    have hSet : Finset.univ.filter (fun x => stdCfg m A x = labA i) =
        Finset.univ.filter (fun x : Fin (m + 1) =>
          (if i.val = 0 then 0 else gapStart m A i + 1) ≤ x.val ∧
            x.val < (stdP m A i).val) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hA x i]
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0]
        constructor
        · rintro ⟨⟨h1', h2', -⟩, -, -⟩
          refine ⟨by omega, by omega⟩
        · rintro ⟨h1', h2'⟩
          have hg0 : gapStart m A i = 0 := by
            unfold gapStart
            rw [dif_pos hi0]
          refine ⟨⟨by omega, by omega, Or.inl hi0⟩, ?_, ?_⟩
          · intro k hk
            have hkv : x.val = (stdP m A k).val := by rw [hk]
            have hstd_k : (stdP m A k).val = (blockStart m A k).val := rfl
            have hstd : (stdP m A i).val = (blockStart m A i).val := rfl
            rcases lt_trichotomy k.val i.val with h | h | h
            · have hlt : k < i := by rw [Fin.lt_iff_val_lt_val]; exact h
              have := hmono hlt
              omega
            · have : k = i := Fin.ext h
              subst this
              omega
            · have hlt : i < k := by rw [Fin.lt_iff_val_lt_val]; exact h
              have := hmono hlt
              omega
          · rintro ⟨k, j, hjF, hjx⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjF
            obtain ⟨hge, hjA, hnext⟩ := hjF
            have hstd_k : (stdP m A k).val = (blockStart m A k).val := rfl
            have hstd : (stdP m A i).val = (blockStart m A i).val := rfl
            rcases lt_trichotomy k.val i.val with h | h | h
            · have hlt : k < i := by rw [Fin.lt_iff_val_lt_val]; exact h
              have := hmono hlt
              omega
            · have hki : k = i := Fin.ext h
              rw [hki] at hge
              omega
            · have hlt : i < k := by rw [Fin.lt_iff_val_lt_val]; exact h
              have := hmono hlt
              omega
      · rw [if_neg hi0]
        have hgap_i : gapStart m A i =
            (blockStart m A (prevFin i)).val + omegaB m A (prevFin i) := by
          unfold gapStart
          rw [dif_neg hi0]
        constructor
        · rintro ⟨⟨h1', h2', h3'⟩, -, -⟩
          rcases h3' with h3' | h3'
          · exact absurd h3' hi0
          · exact ⟨by omega, by omega⟩
        · rintro ⟨h1', h2'⟩
          refine ⟨⟨by omega, by omega, Or.inr (by omega)⟩, ?_, ?_⟩
          · intro k hk
            have hkv : x.val = (stdP m A k).val := by rw [hk]
            have hstd_k : (stdP m A k).val = (blockStart m A k).val := rfl
            have hstd : (stdP m A i).val = (blockStart m A i).val := rfl
            rcases lt_trichotomy k.val i.val with h | h | h
            · have hlt : k < i := by rw [Fin.lt_iff_val_lt_val]; exact h
              have htopk_le : (blockStart m A k).val + omegaB m A k ≤ gapStart m A i := by
                by_cases hkprev : k = prevFin i
                · rw [hkprev, hgap_i]
                · have hklt : k < prevFin i := by
                    rw [Fin.lt_iff_val_lt_val]
                    have h1 : k.val ≤ (prevFin i).val := by
                      rw [prevFin]; simp only [Fin.val_mk]; omega
                    have h2 : k.val ≠ (prevFin i).val := fun hv => hkprev (Fin.ext hv)
                    omega
                  obtain ⟨e, heF, he_top, -⟩ := blk_top k
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
                  obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = k.val + 1 :=
                    ⟨⟨k.val + 1, by omega⟩, rfl⟩
                  have h1 : e.val < (blockStart m A k').val := heF.2.2 k' hk'
                  have h2 : (blockStart m A k').val ≠ e.val + 1 := by
                    intro hcon
                    have hmem := blockStart_mem k'
                    rw [mem_blockStarts_iff] at hmem
                    exact hmem.2 e hcon.symm heF.2.1
                  have hkltv : k.val < (prevFin i).val := hklt
                  have h3 : k' ≤ prevFin i := by
                    rw [Fin.le_iff_val_le_val, hk']
                    omega
                  have h4 : (blockStart m A k').val ≤ (blockStart m A (prevFin i)).val := by
                    by_cases heq : k' = prevFin i
                    · rw [heq]
                    · exact le_of_lt (hmono (by
                        have hne : k'.val ≠ (prevFin i).val := fun hv => heq (Fin.ext hv)
                        rw [Fin.lt_iff_val_lt_val]; omega))
                  omega
              have hb1k : 1 ≤ omegaB m A k := by
                obtain ⟨e, heF, he_top, -⟩ := blk_top k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
                omega
              have := hmono hlt
              omega
            · have hki : k = i := Fin.ext h
              subst hki
              omega
            · have hlt : i < k := by rw [Fin.lt_iff_val_lt_val]; exact h
              have := hmono hlt
              omega
          · rintro ⟨k, j, hjF, hjx⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjF
            obtain ⟨hge, hjA, hnext⟩ := hjF
            have hstd_k : (stdP m A k).val = (blockStart m A k).val := rfl
            have hstd : (stdP m A i).val = (blockStart m A i).val := rfl
            rcases lt_trichotomy k.val i.val with h | h | h
            · have hlt : k < i := by rw [Fin.lt_iff_val_lt_val]; exact h
              have htopk_le : (blockStart m A k).val + omegaB m A k ≤ gapStart m A i := by
                by_cases hkprev : k = prevFin i
                · rw [hkprev, hgap_i]
                · have hklt : k < prevFin i := by
                    rw [Fin.lt_iff_val_lt_val]
                    have h1 : k.val ≤ (prevFin i).val := by
                      rw [prevFin]; simp only [Fin.val_mk]; omega
                    have h2 : k.val ≠ (prevFin i).val := fun hv => hkprev (Fin.ext hv)
                    omega
                  obtain ⟨e, heF, he_top, -⟩ := blk_top k
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
                  obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = k.val + 1 :=
                    ⟨⟨k.val + 1, by omega⟩, rfl⟩
                  have h1 : e.val < (blockStart m A k').val := heF.2.2 k' hk'
                  have h2 : (blockStart m A k').val ≠ e.val + 1 := by
                    intro hcon
                    have hmem := blockStart_mem k'
                    rw [mem_blockStarts_iff] at hmem
                    exact hmem.2 e hcon.symm heF.2.1
                  have hkltv : k.val < (prevFin i).val := hklt
                  have h3 : k' ≤ prevFin i := by
                    rw [Fin.le_iff_val_le_val, hk']
                    omega
                  have h4 : (blockStart m A k').val ≤ (blockStart m A (prevFin i)).val := by
                    by_cases heq : k' = prevFin i
                    · rw [heq]
                    · exact le_of_lt (hmono (by
                        have hne : k'.val ≠ (prevFin i).val := fun hv => heq (Fin.ext hv)
                        rw [Fin.lt_iff_val_lt_val]; omega))
                  omega
              obtain ⟨e, heF, he_top, hemax⟩ := blk_top k
              have hjle : j.val ≤ e.val := hemax j (by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hge, hjA, hnext⟩)
              omega
            · have hki : k = i := Fin.ext h
              rw [hki] at hge
              omega
            · have hlt : i < k := by rw [Fin.lt_iff_val_lt_val]; exact h
              have := hmono hlt
              omega
    rw [hSet]
    by_cases hi0 : i.val = 0
    · rw [if_pos hi0]
      by_cases hs : (stdP m A i).val = 0
      · have hempty : Finset.univ.filter (fun x : Fin (m + 1) =>
            0 ≤ x.val ∧ x.val < (stdP m A i).val) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          omega
        rw [hempty]
        simp
        unfold omegaA stdP
        rw [dif_pos hi0]
        simp only [Fin.val_mk]
        have hsp : (blockStart m A i).val = 0 := hs
        omega
      · have hsp : (blockStart m A i).val ≠ 0 := hs
        have hEq : Finset.univ.filter (fun x : Fin (m + 1) =>
            0 ≤ x.val ∧ x.val < (stdP m A i).val) =
            Finset.univ.filter (fun x : Fin (m + 1) =>
              0 ≤ x.val ∧ x.val ≤ (stdP m A i).val - 1) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hEq, interval_card (by omega) (by have := (stdP m A i).isLt; omega)]
        unfold omegaA stdP
        rw [dif_pos hi0]
        simp only [Fin.val_mk]
        omega
    · rw [if_neg hi0]
      have hgap_i : gapStart m A i =
          (blockStart m A (prevFin i)).val + omegaB m A (prevFin i) := by
        unfold gapStart
        rw [dif_neg hi0]
      have hspos : 1 ≤ (stdP m A i).val := by
        have hpf : (stdP m A i).val = (blockStart m A i).val := rfl
        have hlt : (⟨0, by omega⟩ : Fin (blockCount m A)) < i := by
          rw [Fin.lt_iff_val_lt_val]
          simp only [Fin.val_mk]
          omega
        have := hmono hlt
        omega
      by_cases hle2 : gapStart m A i + 1 ≤ (stdP m A i).val - 1
      · have hEq : Finset.univ.filter (fun x : Fin (m + 1) =>
            gapStart m A i + 1 ≤ x.val ∧ x.val < (stdP m A i).val) =
            Finset.univ.filter (fun x : Fin (m + 1) =>
              gapStart m A i + 1 ≤ x.val ∧ x.val ≤ (stdP m A i).val - 1) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hEq, interval_card hle2 (by have := (stdP m A i).isLt; omega)]
        unfold omegaA stdP
        rw [dif_neg hi0]
        simp only [Fin.val_mk]
        have hpf : (stdP m A i).val = (blockStart m A i).val := rfl
        omega
      · have hempty : Finset.univ.filter (fun x : Fin (m + 1) =>
            gapStart m A i + 1 ≤ x.val ∧ x.val < (stdP m A i).val) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          omega
        rw [hempty]
        simp
        unfold omegaA stdP
        rw [dif_neg hi0]
        simp only [Fin.val_mk]
        have hpf : (stdP m A i).val = (blockStart m A i).val := rfl
        omega
  · -- (2) B-slab counts: B_i slots are exactly the block slots shifted by one
    intro i
    have hSet : Finset.univ.filter (fun x => stdCfg m A x = labB i) =
        Finset.univ.filter (fun x : Fin (m + 1) =>
          ∃ j ∈ Finset.univ.filter (fun j : Fin m =>
            ((blockStart m A i).val ≤ j.val ∧ j ∈ A ∧
            (∀ k' : Fin (blockCount m A), k'.val = i.val + 1 →
              (blockStart m A k').val > j.val))), j.val + 1 = x.val) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hB x i]
      constructor
      · rintro ⟨hj, -⟩
        obtain ⟨j, hjF, hjx⟩ := hj
        refine ⟨j, ?_, hjx⟩
        simpa using hjF
      · rintro hj
        obtain ⟨j, hjF, hjx⟩ := hj
        refine ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjF⟩, hjx⟩, ?_⟩
        obtain ⟨e, heF, he_top, hemax⟩ := blk_top i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
        have hjle : j.val ≤ e.val := hemax j (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hjF.1, hjF.2.1, hjF.2.2⟩)
        intro k hk
        have hstd_k : (stdP m A k).val = (blockStart m A k).val := rfl
        have hstd_i : (stdP m A i).val = (blockStart m A i).val := rfl
        rcases lt_trichotomy k.val i.val with h | h | h
        · have hlt : k < i := by rw [Fin.lt_iff_val_lt_val]; exact h
          have := hmono hlt
          omega
        · have hki : k = i := Fin.ext h
          rw [hki] at hk
          have hkv : x.val = (stdP m A i).val := by rw [hk]
          omega
        · have hlt : i < k := by rw [Fin.lt_iff_val_lt_val]; exact h
          by_cases hik : k.val = i.val + 1
          · have h1 : (blockStart m A k).val > e.val := heF.2.2 k hik
            have h1' : (blockStart m A k).val ≠ e.val + 1 := by
              intro hcon
              have hmem := blockStart_mem k
              rw [mem_blockStarts_iff] at hmem
              exact hmem.2 e hcon.symm heF.2.1
            omega
          · obtain ⟨k', hk'⟩ : ∃ k' : Fin (blockCount m A), k'.val = i.val + 1 :=
              ⟨⟨i.val + 1, by omega⟩, rfl⟩
            have hik1 : i < k' := by rw [Fin.lt_iff_val_lt_val]; omega
            have hik2 : k' < k := by rw [Fin.lt_iff_val_lt_val]; omega
            have h1 : (blockStart m A k').val > e.val := heF.2.2 k' hk' 
            have h2 := hmono hik2
            omega
    rw [hSet, omegaB_filter_eq i]
    have hbij : (Finset.univ.filter (fun x : Fin (m + 1) =>
        ∃ j ∈ Finset.univ.filter (fun j : Fin m =>
          (blockStart m A i).val ≤ j.val ∧
          j.val ≤ (blockStart m A i).val + omegaB m A i - 1), j.val + 1 = x.val)).card =
        (Finset.univ.filter (fun j : Fin m =>
          (blockStart m A i).val ≤ j.val ∧
          j.val ≤ (blockStart m A i).val + omegaB m A i - 1)).card := by
      refine Finset.card_bij' (fun x hx => ⟨x.val - 1, by
        obtain ⟨j, -, hjx⟩ := (Finset.mem_filter.mp hx).2
        have := j.isLt
        omega⟩) (fun j _ => ⟨j.val + 1, by have := j.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨j, hjF, hjx⟩ := hx
        refine ⟨by omega, by omega⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨j, hj, by simp⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨j, -, hjx⟩ := hx
        apply Fin.ext
        show x.val - 1 + 1 = x.val
        omega
      · intro j _
        apply Fin.ext
        show j.val + 1 - 1 = j.val
        simp
    have hb1 : 1 ≤ omegaB m A i := by
      obtain ⟨e, heF, he_top, -⟩ := blk_top i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
      omega
    rw [hbij, interval_card (m := m) (lo := (blockStart m A i).val)
      (hi := (blockStart m A i).val + omegaB m A i - 1) (by omega) (by
      obtain ⟨e, heF, he_top, -⟩ := blk_top i
      have := e.isLt
      omega)]
    omega
  · -- (3) P-slab counts
    intro i
    have hSet : Finset.univ.filter (fun x => stdCfg m A x = labP i) = {stdP m A i} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact hP x i
    rw [hSet, Finset.card_singleton]
  · -- (4) A-slots lie before their P-slot
    intro i x hx y hy
    have h1 : x.val < (stdP m A i).val := ((hA x i).mp hx).1.2.1
    have h2 : y = stdP m A i := (hP y i).mp hy
    omega
  · -- (5) B-slots lie after their P-slot and are smaller under `extPermOf A`
    intro i x y hx hy
    obtain ⟨⟨j, hjF, hjx⟩, -⟩ := (hB x i).mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjF
    have h2 : y = stdP m A i := (hP y i).mp hy
    have hstd_i : (stdP m A i).val = (blockStart m A i).val := rfl
    refine ⟨by omega, ?_⟩
    exact (extPermOf_char m A y x (by omega) (by omega)).mpr ⟨j, hjF.2.1, hjx⟩
  · -- (6) P-slots are increasing
    intro i j x y hij hx hy
    have h1 : x = stdP m A i := (hP x i).mp hx
    have h2 : y = stdP m A j := (hP y j).mp hy
    have h3 := hmono hij
    have h4 : (stdP m A i).val = (blockStart m A i).val := rfl
    have h5 : (stdP m A j).val = (blockStart m A j).val := rfl
    omega

/-- The standard configuration shows the diagonal count is positive. -/
theorem countCfg_pos_diag {m : ℕ} {A : Finset (Fin m)} :
    0 < countCfg (blockCount m A) (omegaA m A) (omegaB m A) (extPermOf m A) := by
  classical
  unfold countCfg
  rw [Finset.card_pos]
  exact ⟨stdCfg m A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, stdCfg_isCfg⟩⟩

/-- Adjacent tail counts differ exactly by membership of the element whose
slot sits between them. -/
theorem tailCard_diff_succ {m : ℕ} {S : Finset (Fin m)} {j : Fin m}
    (hj : j.val + 2 ≤ m) :
    tailCard m S ⟨j.val + 1, by omega⟩ =
      tailCard m S ⟨j.val + 2, by omega⟩ + (if j ∈ S then 1 else 0) := by
  classical
  unfold tailCard
  have hsub : Finset.univ.filter (fun t : Fin m => j.val + 2 ≤ t.val + 1 ∧ t ∈ S) ⊆
      Finset.univ.filter (fun t : Fin m => j.val + 1 ≤ t.val + 1 ∧ t ∈ S) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨by omega, ht.2⟩
  have hdisj : Disjoint (Finset.univ.filter (fun t : Fin m => j.val + 2 ≤ t.val + 1 ∧ t ∈ S))
      (Finset.univ.filter (fun t : Fin m => t.val = j.val ∧ t ∈ S)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    omega
  have huni : Finset.univ.filter (fun t : Fin m => j.val + 1 ≤ t.val + 1 ∧ t ∈ S) =
      Finset.univ.filter (fun t : Fin m => j.val + 2 ≤ t.val + 1 ∧ t ∈ S) ∪
        Finset.univ.filter (fun t : Fin m => t.val = j.val ∧ t ∈ S) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨h1, htS⟩
      by_cases ht : t.val = j.val
      · exact Or.inr ⟨ht, htS⟩
      · exact Or.inl ⟨by omega, htS⟩
    · rintro (⟨h1, htS⟩ | ⟨h1, htS⟩)
      · exact ⟨by omega, htS⟩
      · exact ⟨by omega, htS⟩
  rw [huni, Finset.card_union_of_disjoint hdisj]
  have hcard : (Finset.univ.filter (fun t : Fin m => t.val = j.val ∧ t ∈ S)).card =
      (if j ∈ S then 1 else 0) := by
    by_cases hjS : j ∈ S
    · rw [if_pos hjS]
      have heq : Finset.univ.filter (fun t : Fin m => t.val = j.val ∧ t ∈ S) = {j} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, -⟩
          exact Fin.ext ht
        · intro ht
          rw [ht]
          exact ⟨rfl, hjS⟩
      rw [heq, Finset.card_singleton]
    · rw [if_neg hjS]
      have hempty : Finset.univ.filter (fun t : Fin m => t.val = j.val ∧ t ∈ S) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hteq : t = j := Fin.ext ht.1
        rw [hteq] at ht
        exact hjS ht.2
      rw [hempty, Finset.card_empty]
  rw [hcard]

/-- The topmost tail count is the indicator of the last element. -/
theorem tailCard_top {m : ℕ} {S : Finset (Fin m)} (hm : 0 < m) {j : Fin m}
    (hj : j.val = m - 1) :
    tailCard m S ⟨m, by omega⟩ = (if j ∈ S then 1 else 0) := by
  classical
  unfold tailCard
  have hF : Finset.univ.filter (fun t : Fin m => m ≤ t.val + 1 ∧ t ∈ S) =
      Finset.univ.filter (fun t : Fin m => t.val = j.val ∧ t ∈ S) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have htlt := t.isLt
    constructor
    · rintro ⟨h1, htS⟩
      exact ⟨by omega, htS⟩
    · rintro ⟨h1, htS⟩
      exact ⟨by omega, htS⟩
  rw [hF]
  by_cases hjS : j ∈ S
  · rw [if_pos hjS]
    have heq : Finset.univ.filter (fun t : Fin m => t.val = j.val ∧ t ∈ S) = {j} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, -⟩
        exact Fin.ext ht
      · intro ht
        rw [ht]
        exact ⟨rfl, hjS⟩
    rw [heq, Finset.card_singleton]
  · rw [if_neg hjS]
    have hempty : Finset.univ.filter (fun t : Fin m => t.val = j.val ∧ t ∈ S) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hteq : t = j := Fin.ext ht.1
      rw [hteq] at ht
      exact hjS ht.2
    rw [hempty, Finset.card_empty]

/-- Tail counts determine the set: antisymmetry of `TailLE`. -/
theorem tailLE_antisymm {m : ℕ} {A B : Finset (Fin m)}
    (h1 : TailLE m A B) (h2 : TailLE m B A) : A = B := by
  classical
  ext j
  have hEq : ∀ s : Fin (m + 1), tailCard m A s = tailCard m B s :=
    fun s => le_antisymm (h1 s) (h2 s)
  by_cases hj2 : j.val + 2 ≤ m
  · have hdA := tailCard_diff_succ (S := A) (j := j) hj2
    have hdB := tailCard_diff_succ (S := B) (j := j) hj2
    rw [hEq ⟨j.val + 1, by omega⟩, hEq ⟨j.val + 2, by omega⟩] at hdA
    by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;> simp_all
  · have hjtop : j.val = m - 1 := by have := j.isLt; omega
    have hm : 0 < m := by have := j.isLt; omega
    have htA := tailCard_top (S := A) hm hjtop
    have htB := tailCard_top (S := B) hm hjtop
    rw [hEq ⟨m, by omega⟩] at htA
    by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;> simp_all

/-- Potential of a subset for the tail order: sum of all tail counts. -/
def tailPotential (m : ℕ) (S : Finset (Fin m)) : ℕ :=
  ∑ s : Fin (m + 1), tailCard m S s

theorem tailPotential_lt_of_tailLE_ne {m : ℕ} {A B : Finset (Fin m)}
    (h : TailLE m A B) (hne : A ≠ B) :
    tailPotential m A < tailPotential m B := by
  classical
  unfold tailPotential
  apply Finset.sum_lt_sum
  · intro s _
    exact h s
  · by_contra hcon
    push Not at hcon
    apply hne
    apply tailLE_antisymm h
    intro s
    have hs1 := h s
    have hs2 := hcon s (Finset.mem_univ s)
    omega

/-- The counting function of `ω(A)` as an element of the swap space. -/
noncomputable def cntVec {K : Type*} [Field K] (m : ℕ) (A : Finset (Fin m)) :
    swapSpace K m :=
  ⟨cntFun (blockCount m A) (omegaA m A) (omegaB m A), mem_swapSpace_cntFun _ _ _⟩

/-- The counting functions `c_{ω(A)}` are linearly independent in characteristic
zero. -/
theorem linearIndependent_cntVec {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    LinearIndependent K (cntVec (K := K) m) := by
  classical
  rw [Fintype.linearIndependent_iffₛ]
  intro f g hfg A
  by_contra hne
  set c : Finset (Fin m) → K := fun B => f B - g B with hcdef
  have hsum : ∑ B : Finset (Fin m), c B • cntVec (K := K) m B = 0 := by
    have hstep : ∑ B : Finset (Fin m), c B • cntVec (K := K) m B =
        (∑ B : Finset (Fin m), f B • cntVec (K := K) m B) -
          ∑ B : Finset (Fin m), g B • cntVec (K := K) m B := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro B _
      show (f B - g B) • cntVec (K := K) m B = _
      rw [sub_smul]
    rw [hstep, hfg, sub_self]
  have hcA : c A ≠ 0 := by
    show f A - g A ≠ 0
    exact sub_ne_zero.mpr hne
  set supp := Finset.univ.filter (fun B : Finset (Fin m) => c B ≠ 0) with hsuppdef
  have hsuppne : supp.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hcA⟩⟩
  obtain ⟨Astar, hAstar_mem, hAstar_min⟩ :=
    supp.exists_min_image (fun B : Finset (Fin m) => tailPotential m B) hsuppne
  have hcAstar : c Astar ≠ 0 := (Finset.mem_filter.mp hAstar_mem).2
  have heval : ∀ B : Finset (Fin m), B ∈ supp →
      cntFun (blockCount m B) (omegaA m B) (omegaB m B) (extPermOf m Astar) =
        (countCfg (blockCount m B) (omegaA m B) (omegaB m B) (extPermOf m Astar) : K) :=
    fun B _ => rfl
  have hdiag : (countCfg (blockCount m Astar) (omegaA m Astar) (omegaB m Astar)
      (extPermOf m Astar) : K) ≠ 0 := by
    have hpos : 0 < countCfg (blockCount m Astar) (omegaA m Astar) (omegaB m Astar)
        (extPermOf m Astar) := countCfg_pos_diag
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)
  have hzero_sum : ∑ B : Finset (Fin m), c B *
      (countCfg (blockCount m B) (omegaA m B) (omegaB m B) (extPermOf m Astar) : K) = 0 := by
    have h2 := congrFun (congrArg Subtype.val hsum) (extPermOf m Astar)
    simp only [cntVec, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, Subtype.coe_mk, cntFun] at h2
    exact h2
  have hterm : ∀ B : Finset (Fin m), B ∈ supp → B ≠ Astar →
      c B * (countCfg (blockCount m B) (omegaA m B) (omegaB m B)
        (extPermOf m Astar) : K) = 0 := by
    intro B hBmem hBne
    have hcnt : countCfg (blockCount m B) (omegaA m B) (omegaB m B)
        (extPermOf m Astar) = 0 := by
      by_contra hne0
      have hpos : 0 < countCfg (blockCount m B) (omegaA m B) (omegaB m B)
          (extPermOf m Astar) := Nat.pos_of_ne_zero hne0
      unfold countCfg at hpos
      obtain ⟨fn, hfn⟩ := Finset.card_pos.mp hpos
      have hcfg : IsCfg (blockCount m B) (omegaA m B) (omegaB m B)
          (extPermOf m Astar) fn := (Finset.mem_filter.mp hfn).2
      have hle : TailLE m B Astar := tail_of_cfg hcfg
      have hlt : tailPotential m B < tailPotential m Astar :=
        tailPotential_lt_of_tailLE_ne hle hBne
      have hle2 := hAstar_min B hBmem
      omega
    rw [hcnt]
    simp
  have honly : ∀ B : Finset (Fin m), B ≠ Astar →
      c B * (countCfg (blockCount m B) (omegaA m B) (omegaB m B)
        (extPermOf m Astar) : K) = 0 := by
    intro B hBne
    by_cases hBmem : B ∈ supp
    · exact hterm B hBmem hBne
    · have hcB : c B = 0 := by
        by_contra hcne
        exact hBmem (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hcne⟩)
      rw [hcB]
      simp
  have hsingle : ∑ B : Finset (Fin m), c B *
      (countCfg (blockCount m B) (omegaA m B) (omegaB m B) (extPermOf m Astar) : K) =
      c Astar * (countCfg (blockCount m Astar) (omegaA m Astar) (omegaB m Astar)
        (extPermOf m Astar) : K) := by
    rw [Finset.sum_eq_single Astar]
    · intro B _ hBne
      exact honly B hBne
    · intro hcon
      exact absurd (Finset.mem_univ Astar) hcon
  rw [hsingle] at hzero_sum
  exact (mul_ne_zero hcAstar hdiag) hzero_sum

/-- The finrank of the swap space in characteristic zero. -/
theorem finrank_swapSpace [CharZero K] :
    Module.finrank K (swapSpace K m) = 2 ^ m := by
  classical
  have hlin : LinearIndependent K (cntVec (K := K) m) :=
    linearIndependent_cntVec m
  have hfin : Module.Finite K (swapSpace K m) := inferInstance
  have hge : Fintype.card (Finset (Fin m)) ≤ Module.finrank K (swapSpace K m) :=
    hlin.fintype_card_le_finrank
  have hcard : Fintype.card (Finset (Fin m)) = 2 ^ m := by
    rw [Fintype.card_finset, Fintype.card_fin]
  have hle := finrank_swapSpace_le (K := K) (m := m)
  rw [hcard] at hge
  omega


end LehmerSwap
