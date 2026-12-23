import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.End

/-! # The swap condition (S) determines a function from extremal permutations

Permutations are `π : Equiv.Perm (Fin (m + 1))`, read as words `π 0, π 1, …, π m`
(slot ↦ letter). For slots `i < s, s'` and adjacent letters with `π i = π s + 1`,
the swap condition (S) says the effect of swapping those two letters on `c` is
the same at `s` and at `s'`, where the letter at `s` is moved to `s'` (keeping
the order of the other letters).

An *extremal* permutation is one where every slot `j` holds the minimum or the
maximum of the letters in slots `≤ j`. There are `2^m` of them, and a function
satisfying (S) that vanishes on all extremal permutations vanishes everywhere,
so the solution space has dimension at most `2^m`.

The main proof is an induction on a threshold `u`
(all slots `> u` extremal force the prefix letters to form an interval), and
inside the prefix strong induction on
`(slots after the prefix minimum) * (m + 2) + (prefix maximum − largest letter
after the minimum)`, raising that largest letter one value step at a time
through (S). When the largest letter after the minimum already is the prefix
maximum, the argument switches to the value-reversed problem (mirror form of
(S), obtained from (S) by swapping the two slots, then composing with the
reversal permutation). All moves stay inside slots `≤ u`, so extremality
above `u` is preserved.
-/

namespace LehmerSwap

open Finset Equiv

variable {m : ℕ} {K : Type*} [Field K]

/-- The permutation of slots that takes the letter at slot `s` to slot `s'`,
keeping the order of all other letters. `finSuccEquiv' s` deletes slot `s`
(sends it to `none`); composing the two deletions reinserts it at `s'`. -/
def move (s s' : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  (finSuccEquiv' s').trans (finSuccEquiv' s).symm

/-- The swap condition (S): for slots `i < s` and `i < s'`, if the letters at
`i` and `s` are consecutive values with `π i = π s + 1`, then swapping those two
letters changes `c` by the same amount at `s` and at `s'` (where the letter at
`s` is moved to `s'`). -/
def SwapCond (c : Equiv.Perm (Fin (m + 1)) → K) : Prop :=
  ∀ (π : Equiv.Perm (Fin (m + 1))) (i s s' : Fin (m + 1)),
    i < s → i < s' → (π i : ℕ) = π s + 1 →
    c π - c (Equiv.swap (π i) (π s) * π) =
      c (π * move s s') - c (Equiv.swap (π i) (π s) * (π * move s s'))

/-- Slot `j` is *extremal* in `π` if `π j` is the minimum or the maximum of the
letters in slots `≤ j`. -/
def ext (π : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) : Prop :=
  (∀ t ≤ j, π j ≤ π t) ∨ (∀ t ≤ j, π t ≤ π j)

/-- `π` is extremal if every slot is extremal. -/
def Extremal (π : Equiv.Perm (Fin (m + 1))) : Prop := ∀ j, ext π j

/-- Decidability of extremality, for counting. -/
instance : DecidablePred (fun π : Equiv.Perm (Fin (m + 1)) => Extremal π) := by
  intro π
  haveI : ∀ j : Fin (m + 1), Decidable (ext π j) := by
    intro j
    unfold ext
    infer_instance
  exact Fintype.decidableForallFintype

/-- The solution space of the swap condition (S), as a submodule of all functions. -/
def swapSpace (K : Type*) [Field K] (m : ℕ) :
    Submodule K (Equiv.Perm (Fin (m + 1)) → K) where
  carrier := {c | SwapCond c}
  add_mem' := by
    intro a b ha hb π i s s' his his' hadj
    have h1 := ha π i s s' his his' hadj
    have h2 := hb π i s s' his his' hadj
    simp only [Pi.add_apply]
    linear_combination h1 + h2
  zero_mem' := by
    intro π i s s' _ _ _
    simp
  smul_mem' := by
    intro r c hc π i s s' his his' hadj
    have h1 := hc π i s s' his his' hadj
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination r * h1

/-- Slot `ℓ ≤ u` holding the minimum of the letters in slots `≤ u`. -/
def IsMinSlot (π : Equiv.Perm (Fin (m + 1))) (u ℓ : Fin (m + 1)) : Prop :=
  ℓ ≤ u ∧ ∀ t ≤ u, π ℓ ≤ π t

/-- Slot `r ≤ u` holding the maximum of the letters in slots `≤ u`. -/
def IsMaxSlot (π : Equiv.Perm (Fin (m + 1))) (u r : Fin (m + 1)) : Prop :=
  r ≤ u ∧ ∀ t ≤ u, π t ≤ π r

/-- The letters in slots `≤ u` form an interval of values: every value between
two attained prefix values is itself attained in the prefix. -/
def IntervalAt (π : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1)) : Prop :=
  ∀ x y v : Fin (m + 1), (∃ t ≤ u, π t = x) → (∃ t ≤ u, π t = y) → x ≤ v → v ≤ y →
    ∃ t ≤ u, π t = v

/-! ## The moved permutation, slot by slot -/

/-- Value of `succAbove`: below the hole it is the identity, above it shifts by one. -/
theorem succAbove_val' (p : Fin (m + 1)) (j : Fin m) :
    (p.succAbove j).val = if j.val < p.val then j.val else j.val + 1 := by
  by_cases h : j.val < p.val
  · rw [if_pos h,
      Fin.succAbove_of_castSucc_lt p j (Fin.lt_iff_val_lt_val.2 (by
        rw [Fin.val_castSucc]; exact h))]
    exact Fin.val_castSucc j
  · rw [if_neg h,
      Fin.succAbove_of_le_castSucc p j (Fin.le_iff_val_le_val.2 (by
        rw [Fin.val_castSucc]; omega))]
    exact Fin.val_succ j

/-- The letter moved to `s'` is the letter formerly at `s`. -/
theorem move_at (π : Equiv.Perm (Fin (m + 1))) (s s' : Fin (m + 1)) :
    (π * move s s') s' = π s := by
  have h : move s s' s' = s := by
    show (finSuccEquiv' s).symm ((finSuccEquiv' s') s') = s
    rw [finSuccEquiv'_at, finSuccEquiv'_symm_none]
  rw [Equiv.Perm.mul_apply, h]

/-- Value of the slot permutation `move s s'`: value `s` at `s'`, and elsewhere
the order-preserving bijection between slots `≠ s'` and slots `≠ s`. -/
theorem move_val (s s' x : Fin (m + 1)) :
    (move s s' x).val =
      if x = s' then s.val
      else if x.val < s'.val then (if x.val < s.val then x.val else x.val + 1)
      else (if x.val ≤ s.val then x.val - 1 else x.val) := by
  by_cases hx : x = s'
  · rw [if_pos hx, hx]
    have h : move s s' s' = s := by
      show (finSuccEquiv' s).symm ((finSuccEquiv' s') s') = s
      rw [finSuccEquiv'_at, finSuccEquiv'_symm_none]
    rw [h]
  · rw [if_neg hx]
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1
      (fun h => hx ((finSuccEquiv'_eq_none).1 h).symm)
    have hx2 : x = s'.succAbove j :=
      (finSuccEquiv' s').injective (by rw [hj, finSuccEquiv'_succAbove])
    have hmove : move s s' x = s.succAbove j := by simp [move, hj]
    have hxval : x.val = if j.val < s'.val then j.val else j.val + 1 := by
      rw [hx2]; exact succAbove_val' s' j
    rw [hmove, succAbove_val' s j]
    by_cases h1 : j.val < s'.val
    · rw [if_pos h1] at hxval
      have hc : x.val < s'.val := by rw [hxval]; exact h1
      rw [if_pos hc]
      split_ifs with h2 h3 h4 <;> omega
    · rw [if_neg h1] at hxval
      have hc : ¬ x.val < s'.val := by rw [hxval]; omega
      rw [if_neg hc]
      split_ifs with h2 h3 h4 <;> omega

/-- Slots below both `s` and `s'` are fixed by `move s s'`. -/
theorem move_eq_self_of_lt {s s' x : Fin (m + 1)} (h1 : x.val < s'.val)
    (h2 : x.val < s.val) : move s s' x = x := by
  have hx : x ≠ s' := fun h => by
    have hv := congrArg Fin.val h
    omega
  apply Fin.ext
  rw [move_val, if_neg hx, if_pos h1, if_pos h2]

/-- Slots above both `s` and `s'` are fixed by `move s s'`. -/
theorem move_eq_self_of_gt {s s' x : Fin (m + 1)} (h1 : s'.val < x.val)
    (h2 : s.val < x.val) : move s s' x = x := by
  have hx : x ≠ s' := fun h => by
    have hv := congrArg Fin.val h
    omega
  apply Fin.ext
  rw [move_val, if_neg hx, if_neg (by omega), if_neg (by omega)]

/-- If `s, s' ≤ u` then `move s s'` preserves the prefix `≤ u`. -/
theorem move_le_iff {s s' u x : Fin (m + 1)} (hs : s ≤ u) (hs' : s' ≤ u) :
    move s s' x ≤ u ↔ x ≤ u := by
  have hs1 := Fin.le_iff_val_le_val.1 hs
  have hs2 := Fin.le_iff_val_le_val.1 hs'
  rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, move_val]
  split_ifs with h1 h2 h3 <;> omega

/-- The inverse of `move s s'` is `move s' s`. -/
theorem move_symm (s s' : Fin (m + 1)) : (move s s').symm = move s' s := by
  ext x
  simp [move, Equiv.trans_apply, Equiv.symm_symm]

/-- `swap a b z` is one of `z, a, b`. -/
theorem swap_cases (a b z : Fin (m + 1)) :
    Equiv.swap a b z = z ∨ Equiv.swap a b z = a ∨ Equiv.swap a b z = b := by
  by_cases h1 : z = a
  · exact Or.inr (Or.inr (by rw [h1]; exact Equiv.swap_apply_left a b))
  · by_cases h2 : z = b
    · exact Or.inr (Or.inl (by rw [h2]; exact Equiv.swap_apply_right a b))
    · exact Or.inl (Equiv.swap_apply_of_ne_of_ne h1 h2)

/-- Swapping two values that are both attained in the prefix does not change
which values are attained in the prefix. -/
theorem exists_le_swap_iff {ρ : Equiv.Perm (Fin (m + 1))} {a b u v : Fin (m + 1)}
    (ha : ∃ t ≤ u, ρ t = a) (hb : ∃ t ≤ u, ρ t = b) :
    (∃ t ≤ u, (Equiv.swap a b * ρ) t = v) ↔ (∃ t ≤ u, ρ t = v) := by
  constructor
  · rintro ⟨t, ht, hvt⟩
    rw [Equiv.Perm.mul_apply] at hvt
    by_cases h1 : v = a
    · subst h1; exact ha
    · by_cases h2 : v = b
      · subst h2; exact hb
      · refine ⟨t, ht, ?_⟩
        have hne1 : ρ t ≠ a := by
          intro h
          apply h2
          rw [← hvt, h]
          exact Equiv.swap_apply_left a b
        have hne2 : ρ t ≠ b := by
          intro h
          apply h1
          rw [← hvt, h]
          exact Equiv.swap_apply_right a b
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hvt
        exact hvt
  · rintro ⟨t, ht, hvt⟩
    by_cases h1 : v = a
    · obtain ⟨t1, ht1, ht1v⟩ := hb
      refine ⟨t1, ht1, ?_⟩
      rw [Equiv.Perm.mul_apply, ht1v, h1]
      exact Equiv.swap_apply_right a b
    · by_cases h2 : v = b
      · obtain ⟨t1, ht1, ht1v⟩ := ha
        refine ⟨t1, ht1, ?_⟩
        rw [Equiv.Perm.mul_apply, ht1v, h2]
        exact Equiv.swap_apply_left a b
      · refine ⟨t, ht, ?_⟩
        rw [Equiv.Perm.mul_apply, hvt]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 h) (fun h => h2 h)

/-- Moving a letter inside the prefix does not change which values are attained
in the prefix. -/
theorem exists_le_move_iff {ρ : Equiv.Perm (Fin (m + 1))} {s s' u x : Fin (m + 1)}
    (hs : s ≤ u) (hs' : s' ≤ u) :
    (∃ t ≤ u, (ρ * move s s') t = x) ↔ (∃ t ≤ u, ρ t = x) := by
  constructor
  · rintro ⟨t, ht, hvt⟩
    refine ⟨move s s' t, (move_le_iff hs hs').2 ht, ?_⟩
    rwa [Equiv.Perm.mul_apply] at hvt
  · rintro ⟨t, ht, hvt⟩
    refine ⟨(move s s').symm t, ?_, ?_⟩
    · rw [move_symm]
      exact (move_le_iff hs' hs).2 ht
    · rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
      exact hvt

/-- `IntervalAt` is preserved by moves inside the prefix. -/
theorem IntervalAt.move {ρ : Equiv.Perm (Fin (m + 1))} {s s' u : Fin (m + 1)}
    (h : IntervalAt ρ u) (hs : s ≤ u) (hs' : s' ≤ u) :
    IntervalAt (ρ * move s s') u := by
  intro x y v hx hy hxv hvy
  exact (exists_le_move_iff hs hs').2
    (h x y v ((exists_le_move_iff hs hs').1 hx) ((exists_le_move_iff hs hs').1 hy) hxv hvy)

/-- `IntervalAt` is preserved by swapping two prefix values. -/
theorem IntervalAt.swap {ρ : Equiv.Perm (Fin (m + 1))} {a b u : Fin (m + 1)}
    (h : IntervalAt ρ u) (ha : ∃ t ≤ u, ρ t = a) (hb : ∃ t ≤ u, ρ t = b) :
    IntervalAt (Equiv.swap a b * ρ) u := by
  intro x y v hx hy hxv hvy
  exact (exists_le_swap_iff ha hb).2
    (h x y v ((exists_le_swap_iff ha hb).1 hx) ((exists_le_swap_iff ha hb).1 hy) hxv hvy)

/-- Moving inside the prefix preserves extremality above the prefix. -/
theorem ext_move_preserve {ρ : Equiv.Perm (Fin (m + 1))} {s s' u : Fin (m + 1)}
    (hext : ∀ j : Fin (m + 1), u.val < j.val → ext ρ j) (hs : s ≤ u) (hs' : s' ≤ u)
    (j : Fin (m + 1)) (hj : u.val < j.val) : ext (ρ * move s s') j := by
  have hs1 : s.val ≤ u.val := Fin.le_iff_val_le_val.1 hs
  have hs2 : s'.val ≤ u.val := Fin.le_iff_val_le_val.1 hs'
  have hmovej : move s s' j = j :=
    move_eq_self_of_gt (by omega) (by omega)
  rcases hext j hj with hmin | hmax
  · left
    intro t ht
    have hle : move s s' t ≤ j := by
      by_cases htu : t ≤ u
      · exact le_trans ((move_le_iff hs hs').2 htu) (Fin.le_iff_val_le_val.2 (by omega))
      · have htv : u.val < t.val := by
          have := Fin.le_iff_val_le_val.not.2 htu
          omega
        have : move s s' t = t := move_eq_self_of_gt (by omega) (by omega)
        rw [this]; exact ht
    show (ρ * move s s') j ≤ (ρ * move s s') t
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hmovej]
    exact hmin (move s s' t) hle
  · right
    intro t ht
    have hle : move s s' t ≤ j := by
      by_cases htu : t ≤ u
      · exact le_trans ((move_le_iff hs hs').2 htu) (Fin.le_iff_val_le_val.2 (by omega))
      · have htv : u.val < t.val := by
          have := Fin.le_iff_val_le_val.not.2 htu
          omega
        have : move s s' t = t := move_eq_self_of_gt (by omega) (by omega)
        rw [this]; exact ht
    show (ρ * move s s') t ≤ (ρ * move s s') j
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hmovej]
    exact hmax (move s s' t) hle

/-- Swapping two prefix values preserves extremality above the prefix. -/
theorem ext_swap_preserve {ρ : Equiv.Perm (Fin (m + 1))} {a b u : Fin (m + 1)}
    (hext : ∀ j : Fin (m + 1), u.val < j.val → ext ρ j)
    (ha : ∃ t ≤ u, ρ t = a) (hb : ∃ t ≤ u, ρ t = b)
    (j : Fin (m + 1)) (hj : u.val < j.val) : ext (Equiv.swap a b * ρ) j := by
  obtain ⟨ia, hia, hia'⟩ := ha
  obtain ⟨ib, hib, hib'⟩ := hb
  have hja : ρ j ≠ a := fun h => by
    have : j = ia := ρ.injective (h.trans hia'.symm)
    have hv := congrArg Fin.val this
    have h1 := Fin.le_iff_val_le_val.1 hia
    omega
  have hjb : ρ j ≠ b := fun h => by
    have : j = ib := ρ.injective (h.trans hib'.symm)
    have hv := congrArg Fin.val this
    have h1 := Fin.le_iff_val_le_val.1 hib
    omega
  have hswapj : (Equiv.swap a b * ρ) j = ρ j := by
    rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne hja hjb
  rcases hext j hj with hmin | hmax
  · left
    intro t ht
    have hle1 : ρ j ≤ ρ t := hmin t ht
    have hle2 : ρ j ≤ a := by
      rw [← hia']
      exact hmin ia (Fin.le_iff_val_le_val.2 (by
        have h1 := Fin.le_iff_val_le_val.1 hia
        omega))
    have hle3 : ρ j ≤ b := by
      rw [← hib']
      exact hmin ib (Fin.le_iff_val_le_val.2 (by
        have h1 := Fin.le_iff_val_le_val.1 hib
        omega))
    show (Equiv.swap a b * ρ) j ≤ (Equiv.swap a b * ρ) t
    rw [hswapj, Equiv.Perm.mul_apply]
    rcases swap_cases a b (ρ t) with h | h | h <;> rw [h] <;> assumption
  · right
    intro t ht
    have hle1 : ρ t ≤ ρ j := hmax t ht
    have hle2 : a ≤ ρ j := by
      rw [← hia']
      exact hmax ia (Fin.le_iff_val_le_val.2 (by
        have h1 := Fin.le_iff_val_le_val.1 hia
        omega))
    have hle3 : b ≤ ρ j := by
      rw [← hib']
      exact hmax ib (Fin.le_iff_val_le_val.2 (by
        have h1 := Fin.le_iff_val_le_val.1 hib
        omega))
    show (Equiv.swap a b * ρ) t ≤ (Equiv.swap a b * ρ) j
    rw [hswapj, Equiv.Perm.mul_apply]
    rcases swap_cases a b (ρ t) with h | h | h <;> rw [h] <;> assumption

/-! ## Prefix letters form an interval -/

/-- Downward induction: if all slots `> u` are extremal, then for every
`w ≥ u` the letters in slots `≤ w` form an interval. -/
theorem interval_aux {π : Equiv.Perm (Fin (m + 1))} {u : Fin (m + 1)}
    (hext : ∀ j : Fin (m + 1), u.val < j.val → ext π j) :
    ∀ (d : ℕ) (w : Fin (m + 1)), w.val + d = m → u.val ≤ w.val → IntervalAt π w := by
  intro d
  induction d with
  | zero =>
    intro w hw _ x y v _ _ _ _
    obtain ⟨t, ht⟩ := π.surjective v
    exact ⟨t, Fin.le_iff_val_le_val.2 (by have := t.isLt; omega), ht⟩
  | succ d ih =>
    intro w hw huw x y v hx hy hxv hvy
    have hwlt : w.val + 1 < m + 1 := by omega
    set w' : Fin (m + 1) := ⟨w.val + 1, hwlt⟩ with hw'def
    have hw'val : w'.val = w.val + 1 := rfl
    have hle : ∀ {t : Fin (m + 1)}, t ≤ w → t ≤ w' := fun {t} ht =>
      Fin.le_iff_val_le_val.2 (by
        have h1 := Fin.le_iff_val_le_val.1 ht
        omega)
    obtain ⟨t, ht, htv⟩ := ih w' (by omega) (by omega)
      x y v ⟨hx.choose, hle hx.choose_spec.1, hx.choose_spec.2⟩
      ⟨hy.choose, hle hy.choose_spec.1, hy.choose_spec.2⟩ hxv hvy
    by_cases htw : t ≤ w
    · exact ⟨t, htw, htv⟩
    · have htww' : t.val ≤ w.val + 1 := by
        have h1 := Fin.le_iff_val_le_val.1 ht
        omega
      have htwv : w.val < t.val := by
        have := Fin.le_iff_val_le_val.not.2 htw
        omega
      have hteq : t = w' := Fin.ext (by omega)
      have hext' := hext w' (by omega)
      obtain ⟨tx, htx, htxv⟩ := hx
      obtain ⟨ty, hty, htyv⟩ := hy
      subst hteq
      rcases hext' with hmin | hmax
      · have h1 : π w' ≤ π tx := hmin tx (hle htx)
        rw [htv, htxv] at h1
        have h2 : v = x := le_antisymm h1 hxv
        exact ⟨tx, htx, by rw [htxv, h2]⟩
      · have h1 : π ty ≤ π w' := hmax ty (hle hty)
        rw [htyv, htv] at h1
        have h2 : v = y := le_antisymm hvy h1
        exact ⟨ty, hty, by rw [htyv, h2]⟩

/-! ## Existence of prefix extrema and projections -/

/-- A slot `≤ u` holding the minimum letter of the prefix exists. -/
theorem exists_min_slot (π : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1)) :
    ∃ ℓ, IsMinSlot π u ℓ := by
  obtain ⟨ℓ, hℓ, hmin⟩ := Finset.exists_min_image (Finset.Iic u) (fun t => π t)
    ⟨0, Finset.mem_Iic.2 (Fin.zero_le u)⟩
  exact ⟨ℓ, Finset.mem_Iic.1 hℓ, fun t ht => hmin t (Finset.mem_Iic.2 ht)⟩

/-- A slot `≤ u` holding the maximum letter of the prefix exists. -/
theorem exists_max_slot (π : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1)) :
    ∃ r, IsMaxSlot π u r := by
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.Iic u) (fun t => π t)
    ⟨0, Finset.mem_Iic.2 (Fin.zero_le u)⟩
  exact ⟨r, Finset.mem_Iic.1 hr, fun t ht => hmax t (Finset.mem_Iic.2 ht)⟩

/-- Values attained in the prefix form a set whose maximum is attained. -/
theorem exists_max_val (π : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1)) :
    ∃ r ≤ u, ∀ t ≤ u, π t ≤ π r :=
  exists_max_slot π u

/-- The number of slots in `(ℓ, u]`. -/
def slotsAfter (ℓ u : Fin (m + 1)) : ℕ :=
  ((Finset.Iic u).filter (fun t => ℓ < t)).card

/-- Slots after `ℓ` inside the prefix: count is `u.val - ℓ.val` when `ℓ ≤ u`.
The filter set is exactly `Ioc ℓ u`. -/
theorem slotsAfter_eq {ℓ u : Fin (m + 1)} (h : ℓ ≤ u) :
    slotsAfter ℓ u = u.val - ℓ.val := by
  have h1 : (Finset.Iic u).filter (fun t => ℓ < t) = Finset.Ioc ℓ u := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
    exact and_comm
  rw [slotsAfter, h1, Fin.card_Ioc]

/-- The predecessor slot of a nonzero slot. -/
def predSlot (u : Fin (m + 1)) (h : u.val ≠ 0) : Fin (m + 1) :=
  ⟨u.val - 1, by have := u.isLt; omega⟩

theorem predSlot_val (u : Fin (m + 1)) (h : u.val ≠ 0) :
    (predSlot u h).val = u.val - 1 := rfl

/-- `IsMinSlot` is preserved when moving a later letter to the min slot itself:
the new minimum slot is the immediate successor of `ℓ`. -/
theorem isMinSlot_move_self {π : Equiv.Perm (Fin (m + 1))} {u ℓ s : Fin (m + 1)}
    (hmin : IsMinSlot π u ℓ) (hℓs : ℓ < s) (hsu : s ≤ u) :
    ∃ ℓ', IsMinSlot (π * move s ℓ) u ℓ' ∧ ℓ'.val = ℓ.val + 1 ∧ ℓ' ≤ u := by
  have hlt : ℓ.val < m + 1 := by
    have h1 := hℓs
    have h2 := Fin.lt_iff_val_lt_val.1 h1
    omega
  set ℓ' : Fin (m + 1) := ⟨ℓ.val + 1, by
    have h2 := Fin.lt_iff_val_lt_val.1 hℓs
    have h3 := s.isLt
    omega⟩ with hℓ'def
  have hℓ'val : ℓ'.val = ℓ.val + 1 := rfl
  refine ⟨ℓ', ⟨?_, ?_⟩, hℓ'val, ?_⟩
  · -- ℓ' ≤ u from ℓ < s ≤ u
    have h2 := Fin.lt_iff_val_lt_val.1 hℓs
    have h4 := Fin.le_iff_val_le_val.1 hsu
    exact Fin.le_iff_val_le_val.2 (by omega)
  · intro t ht
    have hmove_min : move s ℓ ℓ' = ℓ := by
      apply Fin.ext
      rw [move_val]
      have hne : ℓ' ≠ ℓ := by
        intro he
        have hv := congrArg Fin.val he
        simp only [hℓ'val] at hv
        omega
      rw [if_neg hne]
      by_cases hcase : ℓ'.val < ℓ.val
      · omega
      · rw [if_neg hcase]
        by_cases hcase2 : ℓ'.val ≤ s.val
        · rw [if_pos hcase2, hℓ'val]
          omega
        · omega
    have h1 : (π * move s ℓ) ℓ' = π ℓ := by rw [Equiv.Perm.mul_apply, hmove_min]
    have h2 : (π * move s ℓ) t = π (move s ℓ t) := Equiv.Perm.mul_apply π (move s ℓ) t
    rw [h1, h2]
    have hle : move s ℓ t ≤ u := by
      by_cases htu : t ≤ u
      · exact (move_le_iff (s := s) (s' := ℓ) (u := u) hsu hmin.1).2 htu
      · exact absurd ht htu
    exact hmin.2 (move s ℓ t) hle
  · have h2 := Fin.lt_iff_val_lt_val.1 hℓs
    have h4 := Fin.le_iff_val_le_val.1 hsu
    exact Fin.le_iff_val_le_val.2 (by omega)

/-! ## Value reversal and the dual swap condition -/

/-- Reversing values: `ρ * τ` where `τ = revPerm` reverses the letter order. -/
theorem ext_rev {ρ : Equiv.Perm (Fin (m + 1))} {j : Fin (m + 1)}
    (h : ext ρ j) : ext (Fin.revPerm * ρ) j := by
  rcases h with hmin | hmax
  · right
    intro t ht
    show Fin.revPerm (ρ t) ≤ Fin.revPerm (ρ j)
    have h1 : ρ j ≤ ρ t := hmin t ht
    exact Fin.rev_le_rev.2 h1
  · left
    intro t ht
    show Fin.revPerm (ρ j) ≤ Fin.revPerm (ρ t)
    have h1 : ρ t ≤ ρ j := hmax t ht
    exact Fin.rev_le_rev.2 h1

theorem isMinSlot_rev {ρ : Equiv.Perm (Fin (m + 1))} {u r : Fin (m + 1)}
    (h : IsMaxSlot ρ u r) : IsMinSlot (Fin.revPerm * ρ) u r :=
  ⟨h.1, fun t ht => by
    show Fin.revPerm (ρ r) ≤ Fin.revPerm (ρ t)
    exact Fin.rev_le_rev.2 (h.2 t ht)⟩

theorem isMaxSlot_rev {ρ : Equiv.Perm (Fin (m + 1))} {u ℓ : Fin (m + 1)}
    (h : IsMinSlot ρ u ℓ) : IsMaxSlot (Fin.revPerm * ρ) u ℓ :=
  ⟨h.1, fun t ht => by
    show Fin.revPerm (ρ t) ≤ Fin.revPerm (ρ ℓ)
    exact Fin.rev_le_rev.2 (h.2 t ht)⟩

/-- The value maximum over the prefix, as a natural number. -/
def prefMaxVal (π : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1)) : ℕ :=
  ((Finset.Iic u).image (fun t => (π t).val)).max'
    ⟨(π 0).val, Finset.mem_image.2 ⟨0, Finset.mem_Iic.2 (Fin.zero_le u), rfl⟩⟩

theorem prefMaxVal_le (π : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1)) :
    prefMaxVal π u ≤ m := by
  have hmem := Finset.max'_mem ((Finset.Iic u).image (fun t => (π t).val))
    ⟨(π 0).val, Finset.mem_image.2 ⟨0, Finset.mem_Iic.2 (Fin.zero_le u), rfl⟩⟩
  obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hmem
  have := (π t).isLt
  unfold prefMaxVal
  rw [← ht]
  omega

theorem exists_prefMax_slot (π : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1)) :
    ∃ r ≤ u, (π r).val = prefMaxVal π u ∧ ∀ t ≤ u, (π t).val ≤ (π r).val := by
  have hmem := Finset.max'_mem ((Finset.Iic u).image (fun t => (π t).val))
    ⟨(π 0).val, Finset.mem_image.2 ⟨0, Finset.mem_Iic.2 (Fin.zero_le u), rfl⟩⟩
  obtain ⟨r, hr, hrval⟩ := Finset.mem_image.1 hmem
  refine ⟨r, Finset.mem_Iic.1 hr, hrval, fun t ht => ?_⟩
  have hle : (π t).val ≤ prefMaxVal π u := by
    show (π t).val ≤ ((Finset.Iic u).image (fun t => (π t).val)).max'
      ⟨(π 0).val, Finset.mem_image.2 ⟨0, Finset.mem_Iic.2 (Fin.zero_le u), rfl⟩⟩
    exact Finset.le_max' (s := (Finset.Iic u).image (fun t => (π t).val)) _
      (Finset.mem_image.2 ⟨t, Finset.mem_Iic.2 ht, rfl⟩)
  have hpr : (π r).val = prefMaxVal π u := hrval
  rw [hpr]
  exact hle

/-- Moving letters inside the prefix does not change `prefMaxVal`. -/
theorem prefMaxVal_move {π : Equiv.Perm (Fin (m + 1))} {s s' u : Fin (m + 1)}
    (hs : s ≤ u) (hs' : s' ≤ u) :
    prefMaxVal (π * move s s') u = prefMaxVal π u := by
  have himage : (Finset.Iic u).image (fun t => ((π * move s s') t).val) =
      (Finset.Iic u).image (fun t => (π t).val) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨t, ht, htx⟩
      exact ⟨move s s' t, (move_le_iff hs hs').2 ht, by
        rw [← htx]; rfl⟩
    · rintro ⟨t, ht, htx⟩
      refine ⟨(move s s').symm t, ?_, ?_⟩
      · rw [move_symm]
        exact (move_le_iff hs' hs).2 ht
      · rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
        exact htx
  unfold prefMaxVal
  congr 1

/-- Swapping two values attained in the prefix does not change `prefMaxVal`. -/
theorem prefMaxVal_swap {π : Equiv.Perm (Fin (m + 1))} {a b u : Fin (m + 1)}
    (ha : ∃ t ≤ u, π t = a) (hb : ∃ t ≤ u, π t = b) :
    prefMaxVal (Equiv.swap a b * π) u = prefMaxVal π u := by
  have himage : (Finset.Iic u).image (fun t => ((Equiv.swap a b * π) t).val) =
      (Finset.Iic u).image (fun t => (π t).val) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨t, ht, htx⟩
      have hxlt : x < m + 1 := by
        rw [← htx]
        exact ((Equiv.swap a b * π) t).isLt
      set xf : Fin (m + 1) := ⟨x, hxlt⟩ with hxf
      have h1 : (Equiv.swap a b * π) t = xf := Fin.ext htx
      rw [Equiv.Perm.mul_apply] at h1
      rcases swap_cases a b (π t) with h | h | h
      · refine ⟨t, ht, ?_⟩
        rw [h] at h1
        have hxval : x = (π t).val := by
          have := congrArg Fin.val h1
          exact this.symm
        rw [hxval]
      · -- swap value is a, so xf = a attained
        rw [h] at h1
        have hxf_eq : xf = a := h1.symm
        obtain ⟨t2, ht2, ht2v⟩ := ha
        refine ⟨t2, ht2, ?_⟩
        have hv : (π t2).val = x := by
          rw [ht2v, ← hxf_eq]
        exact hv
      · rw [h] at h1
        have hxf_eq : xf = b := h1.symm
        obtain ⟨t2, ht2, ht2v⟩ := hb
        refine ⟨t2, ht2, ?_⟩
        have hv : (π t2).val = x := by
          rw [ht2v, ← hxf_eq]
        exact hv
    · rintro ⟨t, ht, htx⟩
      have hxlt : x < m + 1 := by
        rw [← htx]
        exact (π t).isLt
      set xf : Fin (m + 1) := ⟨x, hxlt⟩ with hxf
      have h1 : π t = xf := Fin.ext htx
      -- xf is one of π t's value positions; use t' = slot of swap xf val
      obtain ⟨t2, ht2⟩ := (Equiv.swap a b * π).surjective xf
      -- find the slot of xf under swap*π: it is t if xf ∉ {a,b}, slot of b if xf = a, slot of a if xf = b
      by_cases hxa : xf = a
      · obtain ⟨t3, ht3, ht3v⟩ := hb
        refine ⟨t3, ?_, ?_⟩
        · exact ht3
        · have h2 : (Equiv.swap a b * π) t3 = xf := by
            rw [Equiv.Perm.mul_apply, ht3v]
            exact (Equiv.swap_apply_right a b).trans hxa.symm
          rw [h2]
      · by_cases hxb : xf = b
        · obtain ⟨t3, ht3, ht3v⟩ := ha
          refine ⟨t3, ?_, ?_⟩
          · exact ht3
          · have h2 : (Equiv.swap a b * π) t3 = xf := by
              rw [Equiv.Perm.mul_apply, ht3v]
              exact (Equiv.swap_apply_left a b).trans hxb.symm
            rw [h2]
        · refine ⟨t, ht, ?_⟩
          have h2 : (Equiv.swap a b * π) t = xf := by
            rw [Equiv.Perm.mul_apply, h1]
            exact Equiv.swap_apply_of_ne_of_ne
              (fun h => hxa h) (fun h => hxb h)
          rw [h2]
  unfold prefMaxVal
  congr 1

/-- The mirror swap condition: same equation with the adjacency flipped. -/
def MirrorCond (c : Equiv.Perm (Fin (m + 1)) → K) : Prop :=
  ∀ (π : Equiv.Perm (Fin (m + 1))) (i s s' : Fin (m + 1)),
    i < s → i < s' → (π s : ℕ) = π i + 1 →
    c π - c (Equiv.swap (π i) (π s) * π) =
      c (π * move s s') - c (Equiv.swap (π i) (π s) * (π * move s s'))

/-- (S) implies its mirror, by applying (S) to the swapped permutation. -/
theorem MirrorCond.of_swapCond {c : Equiv.Perm (Fin (m + 1)) → K}
    (hc : SwapCond c) : MirrorCond c := by
  intro π i s s' his his' hadj
  set π' := Equiv.swap (π i) (π s) * π with hπ'
  have hπ'i : π' i = π s := by
    rw [hπ', Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left _ _
  have hπ's : π' s = π i := by
    rw [hπ', Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_right _ _
  have hadj' : (π' i : ℕ) = π' s + 1 := by
    rw [hπ'i, hπ's]
    exact hadj
  have hS := hc π' i s s' his his' hadj'
  have hswap_id : ∀ a b : Fin (m + 1),
      Equiv.swap a b * Equiv.swap a b = 1 := by
    intro a b
    ext t
    simp [Equiv.Perm.mul_apply, Equiv.swap_swap]
  have hswapπ' : Equiv.swap (π' i) (π' s) * π' = π := by
    rw [hπ'i, hπ's, Equiv.swap_comm (π s) (π i), hπ', ← mul_assoc,
      hswap_id (π i) (π s), one_mul]
  have hπ'moved : π' * move s s' = Equiv.swap (π i) (π s) * (π * move s s') := by
    rw [hπ', mul_assoc]
  have hswapmoved : Equiv.swap (π' i) (π' s) * (π' * move s s') =
      π * move s s' := by
    rw [hπ'moved, hπ'i, hπ's, Equiv.swap_comm (π s) (π i), ← mul_assoc,
      hswap_id (π i) (π s), one_mul]
  rw [hswapπ', hswapmoved, hπ'moved] at hS
  rw [hπ'] at hS
  linear_combination -hS

/-- Conjugation by `revPerm` swaps values by reversal. -/
theorem revPerm_swap_mul {ρ : Equiv.Perm (Fin (m + 1))} (x y : Fin (m + 1)) :
    Fin.revPerm * (Equiv.swap x y * ρ) =
      Equiv.swap (Fin.revPerm x) (Fin.revPerm y) * (Fin.revPerm * ρ) := by
  ext t
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
  by_cases h1 : ρ t = x
  · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases h2 : ρ t = y
    · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne
          (fun h => h1 (Fin.rev_injective h)) (fun h => h2 (Fin.rev_injective h))]

/-- The mirror condition for `c` gives (S) for `c ∘ rev*`. -/
theorem SwapCond.of_mirror_rev {c : Equiv.Perm (Fin (m + 1)) → K}
    (hc : MirrorCond c) : SwapCond (fun ρ => c (Fin.revPerm * ρ)) := by
  intro ρ i s s' his his' hadj
  have hadj' : ((Fin.revPerm (n := m + 1) * ρ) s : ℕ) =
      (Fin.revPerm (n := m + 1) * ρ) i + 1 := by
    have h1 : ((Fin.revPerm (n := m + 1) * ρ) i).val = m - (ρ i).val := by
      rw [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
      have := (ρ i).isLt
      omega
    have h2 : ((Fin.revPerm (n := m + 1) * ρ) s).val = m - (ρ s).val := by
      rw [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
      have := (ρ s).isLt
      omega
    rw [h1, h2]
    have h3 := (ρ s).isLt
    omega
  have hM := hc (Fin.revPerm (n := m + 1) * ρ) i s s' his his' hadj'
  have e1 : Fin.revPerm (n := m + 1) * (Equiv.swap (ρ i) (ρ s) * ρ) =
      Equiv.swap ((Fin.revPerm (n := m + 1) * ρ) i)
        ((Fin.revPerm (n := m + 1) * ρ) s) * (Fin.revPerm (n := m + 1) * ρ) := by
    rw [revPerm_swap_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have e2 : Fin.revPerm (n := m + 1) *
        (Equiv.swap (ρ i) (ρ s) * (ρ * move s s')) =
      Equiv.swap ((Fin.revPerm (n := m + 1) * ρ) i)
        ((Fin.revPerm (n := m + 1) * ρ) s) *
        ((Fin.revPerm (n := m + 1) * ρ) * move s s') := by
    rw [← mul_assoc (Equiv.swap (ρ i) (ρ s))]
    rw [show Fin.revPerm (n := m + 1) * (Equiv.swap (ρ i) (ρ s) * ρ * move s s') =
      (Fin.revPerm (n := m + 1) * (Equiv.swap (ρ i) (ρ s) * ρ)) * move s s' from
      (mul_assoc _ _ _).symm]
    rw [e1, mul_assoc]
  rw [← e1, ← e2] at hM
  exact hM

/-- `IntervalAt` is preserved by value reversal. -/
theorem IntervalAt.rev {ρ : Equiv.Perm (Fin (m + 1))} {u : Fin (m + 1)}
    (h : IntervalAt ρ u) : IntervalAt (Fin.revPerm (n := m + 1) * ρ) u := by
  intro x y v hx hy hxv hvy
  obtain ⟨tx, htx, htxv⟩ := hx
  obtain ⟨ty, hty, htyv⟩ := hy
  -- x, y attained as rev values means Fin.rev x, Fin.rev y attained as ρ values
  have hx0 : ∃ t ≤ u, ρ t = Fin.rev x := by
    refine ⟨tx, htx, ?_⟩
    have h1 : Fin.revPerm (n := m + 1) (ρ tx) = x := htxv
    have h2 := congrArg Fin.rev h1
    simp only [Fin.revPerm_apply, Fin.rev_rev] at h2
    exact h2
  have hy0 : ∃ t ≤ u, ρ t = Fin.rev y := by
    refine ⟨ty, hty, ?_⟩
    have h1 : Fin.revPerm (n := m + 1) (ρ ty) = y := htyv
    have h2 := congrArg Fin.rev h1
    simp only [Fin.revPerm_apply, Fin.rev_rev] at h2
    exact h2
  -- goal values: apply h with lower = Fin.rev y, upper = Fin.rev x, middle = Fin.rev v
  have hv1 : Fin.rev y ≤ Fin.rev v := Fin.rev_le_rev.2 hvy
  have hv2 : Fin.rev v ≤ Fin.rev x := Fin.rev_le_rev.2 hxv
  obtain ⟨t, ht, htv⟩ := h (Fin.rev y) (Fin.rev x) (Fin.rev v) hy0 hx0 hv1 hv2
  refine ⟨t, ht, ?_⟩
  have h1 : (Fin.revPerm (n := m + 1) * ρ) t = Fin.revPerm (n := m + 1) (ρ t) :=
    Equiv.Perm.mul_apply _ _ _
  rw [h1, htv, Fin.revPerm_apply, Fin.rev_rev]

/-! ## The main induction -/

/-- If the prefix minimum sits at the last prefix slot `u`, the value is
already forced by the outer induction (or by extremality at `u.val = 0`). -/
theorem hz_of_min_at_end {c : Equiv.Perm (Fin (m + 1)) → K}
    {ρ : Equiv.Perm (Fin (m + 1))} {u ℓ' : Fin (m + 1)}
    (houter : ∀ (ρ : Equiv.Perm (Fin (m + 1))) (u' : Fin (m + 1)),
      u'.val < u.val → (∀ j : Fin (m + 1), u'.val < j.val → ext ρ j) →
      IntervalAt ρ u' → c ρ = 0)
    (h0 : ∀ π, Extremal π → c π = 0)
    (hℓ' : ℓ' = u) (hmin : IsMinSlot ρ u ℓ')
    (hext : ∀ j, u.val < j.val → ext ρ j) : c ρ = 0 := by
  by_cases hu0 : u.val = 0
  · apply h0
    intro j
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · left
      intro t ht
      have htval : t.val ≤ j.val := Fin.le_iff_val_le_val.1 ht
      have hteq : t = j := Fin.ext (by omega)
      rw [hteq]
    · exact hext j (by omega)
  · set u' := predSlot u hu0 with hu'def
    have hu'val : u'.val = u.val - 1 := predSlot_val u hu0
    have hext' : ∀ j : Fin (m + 1), u'.val < j.val → ext ρ j := by
      intro j hj
      have hjge : u.val ≤ j.val := by omega
      rcases eq_or_lt_of_le hjge with hjeq | hjlt
      · have hjeq' : j = u := Fin.ext hjeq.symm
        subst hjeq'
        left
        intro t ht
        rw [← hℓ']
        exact hmin.2 t ht
      · exact hext j hjlt
    have hint' : IntervalAt ρ u' :=
      interval_aux hext' (m - u'.val) u' (by
        have := u'.isLt
        omega) le_rfl
    exact houter ρ u' (by omega) hext' hint'

/-- Auxiliary induction inside a fixed prefix threshold `u`. The measure mixes
the slot count after the prefix minimum with the remaining value room
`prefMaxVal - a`, where `a` is the largest letter after the minimum. -/
theorem eq_zero_aux :
    ∀ (N : ℕ) (c : Equiv.Perm (Fin (m + 1)) → K), SwapCond c →
    (∀ π, Extremal π → c π = 0) →
    ∀ (π : Equiv.Perm (Fin (m + 1))) (u ℓ a : Fin (m + 1)),
    (∀ (ρ : Equiv.Perm (Fin (m + 1))) (u' : Fin (m + 1)) (c' : Equiv.Perm (Fin (m + 1)) → K),
      u'.val < u.val → (∀ j, u'.val < j.val → ext ρ j) → IntervalAt ρ u' →
      SwapCond c' → (∀ π, Extremal π → c' π = 0) → c' ρ = 0) →
    (∀ j, u.val < j.val → ext π j) → IntervalAt π u → IsMinSlot π u ℓ →
    (∀ t, ℓ < t → t ≤ u → π t ≤ a) → (∃ t, ℓ < t ∧ t ≤ u ∧ π t = a) →
    slotsAfter ℓ u * (m + 2) + (prefMaxVal π u - a.val) = N → c π = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro c hc h0 π u ℓ a houter hext hint hmin ha_max ha_exists hN
    obtain ⟨s, hℓs, hsu, hsa⟩ := ha_exists
    obtain ⟨r, hru, hmaxr⟩ := exists_max_slot π u
    have houter_c : ∀ (ρ : Equiv.Perm (Fin (m + 1))) (u' : Fin (m + 1)),
        u'.val < u.val → (∀ j : Fin (m + 1), u'.val < j.val → ext ρ j) →
        IntervalAt ρ u' → c ρ = 0 :=
      fun ρ u' hu he hi => houter ρ u' c hu he hi hc h0
    -- the generic "min slot at u" closer, for this c (used for π* variants)
    have hz_c : ∀ (ρ : Equiv.Perm (Fin (m + 1))) (ℓ' : Fin (m + 1)),
        ℓ' = u → IsMinSlot ρ u ℓ' → (∀ j, u.val < j.val → ext ρ j) → c ρ = 0 :=
      fun ρ ℓ' hℓe hmn he => hz_of_min_at_end houter_c h0 hℓe hmn he
    by_cases hcase : a = π r
    · -- a is the prefix maximum: switch to the reversed problem
      have hmaxs : IsMaxSlot π u s := by
        refine ⟨hsu, fun t ht => ?_⟩
        have h1 : π t ≤ π r := hmaxr t ht
        rw [hsa, hcase]
        exact h1
      -- reversed permutation ρ := rev * π, function c' := c ∘ rev*
      set c' : Equiv.Perm (Fin (m + 1)) → K := fun ρ => c (Fin.revPerm (n := m + 1) * ρ) with hc'def
      have hc' : SwapCond c' :=
        SwapCond.of_mirror_rev (MirrorCond.of_swapCond hc)
      have h0' : ∀ ρ, Extremal ρ → c' ρ = 0 := by
        intro ρ hρ
        have hρrev : Extremal (Fin.revPerm (n := m + 1) * ρ) := by
          intro j
          exact ext_rev (hρ j)
        exact h0 _ hρrev
      set ρ := Fin.revPerm (n := m + 1) * π with hρdef
      have hmin' : IsMinSlot ρ u s := isMinSlot_rev hmaxs
      have hext' : ∀ j, u.val < j.val → ext ρ j :=
        fun j hj => ext_rev (hext j hj)
      have hint' : IntervalAt ρ u := hint.rev
      have hgoal : c' ρ = 0 → c π = 0 := by
        intro h
        have h2 : Fin.revPerm (n := m + 1) * ρ = π := by
          rw [hρdef, ← mul_assoc]
          ext t
          simp [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev]
        have h3 : c' ρ = c π := by rw [hc'def]; simp only []; rw [h2]
        rw [h3] at h
        exact h
      apply hgoal
      -- slots after r in ρ equal slotsAfter s u counted in π; compare measures
      by_cases hslot0 : slotsAfter s u = 0
      · have hsu_eq : s.val = u.val := by
          have h1 : slotsAfter s u = u.val - s.val := slotsAfter_eq hsu
          omega
        have hreq : s = u := Fin.ext hsu_eq
        exact hz_of_min_at_end (fun ρ' u' hu he hi =>
          houter ρ' u' c' hu he hi hc' h0') h0' hreq hmin' hext'
      · -- pick a' = max letter after r in ρ
        have hcard_pos : 0 < slotsAfter s u := Nat.pos_of_ne_zero hslot0
        have hfilter_ne : ((Finset.Iic u).filter (fun t => s < t)).Nonempty := by
          have hpos2 : 0 < ((Finset.Iic u).filter (fun t => s < t)).card := hcard_pos
          exact Finset.card_pos.1 hpos2
        obtain ⟨s', hs'mem, hs'max⟩ := Finset.exists_max_image
          ((Finset.Iic u).filter (fun t => s < t)) (fun t => ρ t) hfilter_ne
        rw [Finset.mem_filter, Finset.mem_Iic] at hs'mem
        obtain ⟨hsu', hss'⟩ := hs'mem
        set a' := ρ s' with ha'def
        have hN' : slotsAfter s u * (m + 2) + (prefMaxVal ρ u - a'.val) < N := by
          have hle1 : slotsAfter s u ≤ slotsAfter ℓ u - 1 := by
            have e1 : slotsAfter s u = u.val - s.val := slotsAfter_eq hsu
            have e2 : slotsAfter ℓ u = u.val - ℓ.val := slotsAfter_eq hmin.1
            have hlt : ℓ.val < s.val := Fin.lt_iff_val_lt_val.1 hℓs
            omega
          have hle2 : prefMaxVal ρ u ≤ m := prefMaxVal_le ρ u
          have hNge : slotsAfter ℓ u * (m + 2) ≤ N := by
            rw [← hN]; exact Nat.le_add_right _ _
          have hS1 : slotsAfter ℓ u ≥ 1 := by
            have e2 : slotsAfter ℓ u = u.val - ℓ.val := slotsAfter_eq hmin.1
            have h1 := Fin.lt_iff_val_lt_val.1 hℓs
            omega
          calc slotsAfter s u * (m + 2) + (prefMaxVal ρ u - a'.val)
              ≤ (slotsAfter ℓ u - 1) * (m + 2) + m := by
                have ha'nn : 0 ≤ a'.val := Nat.zero_le _
                have hpm : prefMaxVal ρ u - a'.val ≤ m := by omega
                have hmul : slotsAfter s u * (m + 2) ≤ (slotsAfter ℓ u - 1) * (m + 2) :=
                  Nat.mul_le_mul_right _ hle1
                exact Nat.add_le_add hmul hpm
            _ < slotsAfter ℓ u * (m + 2) := by
                have hS1' : slotsAfter ℓ u ≥ 1 := hS1
                have hcalc : (slotsAfter ℓ u - 1) * (m + 2) =
                    slotsAfter ℓ u * (m + 2) - (m + 2) := by
                  rw [Nat.sub_mul, Nat.one_mul]
                have hge : m + 2 ≤ slotsAfter ℓ u * (m + 2) := by
                  have h1 := Nat.mul_le_mul_right (m + 2) hS1'
                  simpa using h1
                omega
            _ ≤ N := hNge
        exact ih _ hN' c' hc' h0' ρ u s a' houter hext' hint' hmin'
          (fun t hst htu => hs'max t (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 htu, hst⟩))
          ⟨s', hss', hsu', rfl⟩ rfl
    · -- a < prefix maximum: the raising step
      have ha_lt : a.val < (π r).val := by
        have h1 : a ≤ π r := by
          rw [← hsa]
          exact hmaxr s hsu
        have h2 : a ≠ π r := hcase
        have h3 : a.val ≤ (π r).val := Fin.le_iff_val_le_val.1 h1
        have h4 : a.val ≠ (π r).val := by
          intro hv
          apply h2
          exact Fin.ext hv
        omega
      have ha'_lt_m : a.val + 1 < m + 1 := by
        have h1 := (π r).isLt
        omega
      set a' : Fin (m + 1) := ⟨a.val + 1, ha'_lt_m⟩ with ha'def
      have ha'val : a'.val = a.val + 1 := rfl
      -- slot of a' is before ℓ
      obtain ⟨i, hi⟩ := π.surjective a'
      have hiu : i ≤ u := by
        have h1 : ∃ t ≤ u, π t = a' := by
          apply hint a (π r) a'
          · exact ⟨s, hsu, hsa⟩
          · exact ⟨r, hru, rfl⟩
          · rw [Fin.le_iff_val_le_val]; omega
          · rw [Fin.le_iff_val_le_val]; omega
        obtain ⟨t, ht, htv⟩ := h1
        have : t = i := π.injective (by rw [htv, hi])
        rwa [this] at ht
      have hπℓ_le_a : π ℓ ≤ a := by
        have h1 := hmin.2 s hsu
        rwa [hsa] at h1
      have hπℓ_ne_a : π ℓ ≠ a := by
        intro he
        have h1 : ℓ = s := π.injective (by rw [he, hsa])
        have h2 := Fin.lt_iff_val_lt_val.1 hℓs
        rw [h1] at h2
        exact lt_irrefl _ h2
      have hπℓ_lt_a : π ℓ < a := lt_of_le_of_ne hπℓ_le_a hπℓ_ne_a
      have hiℓ : i < ℓ := by
        rcases lt_trichotomy i ℓ with h' | h' | h'
        · exact h'
        · exfalso
          have h1 : π i = π ℓ := by rw [h']
          rw [← h1, hi] at hπℓ_lt_a
          have hv := Fin.lt_iff_val_lt_val.1 hπℓ_lt_a
          rw [ha'val] at hv
          omega
        · exfalso
          have h1 : π i ≤ a := ha_max i h' hiu
          rw [hi] at h1
          have hv := Fin.le_iff_val_le_val.1 h1
          rw [ha'val] at hv
          omega
      have his_lt : i < s := lt_trans hiℓ hℓs
      -- the three permutations from (S)
      set πmin := Equiv.swap (π i) (π s) * π with hπmindef
      set πmoved := π * move s ℓ with hπmoveddef
      set πstar := Equiv.swap (π i) (π s) * πmoved with hπstardef
      have hpmove_at : ∀ t, πstar t = Equiv.swap (π i) (π s) (πmoved t) :=
        fun t => Equiv.Perm.mul_apply _ _ _
      have hπmin_at : ∀ t, πmin t = Equiv.swap (π i) (π s) (π t) :=
        fun t => Equiv.Perm.mul_apply _ _ _
      have hπmoved_at : ∀ t, πmoved t = π (move s ℓ t) :=
        fun t => Equiv.Perm.mul_apply _ _ _
      -- c πmin = 0
      have hmin_min : IsMinSlot πmin u ℓ := by
        refine ⟨hmin.1, fun t ht => ?_⟩
        have hπℓ_swap : πmin ℓ = π ℓ := by
          rw [hπmin_at]
          apply Equiv.swap_apply_of_ne_of_ne
          · intro he
            have hv := congrArg Fin.val he
            rw [hi] at hv
            have hv2 := Fin.lt_iff_val_lt_val.1 hπℓ_lt_a
            rw [ha'val] at hv
            omega
          · intro he
            exact hπℓ_ne_a (he.trans hsa)
        rw [hπℓ_swap, hπmin_at]
        rcases swap_cases (π i) (π s) (π t) with h | h | h
        · rw [h]
          exact hmin.2 t ht
        · rw [h, hi]
          exact le_of_lt (lt_of_le_of_lt hπℓ_le_a (by
            rw [Fin.lt_iff_val_lt_val]
            omega))
        · rw [h, hsa]
          exact hπℓ_le_a
      have hmax_min : ∀ t, ℓ < t → t ≤ u → πmin t ≤ a' := by
        intro t hℓt ht
        rw [hπmin_at]
        rcases swap_cases (π i) (π s) (π t) with h | h | h
        · rw [h]
          have h1 : π t ≤ a := ha_max t hℓt ht
          rw [Fin.le_iff_val_le_val]
          have hv := Fin.le_iff_val_le_val.1 h1
          rw [ha'val]
          omega
        · rw [h, hi]
        · rw [h, hsa]
          rw [Fin.le_iff_val_le_val, ha'val]
          omega
      have hexists_min : ∃ t, ℓ < t ∧ t ≤ u ∧ πmin t = a' := by
        refine ⟨s, hℓs, hsu, ?_⟩
        have h1 : πmin s = π i := by
          rw [hπmin_at]
          exact Equiv.swap_apply_right _ _
        rw [h1, hi]
      have hpm_eq : prefMaxVal π u = (π r).val := by
        obtain ⟨r0, hr0u, hr0val, hr0max⟩ := exists_prefMax_slot π u
        have h1 : (π r).val ≤ (π r0).val := hr0max r hru
        have h2 : (π r0).val ≤ (π r).val := by
          have h3 := hmaxr r0 hr0u
          exact Fin.le_iff_val_le_val.1 h3
        have h4 : (π r).val = (π r0).val := le_antisymm h1 h2
        rw [h4, hr0val]
      have hNmin : slotsAfter ℓ u * (m + 2) + (prefMaxVal πmin u - a'.val) < N := by
        have h1 : prefMaxVal πmin u = (π r).val := by
          rw [prefMaxVal_swap ⟨i, hiu, rfl⟩ ⟨s, hsu, rfl⟩]
          exact hpm_eq
        rw [h1, ha'val]
        omega
      have hcmin0 : c πmin = 0 :=
        ih _ hNmin c hc h0 πmin u ℓ a' houter
          (fun j hj => ext_swap_preserve hext ⟨i, hiu, rfl⟩ ⟨s, hsu, rfl⟩ j hj)
          (hint.swap ⟨i, hiu, rfl⟩ ⟨s, hsu, rfl⟩)
          hmin_min hmax_min hexists_min rfl
      -- the moved permutation
      have hmove_i : move s ℓ i = i :=
        move_eq_self_of_lt (Fin.lt_iff_val_lt_val.1 hiℓ) (Fin.lt_iff_val_lt_val.1 his_lt)
      have hπmoved_i : πmoved i = π i := by
        rw [hπmoved_at, hmove_i]
      have hπmoved_ℓ : πmoved ℓ = π s := move_at π s ℓ
      obtain ⟨ℓ', hmin_moved, hℓ'val, hℓ'u⟩ := isMinSlot_move_self hmin hℓs hsu
      have hπmoved_ℓ' : πmoved ℓ' = π ℓ := by
        rw [hπmoved_at]
        congr 1
        apply Fin.ext
        have hne : ℓ' ≠ ℓ := by
          intro he
          have hv := congrArg Fin.val he
          omega
        have hv1 : ℓ.val < s.val := Fin.lt_iff_val_lt_val.1 hℓs
        rw [move_val, if_neg hne, if_neg (by omega), if_pos (by omega), hℓ'val]
        omega
      have hext_moved : ∀ j, u.val < j.val → ext πmoved j :=
        fun j hj => ext_move_preserve hext hsu hmin.1 j hj
      have hint_moved : IntervalAt πmoved u := hint.move hsu hmin.1
      have hslots_moved : slotsAfter ℓ' u = slotsAfter ℓ u - 1 := by
        rw [slotsAfter_eq hℓ'u, slotsAfter_eq hmin.1, hℓ'val]
        have hv1 : ℓ.val < s.val := Fin.lt_iff_val_lt_val.1 hℓs
        have hv2 := Fin.le_iff_val_le_val.1 hsu
        omega
      have hslots_pos : 1 ≤ slotsAfter ℓ u := by
        rw [slotsAfter_eq hmin.1]
        have hv1 : ℓ.val < s.val := Fin.lt_iff_val_lt_val.1 hℓs
        have hv2 := Fin.le_iff_val_le_val.1 hsu
        omega
      have hpm_moved : prefMaxVal πmoved u = prefMaxVal π u :=
        prefMaxVal_move hsu hmin.1
      have hcmoved0 : c πmoved = 0 := by
        by_cases hsz : slotsAfter ℓ' u = 0
        · have hℓ'u_eq : ℓ' = u := by
            apply Fin.ext
            have h1 : slotsAfter ℓ' u = u.val - ℓ'.val := slotsAfter_eq hℓ'u
            omega
          exact hz_c πmoved ℓ' hℓ'u_eq hmin_moved hext_moved
        · have hfilter_ne : ((Finset.Iic u).filter (fun t => ℓ' < t)).Nonempty := by
            have hpos : 0 < slotsAfter ℓ' u := Nat.pos_of_ne_zero hsz
            exact Finset.card_pos.1 hpos
          obtain ⟨sm, hsmem, hsmax⟩ := Finset.exists_max_image
            ((Finset.Iic u).filter (fun t => ℓ' < t)) (fun t => πmoved t) hfilter_ne
          rw [Finset.mem_filter, Finset.mem_Iic] at hsmem
          obtain ⟨hsmu, hℓ'sm⟩ := hsmem
          have hN' : slotsAfter ℓ' u * (m + 2) +
              (prefMaxVal πmoved u - (πmoved sm).val) < N := by
            have hpmle : prefMaxVal πmoved u ≤ m := prefMaxVal_le πmoved u
            have hNge : slotsAfter ℓ u * (m + 2) ≤ N := by
              rw [← hN]
              exact Nat.le_add_right _ _
            have hdiff : prefMaxVal πmoved u - (πmoved sm).val ≤ m :=
              Nat.sub_le_of_le_add (by omega)
            rw [hslots_moved]
            have hcalc : (slotsAfter ℓ u - 1) * (m + 2) =
                slotsAfter ℓ u * (m + 2) - (m + 2) := by
              rw [Nat.sub_mul, Nat.one_mul]
            have hge : m + 2 ≤ slotsAfter ℓ u * (m + 2) := by
              have h1 := Nat.mul_le_mul_right (m + 2) hslots_pos
              simpa using h1
            omega
          exact ih _ hN' c hc h0 πmoved u ℓ' (πmoved sm) houter hext_moved hint_moved
            hmin_moved
            (fun t hℓ't htu => hsmax t (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 htu, hℓ't⟩))
            ⟨sm, hℓ'sm, hsmu, rfl⟩ rfl
      -- the starred permutation
      have hmin_star : IsMinSlot πstar u ℓ' := by
        refine ⟨hℓ'u, fun t ht => ?_⟩
        have hπℓ'ne1 : π ℓ ≠ π i := by
          intro he
          have hv := congrArg Fin.val he
          rw [hi] at hv
          have hv2 := Fin.lt_iff_val_lt_val.1 hπℓ_lt_a
          rw [ha'val] at hv
          omega
        have hπℓ'ne2 : π ℓ ≠ π s := by
          intro he
          exact hπℓ_ne_a (by rw [he, hsa])
        have hstar_ℓ' : πstar ℓ' = π ℓ := by
          rw [hpmove_at, hπmoved_ℓ']
          exact Equiv.swap_apply_of_ne_of_ne hπℓ'ne1 hπℓ'ne2
        rw [hstar_ℓ', hpmove_at]
        rcases swap_cases (π i) (π s) (πmoved t) with h | h | h
        · rw [h, ← hπmoved_ℓ']
          exact hmin_moved.2 t ht
        · rw [h, hi]
          rw [Fin.le_iff_val_le_val, ha'val]
          have hv := Fin.lt_iff_val_lt_val.1 hπℓ_lt_a
          omega
        · rw [h, hsa]
          exact hπℓ_le_a
      have hext_star : ∀ j, u.val < j.val → ext πstar j :=
        fun j hj => ext_swap_preserve hext_moved ⟨i, hiu, hπmoved_i⟩ ⟨ℓ, hmin.1, by rw [hπmoved_ℓ]⟩ j hj
      have hint_star : IntervalAt πstar u :=
        hint_moved.swap ⟨i, hiu, hπmoved_i⟩ ⟨ℓ, hmin.1, by rw [hπmoved_ℓ]⟩
      have hcstar0 : c πstar = 0 := by
        by_cases hsz : slotsAfter ℓ' u = 0
        · have hℓ'u_eq : ℓ' = u := by
            apply Fin.ext
            have h1 : slotsAfter ℓ' u = u.val - ℓ'.val := slotsAfter_eq hℓ'u
            omega
          exact hz_c πstar ℓ' hℓ'u_eq hmin_star hext_star
        · have hfilter_ne : ((Finset.Iic u).filter (fun t => ℓ' < t)).Nonempty := by
            have hpos : 0 < slotsAfter ℓ' u := Nat.pos_of_ne_zero hsz
            exact Finset.card_pos.1 hpos
          obtain ⟨sm, hsmem, hsmax⟩ := Finset.exists_max_image
            ((Finset.Iic u).filter (fun t => ℓ' < t)) (fun t => πstar t) hfilter_ne
          rw [Finset.mem_filter, Finset.mem_Iic] at hsmem
          obtain ⟨hsmu, hℓ'sm⟩ := hsmem
          have hpm_star : prefMaxVal πstar u = prefMaxVal π u := by
            rw [prefMaxVal_swap ⟨i, hiu, hπmoved_i⟩ ⟨ℓ, hmin.1, by rw [hπmoved_ℓ]⟩]
            exact hpm_moved
          have hN' : slotsAfter ℓ' u * (m + 2) +
              (prefMaxVal πstar u - (πstar sm).val) < N := by
            have hpmle : prefMaxVal πstar u ≤ m := prefMaxVal_le πstar u
            have hNge : slotsAfter ℓ u * (m + 2) ≤ N := by
              rw [← hN]
              exact Nat.le_add_right _ _
            have hdiff : prefMaxVal πstar u - (πstar sm).val ≤ m :=
              Nat.sub_le_of_le_add (by omega)
            rw [hslots_moved]
            have hcalc : (slotsAfter ℓ u - 1) * (m + 2) =
                slotsAfter ℓ u * (m + 2) - (m + 2) := by
              rw [Nat.sub_mul, Nat.one_mul]
            have hge : m + 2 ≤ slotsAfter ℓ u * (m + 2) := by
              have h1 := Nat.mul_le_mul_right (m + 2) hslots_pos
              simpa using h1
            omega
          exact ih _ hN' c hc h0 πstar u ℓ' (πstar sm) houter hext_star hint_star
            hmin_star
            (fun t hℓ't htu => hsmax t (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 htu, hℓ't⟩))
            ⟨sm, hℓ'sm, hsmu, rfl⟩ rfl
      -- conclude via (S)
      have hAdj : (π i : ℕ) = π s + 1 := by
        rw [hi, hsa, ha'val]
      have hS := hc π i s ℓ his_lt hiℓ hAdj
      rw [← hπmoveddef, ← hπmindef, ← hπstardef, hcmin0, hcmoved0, hcstar0] at hS
      simpa using hS

/-! ## The main theorem -/

/-- A function satisfying (S) that vanishes on all extremal permutations
vanishes everywhere. -/
theorem eq_zero_of_extremal {c : Equiv.Perm (Fin (m + 1)) → K}
    (hc : SwapCond c) (h0 : ∀ π, Extremal π → c π = 0) : c = 0 := by
  have key : ∀ (t : ℕ) (ρ : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1)),
      u.val = t → (∀ j, u.val < j.val → ext ρ j) →
      ∀ (c' : Equiv.Perm (Fin (m + 1)) → K), SwapCond c' →
      (∀ π, Extremal π → c' π = 0) → c' ρ = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ihn =>
      intro ρ u hu hext c' hc' h0'
      have hint : IntervalAt ρ u :=
        interval_aux hext (m - u.val) u
          (Nat.add_sub_cancel' (Nat.le_of_lt_succ u.isLt)) le_rfl
      obtain ⟨ℓ, hmin⟩ := exists_min_slot ρ u
      by_cases hsz : slotsAfter ℓ u = 0
      · have hℓu : ℓ.val = u.val := by
          have h1 : slotsAfter ℓ u = u.val - ℓ.val := slotsAfter_eq hmin.1
          have hle : ℓ.val ≤ u.val := Fin.le_iff_val_le_val.1 hmin.1
          omega
        have hℓeq : ℓ = u := Fin.ext hℓu
        have houter' : ∀ (ρ' : Equiv.Perm (Fin (m + 1))) (u' : Fin (m + 1)),
            u'.val < u.val → (∀ j, u'.val < j.val → ext ρ' j) →
            IntervalAt ρ' u' → c' ρ' = 0 := by
          intro ρ' u' hu' he' hi'
          exact ihn u'.val (by omega) ρ' u' rfl he' c' hc' h0'
        exact hz_of_min_at_end houter' h0' hℓeq hmin hext
      · have hfilter_ne : ((Finset.Iic u).filter (fun t => ℓ < t)).Nonempty := by
          have hpos : 0 < slotsAfter ℓ u := Nat.pos_of_ne_zero hsz
          exact Finset.card_pos.1 hpos
        obtain ⟨s, hsmem, hsmax⟩ := Finset.exists_max_image
          ((Finset.Iic u).filter (fun t => ℓ < t)) (fun t => ρ t) hfilter_ne
        rw [Finset.mem_filter, Finset.mem_Iic] at hsmem
        obtain ⟨hsu, hℓs⟩ := hsmem
        have houter : ∀ (ρ' : Equiv.Perm (Fin (m + 1))) (u' : Fin (m + 1))
            (c'' : Equiv.Perm (Fin (m + 1)) → K),
            u'.val < u.val → (∀ j, u'.val < j.val → ext ρ' j) → IntervalAt ρ' u' →
            SwapCond c'' → (∀ π, Extremal π → c'' π = 0) → c'' ρ' = 0 := by
          intro ρ' u' c'' hu' he' hi' hc'' h0''
          exact ihn u'.val (by omega) ρ' u' rfl he' c'' hc'' h0''
        exact eq_zero_aux _ c' hc' h0' ρ u ℓ (ρ s) houter hext hint hmin
          (fun t hℓt htu => hsmax t (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 htu, hℓt⟩))
          ⟨s, hℓs, hsu, rfl⟩ rfl
  funext π
  have hlast : (Fin.last m).val = m := Fin.val_last m
  have h := key m π (Fin.last m) hlast
    (fun j hj => by
      have := j.isLt
      omega) c hc h0
  simpa using h

/-! ## Counting extremal permutations -/

/-- The last letter of an extremal permutation is the global minimum or maximum. -/
theorem last_val {π : Equiv.Perm (Fin (m + 1))} (hπ : Extremal π) :
    π (Fin.last m) = 0 ∨ π (Fin.last m) = Fin.last m := by
  rcases hπ (Fin.last m) with hmin | hmax
  · left
    have h1 := hmin (π.symm 0) le_top
    rw [Equiv.apply_symm_apply] at h1
    exact le_antisymm h1 (Fin.zero_le _)
  · right
    have h1 := hmax (π.symm (Fin.last m)) le_top
    rw [Equiv.apply_symm_apply] at h1
    exact le_antisymm (Fin.le_last _) h1

/-- Dropping the last letter of an extremal permutation (with values relabeled
into `Fin (m+1)`) gives an extremal permutation of one size less. -/
theorem exists_dropLast {π : Equiv.Perm (Fin (m + 2))} (hπ : Extremal π) :
    ∃ (σ : Equiv.Perm (Fin (m + 1))) (b : Bool),
      Extremal σ ∧
      (∀ t : Fin (m + 1), (if b then (σ t).val = (π t.castSucc).val
         else (σ t).val + 1 = (π t.castSucc).val)) ∧
      (b = true ↔ π (Fin.last (m + 1)) = Fin.last (m + 1)) := by
  have hlast := last_val (m := m + 1) hπ
  by_cases hb : π (Fin.last (m + 1)) = Fin.last (m + 1)
  · -- b = true: values unchanged
    have hlt : ∀ t : Fin (m + 1), (π t.castSucc).val < m + 1 := by
      intro t
      have hle : (π t.castSucc).val ≤ m + 1 := Nat.le_of_lt_succ (π t.castSucc).isLt
      have hne : (π t.castSucc).val ≠ m + 1 := by
        intro hv
        have h1 : π t.castSucc = Fin.last (m + 1) := Fin.ext hv
        have h2 : t.castSucc = Fin.last (m + 1) := π.injective (by rw [h1, hb])
        have hv2 := congrArg Fin.val h2
        simp only [Fin.val_last, Fin.val_castSucc] at hv2
        have := t.isLt
        omega
      omega
    set f : Fin (m + 1) → Fin (m + 1) := fun t => ⟨(π t.castSucc).val, hlt t⟩ with hfdef
    have hinj : Function.Injective f := by
      intro t1 t2 h
      have h1 : π t1.castSucc = π t2.castSucc := by
        apply Fin.ext
        have hv := congrArg Fin.val h
        exact hv
      have h2 : t1.castSucc = t2.castSucc := π.injective h1
      exact Fin.castSucc_injective _ h2
    refine ⟨Equiv.ofBijective f (hinj.bijective_of_finite), true, ?_, ?_, ?_⟩
    · intro j
      obtain h | h := hπ j.castSucc
      · left
        intro t ht
        have ht' : t.castSucc ≤ j.castSucc := by
          rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc]
          have hv := Fin.le_iff_val_le_val.1 ht
          omega
        have h1 := h t.castSucc ht'
        have e1 : (Equiv.ofBijective f (hinj.bijective_of_finite)) j = f j := rfl
        have e2 : (Equiv.ofBijective f (hinj.bijective_of_finite)) t = f t := rfl
        rw [e1, e2]
        show f j ≤ f t
        rw [Fin.le_iff_val_le_val]
        have hv := Fin.le_iff_val_le_val.1 h1
        exact hv
      · right
        intro t ht
        have ht' : t.castSucc ≤ j.castSucc := by
          rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc]
          have hv := Fin.le_iff_val_le_val.1 ht
          omega
        have h1 := h t.castSucc ht'
        have e1 : (Equiv.ofBijective f (hinj.bijective_of_finite)) j = f j := rfl
        have e2 : (Equiv.ofBijective f (hinj.bijective_of_finite)) t = f t := rfl
        rw [e1, e2]
        show f t ≤ f j
        rw [Fin.le_iff_val_le_val]
        have hv := Fin.le_iff_val_le_val.1 h1
        exact hv
    · intro t
      simp only [Equiv.ofBijective_apply]
      rfl
    · simp [hb]
  · -- b = false: last letter is 0, values shift down by 1
    have hlast0 : π (Fin.last (m + 1)) = 0 := by
      rcases hlast with h | h
      · exact h
      · exact absurd h hb
    have hlt : ∀ t : Fin (m + 1), (π t.castSucc).val - 1 < m + 1 ∧ 1 ≤ (π t.castSucc).val := by
      intro t
      have hne : π t.castSucc ≠ 0 := by
        intro he
        have h1 : t.castSucc = Fin.last (m + 1) :=
          π.injective (by rw [he, hlast0])
        have hv := congrArg Fin.val h1
        simp only [Fin.val_last, Fin.val_castSucc] at hv
        have := t.isLt
        omega
      have hge : 1 ≤ (π t.castSucc).val := by
        by_contra hc
        have h0v : (π t.castSucc).val = 0 := by omega
        exact hne (Fin.ext h0v)
      have hle : (π t.castSucc).val ≤ m + 1 := Nat.le_of_lt_succ (π t.castSucc).isLt
      exact ⟨by omega, hge⟩
    set f : Fin (m + 1) → Fin (m + 1) := fun t => ⟨(π t.castSucc).val - 1, (hlt t).1⟩ with hfdef
    have hinj : Function.Injective f := by
      intro t1 t2 h
      have h1 : π t1.castSucc = π t2.castSucc := by
        apply Fin.ext
        have hv := congrArg Fin.val h
        have hge1 := (hlt t1).2
        have hge2 := (hlt t2).2
        simp only [hfdef] at hv
        omega
      have h2 : t1.castSucc = t2.castSucc := π.injective h1
      exact Fin.castSucc_injective _ h2
    refine ⟨Equiv.ofBijective f (hinj.bijective_of_finite), false, ?_, ?_, ?_⟩
    · intro j
      obtain h | h := hπ j.castSucc
      · left
        intro t ht
        have ht' : t.castSucc ≤ j.castSucc := by
          rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc]
          have hv := Fin.le_iff_val_le_val.1 ht
          omega
        have h1 := h t.castSucc ht'
        have e1 : (Equiv.ofBijective f (hinj.bijective_of_finite)) j = f j := rfl
        have e2 : (Equiv.ofBijective f (hinj.bijective_of_finite)) t = f t := rfl
        rw [e1, e2]
        show f j ≤ f t
        rw [Fin.le_iff_val_le_val]
        have hv := Fin.le_iff_val_le_val.1 h1
        have hge1 := (hlt j).2
        have hge2 := (hlt t).2
        have efj : (f j).val = (π j.castSucc).val - 1 := rfl
        have eft : (f t).val = (π t.castSucc).val - 1 := rfl
        rw [efj, eft]
        omega
      · right
        intro t ht
        have ht' : t.castSucc ≤ j.castSucc := by
          rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc]
          have hv := Fin.le_iff_val_le_val.1 ht
          omega
        have h1 := h t.castSucc ht'
        have e1 : (Equiv.ofBijective f (hinj.bijective_of_finite)) j = f j := rfl
        have e2 : (Equiv.ofBijective f (hinj.bijective_of_finite)) t = f t := rfl
        rw [e1, e2]
        show f t ≤ f j
        rw [Fin.le_iff_val_le_val]
        have hv := Fin.le_iff_val_le_val.1 h1
        have hge1 := (hlt j).2
        have hge2 := (hlt t).2
        have efj : (f j).val = (π j.castSucc).val - 1 := rfl
        have eft : (f t).val = (π t.castSucc).val - 1 := rfl
        rw [efj, eft]
        omega
    · intro t
      simp only [Equiv.ofBijective_apply]
      have hge := (hlt t).2
      have eft : (f t).val = (π t.castSucc).val - 1 := rfl
      show (f t).val + 1 = (π t.castSucc).val
      rw [eft]
      omega
    · simp [hb]

/-- Extending an extremal permutation by a new minimum or maximum last letter. -/
theorem exists_extend {σ : Equiv.Perm (Fin (m + 1))} (hσ : Extremal σ) (b : Bool) :
    ∃ (π : Equiv.Perm (Fin (m + 2))),
      Extremal π ∧
      (∀ t : Fin (m + 1), (if b then (σ t).val = (π t.castSucc).val
         else (σ t).val + 1 = (π t.castSucc).val)) ∧
      (π (Fin.last (m + 1)) = if b then Fin.last (m + 1) else 0) := by
  -- g : Fin (m+2) -> Fin (m+2)
  set g : Fin (m + 2) → Fin (m + 2) := fun t =>
    if ht : t.val < m + 1 then
      (if b then (σ ⟨t.val, ht⟩).castSucc else ⟨(σ ⟨t.val, ht⟩).val + 1, by
        have := (σ ⟨t.val, ht⟩).isLt
        omega⟩)
    else if b then Fin.last (m + 1) else 0 with hgdef
  have hg_cast : ∀ t : Fin (m + 1), g t.castSucc =
      (if b then (σ t).castSucc else ⟨(σ t).val + 1, by
        have := (σ t).isLt
        omega⟩) := by
    intro t
    simp only [hgdef, Fin.val_castSucc]
    rw [dif_pos t.isLt]
  have hg_last : g (Fin.last (m + 1)) = (if b then Fin.last (m + 1) else 0) := by
    simp only [hgdef]
    rw [dif_neg (by simp [Fin.val_last])]
  have hinj : Function.Injective g := by
    intro t1 t2 h
    by_cases h1 : t1.val < m + 1
    · by_cases h2 : t2.val < m + 1
      · -- both in cast range
        have e1 : g t1 = (if b then (σ ⟨t1.val, h1⟩).castSucc else
            ⟨(σ ⟨t1.val, h1⟩).val + 1, by have := (σ ⟨t1.val, h1⟩).isLt; omega⟩) := by
          simp only [hgdef]; exact dif_pos h1
        have e2 : g t2 = (if b then (σ ⟨t2.val, h2⟩).castSucc else
            ⟨(σ ⟨t2.val, h2⟩).val + 1, by have := (σ ⟨t2.val, h2⟩).isLt; omega⟩) := by
          simp only [hgdef]; exact dif_pos h2
        rw [e1, e2] at h
        have hσ : σ ⟨t1.val, h1⟩ = σ ⟨t2.val, h2⟩ := by
          cases b with
          | false =>
            apply Fin.ext
            have hv := congrArg Fin.val h
            have hv2 : (σ ⟨t1.val, h1⟩).val + 1 = (σ ⟨t2.val, h2⟩).val + 1 := hv
            omega
          | true =>
            have h1' : (σ ⟨t1.val, h1⟩).castSucc = (σ ⟨t2.val, h2⟩).castSucc := by
              simpa using h
            exact Fin.castSucc_injective _ h1'
        have hvals : t1.val = t2.val := by
          have h3 : (⟨t1.val, h1⟩ : Fin (m + 1)) = ⟨t2.val, h2⟩ := σ.injective hσ
          exact congrArg (fun x : Fin (m + 1) => x.val) h3
        exact Fin.ext hvals
      · -- t2 = last
        have ht2 : t2 = Fin.last (m + 1) := by
          apply Fin.ext
          have hle := Nat.le_of_lt_succ t2.isLt
          have hgt : m + 1 ≤ t2.val := by omega
          simp [Fin.val_last]
          omega
        have e1 : g t1 = (if b then (σ ⟨t1.val, h1⟩).castSucc else
            ⟨(σ ⟨t1.val, h1⟩).val + 1, by have := (σ ⟨t1.val, h1⟩).isLt; omega⟩) := by
          simp only [hgdef]; exact dif_pos h1
        rw [ht2, hg_last] at h
        rw [e1] at h
        cases b with
        | false =>
          exfalso
          have hv := congrArg Fin.val h
          have hv2 : (σ ⟨t1.val, h1⟩).val + 1 = 0 := hv
          omega
        | true =>
          have h1' : (σ ⟨t1.val, h1⟩).castSucc = Fin.last (m + 1) := by simpa using h
          have hv := congrArg Fin.val h1'
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          have := (σ ⟨t1.val, h1⟩).isLt
          omega
    · by_cases h2 : t2.val < m + 1
      · exfalso
        have ht1 : t1 = Fin.last (m + 1) := by
          apply Fin.ext
          have hle := Nat.le_of_lt_succ t1.isLt
          have hgt : m + 1 ≤ t1.val := by omega
          simp [Fin.val_last]
          omega
        have e2 : g t2 = (if b then (σ ⟨t2.val, h2⟩).castSucc else
            ⟨(σ ⟨t2.val, h2⟩).val + 1, by have := (σ ⟨t2.val, h2⟩).isLt; omega⟩) := by
          simp only [hgdef]; exact dif_pos h2
        rw [ht1, hg_last, e2] at h
        cases b with
        | false =>
          exfalso
          have hv := congrArg Fin.val h.symm
          have hv2 : (σ ⟨t2.val, h2⟩).val + 1 = 0 := hv
          omega
        | true =>
          have h1' : Fin.last (m + 1) = (σ ⟨t2.val, h2⟩).castSucc := by simpa using h
          have hv := congrArg Fin.val h1'
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          have := (σ ⟨t2.val, h2⟩).isLt
          omega
      · have ht1 : t1 = Fin.last (m + 1) := by
          apply Fin.ext
          have hle := Nat.le_of_lt_succ t1.isLt
          have hgt : m + 1 ≤ t1.val := by omega
          simp [Fin.val_last]
          omega
        have ht2 : t2 = Fin.last (m + 1) := by
          apply Fin.ext
          have hle := Nat.le_of_lt_succ t2.isLt
          have hgt : m + 1 ≤ t2.val := by omega
          simp [Fin.val_last]
          omega
        rw [ht1, ht2]
  set π := Equiv.ofBijective g (hinj.bijective_of_finite) with hπdef
  have hπ_apply : ∀ t, π t = g t := fun t => rfl
  refine ⟨π, ?_, ?_, ?_⟩
  · -- Extremal π
    intro j
    by_cases hj : j.val < m + 1
    · -- j in cast range: transport from σ at ⟨j.val, hj⟩
      set jj : Fin (m + 1) := ⟨j.val, hj⟩ with hjjdef
      have hjeq : j = jj.castSucc := Fin.ext rfl
      obtain h | h := hσ jj
      · left
        intro t ht
        have htlt : t.val < m + 1 := by
          have hv := Fin.le_iff_val_le_val.1 ht
          omega
        set tt : Fin (m + 1) := ⟨t.val, htlt⟩ with httdef
        have hteq : t = tt.castSucc := Fin.ext rfl
        have htt : tt ≤ jj := by
          rw [Fin.le_iff_val_le_val] at ht ⊢
          have hv := Fin.le_iff_val_le_val.1 ht
          exact hv
        have h1 := h tt htt
        rw [hjeq, hteq, hπ_apply, hπ_apply, hg_cast, hg_cast]
        cases b with
        | false =>
          have hv : (σ jj).val ≤ (σ tt).val := Fin.le_iff_val_le_val.1 h1
          show (⟨(σ jj).val + 1, by have := (σ jj).isLt; omega⟩ : Fin (m + 2)) ≤
            ⟨(σ tt).val + 1, by have := (σ tt).isLt; omega⟩
          rw [Fin.le_iff_val_le_val]
          change (σ jj).val + 1 ≤ (σ tt).val + 1
          omega
        | true =>
          have h1' : (σ jj).castSucc ≤ (σ tt).castSucc := by
            have hv := Fin.le_iff_val_le_val.1 h1
            rw [Fin.le_iff_val_le_val]
            simp only [Fin.val_castSucc]
            exact hv
          exact h1'
      · right
        intro t ht
        have htlt : t.val < m + 1 := by
          have hv := Fin.le_iff_val_le_val.1 ht
          omega
        set tt : Fin (m + 1) := ⟨t.val, htlt⟩ with httdef
        have hteq : t = tt.castSucc := Fin.ext rfl
        have htt : tt ≤ jj := by
          rw [Fin.le_iff_val_le_val] at ht ⊢
          have hv := Fin.le_iff_val_le_val.1 ht
          exact hv
        have h1 := h tt htt
        rw [hjeq, hteq, hπ_apply, hπ_apply, hg_cast, hg_cast]
        cases b with
        | false =>
          have hv : (σ tt).val ≤ (σ jj).val := Fin.le_iff_val_le_val.1 h1
          show (⟨(σ tt).val + 1, by have := (σ tt).isLt; omega⟩ : Fin (m + 2)) ≤
            ⟨(σ jj).val + 1, by have := (σ jj).isLt; omega⟩
          rw [Fin.le_iff_val_le_val]
          change (σ tt).val + 1 ≤ (σ jj).val + 1
          omega
        | true =>
          have h1' : (σ tt).castSucc ≤ (σ jj).castSucc := by
            have hv := Fin.le_iff_val_le_val.1 h1
            rw [Fin.le_iff_val_le_val]
            simp only [Fin.val_castSucc]
            exact hv
          exact h1'
    · -- j = last
      have hjeq : j = Fin.last (m + 1) := by
        apply Fin.ext
        have hle := Nat.le_of_lt_succ j.isLt
        have hgt : m + 1 ≤ j.val := by omega
        simp [Fin.val_last]
        omega
      subst hjeq
      cases b with
      | false =>
        left
        intro t ht
        rw [hπ_apply ((Fin.last (m + 1)) : Fin (m + 2)), hπ_apply t, hg_last]
        exact Fin.zero_le _
      | true =>
        right
        intro t ht
        rw [hπ_apply ((Fin.last (m + 1)) : Fin (m + 2)), hπ_apply t, hg_last]
        exact Fin.le_last _
  · intro t
    rw [hπ_apply, hg_cast]
    cases b with
    | false =>
      rfl
    | true =>
      simp only [↓reduceIte, Fin.val_castSucc]
  · rw [hπ_apply, hg_last]

/-- There are `2^m` extremal permutations of `Fin (m+1)`. -/
theorem card_extremal (m : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin (m + 1)) // Extremal π} = 2 ^ m := by
  induction m with
  | zero =>
    classical
    have h1 : Fintype.card {π : Equiv.Perm (Fin 1) // Extremal π} = 1 := by
      apply Fintype.card_eq_one_iff.2
      refine ⟨⟨1, ?_⟩, fun π => ?_⟩
      · intro j
        left
        intro t _
        have htj : t = j := by
          apply Fin.ext
          have h1 := t.isLt
          have h2 := j.isLt
          omega
        rw [htj]
      · apply Subtype.ext
        exact Subsingleton.elim _ _
    rw [h1]
    rfl
  | succ m ih =>
    classical
    -- forward map via dropLast (choice), backward via extend (choice)
    have hdrop : ∀ π : {π : Equiv.Perm (Fin (m + 2)) // Extremal π},
        ∃ (σ : Equiv.Perm (Fin (m + 1))) (b : Bool),
          Extremal σ ∧
          (∀ t : Fin (m + 1), (if b then (σ t).val = (π.1 t.castSucc).val
             else (σ t).val + 1 = (π.1 t.castSucc).val)) ∧
          (b = true ↔ π.1 (Fin.last (m + 1)) = Fin.last (m + 1)) :=
      fun π => exists_dropLast π.2
    have hextend : ∀ (p : {σ : Equiv.Perm (Fin (m + 1)) // Extremal σ} × Bool),
        ∃ (π : Equiv.Perm (Fin (m + 2))),
          Extremal π ∧
          (∀ t : Fin (m + 1), (if p.2 then (p.1.1 t).val = (π t.castSucc).val
             else (p.1.1 t).val + 1 = (π t.castSucc).val)) ∧
          (π (Fin.last (m + 1)) = if p.2 then Fin.last (m + 1) else 0) :=
      fun p => exists_extend p.1.2 p.2
    choose fσ fb hfσext hfσval hfb using hdrop
    choose gπ hgπext hgπval hgπlast using hextend
    -- the data determines σ, b, π uniquely, which makes the inverses checkable
    have hσuniq : ∀ (π : Equiv.Perm (Fin (m + 2))) (hπ : Extremal π)
        (σ₁ σ₂ : Equiv.Perm (Fin (m + 1))) (b₁ b₂ : Bool),
        (∀ t, (if b₁ then (σ₁ t).val = (π t.castSucc).val
          else (σ₁ t).val + 1 = (π t.castSucc).val)) →
        (∀ t, (if b₂ then (σ₂ t).val = (π t.castSucc).val
          else (σ₂ t).val + 1 = (π t.castSucc).val)) →
        (b₁ = true ↔ π (Fin.last (m + 1)) = Fin.last (m + 1)) →
        (b₂ = true ↔ π (Fin.last (m + 1)) = Fin.last (m + 1)) →
        σ₁ = σ₂ ∧ b₁ = b₂ := by
      intro π hπ σ₁ σ₂ b₁ b₂ h1 h2 hb1 hb2
      have hb : b₁ = b₂ := by
        cases hb1' : b₁ <;> cases hb2' : b₂
        · rfl
        · exfalso
          have h3 : π (Fin.last (m + 1)) = Fin.last (m + 1) := by
            have h4 : b₂ = true := by rw [hb2']
            exact (hb2).1 h4
          have h5 : b₁ = true := (hb1).2 h3
          rw [hb1'] at h5
          exact Bool.noConfusion h5
        · exfalso
          have h3 : π (Fin.last (m + 1)) = Fin.last (m + 1) := by
            have h4 : b₁ = true := by rw [hb1']
            exact (hb1).1 h4
          have h5 : b₂ = true := (hb2).2 h3
          rw [hb2'] at h5
          exact Bool.noConfusion h5
        · rfl
      refine ⟨?_, hb⟩
      subst hb
      ext t
      have e1 := h1 t
      have e2 := h2 t
      cases b₁ with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2; omega
      | true => simp only [↓reduceIte] at e1 e2; omega
    have hπuniq : ∀ (σ : Equiv.Perm (Fin (m + 1))) (b : Bool)
        (π₁ π₂ : Equiv.Perm (Fin (m + 2))),
        (∀ t, (if b then (σ t).val = (π₁ t.castSucc).val
          else (σ t).val + 1 = (π₁ t.castSucc).val)) →
        (π₁ (Fin.last (m + 1)) = if b then Fin.last (m + 1) else 0) →
        (∀ t, (if b then (σ t).val = (π₂ t.castSucc).val
          else (σ t).val + 1 = (π₂ t.castSucc).val)) →
        (π₂ (Fin.last (m + 1)) = if b then Fin.last (m + 1) else 0) →
        π₁ = π₂ := by
      intro σ b π₁ π₂ h1 hl1 h2 hl2
      ext t
      by_cases ht : t.val < m + 1
      · set tt : Fin (m + 1) := ⟨t.val, ht⟩ with httdef
        have hteq : t = tt.castSucc := Fin.ext rfl
        have e1 := h1 tt
        have e2 := h2 tt
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2
          rw [hteq]
          omega
        | true =>
          simp only [↓reduceIte] at e1 e2
          rw [hteq]
          omega
      · have hteq : t = Fin.last (m + 1) := by
          apply Fin.ext
          have hle := Nat.le_of_lt_succ t.isLt
          have hgt : m + 1 ≤ t.val := by omega
          simp [Fin.val_last]
          omega
        rw [hteq, hl1, hl2]
    let e : {π : Equiv.Perm (Fin (m + 2)) // Extremal π} ≃
        {σ : Equiv.Perm (Fin (m + 1)) // Extremal σ} × Bool :=
      { toFun := fun π => Prod.mk (Subtype.mk (fσ π) (hfσext π)) (fb π)
        invFun := fun p => Subtype.mk (gπ p) (hgπext p)
        left_inv := by
          intro π
          apply Subtype.ext
          apply hπuniq
          · exact hgπval _
          · exact hgπlast _
          · exact hfσval π
          · cases hbfb : fb π with
            | false =>
              rw [if_neg (by simp [hbfb])]
              have h1 := last_val (m := m + 1) π.2
              rcases h1 with h0 | h0
              · exact h0
              · exact absurd ((hfb π).2 h0) (by simp [hbfb])
            | true =>
              rw [if_pos (by simp [hbfb])]
              exact (hfb π).1 (by simp [hbfb])
        right_inv := by
          intro p
          obtain ⟨σ, b⟩ := p
          have hgl := hgπlast ⟨σ, b⟩
          have hiff : (fb ⟨gπ ⟨σ, b⟩, hgπext ⟨σ, b⟩⟩) = true ↔
              gπ ⟨σ, b⟩ (Fin.last (m + 1)) = Fin.last (m + 1) := by
            constructor
            · intro hb'
              cases hbcase : b with
              | false =>
                have hπ0 : gπ ⟨σ, b⟩ (Fin.last (m + 1)) = 0 := by
                  rw [hbcase] at hgl ⊢
                  simpa using hgl
                have hcontra := (hfb ⟨gπ ⟨σ, b⟩, hgπext ⟨σ, b⟩⟩).1 hb'
                rw [hπ0] at hcontra
                have hv := congrArg Fin.val hcontra
                simp [Fin.val_last] at hv
              | true =>
                rw [hbcase] at hgl
                simpa using hgl
            · intro hb''
              apply (hfb ⟨gπ ⟨σ, b⟩, hgπext ⟨σ, b⟩⟩).2
              rw [hb'']
          have hb2' : b = true ↔ gπ ⟨σ, b⟩ (Fin.last (m + 1)) = Fin.last (m + 1) := by
            constructor
            · intro hbtt
              simp only [hbtt, ↓reduceIte] at hgl ⊢
              exact hgl
            · intro hb''
              cases hbcase : b with
              | false =>
                exfalso
                rw [hbcase] at hgl hb''
                simp only [Bool.false_eq_true, ↓reduceIte] at hgl
                rw [hgl] at hb''
                have hv := congrArg Fin.val hb''
                simp [Fin.val_last] at hv
              | true =>
                rfl
          obtain ⟨hσeq, hbeq⟩ := hσuniq (gπ ⟨σ, b⟩) (hgπext ⟨σ, b⟩)
            (fσ ⟨gπ ⟨σ, b⟩, hgπext ⟨σ, b⟩⟩) σ.1
            (fb ⟨gπ ⟨σ, b⟩, hgπext ⟨σ, b⟩⟩) b
            (hfσval ⟨gπ ⟨σ, b⟩, hgπext ⟨σ, b⟩⟩)
            (hgπval ⟨σ, b⟩)
            hiff
            hb2'
          apply Prod.ext
          · apply Subtype.ext
            exact hσeq
          · exact hbeq }
    calc Fintype.card {π : Equiv.Perm (Fin (m + 2)) // Extremal π}
        = Fintype.card ({σ : Equiv.Perm (Fin (m + 1)) // Extremal σ} × Bool) :=
          Fintype.card_congr e
      _ = Fintype.card {σ : Equiv.Perm (Fin (m + 1)) // Extremal σ} * Fintype.card Bool := by
          rw [Fintype.card_prod]
      _ = 2 ^ m * 2 := by rw [ih, Fintype.card_bool]
      _ = 2 ^ (m + 1) := by rw [pow_succ]

/-! ## Dimension bound -/

/-- Restriction of a function to extremal permutations, as a linear map. -/
def restrictMap : swapSpace K m →ₗ[K] ({π : Equiv.Perm (Fin (m + 1)) // Extremal π} → K) where
  toFun := fun c π => c.1 π.1
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The solution space of (S) has dimension at most `2^m`. -/
theorem finrank_swapSpace_le :
    Module.finrank K (swapSpace K m) ≤ 2 ^ m := by
  classical
  have hinj : Function.Injective (restrictMap (K := K) (m := m)) := by
    intro c d hcd
    have hcdiff : ∀ π : Equiv.Perm (Fin (m + 1)), Extremal π → (c.1 - d.1) π = 0 := by
      intro π hπ
      have h1 : restrictMap c ⟨π, hπ⟩ = restrictMap d ⟨π, hπ⟩ := by
        rw [hcd]
      have h2 : (c.1 - d.1) π = c.1 π - d.1 π := rfl
      rw [h2]
      have h3 : restrictMap c ⟨π, hπ⟩ = c.1 π := rfl
      have h4 : restrictMap d ⟨π, hπ⟩ = d.1 π := rfl
      rw [← h3, ← h4, h1, sub_self]
    have hSwap : SwapCond (c.1 - d.1) := by
      have h1 : c.1 - d.1 ∈ swapSpace K m := Submodule.sub_mem _ c.2 d.2
      exact h1
    have hzero : c.1 - d.1 = 0 := eq_zero_of_extremal hSwap hcdiff
    have hcc : c.1 = d.1 := sub_eq_zero.1 hzero
    exact Subtype.ext hcc
  calc Module.finrank K (swapSpace K m)
      ≤ Module.finrank K ({π : Equiv.Perm (Fin (m + 1)) // Extremal π} → K) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card {π : Equiv.Perm (Fin (m + 1)) // Extremal π} :=
        Module.finrank_fintype_fun_eq_card K
    _ = 2 ^ m := card_extremal m

/-! ## Non-vacuity: constants and the inversion number -/

/-- Constant functions satisfy (S). -/
theorem mem_swapSpace_const (a : K) : (fun _ => a) ∈ swapSpace K m := by
  intro π i s s' _ _ _
  simp

/-- The inversion number of a permutation (as a natural). -/
def invNumber (π : Equiv.Perm (Fin (m + 1))) : ℕ :=
  (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) =>
    p.1 < p.2 ∧ π p.2 < π p.1)).card

/-- Swapping adjacent values at slots `i < s` (with `π i = π s + 1`) decreases
the inversion number by 1. -/
theorem invNumber_swap_adj {π : Equiv.Perm (Fin (m + 1))} {i s : Fin (m + 1)}
    (his : i < s) (hadj : (π i : ℕ) = π s + 1) :
    invNumber (Equiv.swap (π i) (π s) * π) + 1 = invNumber π := by
  have hswap_val : ∀ z : Fin (m + 1),
      (Equiv.swap (π i) (π s) z).val =
        if z = π i then (π s).val else if z = π s then (π i).val else z.val := by
    intro z
    by_cases h1 : z = π i
    · rw [if_pos h1, h1]
      exact congrArg Fin.val (Equiv.swap_apply_left (π i) (π s))
    · by_cases h2 : z = π s
      · rw [if_neg h1, if_pos h2, h2]
        exact congrArg Fin.val (Equiv.swap_apply_right (π i) (π s))
      · rw [if_neg h1, if_neg h2]
        exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h1 h2)
  have key : ∀ x y : Fin (m + 1), x < y →
      ((Equiv.swap (π i) (π s) (π y) < Equiv.swap (π i) (π s) (π x)) ↔
        (π y < π x ∧ ¬ (π x = π i ∧ π y = π s))) := by
    rintro x y hxy
    have hφi : (Equiv.swap (π i) (π s) (π i)).val = (π s).val :=
      congrArg Fin.val (Equiv.swap_apply_left (π i) (π s))
    have hφs : (Equiv.swap (π i) (π s) (π s)).val = (π i).val :=
      congrArg Fin.val (Equiv.swap_apply_right (π i) (π s))
    have hφother : ∀ z : Fin (m + 1), z ≠ π i → z ≠ π s →
        (Equiv.swap (π i) (π s) z).val = z.val := by
      intro z h1 h2
      rw [hswap_val, if_neg h1, if_neg h2]
    rw [Fin.lt_iff_val_lt_val, Fin.lt_iff_val_lt_val]
    by_cases hx1 : π x = π i
    · by_cases hy2 : π y = π s
      · rw [hx1, hy2, hφs, hφi]
        simp only [hx1, hy2, eq_self_iff_true, and_true, true_and, not_true]
        constructor
        · intro hh
          exact absurd hh (by omega)
        · intro hh
          exact hh.2.elim
      · by_cases hy1 : π y = π i
        · rw [hx1, hy1, hφi]
          simp only [hx1, hy1, eq_self_iff_true, and_true, true_and, not_true, not_false]
          try simp only [Fin.lt_iff_val_lt_val]
          constructor <;> intro hh <;> (try simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff, not_false_eq_true, and_true] at hh ⊢) <;> omega
        · have hv1 : (π y).val ≠ (π i).val := fun h => hy1 (Fin.ext h)
          have hv2 : (π y).val ≠ (π s).val := fun h => hy2 (Fin.ext h)
          rw [hx1, hφi, hφother (π y) hy1 hy2]
          simp only [hx1, hy2, eq_self_iff_true, and_true, true_and, and_false, false_and, not_false]
          try simp only [Fin.lt_iff_val_lt_val]
          constructor <;> intro hh <;> (try simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff, not_false_eq_true, and_true] at hh ⊢) <;> omega
    · by_cases hx2 : π x = π s
      · by_cases hy1 : π y = π i
        · have hxs : x = s := π.injective hx2
          have hyi : y = i := π.injective hy1
          rw [hxs, hyi] at hxy
          try simp only [Fin.lt_iff_val_lt_val]
          constructor <;> intro hh <;> (try simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff, not_false_eq_true, and_true] at hh ⊢) <;> omega
        · by_cases hy2 : π y = π s
          · rw [hx2, hy2, hφs]
            simp only [hx2, hy2, eq_self_iff_true, and_true, true_and, not_true, not_false]
            try simp only [Fin.lt_iff_val_lt_val]
            constructor <;> intro hh <;> (try simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff, not_false_eq_true, and_true] at hh ⊢) <;> omega
          · have hv1 : (π y).val ≠ (π i).val := fun h => hy1 (Fin.ext h)
            have hv2 : (π y).val ≠ (π s).val := fun h => hy2 (Fin.ext h)
            rw [hx2, hφs, hφother (π y) hy1 hy2]
            simp only [hx1, hx2, hy1, hy2, eq_self_iff_true, and_true, true_and, and_false, false_and, not_false]
            try simp only [Fin.lt_iff_val_lt_val]
            constructor <;> intro hh <;> (try simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff, not_false_eq_true, and_true] at hh ⊢) <;> omega
      · by_cases hy1 : π y = π i
        · have hv1 : (π x).val ≠ (π i).val := fun h => hx1 (Fin.ext h)
          have hv2 : (π x).val ≠ (π s).val := fun h => hx2 (Fin.ext h)
          rw [hy1, hφi, hφother (π x) hx1 hx2]
          simp only [hx1, hy1, eq_self_iff_true, and_true, true_and, and_false, false_and, not_false]
          try simp only [Fin.lt_iff_val_lt_val]
          constructor <;> intro hh <;> (try simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff, not_false_eq_true, and_true] at hh ⊢) <;> omega
        · by_cases hy2 : π y = π s
          · have hv1 : (π x).val ≠ (π i).val := fun h => hx1 (Fin.ext h)
            rw [hy2, hφs, hφother (π x) hx1 hx2]
            simp only [hx1, hy1, hy2, eq_self_iff_true, and_true, true_and, and_false, false_and, not_false]
            try simp only [Fin.lt_iff_val_lt_val]
            constructor <;> intro hh <;> (try simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff, not_false_eq_true, and_true] at hh ⊢) <;> omega
          · rw [hφother (π x) hx1 hx2, hφother (π y) hy1 hy2]
            simp only [hx1, eq_self_iff_true, and_true, true_and, and_false, false_and, not_false]
            try simp only [Fin.lt_iff_val_lt_val]
            constructor <;> intro hh <;> (try simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff, not_false_eq_true, and_true] at hh ⊢) <;> omega

  have hset : Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) =>
        p.1 < p.2 ∧ (Equiv.swap (π i) (π s) * π) p.2 < (Equiv.swap (π i) (π s) * π) p.1) =
      (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) =>
        p.1 < p.2 ∧ π p.2 < π p.1)).erase (i, s) := by
    ext p
    obtain ⟨x, y⟩ := p
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hlt⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hlt
      have hk := (key x y hxy).1 hlt
      refine ⟨fun h => hk.2 ⟨?_, ?_⟩, hxy, hk.1⟩
      · have hx : x = i := congrArg Prod.fst h
        rw [hx]
      · have hy : y = s := congrArg Prod.snd h
        rw [hy]
    · rintro ⟨hne, hxy, hlt⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ⟨hxy, (key x y hxy).2 ⟨hlt, fun h => hne (Prod.ext (π.injective h.1) (π.injective h.2))⟩⟩
  have hmem : (i, s) ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) =>
      p.1 < p.2 ∧ π p.2 < π p.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨his, by rw [Fin.lt_iff_val_lt_val]; omega⟩
  have hcard : (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) =>
        p.1 < p.2 ∧ π p.2 < π p.1)).card =
      (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) =>
        p.1 < p.2 ∧ (Equiv.swap (π i) (π s) * π) p.2 <
          (Equiv.swap (π i) (π s) * π) p.1)).card + 1 := by
    rw [hset, Finset.card_erase_of_mem hmem]
    have hpos : 0 < (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) =>
        p.1 < p.2 ∧ π p.2 < π p.1)).card := Finset.card_pos.2 ⟨(i, s), hmem⟩
    omega
  unfold invNumber at hcard ⊢
  omega

/-- The inversion number (cast to `K`) satisfies (S). -/
theorem mem_swapSpace_invNumber : (fun π => (invNumber π : K)) ∈ swapSpace K m := by
  intro π i s s' his his' hadj
  have e1 := invNumber_swap_adj his hadj (π := π) (i := i) (s := s)
  set μ := π * move s s' with hμdef
  have hμi : μ i = π i := by
    rw [hμdef, Equiv.Perm.mul_apply]
    congr 1
    exact move_eq_self_of_lt (Fin.lt_iff_val_lt_val.1 his') (Fin.lt_iff_val_lt_val.1 his)
  have hμs' : μ s' = π s := move_at π s s'
  have hadjμ : (μ i : ℕ) = μ s' + 1 := by
    rw [hμi, hμs']
    exact hadj
  have e2 := invNumber_swap_adj (π := μ) (i := i) (s := s') his' hadjμ
  rw [hμi, hμs'] at e2
  have e1K : (invNumber (Equiv.swap (π i) (π s) * π) : K) + 1 = (invNumber π : K) := by
    have h := congrArg (fun n : ℕ => (n : K)) e1
    push_cast at h
    exact h
  have e2K : (invNumber (Equiv.swap (π i) (π s) * μ) : K) + 1 = (invNumber μ : K) := by
    have h := congrArg (fun n : ℕ => (n : K)) e2
    push_cast at h
    exact h
  show (invNumber π : K) - (invNumber (Equiv.swap (π i) (π s) * π) : K) =
    (invNumber μ : K) - (invNumber (Equiv.swap (π i) (π s) * μ) : K)
  linear_combination -e1K + e2K

/-- Sanity check: the extremal permutations of `Fin 3` are the `4 = 2^2` ones. -/
example : Fintype.card {π : Equiv.Perm (Fin 3) // Extremal π} = 4 := by decide

/-- Sanity check: the identity has no inversions. -/
example : invNumber (1 : Equiv.Perm (Fin 3)) = 0 := by decide

/-- Sanity check: the reverse permutation of `Fin 3` has `3` inversions. -/
example : invNumber (Fin.revPerm (n := 3)) = 3 := by decide

end LehmerSwap
