import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ConjAW

open Finset

/-- Boolean mask bit as a natural number. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- The lower candidate target `i + t - 1` of row `i` lies in `[0, v)`. -/
def lowIn (v t i : Nat) : Prop := 1 ≤ i + t ∧ i + t - 1 < v

/-- The upper candidate target `i + t` of row `i` lies in `[0, v)`. -/
def upIn (v t i : Nat) : Prop := i + t < v

instance (v t i : Nat) : Decidable (lowIn v t i) := by
  unfold lowIn; infer_instance

instance (v t i : Nat) : Decidable (upIn v t i) := by
  unfold upIn; infer_instance

/-- Contribution of row `i` to target `j` (natural index). The upper
    edge is selected iff `u i` is true; the lower edge is selected
    `2 - s i` minus the upper selection. For a realised row this
    gives `u i = 1` when `s i = 0` and `u i = 0` when `s i = 2`,
    which is exactly the coupling of Lemma P below. -/
def rowC {w : Nat} (s : Fin w → Nat) (u : Fin w → Bool) (t : Nat)
    (i : Fin w) (j : Nat) : Nat :=
  if j = i.val + t then bit (u i)
  else if 1 ≤ i.val + t ∧ j = i.val + t - 1 then (2 - s i) - bit (u i)
  else 0

/-- Indegree of target `j` realised by mask choice `u` from source `s`. -/
def targetOf {w v : Nat} (t : Nat) (s : Fin w → Nat) (u : Fin w → Bool) :
    Fin v → Nat :=
  fun j => ∑ i, rowC s u t i j.val

/-- Source out-degree sequence `s` over `w` rows, target length `v`,
    offset `t`, mask choice `u` realises target `tau`: every row value
    is at most 2; every row has at least `2 - s i` of its candidate
    targets in range; the contributions of the in-range candidates sum
    to `2 - s i` (each row selects `2 - s i` targets); `s i = 0` forces
    the upper edge when it is in range and `s i = 2` forces `u i = false`;
    and the realised indegrees equal `tau`. -/
def realisedMask {w v t : Nat} (s : Fin w → Nat) (tau : Fin v → Nat)
    (u : Fin w → Bool) : Prop :=
  (∀ i, s i ≤ 2) ∧
  (∀ i, 2 - s i ≤ (if lowIn v t i.val then 1 else 0) +
                 (if upIn v t i.val then 1 else 0)) ∧
  (∀ i, (if lowIn v t i.val then (2 - s i) - bit (u i) else 0) +
        (if upIn v t i.val then bit (u i) else 0) = 2 - s i) ∧
  (∀ i, s i = 0 → upIn v t i.val → u i = true) ∧
  (∀ i, s i = 2 → u i = false) ∧
  targetOf t s u = tau

/-- Prefix sum `P_j(s) = ∑_{i < j} s_i`, with `j` a natural number. -/
def pref {w : Nat} (s : Fin w → Nat) (j : Nat) : Nat :=
  ∑ i, if i.val < j then s i else 0

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by
  unfold bit; split <;> omega

theorem bit_eq_zero_iff (b : Bool) : bit b = 0 ↔ b = false := by
  cases b <;> simp [bit]

theorem bit_eq_one_iff (b : Bool) : bit b = 1 ↔ b = true := by
  cases b <;> simp [bit]

theorem rowC_upper {w : Nat} (s : Fin w → Nat) (u : Fin w → Bool) (t : Nat)
    (i : Fin w) (j : Nat) (hj : j = i.val + t) :
    rowC s u t i j = bit (u i) := by
  unfold rowC; rw [if_pos hj]

theorem rowC_lower {w : Nat} (s : Fin w → Nat) (u : Fin w → Bool) (t : Nat)
    (i : Fin w) (j : Nat) (hj : ¬ j = i.val + t)
    (hj' : 1 ≤ i.val + t ∧ j = i.val + t - 1) :
    rowC s u t i j = (2 - s i) - bit (u i) := by
  unfold rowC; rw [if_neg hj, if_pos hj']

theorem rowC_eq_zero {w : Nat} (s : Fin w → Nat) (u : Fin w → Bool) (t : Nat)
    (i : Fin w) (j : Nat) (h1 : ¬ j = i.val + t)
    (h2 : ¬ (1 ≤ i.val + t ∧ j = i.val + t - 1)) :
    rowC s u t i j = 0 := by
  unfold rowC; rw [if_neg h1, if_neg h2]

theorem pref_zero {w : Nat} (s : Fin w → Nat) : pref s 0 = 0 := by
  unfold pref; simp

theorem pref_succ {w : Nat} (s : Fin w → Nat) {j : Nat} (hj : j < w) :
    pref s (j + 1) = pref s j + s ⟨j, hj⟩ := by
  have hne : ∀ i : Fin w, i ≠ ⟨j, hj⟩ →
      (if i.val < j + 1 then s i else 0) = (if i.val < j then s i else 0) := by
    intro i hi
    have hv : i.val ≠ j := by
      intro h; exact hi (Fin.ext h)
    by_cases hlt : i.val < j
    · rw [if_pos hlt, if_pos (by omega : i.val < j + 1)]
    · have hge : ¬ i.val < j + 1 := by omega
      rw [if_neg hlt, if_neg hge]
  have h1 : pref s (j + 1) =
      s ⟨j, hj⟩ + ∑ i ∈ univ.erase ⟨j, hj⟩, if i.val < j then s i else 0 := by
    unfold pref
    have hmem : (⟨j, hj⟩ : Fin w) ∈ (univ : Finset (Fin w)) := Finset.mem_univ _
    have hsplit := (Finset.add_sum_erase univ
      (fun i : Fin w => if i.val < j + 1 then s i else 0) hmem).symm
    rw [hsplit]
    have hterm : (if (⟨j, hj⟩ : Fin w).val < j + 1 then s ⟨j, hj⟩ else 0) =
        s ⟨j, hj⟩ := by rw [if_pos (by simp : j < j + 1)]
    rw [hterm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, true_and] at hi
    exact hne i hi.1
  have h2 : pref s j =
      ∑ i ∈ univ.erase ⟨j, hj⟩, if i.val < j then s i else 0 := by
    unfold pref
    have hmem : (⟨j, hj⟩ : Fin w) ∈ (univ : Finset (Fin w)) := Finset.mem_univ _
    have hsplit := (Finset.add_sum_erase univ
      (fun i : Fin w => if i.val < j then s i else 0) hmem).symm
    rw [hsplit]
    have hterm : (if (⟨j, hj⟩ : Fin w).val < j then s ⟨j, hj⟩ else 0) = 0 := by
      rw [if_neg (by simp : ¬ j < j)]
    rw [hterm, zero_add]
  rw [h1, h2, Nat.add_comm]

theorem pref_full {w : Nat} (s : Fin w → Nat) :
    pref s w = ∑ i, s i := by
  unfold pref
  apply Finset.sum_congr rfl
  intro i _
  rw [if_pos i.isLt]

theorem pref_one {w : Nat} (s : Fin w → Nat) (hw : 0 < w) :
    pref s 1 = s ⟨0, hw⟩ := by
  unfold pref
  rw [Finset.sum_eq_single (⟨0, hw⟩ : Fin w)]
  · rw [if_pos (by simp : (⟨0, hw⟩ : Fin w).val < 1)]
  · intro b _ hb
    have hv : b.val ≠ 0 := by
      intro h; exact hb (Fin.ext h)
    have hval : (⟨0, hw⟩ : Fin w).val = 0 := rfl
    rw [if_neg (by omega : ¬ b.val < 1)]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨0, hw⟩ : Fin w)) hmem

theorem rowC_decomp {w : Nat} (s : Fin w → Nat) (u : Fin w → Bool) (t : Nat)
    (i : Fin w) (j : Nat) :
    rowC s u t i j =
      (if j = i.val + t then bit (u i) else 0) +
      (if (1 ≤ i.val + t ∧ j = i.val + t - 1) then (2 - s i) - bit (u i) else 0) := by
  show rowC s u t i j = _
  by_cases h1 : j = i.val + t
  · have h2 : ¬ (1 ≤ i.val + t ∧ j = i.val + t - 1) := by
      rintro ⟨hge, hl⟩
      omega
    rw [rowC_upper s u t i j h1, if_pos h1, if_neg h2, Nat.add_zero]
  · by_cases h2 : (1 ≤ i.val + t ∧ j = i.val + t - 1)
    · rw [rowC_lower s u t i j h1 h2, if_neg h1, if_pos h2, zero_add]
    · rw [rowC_eq_zero s u t i j h1 h2, if_neg h1, if_neg h2, add_zero]

theorem sum_ite_val {v a : Nat} (c : Nat) :
    (∑ q : Fin v, if q.val = a then c else 0) = if a < v then c else 0 := by
  by_cases ha : a < v
  · rw [if_pos ha, Finset.sum_eq_single ⟨a, ha⟩]
    · rw [if_pos rfl]
    · intro b _ hb
      have hne : b.val ≠ a := fun h => hb (Fin.ext h)
      rw [if_neg hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro q _
    have hq := q.isLt
    have hne : q.val ≠ a := by omega
    rw [if_neg hne]

theorem sum_ite_lt_val {v a j : Nat} (c : Nat) :
    (∑ q : Fin v, if q.val < j then (if q.val = a then c else 0) else 0) =
      if (a < j ∧ a < v) then c else 0 := by
  by_cases ha : (a < j ∧ a < v)
  · rw [if_pos ha, Finset.sum_eq_single ⟨a, ha.2⟩]
    · rw [if_pos ha.1, if_pos rfl]
    · intro b _ hb
      have hne : b.val ≠ a := fun h => hb (Fin.ext h)
      by_cases hb2 : b.val < j <;> simp [hb2, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro q _
    have hq := q.isLt
    split_ifs with h1 h2
    · exfalso; exact ha ⟨by omega, by omega⟩
    · rfl
    · rfl

theorem sum_ite_low {v t i : Nat} (c : Nat) :
    (∑ q : Fin v, if (1 ≤ i + t ∧ q.val = i + t - 1) then c else 0) =
      if lowIn v t i then c else 0 := by
  unfold lowIn
  by_cases ha : (1 ≤ i + t ∧ i + t - 1 < v)
  · rw [if_pos ha, Finset.sum_eq_single ⟨i + t - 1, ha.2⟩]
    · rw [if_pos ⟨ha.1, rfl⟩]
    · intro b _ hb
      have hne : b.val ≠ i + t - 1 := fun h => hb (Fin.ext h)
      rw [if_neg (fun hc => hne hc.2)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro q _
    have hq := q.isLt
    rw [if_neg]
    rintro ⟨hge, hval⟩
    exact ha ⟨hge, by omega⟩

theorem sum_ite_low_lt {v t i j : Nat} (c : Nat) :
    (∑ q : Fin v,
      if q.val < j then (if (1 ≤ i + t ∧ q.val = i + t - 1) then c else 0) else 0) =
      if (1 ≤ i + t ∧ i + t - 1 < j ∧ i + t - 1 < v) then c else 0 := by
  by_cases ha : (1 ≤ i + t ∧ i + t - 1 < j ∧ i + t - 1 < v)
  · rw [if_pos ha, Finset.sum_eq_single ⟨i + t - 1, ha.2.2⟩]
    · rw [if_pos ha.2.1, if_pos ⟨ha.1, rfl⟩]
    · intro b _ hb
      have hne : b.val ≠ i + t - 1 := fun h => hb (Fin.ext h)
      have hne2 : ¬ (1 ≤ i + t ∧ b.val = i + t - 1) := fun hc => hne hc.2
      by_cases hb2 : b.val < j <;> simp [hb2, hne2]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro q _
    have hq := q.isLt
    split_ifs with h1 h2
    · exfalso; exact ha ⟨h2.1, by omega, by omega⟩
    · rfl
    · rfl

theorem sum_ite_lt_two {w j : Nat} (hj : j ≤ w) :
    (∑ i : Fin w, if i.val < j then (2 : Nat) else 0) = 2 * j := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < j then (2 : Nat) else 0) w]
  have h1 : (∑ k ∈ Finset.range j, (2 : Nat)) =
      ∑ k ∈ Finset.range j, (if k < j then (2 : Nat) else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [if_pos (Finset.mem_range.mp hk)]
  have h2 : (∑ k ∈ Finset.range j, (if k < j then (2 : Nat) else 0)) =
      ∑ k ∈ Finset.range w, (if k < j then (2 : Nat) else 0) := by
    apply Finset.sum_subset (Finset.range_mono hj)
    intro k _ hkj
    have hkj2 : ¬ k < j := by
      simp only [Finset.mem_range] at hkj; exact hkj
    rw [if_neg hkj2]
  rw [← h2, ← h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.mul_comm]
  simp

theorem sum_ite_lt_sub {w : Nat} {s : Fin w → Nat} (hs : ∀ i, s i ≤ 2)
    {j : Nat} (hj : j ≤ w) :
    (∑ i, if i.val < j then (2 - s i) else 0) = 2 * j - pref s j := by
  have hpt : ∀ i : Fin w,
      (if i.val < j then (2 - s i) else 0) + (if i.val < j then s i else 0) =
        if i.val < j then (2 : Nat) else 0 := by
    intro i
    have hsi := hs i
    by_cases hi : i.val < j <;> simp only [hi, if_true, if_false] <;> omega
  have hsum : (∑ i, if i.val < j then (2 - s i) else 0) + pref s j = 2 * j := by
    unfold pref
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => hpt i)]
    exact sum_ite_lt_two hj
  omega

theorem pref_mono {w : Nat} {s : Fin w → Nat} {j k : Nat} (hjk : j ≤ k) :
    pref s j ≤ pref s k := by
  unfold pref
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < j
  · rw [if_pos hi, if_pos (by omega : i.val < k)]
  · rw [if_neg hi]; exact Nat.zero_le _

theorem lemmaP_total {w v : Nat} {t : Nat} {s : Fin w → Nat} {tau : Fin v → Nat}
    {u : Fin w → Bool} (h : realisedMask (t := t) s tau u) :
    pref tau v = 2 * w - pref s w := by
  have htar := h.2.2.2.2.2
  have hrow : ∀ i : Fin w, (∑ j : Fin v, rowC s u t i j.val) = 2 - s i := by
    intro i
    have hdecomp : ∀ j : Fin v, rowC s u t i j.val =
        (if j.val = i.val + t then bit (u i) else 0) +
        (if (1 ≤ i.val + t ∧ j.val = i.val + t - 1) then (2 - s i) - bit (u i) else 0) :=
      fun j => rowC_decomp s u t i j.val
    trans (∑ j : Fin v, ((if j.val = i.val + t then bit (u i) else 0) +
        (if (1 ≤ i.val + t ∧ j.val = i.val + t - 1) then (2 - s i) - bit (u i) else 0)))
    · exact Finset.sum_congr rfl (fun j _ => hdecomp j)
    · rw [Finset.sum_add_distrib]
      have hup := sum_ite_val (v := v) (a := i.val + t) (bit (u i))
      have hlow := sum_ite_low (v := v) (t := t) (i := i.val) ((2 - s i) - bit (u i))
      rw [hup, hlow]
      have hreq := h.2.2.1 i
      unfold upIn at hreq
      rw [Nat.add_comm]
      exact hreq
  have hsum2 : (∑ i, (2 - s i)) + (∑ i, s i) = 2 * w := by
    have h2 : ∀ i : Fin w, (2 - s i) + s i = 2 := by
      intro i; have hsi := h.1 i; omega
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => h2 i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_comm]
    simp
  rw [pref_full, pref_full, ← htar]
  unfold targetOf
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hrow i)]
  omega

theorem lemmaP_total_t0 {v : Nat} {s : Fin (v + 1) → Nat} {tau : Fin v → Nat}
    {u : Fin (v + 1) → Bool} (h : realisedMask (t := 0) s tau u) :
    pref tau v = 2 * (v + 1) - pref s (v + 1) :=
  lemmaP_total h

theorem lemmaP_total_t1 {w : Nat} {s : Fin w → Nat} {tau : Fin (w + 1) → Nat}
    {u : Fin w → Bool} (h : realisedMask (v := w + 1) (t := 1) s tau u) :
    pref tau (w + 1) = 2 * w - pref s w :=
  lemmaP_total h

theorem lemmaP_t0 {v : Nat} {s : Fin (v + 1) → Nat} {tau : Fin v → Nat}
    {u : Fin (v + 1) → Bool} (h : realisedMask (t := 0) s tau u)
    {j : Nat} (hj1 : 1 ≤ j) (hj2 : j ≤ v - 1) :
    pref tau j + pref s (j + 1) + bit (u ⟨j, by omega⟩) = 2 * (j + 1) := by
  let jj : Fin (v + 1) := ⟨j, by omega⟩
  show pref tau j + pref s (j + 1) + bit (u jj) = 2 * (j + 1)
  have htar := h.2.2.2.2.2
  have hjv : j < v := by omega
  have hs := h.1
  have hrow3 := h.2.2.1
  have hdecomp2 : ∀ i : Fin (v + 1), ∀ j0 : Nat,
      (if j0 < j then rowC s u 0 i j0 else 0) =
      (if j0 = i.val + 0 then (if j0 < j then bit (u i) else 0) else 0) +
      (if (1 ≤ i.val + 0 ∧ j0 = i.val + 0 - 1)
        then (if j0 < j then (2 - s i) - bit (u i) else 0) else 0) := by
    intro i j0
    rw [rowC_decomp s u 0 i j0]
    split_ifs <;> omega
  have key : pref tau j =
      (∑ i, if (i.val + 0 < j ∧ i.val + 0 < v) then bit (u i) else 0) +
      (∑ i, if (1 ≤ i.val + 0 ∧ i.val + 0 - 1 < j ∧ i.val + 0 - 1 < v)
        then (2 - s i) - bit (u i) else 0) := by
    have e1 : pref tau j = ∑ q : Fin v, if q.val < j then tau q else 0 := rfl
    rw [e1]
    have htar2 : ∀ q : Fin v, tau q = ∑ i, rowC s u 0 i q.val := by
      intro q
      have hq : targetOf 0 s u q = tau q := by rw [htar]
      exact hq.symm
    trans (∑ q : Fin v, ∑ i, if q.val < j then rowC s u 0 i q.val else 0)
    · apply Finset.sum_congr rfl
      intro q _
      rw [htar2 q]
      by_cases hq : q.val < j
      · rw [if_pos hq]
        apply Finset.sum_congr rfl
        intro i _
        rw [if_pos hq]
      · rw [if_neg hq]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg hq]
    · rw [Finset.sum_comm]
      have hpt : ∀ i : Fin (v + 1),
          (∑ q : Fin v, if q.val < j then rowC s u 0 i q.val else 0) =
          (if (i.val + 0 < j ∧ i.val + 0 < v) then bit (u i) else 0) +
          (if (1 ≤ i.val + 0 ∧ i.val + 0 - 1 < j ∧ i.val + 0 - 1 < v)
            then (2 - s i) - bit (u i) else 0) := by
        intro i
        trans (∑ q : Fin v,
          ((if q.val = i.val + 0 then (if q.val < j then bit (u i) else 0) else 0) +
           (if (1 ≤ i.val + 0 ∧ q.val = i.val + 0 - 1)
             then (if q.val < j then (2 - s i) - bit (u i) else 0) else 0)))
        · exact Finset.sum_congr rfl (fun q _ => hdecomp2 i q.val)
        · rw [Finset.sum_add_distrib]
          have hpt1 : ∀ q : Fin v,
              (if q.val = i.val + 0 then (if q.val < j then bit (u i) else 0) else 0) =
              (if q.val < j then (if q.val = i.val + 0 then bit (u i) else 0) else 0) := by
            intro q; split_ifs <;> omega
          have hpt2 : ∀ q : Fin v,
              (if (1 ≤ i.val + 0 ∧ q.val = i.val + 0 - 1)
                then (if q.val < j then (2 - s i) - bit (u i) else 0) else 0) =
              (if q.val < j then (if (1 ≤ i.val + 0 ∧ q.val = i.val + 0 - 1)
                then (2 - s i) - bit (u i) else 0) else 0) := by
            intro q; split_ifs <;> omega
          rw [Finset.sum_congr rfl (fun q _ => hpt1 q),
            Finset.sum_congr rfl (fun q _ => hpt2 q),
            sum_ite_lt_val, sum_ite_low_lt]
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib]
  have hbit0 : ∀ i : Fin (v + 1), i.val = 0 → bit (u i) = 2 - s i := by
    intro i hi0
    have hr := hrow3 i
    rw [if_neg (show ¬ lowIn v 0 i.val by unfold lowIn; simp [hi0]),
      if_pos (show upIn v 0 i.val by unfold upIn; omega)] at hr
    omega
  have hle : ∀ i : Fin (v + 1), 1 ≤ i.val → i.val ≤ j → bit (u i) ≤ 2 - s i := by
    intro i hi1 hi2
    have hr := hrow3 i
    rw [if_pos (show lowIn v 0 i.val from ⟨by omega, by omega⟩),
      if_pos (show upIn v 0 i.val by unfold upIn; omega)] at hr
    omega
  have hupsum_eq : (∑ i, if (i.val + 0 < j ∧ i.val + 0 < v) then bit (u i) else 0) =
      (∑ i, if i.val < j then bit (u i) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < j
    · rw [if_pos ⟨by omega, by omega⟩, if_pos hi]
    · rw [if_neg (by rintro ⟨h1, -⟩; omega), if_neg hi]
  have hlowsum_eq : (∑ i, if (1 ≤ i.val + 0 ∧ i.val + 0 - 1 < j ∧ i.val + 0 - 1 < v)
        then (2 - s i) - bit (u i) else 0) =
      (∑ i, if (1 ≤ i.val ∧ i.val ≤ j) then (2 - s i) - bit (u i) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hc : (1 ≤ i.val + 0 ∧ i.val + 0 - 1 < j ∧ i.val + 0 - 1 < v)
    · have hi : (1 ≤ i.val ∧ i.val ≤ j) := ⟨by omega, by omega⟩
      rw [if_pos hc, if_pos hi]
    · rw [if_neg hc, if_neg (by rintro ⟨h1, h2⟩; exact hc ⟨by omega, by omega, by omega⟩)]
  have hcomb : (∑ i, if i.val < j then bit (u i) else 0) +
      (∑ i, if (1 ≤ i.val ∧ i.val ≤ j) then (2 - s i) - bit (u i) else 0) =
      (∑ i, if i.val < j then (2 - s i) else 0) +
        ((2 - s jj) - bit (u jj)) := by
    rw [← Finset.sum_add_distrib]
    trans (∑ i, ((if i.val < j then (2 - s i) else 0) +
      (if i = jj then (2 - s jj) - bit (u jj) else 0)))
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hij : i.val = j
      · have hi : i = jj := Fin.ext hij
        rw [if_neg (by omega : ¬ i.val < j),
          if_pos (show (1 ≤ i.val ∧ i.val ≤ j) by omega),
          if_neg (by omega : ¬ i.val < j), if_pos hi, hi]
      · by_cases hi0 : i.val = 0
        · rw [if_pos (by omega : i.val < j),
            if_neg (by rintro ⟨h1, -⟩; omega),
            if_pos (by omega : i.val < j),
            if_neg (fun h => hij (Fin.ext_iff.mp h)), hbit0 i hi0]
        · by_cases hlt : i.val < j
          · have hge : 1 ≤ i.val := by omega
            have hbi := hle i hge (by omega)
            rw [if_pos hlt, if_pos (show (1 ≤ i.val ∧ i.val ≤ j) by omega),
              if_pos hlt, if_neg (fun h => hij (Fin.ext_iff.mp h))]
            omega
          · rw [if_neg hlt,
              if_neg (by rintro ⟨-, h2⟩; omega),
              if_neg hlt, if_neg (fun h => hij (Fin.ext_iff.mp h))]
    · rw [Finset.sum_add_distrib, Fintype.sum_ite_eq']
  have htau : pref tau j =
      (∑ i, if i.val < j then (2 - s i) else 0) + ((2 - s jj) - bit (u jj)) := by
    rw [key, hupsum_eq, hlowsum_eq]; exact hcomb
  rw [htau]
  have h2sub : (∑ i, if i.val < j then (2 - s i) else 0) = 2 * j - pref s j :=
    sum_ite_lt_sub hs (by omega : j ≤ v + 1)
  have hsucc : pref s (j + 1) = pref s j + s jj :=
    pref_succ s (by omega)
  have hlej : bit (u jj) ≤ 2 - s jj :=
    hle jj (by show 1 ≤ j; omega) (by show j ≤ j; omega)
  have hsjj : s jj ≤ 2 := hs jj
  rw [h2sub, hsucc]
  have hgoal : (2 * j - pref s j) + ((2 - s jj) - bit (u jj)) +
      (pref s j + s jj) + bit (u jj) = 2 * (j + 1) := by
    have h1 : pref s j ≤ 2 * j := by
      have hpt : ∀ i : Fin (v + 1),
          (if i.val < j then s i else 0) ≤ (if i.val < j then (2 : Nat) else 0) := by
        intro i
        have hsi := hs i
        by_cases hi : i.val < j <;> simp only [hi, if_true, if_false] <;> omega
      have hle2 : (∑ i : Fin (v + 1), if i.val < j then s i else 0) ≤
          (∑ i : Fin (v + 1), if i.val < j then (2 : Nat) else 0) :=
        Finset.sum_le_sum (fun i _ => hpt i)
      rw [sum_ite_lt_two (by omega : j ≤ v + 1)] at hle2
      exact hle2
    omega
  exact hgoal

theorem lemmaP_t1 {w : Nat} {s : Fin w → Nat} {tau : Fin (w + 1) → Nat}
    {u : Fin w → Bool} (h : realisedMask (v := w + 1) (t := 1) s tau u)
    {j : Nat} (hj1 : 1 ≤ j) (hj2 : j ≤ w) :
    pref tau j + pref s j + bit (u ⟨j - 1, by omega⟩) = 2 * j := by
  let jm : Fin w := ⟨j - 1, by omega⟩
  have hjmv : jm.val = j - 1 := rfl
  have hjm1 : jm.val + 1 = j := by rw [hjmv]; omega
  have hjmj : jm.val < j := by omega
  show pref tau j + pref s j + bit (u jm) = 2 * j
  have htar := h.2.2.2.2.2
  have hs := h.1
  have hrow3 := h.2.2.1
  have hdecomp2 : ∀ i : Fin w, ∀ j0 : Nat,
      (if j0 < j then rowC s u 1 i j0 else 0) =
      (if j0 = i.val + 1 then (if j0 < j then bit (u i) else 0) else 0) +
      (if (1 ≤ i.val + 1 ∧ j0 = i.val + 1 - 1)
        then (if j0 < j then (2 - s i) - bit (u i) else 0) else 0) := by
    intro i j0
    rw [rowC_decomp s u 1 i j0]
    split_ifs <;> omega
  have key : pref tau j =
      (∑ i, if (i.val + 1 < j ∧ i.val + 1 < w + 1) then bit (u i) else 0) +
      (∑ i, if (1 ≤ i.val + 1 ∧ i.val + 1 - 1 < j ∧ i.val + 1 - 1 < w + 1)
        then (2 - s i) - bit (u i) else 0) := by
    have e1 : pref tau j = ∑ q : Fin (w + 1), if q.val < j then tau q else 0 := rfl
    rw [e1]
    have htar2 : ∀ q : Fin (w + 1), tau q = ∑ i, rowC s u 1 i q.val := by
      intro q
      have hq : targetOf 1 s u q = tau q := by rw [htar]
      exact hq.symm
    trans (∑ q : Fin (w + 1), ∑ i, if q.val < j then rowC s u 1 i q.val else 0)
    · apply Finset.sum_congr rfl
      intro q _
      rw [htar2 q]
      by_cases hq : q.val < j
      · rw [if_pos hq]
        apply Finset.sum_congr rfl
        intro i _
        rw [if_pos hq]
      · rw [if_neg hq]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg hq]
    · rw [Finset.sum_comm]
      have hpt : ∀ i : Fin w,
          (∑ q : Fin (w + 1), if q.val < j then rowC s u 1 i q.val else 0) =
          (if (i.val + 1 < j ∧ i.val + 1 < w + 1) then bit (u i) else 0) +
          (if (1 ≤ i.val + 1 ∧ i.val + 1 - 1 < j ∧ i.val + 1 - 1 < w + 1)
            then (2 - s i) - bit (u i) else 0) := by
        intro i
        trans (∑ q : Fin (w + 1),
          ((if q.val = i.val + 1 then (if q.val < j then bit (u i) else 0) else 0) +
           (if (1 ≤ i.val + 1 ∧ q.val = i.val + 1 - 1)
             then (if q.val < j then (2 - s i) - bit (u i) else 0) else 0)))
        · exact Finset.sum_congr rfl (fun q _ => hdecomp2 i q.val)
        · rw [Finset.sum_add_distrib]
          have hpt1 : ∀ q : Fin (w + 1),
              (if q.val = i.val + 1 then (if q.val < j then bit (u i) else 0) else 0) =
              (if q.val < j then (if q.val = i.val + 1 then bit (u i) else 0) else 0) := by
            intro q; split_ifs <;> omega
          have hpt2 : ∀ q : Fin (w + 1),
              (if (1 ≤ i.val + 1 ∧ q.val = i.val + 1 - 1)
                then (if q.val < j then (2 - s i) - bit (u i) else 0) else 0) =
              (if q.val < j then (if (1 ≤ i.val + 1 ∧ q.val = i.val + 1 - 1)
                then (2 - s i) - bit (u i) else 0) else 0) := by
            intro q; split_ifs <;> omega
          rw [Finset.sum_congr rfl (fun q _ => hpt1 q),
            Finset.sum_congr rfl (fun q _ => hpt2 q),
            sum_ite_lt_val, sum_ite_low_lt]
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib]
  have hupsum_eq : (∑ i, if (i.val + 1 < j ∧ i.val + 1 < w + 1) then bit (u i) else 0) =
      (∑ i, if i.val + 1 < j then bit (u i) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val + 1 < j
    · rw [if_pos ⟨hi, by have := i.isLt; omega⟩, if_pos hi]
    · rw [if_neg (by rintro ⟨h1, -⟩; exact hi h1), if_neg hi]
  have hlowsum_eq : (∑ i, if (1 ≤ i.val + 1 ∧ i.val + 1 - 1 < j ∧ i.val + 1 - 1 < w + 1)
        then (2 - s i) - bit (u i) else 0) =
      (∑ i, if i.val < j then (2 - s i) - bit (u i) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hc : (1 ≤ i.val + 1 ∧ i.val + 1 - 1 < j ∧ i.val + 1 - 1 < w + 1)
    · rw [if_pos hc, if_pos (by omega : i.val < j)]
    · rw [if_neg hc, if_neg (by rintro h1; exact hc ⟨by omega, by omega, by omega⟩)]
  have hrow_eq : ∀ i : Fin w, i.val < j →
      (2 - s i - bit (u i)) = (2 - s i) - bit (u i) ∧
      (2 - s i - bit (u i)) + bit (u i) = 2 - s i := by
    intro i _
    have hr2 := hrow3 i
    have hsi := hs i
    have hb := bit_le_one (u i)
    rw [if_pos (show lowIn (w + 1) 1 i.val from ⟨by omega, by omega⟩),
      if_pos (show upIn (w + 1) 1 i.val by unfold upIn; have := i.isLt; omega)] at hr2
    constructor
    · omega
    · omega
  have hcomb : (∑ i, if i.val + 1 < j then bit (u i) else 0) +
      (∑ i, if i.val < j then (2 - s i) - bit (u i) else 0) =
      (∑ i, if i.val < j then (2 - s i) else 0) - bit (u jm) := by
    have hsplit : (∑ i, if i.val < j then (2 - s i) else 0) =
        (∑ i : Fin w, ((if i.val < j then (2 - s i) else 0) -
          (if i = jm then bit (u i) else 0))) + bit (u jm) := by
      have hptA : ∀ i : Fin w,
          (if i.val < j then (2 - s i) else 0) =
          (((if i.val < j then (2 - s i) else 0) -
            (if i = jm then bit (u i) else 0)) +
            (if i = jm then bit (u i) else 0)) := by
        intro i
        have hsi := hs i
        by_cases hlt : i.val < j
        · by_cases hi : i = jm
          · rw [if_pos hlt, if_pos hi]
            have hb2 : bit (u i) ≤ 2 - s i := by
              have hr2 := hrow3 i
              rw [if_pos (show lowIn (w + 1) 1 i.val from ⟨by omega, by omega⟩),
                if_pos (show upIn (w + 1) 1 i.val by unfold upIn; have := i.isLt; omega)] at hr2
              omega
            omega
          · rw [if_pos hlt, if_neg hi]; omega
        · by_cases hi : i = jm
          · exfalso; rw [hi] at hlt; omega
          · rw [if_neg hlt, if_neg hi]
      rw [Finset.sum_congr rfl (fun i _ => hptA i), Finset.sum_add_distrib,
        Fintype.sum_ite_eq']
    have hptB : ∀ i : Fin w,
        (if i.val + 1 < j then bit (u i) else 0) +
        (if i.val < j then (2 - s i) - bit (u i) else 0) =
        ((if i.val < j then (2 - s i) else 0) -
          (if i = jm then bit (u i) else 0)) := by
      intro i
      have hsi := hs i
      by_cases hij : i.val + 1 = j
      · have hi : i = jm := Fin.ext (by omega)
        have hlt : i.val < j := by omega
        have hb2 : bit (u i) ≤ 2 - s i := by
          have hr2 := hrow3 i
          rw [if_pos (show lowIn (w + 1) 1 i.val from ⟨by omega, by omega⟩),
            if_pos (show upIn (w + 1) 1 i.val by unfold upIn; have := i.isLt; omega)] at hr2
          omega
        rw [if_neg (by omega : ¬ i.val + 1 < j), if_pos hlt, if_pos hi, if_pos hlt]
        simp only [zero_add]
      · by_cases hlt : i.val < j
        · have hup : i.val + 1 < j := by omega
          have hni : i ≠ jm := by
            intro hcontra
            rw [hcontra] at hij
            exact hij hjm1
          have hbi : bit (u i) ≤ 2 - s i := by
            have hr2 := hrow3 i
            rw [if_pos (show lowIn (w + 1) 1 i.val from ⟨by omega, by omega⟩),
              if_pos (show upIn (w + 1) 1 i.val by unfold upIn; have := i.isLt; omega)] at hr2
            omega
          rw [if_pos hup, if_pos hlt, if_pos hlt, if_neg hni, Nat.sub_zero]
          omega
        · rw [if_neg (by omega : ¬ i.val + 1 < j), if_neg hlt, if_neg hlt,
            if_neg (by intro hcontra; rw [hcontra] at hlt; exact hlt hjmj), Nat.sub_zero]
    have hsumB : (∑ i, if i.val + 1 < j then bit (u i) else 0) +
        (∑ i, if i.val < j then (2 - s i) - bit (u i) else 0) =
        (∑ i : Fin w, ((if i.val < j then (2 - s i) else 0) -
          (if i = jm then bit (u i) else 0))) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => hptB i)]
    omega
  have h2sub : (∑ i, if i.val < j then (2 - s i) else 0) = 2 * j - pref s j :=
    sum_ite_lt_sub hs (by omega : j ≤ w)
  have htau : pref tau j + bit (u jm) =
      (∑ i, if i.val < j then (2 - s i) else 0) := by
    rw [key, hupsum_eq, hlowsum_eq]
    have hbj : bit (u jm) ≤ (∑ i, if i.val < j then (2 - s i) else 0) := by
      have hr2 := hrow3 jm
      have hsi := hs jm
      rw [if_pos (show lowIn (w + 1) 1 jm.val from ⟨by omega, by omega⟩),
        if_pos (show upIn (w + 1) 1 jm.val by unfold upIn; have := jm.isLt; omega)] at hr2
      have hpt : ∀ i : Fin w, bit (u i) ≤ 2 - s i := by
        intro i
        have hr3 := hrow3 i
        have hsi3 := hs i
        by_cases hlt : i.val < j
        · rw [if_pos (show lowIn (w + 1) 1 i.val from ⟨by omega, by omega⟩),
            if_pos (show upIn (w + 1) 1 i.val by unfold upIn; have := i.isLt; omega)] at hr3
          omega
        · have hb2 := bit_le_one (u i)
          have hr4 := hrow3 i
          have hsi4 := hs i
          rw [if_pos (show lowIn (w + 1) 1 i.val from ⟨by omega, by omega⟩),
            if_pos (show upIn (w + 1) 1 i.val by unfold upIn; have := i.isLt; omega)] at hr4
          omega
      have hle2 : (∑ i, if i.val < j then (2 - s i) else 0) =
          (∑ i, if i.val < j then (2 - s i) - bit (u i) else 0) +
          (∑ i, if i.val < j then bit (u i) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hsi4 := hs i
        have hb4 := bit_le_one (u i)
        by_cases hlt : i.val < j
        · rw [if_pos hlt, if_pos hlt, if_pos hlt]
          have hb5 : bit (u i) ≤ 2 - s i := hpt i
          omega
        · rw [if_neg hlt, if_neg hlt, if_neg hlt]
      rw [hle2]
      have hterm : bit (u jm) ≤ (if jm.val < j then (2 - s jm) else 0) + 0 := by
        rw [if_pos hjmj]
        omega
      have hle3 : (if jm.val < j then (2 - s jm) else 0) ≤
          (∑ i, if i.val < j then (2 - s i) else 0) :=
        Finset.single_le_sum (f := fun i : Fin w => if i.val < j then (2 - s i) else 0)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ jm)
      omega
    have hcomb2 := hcomb
    omega
  have h1le : pref s j ≤ 2 * j := by
    have hpt : ∀ i : Fin w,
        (if i.val < j then s i else 0) ≤ (if i.val < j then (2 : Nat) else 0) := by
      intro i
      have hsi := hs i
      by_cases hi : i.val < j <;> simp only [hi, if_true, if_false] <;> omega
    have hle2 : (∑ i : Fin w, if i.val < j then s i else 0) ≤
        (∑ i : Fin w, if i.val < j then (2 : Nat) else 0) :=
      Finset.sum_le_sum (fun i _ => hpt i)
    rw [sum_ite_lt_two (by omega : j ≤ w)] at hle2
    exact hle2
  have hfin1 := htau
  have hfin2 := h2sub
  have hfin3 := h1le
  omega


/-- Interior row coupling (C1)-(C3): with `d = s r` and `b = bit (u r)`,
    when both candidate targets of row `r` are in range. -/
theorem couple_C1 {w v t : Nat} {s : Fin w → Nat} {tau : Fin v → Nat}
    {u : Fin w → Bool} (h : realisedMask (t := t) s tau u)
    (r : Fin w) (hlow : lowIn v t r.val) (hup : upIn v t r.val) :
    1 ≤ s r + bit (u r) := by
  have hsi := h.1 r
  have hb := bit_le_one (u r)
  by_cases hs0 : s r = 0
  · have hu := h.2.2.2.1 r hs0 hup
    have hbit1 : bit (u r) = 1 := by rw [hu]; rfl
    omega
  · omega

theorem couple_C2 {w v t : Nat} {s : Fin w → Nat} {tau : Fin v → Nat}
    {u : Fin w → Bool} (h : realisedMask (t := t) s tau u)
    (r : Fin w) (hlow : lowIn v t r.val) (hup : upIn v t r.val) :
    s r + bit (u r) ≤ 2 := by
  have hr := h.2.2.1 r
  rw [if_pos hlow, if_pos hup] at hr
  have hsi := h.1 r
  have hb := bit_le_one (u r)
  omega

theorem couple_C3 {w v t : Nat} {s : Fin w → Nat} {tau : Fin v → Nat}
    {u : Fin w → Bool} (h : realisedMask (t := t) s tau u)
    (r : Fin w) (hlow : lowIn v t r.val) (hup : upIn v t r.val) :
    bit (u r) = 1 → s r ≤ 1 := by
  intro hb1
  have hc2 := couple_C2 h r hlow hup
  omega

theorem couple_C3' {w v t : Nat} {s : Fin w → Nat} {tau : Fin v → Nat}
    {u : Fin w → Bool} (h : realisedMask (t := t) s tau u)
    (r : Fin w) (hlow : lowIn v t r.val) (hup : upIn v t r.val) :
    s r = 2 → bit (u r) = 0 := by
  intro hd
  have hc2 := couple_C2 h r hlow hup
  have hb := bit_le_one (u r)
  omega

theorem couple_not_both_zero {w v t : Nat} {s : Fin w → Nat} {tau : Fin v → Nat}
    {u : Fin w → Bool} (h : realisedMask (t := t) s tau u)
    (r : Fin w) (hlow : lowIn v t r.val) (hup : upIn v t r.val) :
    ¬ (s r = 0 ∧ bit (u r) = 0) := by
  intro hc
  have hc1 := couple_C1 h r hlow hup
  omega

/-- Top-row boundary for `t = 0`, `w = v + 1`: row `w - 1 = v` has upper
    target `v` out of range, so `s (w-1) = 0` admits no mask. -/
theorem top_t0 {v : Nat} {s : Fin (v + 1) → Nat} {tau : Fin v → Nat}
    {u : Fin (v + 1) → Bool} (h : realisedMask (t := 0) s tau u) :
    1 ≤ s ⟨v, by omega⟩ := by
  have hr := h.2.1 ⟨v, by omega⟩
  have hup : ¬ upIn v 0 (⟨v, by omega⟩ : Fin (v + 1)).val := by
    unfold upIn; simp
  rw [if_neg hup] at hr
  have hlowbit : (if lowIn v 0 (⟨v, by omega⟩ : Fin (v + 1)).val then 1 else 0) ≤ 1 := by
    split <;> omega
  omega

theorem no_mask_top_t0 {v : Nat} {s : Fin (v + 1) → Nat} {tau : Fin v → Nat}
    {u : Fin (v + 1) → Bool} (hs0 : s ⟨v, by omega⟩ = 0) :
    ¬ realisedMask (t := 0) s tau u := by
  intro h
  have h1 := top_t0 h
  omega

/-- Row-0 boundary for `t = 0`: row 0's lower target `-1` is out of range,
    so `s 0 = 0` admits no mask and `s 0 ≥ 1`. -/
theorem row0_t0 {v : Nat} (hv : 0 < v) {s : Fin (v + 1) → Nat} {tau : Fin v → Nat}
    {u : Fin (v + 1) → Bool} (h : realisedMask (t := 0) s tau u) :
    1 ≤ s ⟨0, by omega⟩ := by
  have hr := h.2.1 ⟨0, by omega⟩
  have hlow : ¬ lowIn v 0 (⟨0, by omega⟩ : Fin (v + 1)).val := by
    unfold lowIn; simp
  rw [if_neg hlow] at hr
  have hup : upIn v 0 (⟨0, by omega⟩ : Fin (v + 1)).val := by
    unfold upIn
    simp only [Fin.isValue, Fin.val_zero, Nat.zero_add]
    omega
  rw [if_pos hup] at hr
  omega

theorem no_mask_row0_t0 {v : Nat} (hv : 0 < v) {s : Fin (v + 1) → Nat}
    {tau : Fin v → Nat} {u : Fin (v + 1) → Bool}
    (hs0 : s ⟨0, by omega⟩ = 0) :
    ¬ realisedMask (t := 0) s tau u := by
  intro h
  have h1 := row0_t0 hv h
  omega

/-- `t = 1` row-0 boundary: row 0's targets `0, 1` are both in range when
    `v ≥ 2`; `s 0 = 0` forces `u 0 = true`, no exception. -/
theorem row0_t1_forces {w : Nat} (hw : 2 ≤ w) {s : Fin w → Nat}
    {tau : Fin (w + 1) → Nat} {u : Fin w → Bool}
    (h : realisedMask (v := w + 1) (t := 1) s tau u)
    (hs0 : s ⟨0, by omega⟩ = 0) : u ⟨0, by omega⟩ = true :=
  h.2.2.2.1 ⟨0, by omega⟩ hs0 (by unfold upIn; simp; omega)

theorem pref_one_pos_t0 {v : Nat} {s : Fin (v + 1) → Nat} {tau : Fin v → Nat}
    {u : Fin (v + 1) → Bool} (h : realisedMask (t := 0) s tau u) :
    1 ≤ pref s 1 := by
  have h1 : 1 ≤ s ⟨0, by omega⟩ := by
    have hr := h.2.1 ⟨0, by omega⟩
    have hsi := h.1 ⟨0, by omega⟩
    have hlow : ¬ lowIn v 0 (⟨0, by omega⟩ : Fin (v + 1)).val := by
      unfold lowIn; simp
    rw [if_neg hlow] at hr
    split_ifs at hr <;> omega
  rw [pref_one s (by omega : 0 < v + 1)]
  exact h1

#print axioms lemmaP_total
#print axioms lemmaP_t0
#print axioms lemmaP_t1
#print axioms couple_C1
#print axioms couple_C2
#print axioms couple_C3
#print axioms couple_C3'
#print axioms top_t0
#print axioms row0_t0

end ConjAW
