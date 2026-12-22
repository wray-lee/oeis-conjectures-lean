import Proofs.ToricPath_Basic
import Proofs.ToricPath_Values
import Proofs.ToricPath_Transfer
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Tactic

/-! The pair pattern statistics of `pattern_family_homomesic` are not constant. -/

namespace ToricPromotionPath

open Finset Function

variable {n : ℕ} [NeZero n]

/-- The stone labelled `v + 1` (the same map as in `ToricPath_Pairs`, which
this module does not import). -/
def stoneIdx (v : Fin (n - 1)) : Fin n := ⟨v.1 + 1, by have := v.2; omega⟩

theorem stoneIdx_val (v : Fin (n - 1)) : (stoneIdx v).1 = v.1 + 1 := rfl

theorem stoneIdx_ne_zero (v : Fin (n - 1)) : stoneIdx v ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [stoneIdx] at hv

/-- Every nonzero label is a stone. -/
theorem exists_stoneIdx (x : Fin n) (hx : x ≠ 0) :
    ∃ v : Fin (n - 1), stoneIdx v = x := by
  have h1 : 1 ≤ x.1 := by
    rcases Nat.eq_zero_or_pos x.1 with hh | hh
    · exfalso; exact hx (Fin.ext hh)
    · exact hh
  have h2 := x.2
  refine ⟨⟨x.1 - 1, by omega⟩, ?_⟩
  apply Fin.ext
  simp only [stoneIdx]
  omega

/-- `down` on a stone label is the stone `v - 1` in `Fin (n - 1)`. -/
theorem down_stoneIdx (hn : 2 ≤ n) [NeZero (n - 1)] (v : Fin (n - 1)) :
    down (stoneIdx v) = stoneIdx (v + (-1 : Fin (n - 1))) := by
  have hval_neg : ((-1 : Fin (n - 1))).1 = n - 2 := by
    rw [Fin.val_neg', Fin.val_one']
    by_cases hn2 : n - 1 = 1
    · have : n = 2 := by omega
      subst this
      rfl
    · have hm2 : 1 % (n - 1) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm2, Nat.mod_eq_of_lt (by omega : n - 1 - 1 < n - 1)]
      omega
  apply Fin.ext
  by_cases hv0 : v = 0
  · subst hv0
    have h1v : (1 : Fin n).1 = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have heq : stoneIdx (0 : Fin (n - 1)) = (1 : Fin n) := by
      apply Fin.ext
      rw [stoneIdx_val, h1v]; simp
    have hdown : down (stoneIdx (0 : Fin (n - 1))) = -1 := by
      rw [heq]; unfold down; rw [if_pos rfl]
    have e1 : (down (stoneIdx (0 : Fin (n - 1)))).1 = n - 1 := by
      rw [hdown, neg_one_eq (by omega)]
    have e2 : ((0 : Fin (n - 1)) + (-1 : Fin (n - 1))).1 = n - 2 := by
      rw [zero_add]; exact hval_neg
    rw [e1, stoneIdx_val, e2]; omega
  · have hv1 : 1 ≤ v.1 := by
      rcases Nat.eq_zero_or_pos v.1 with hh | hh
      · exfalso; exact hv0 (Fin.ext hh)
      · exact hh
    have hs1 : stoneIdx v ≠ 1 := by
      intro hcon
      apply hv0
      apply Fin.ext
      have hvv := congrArg Fin.val hcon
      have h1v : (1 : Fin n).1 = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      rw [stoneIdx_val, h1v] at hvv
      simp only [Fin.val_zero]
      omega
    have hds : down (stoneIdx v) = stoneIdx v - 1 := by
      unfold down; rw [if_neg hs1]
    have hsub := Fin.val_sub_one_of_ne_zero (i := stoneIdx v) (stoneIdx_ne_zero v)
    have hval : (v + (-1 : Fin (n - 1))).1 = v.1 - 1 := by
      rw [Fin.val_add, hval_neg]
      have hv2 := v.2
      have e1 : v.1 + (n - 2) = (v.1 - 1) + (n - 1) := by omega
      rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hds, hsub, stoneIdx_val, stoneIdx_val, hval]; omega

/-- Iterating `down_stoneIdx`. -/
theorem down_iter_stoneIdx (hn : 2 ≤ n) [NeZero (n - 1)] (t : ℕ) (v : Fin (n - 1)) :
    down^[t] (stoneIdx v) = stoneIdx (v + t • (-1 : Fin (n - 1))) := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, down_stoneIdx hn]
    congr 1
    rw [succ_nsmul]; abel

/-- Transfer along `t` toric steps (the `+1` form, avoiding negation). -/
theorem before_iter_stoneIdx (hn : 3 ≤ n) [NeZero (n - 1)] (σ : Equiv.Perm (Fin n)) (t : ℕ)
    (u v : Fin (n - 1)) :
    Before (stoneIdx u) (stoneIdx v) (toric^[t] σ) ↔
      Before (stoneIdx (u + t • (1 : Fin (n - 1)))) (stoneIdx (v + t • (1 : Fin (n - 1)))) σ := by
  induction t generalizing u v with
  | zero => simp
  | succ t ih =>
    have hdown1 : ∀ w : Fin (n - 1), down (stoneIdx (w + 1)) = stoneIdx w := by
      intro w
      rw [down_stoneIdx (by omega)]
      congr 1; abel
    have hstep := before_toric hn (toric^[t] σ) (stoneIdx (u + 1)) (stoneIdx (v + 1))
      (stoneIdx_ne_zero _) (stoneIdx_ne_zero _)
    rw [hdown1 u, hdown1 v] at hstep
    have htor : toric (toric^[t] σ) = toric^[t + 1] σ := by
      rw [Function.iterate_succ_apply']
    rw [htor] at hstep
    have hih := ih (u + 1) (v + 1)
    have e1 : (u + 1) + t • (1 : Fin (n - 1)) = u + (t + 1) • (1 : Fin (n - 1)) := by
      rw [succ_nsmul]; abel
    have e2 : (v + 1) + t • (1 : Fin (n - 1)) = v + (t + 1) • (1 : Fin (n - 1)) := by
      rw [succ_nsmul]; abel
    rw [e1, e2] at hih
    rw [Function.iterate_succ_apply'] at hstep ⊢
    exact hstep.trans hih

/-- `t • (1 : Fin (n - 1))` has value `t % (n - 1)` (Fin scalar multiplication). -/
theorem nsmul_one_valIdx [NeZero (n - 1)] (hn : 3 ≤ n) (t : ℕ) :
    (t • (1 : Fin (n - 1))).1 = t % (n - 1) := by
  have h1 : ((1 : Fin (n - 1))).1 = 1 % (n - 1) := Fin.val_one' _
  have hpos : 0 < n - 1 := by omega
  induction t with
  | zero => simp
  | succ t ih =>
    rw [succ_nsmul, Fin.val_add, ih, h1]
    have hm2 : 1 % (n - 1) = 1 := by
      by_cases hnn : n - 1 = 1
      · rw [hnn]; exact Nat.mod_eq_of_lt (by omega)
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hm2]
    conv_rhs => rw [Nat.add_mod, hm2]

/-- `down` iterated `n - 1` times is the identity on stones. -/
theorem down_iter_period [NeZero (n - 1)] (hn : 2 ≤ n) (x : Fin n) (hx : x ≠ 0) :
    down^[n - 1] x = x := by
  obtain ⟨v, hv⟩ := exists_stoneIdx x hx
  rw [← hv, down_iter_stoneIdx hn]
  have hper : (n - 1) • (-1 : Fin (n - 1)) = 0 := by
    apply Fin.ext
    have hvm1 : ((-1 : Fin (n - 1))).1 = n - 2 := by
      rw [Fin.val_neg', Fin.val_one']
      by_cases hn2 : n - 1 = 1
      · have : n = 2 := by omega
        subst this; rfl
      · rw [Nat.mod_eq_of_lt (by omega : 1 < n - 1),
          Nat.mod_eq_of_lt (by omega : n - 1 - 1 < n - 1)]
        omega
    -- value of `(n-1) • (-1)` by induction-free val computation:
    have hgen : ∀ t : ℕ, (t • (-1 : Fin (n - 1))).1 = (t * (n - 2)) % (n - 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [succ_nsmul, Fin.val_add, ih, hvm1, Nat.succ_mul]
        have hmod : (t * (n - 2) % (n - 1) + (n - 2)) % (n - 1) =
            (t * (n - 2) + (n - 2)) % (n - 1) := by
          have hm2 : (n - 2) % (n - 1) = n - 2 := Nat.mod_eq_of_lt (by omega)
          conv_lhs => rw [← hm2, ← Nat.add_mod, hm2]
        rw [hmod]
    rw [hgen (n - 1)]
    have hpos : 0 < n - 1 := by omega
    have e2 : (n - 1) * (n - 2) % (n - 1) = 0 := by
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
    rw [e2]
    simp
  rw [hper, add_zero, hv]

/-- Pair form of `values_formula`: the pair statistic as a sum over increasing
value tuples. -/
theorem pair_values_formula {k : ℕ} [NeZero k] (i j i' j' : Fin k)
    (σ : Equiv.Perm (Fin n)) :
    (∑ q : Equiv.Perm (Fin k),
      ((if q.symm i < q.symm j then (1 : ℚ) else 0) -
        if q.symm i' < q.symm j' then (1 : ℚ) else 0) * (patternCount q σ : ℚ)) =
    ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v),
      ((if Before (v i) (v j) σ then (1 : ℚ) else 0) -
        if Before (v i') (v j') σ then (1 : ℚ) else 0) := by
  classical
  have h := values_formula (n := n) (k := k)
    (H := fun R => (if R i j then (1 : ℚ) else 0) - (if R i' j' then (1 : ℚ) else 0)) σ
  have hL : ∀ q : Equiv.Perm (Fin k),
      ((if q.symm i < q.symm j then (1 : ℚ) else 0) -
        if q.symm i' < q.symm j' then (1 : ℚ) else 0) * (patternCount q σ : ℚ) =
      (((@ite ℚ ((fun i j => q.symm i < q.symm j) i j)
          (Classical.propDecidable ((fun i j => q.symm i < q.symm j) i j)) 1 0) -
        (@ite ℚ ((fun i j => q.symm i < q.symm j) i' j')
          (Classical.propDecidable ((fun i j => q.symm i < q.symm j) i' j')) 1 0))) *
        (patternCount q σ : ℚ) := by
    intro q
    by_cases h1 : q.symm i < q.symm j <;> by_cases h2 : q.symm i' < q.symm j' <;>
      simp [h1, h2]
  calc (∑ q : Equiv.Perm (Fin k),
        ((if q.symm i < q.symm j then (1 : ℚ) else 0) -
          if q.symm i' < q.symm j' then (1 : ℚ) else 0) * (patternCount q σ : ℚ))
      = ∑ q : Equiv.Perm (Fin k),
        (((@ite ℚ ((fun i j => q.symm i < q.symm j) i j)
            (Classical.propDecidable ((fun i j => q.symm i < q.symm j) i j)) 1 0) -
          (@ite ℚ ((fun i j => q.symm i < q.symm j) i' j')
            (Classical.propDecidable ((fun i j => q.symm i < q.symm j) i' j')) 1 0)) *
          (patternCount q σ : ℚ)) :=
        Finset.sum_congr rfl (fun q _ => hL q)
    _ = ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v),
        (((@ite ℚ ((fun i j => Before (v i) (v j) σ) i j)
            (Classical.propDecidable ((fun i j => Before (v i) (v j) σ) i j)) 1 0) -
          (@ite ℚ ((fun i j => Before (v i) (v j) σ) i' j')
            (Classical.propDecidable ((fun i j => Before (v i) (v j) σ) i' j')) 1 0))) := h
    _ = ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v),
        ((if Before (v i) (v j) σ then (1 : ℚ) else 0) -
          if Before (v i') (v j') σ then (1 : ℚ) else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h1 : Before (v i) (v j) σ <;> by_cases h2 : Before (v i') (v j') σ <;>
          simp [h1, h2]

/-- Values of a transposition read through `symm`. -/
theorem swap_symm_val_gen (P Q x : Fin n) :
    ((Equiv.swap P Q).symm x).val =
      if x.val = P.val then Q.val else if x.val = Q.val then P.val else x.val := by
  rw [Equiv.symm_swap]
  by_cases h1 : x.val = P.val
  · have hx : x = P := Fin.ext h1
    rw [if_pos h1, hx, Equiv.swap_apply_left]
  · by_cases h2 : x.val = Q.val
    · have hx : x = Q := Fin.ext h2
      rw [if_neg h1, if_pos h2, hx, Equiv.swap_apply_right]
    · have hx1 : x ≠ P := fun hh => h1 (congrArg Fin.val hh)
      have hx2 : x ≠ Q := fun hh => h2 (congrArg Fin.val hh)
      rw [if_neg h1, if_neg h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

/-- A strictly monotone tuple grows at least by the index difference, step form. -/
theorem sm_add_le {k : ℕ} {v : Fin k → Fin n} (hv : StrictMono v) :
    ∀ d (a : Fin k) (h : a.val + d < k), (v a).val + d ≤ (v ⟨a.val + d, h⟩).val := by
  intro d
  induction d with
  | zero =>
    intro a h
    exact Nat.le_refl _
  | succ d ih =>
    intro a h
    have h1 : a.val + d < k := by omega
    have ih' := ih a h1
    have hlt : (⟨a.val + d, h1⟩ : Fin k) < ⟨a.val + (d + 1), h⟩ :=
      Fin.lt_def.mpr (show a.val + d < a.val + (d + 1) by omega)
    have hvltv : (v ⟨a.val + d, h1⟩).val < (v ⟨a.val + (d + 1), h⟩).val :=
      Fin.lt_def.mp (hv hlt)
    omega

/-- Index-difference lower bound for strictly monotone tuples. -/
theorem sm_gap_val {k : ℕ} {v : Fin k → Fin n} (hv : StrictMono v) {a b : Fin k}
    (h : a.val ≤ b.val) : (v a).val + (b.val - a.val) ≤ (v b).val := by
  have hlt : a.val + (b.val - a.val) < k := by have hb := b.isLt; omega
  have h1 := sm_add_le hv (b.val - a.val) a hlt
  have e : (⟨a.val + (b.val - a.val), hlt⟩ : Fin k) = b :=
    Fin.ext (show a.val + (b.val - a.val) = b.val by omega)
  rwa [e] at h1

/-- Lower bound `(v a).val ≥ a.val` for strictly monotone tuples. -/
theorem sm_lower_val {k : ℕ} {v : Fin k → Fin n} (hv : StrictMono v) (hkpos : 0 < k)
    (a : Fin k) : a.val ≤ (v a).val := by
  have hlt0 : ((⟨0, hkpos⟩ : Fin k)).val = 0 := rfl
  have hlt : (⟨0, hkpos⟩ : Fin k).val + a.val < k := by rw [hlt0, Nat.zero_add]; exact a.isLt
  have h1 := sm_add_le hv a.val ⟨0, hkpos⟩ hlt
  have e : (⟨(⟨0, hkpos⟩ : Fin k).val + a.val, hlt⟩ : Fin k) = a := Fin.ext (by simp)
  rw [e] at h1
  omega

/-- Sign lemma: with `σ` swapping the values `i'` and `j`, the pair term is
nonnegative when `i' < i < j` and the gaps agree. -/
theorem pair_term_nonneg {k : ℕ} (hk : k ≤ n) {i j i' j' : Fin k}
    (hij : i < j) (hij' : i' < j') (hlt : i'.val < i.val)
    (hgap : j.val + i'.val = j'.val + i.val) (v : Fin k → Fin n) (hv : StrictMono v) :
    0 ≤ (if Before (v i) (v j)
          (Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        then (1 : ℚ) else 0)
      - (if Before (v i') (v j')
          (Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        then (1 : ℚ) else 0) := by
  have hkpos : 0 < k := by have := i.isLt; omega
  set σ : Equiv.Perm (Fin n) :=
    Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ with hσdef
  have hs_val : ∀ x : Fin n, (σ.symm x).val =
      if x.val = i'.val then j.val else if x.val = j.val then i'.val else x.val := by
    intro x
    rw [hσdef]
    exact swap_symm_val_gen _ _ x
  have hival : i.val < j.val := Fin.lt_def.mp hij
  have hj'le : j'.val ≤ j.val := by omega
  have hlb : ∀ r : Fin k, r.val ≤ (v r).val := fun r => sm_lower_val hv hkpos r
  have hg1 : (v i').val + (i.val - i'.val) ≤ (v i).val := sm_gap_val hv (by omega)
  have hg2 : (v i).val + (j.val - i.val) ≤ (v j).val := sm_gap_val hv (by omega)
  have hg4 : (v j').val + (j.val - j'.val) ≤ (v j).val := sm_gap_val hv hj'le
  have hCnep : (v i).val ≠ i'.val := by have := hlb i'; omega
  suffices hle : (if Before (v i') (v j') σ then (1 : ℚ) else 0) ≤
      (if Before (v i) (v j) σ then (1 : ℚ) else 0) by linarith
  by_cases h2 : Before (v i') (v j') σ
  · have h1 : Before (v i) (v j) σ := by
      have h2v : (σ.symm (v i')).val < (σ.symm (v j')).val := h2
      by_contra h1
      have h1v : (σ.symm (v j)).val ≤ (σ.symm (v i)).val := le_of_not_gt h1
      have hDge : j.val ≤ (v j).val := hlb j
      have main : (v j).val = j.val → False := by
        intro hDq
        have hAval : (v i').val = i'.val := by
          have hg5 : (v i').val + (j.val - i'.val) ≤ (v j).val :=
            sm_gap_val hv (by omega)
          have := hlb i'
          omega
        have hBval : (v j').val = j'.val := by
          have := hlb j'
          omega
        have hsA : (σ.symm (v i')).val = j.val := by
          rw [hs_val (v i'), if_pos hAval]
        have hsBlt : (σ.symm (v j')).val < j.val := by
          rw [hs_val (v j')]
          by_cases hBq : (v j').val = j.val
          · rw [if_neg (by omega), if_pos hBq]; omega
          · rw [if_neg (by omega), if_neg hBq, hBval]; omega
        omega
      by_cases hCq : (v i).val = j.val
      · have hsC : (σ.symm (v i)).val = i'.val := by
          rw [hs_val (v i), if_neg hCnep, if_pos hCq]
        have hDq : (v j).val = j.val := by
          by_contra hDne
          have hDnep : (v j).val ≠ i'.val := by omega
          have hsD : (σ.symm (v j)).val = (v j).val := by
            rw [hs_val (v j), if_neg hDnep, if_neg hDne]
          omega
        exact main hDq
      · have hsC : (σ.symm (v i)).val = (v i).val := by
          rw [hs_val (v i), if_neg hCnep, if_neg hCq]
        by_cases hDq : (v j).val = j.val
        · exact main hDq
        · have hDnep : (v j).val ≠ i'.val := by omega
          have hsD : (σ.symm (v j)).val = (v j).val := by
            rw [hs_val (v j), if_neg hDnep, if_neg hDq]
          omega
    rw [if_pos h2, if_pos h1]
  · rw [if_neg h2]
    split_ifs <;> norm_num

/-- The pair statistics of the family are not constant. -/
theorem pattern_family_nonconstant {k : ℕ} (hk : k ≤ n) (i j i' j' : Fin k) (hij : i < j) (hij' : i' < j')
    (hne : i ≠ i') (hgap : j.1 + i'.1 = j'.1 + i.1) :
    ∃ σ : Equiv.Perm (Fin n), (∑ q : Equiv.Perm (Fin k),
      ((if q.symm i < q.symm j then (1 : ℚ) else 0) - if q.symm i' < q.symm j' then 1 else 0) *
        patternCount q σ) ≠ 0 := by
  have hkpos : 0 < k := by have := i.isLt; omega
  haveI : NeZero k := ⟨by omega⟩
  have hival : i.val < j.val := Fin.lt_def.mp hij
  have hi'val : i'.val < j'.val := Fin.lt_def.mp hij'
  have hne' : i.val ≠ i'.val := fun hh => hne (Fin.ext hh)
  have hijle : i.val ≤ j.val := by omega
  have hij'le : i'.val ≤ j'.val := by omega
  have hgapi : j.val + i'.val = j'.val + i.val := hgap
  have hgap' : j.val + i'.val = j'.val + i.val := hgap
  rcases eq_or_lt_of_le hk with hkn | hklt
  · -- Case `k = n`: the unique value tuple is the identity.
    subst hkn
    have hgap'' : j.val + i'.val = j'.val + i.val := hgap
    refine ⟨Equiv.swap i' j', ?_⟩
    rw [pair_values_formula i j i' j']
    have huniq : ∀ v : Fin k → Fin k, StrictMono v → v = fun r => r := by
      intro v hv
      funext r
      apply Fin.ext
      have hlast : (⟨k - 1, by omega⟩ : Fin k).val = k - 1 := rfl
      have hg := sm_gap_val hv (a := r) (b := ⟨k - 1, by omega⟩) (by simp; omega)
      have hlt := (v ⟨k - 1, by omega⟩).isLt
      have heq : (v r).val = r.val := by
        have hlb := sm_lower_val hv hkpos r
        simp only [hlast] at hg
        omega
      exact heq
    have hfilter : Finset.univ.filter (fun v : Fin k → Fin k => StrictMono v) =
        {fun r => r} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hv; exact huniq v hv
      · intro hv; rw [hv]; exact fun _ _ h => h
    rw [hfilter, Finset.sum_singleton]
    have hs_val : ∀ x : Fin k, ((Equiv.swap i' j').symm x).val =
        if x.val = i'.val then j'.val else if x.val = j'.val then i'.val else x.val :=
      fun x => swap_symm_val_gen _ _ x
    have hB2 : ¬ Before i' j' (Equiv.swap i' j') := by
      show ¬ ((Equiv.swap i' j').symm i').val < ((Equiv.swap i' j').symm j').val
      rw [hs_val i', hs_val j', if_pos rfl, if_neg (by omega), if_pos rfl]
      omega
    have hB1 : Before i j (Equiv.swap i' j') := by
      show ((Equiv.swap i' j').symm i).val < ((Equiv.swap i' j').symm j).val
      have h1 : i.val < j.val := hival
      have h2 : i'.val < j'.val := hi'val
      have h3 : j.val + i'.val = j'.val + i.val := hgap
      have h4 : i.val ≠ i'.val := hne'
      rw [hs_val i, hs_val j]
      split_ifs <;> omega
    rw [if_pos hB1, if_neg hB2]
    norm_num
  · -- Case `k < n`: skip-`j` value tuple as witness term.
    set v0 : Fin k → Fin n := fun r =>
      ⟨if r.val < j.val then r.val else r.val + 1, by
        have hr := r.isLt
        split_ifs <;> omega⟩ with hv0def
    have hv0_val : ∀ r : Fin k, (v0 r).val =
        if r.val < j.val then r.val else r.val + 1 := fun r => rfl
    have hv0SM : StrictMono v0 := by
      intro a b hab
      have habv : a.val < b.val := Fin.lt_def.mp hab
      apply Fin.lt_def.mpr
      rw [hv0_val a, hv0_val b]
      split_ifs <;> omega
    have hv0mem : v0 ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hv0SM⟩
    have hv0i : (v0 i).val = i.val := by rw [hv0_val i, if_pos hival]
    have hv0j : (v0 j).val = j.val + 1 := by rw [hv0_val j, if_neg (by omega)]
    rcases lt_trichotomy i.val i'.val with hlt | heq | hgt
    · -- Subcase `i < i'`: `σ` swaps `i` and `j'`; all terms `≤ 0`, witness term `-1`.
      refine ⟨Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩, ?_⟩
      rw [pair_values_formula i j i' j']
      have hsA : ∀ x : Fin n,
          ((Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
            ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩).symm x).val =
          if x.val = i.val then j'.val
          else if x.val = j'.val then i.val else x.val :=
        fun x => swap_symm_val_gen _ _ x
      have hB1 : ¬ Before (v0 i) (v0 j) (Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
          ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩) := by
        show ¬ ((Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
            ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩).symm (v0 i)).val <
          ((Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
            ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩).symm (v0 j)).val
        rw [hsA (v0 i), hsA (v0 j), hv0i, hv0j, if_pos rfl]
        split_ifs <;> omega
      have hv0j' : (v0 j').val = j'.val + 1 := by
        rw [hv0_val j', if_neg (by omega)]
      have e2 : ((Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
          ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩).symm (v0 j')).val = j'.val + 1 := by
        rw [hsA (v0 j'), hv0j', if_neg (by omega), if_neg (by omega)]
      have hv0i'b : i'.val ≤ (v0 i').val ∧ (v0 i').val ≤ i'.val + 1 := by
        rw [hv0_val i']
        split_ifs <;> omega
      have hB2 : Before (v0 i') (v0 j') (Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
          ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩) := by
        show ((Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
            ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩).symm (v0 i')).val <
          ((Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
            ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩).symm (v0 j')).val
        rw [hsA (v0 i'), e2]
        split_ifs <;> omega
      have hT0 : ((if Before (v0 i) (v0 j) (Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
            ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩) then (1 : ℚ) else 0)
          - (if Before (v0 i') (v0 j') (Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
            ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩) then (1 : ℚ) else 0)) = -1 := by
        rw [if_neg hB1, if_pos hB2]; norm_num
      have hsign : ∀ v ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v),
          ((if Before (v i) (v j) (Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
              ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩) then (1 : ℚ) else 0)
            - (if Before (v i') (v j') (Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
              ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩) then (1 : ℚ) else 0)) ≤ 0 := by
        intro v hv
        have h := pair_term_nonneg hk (i := i') (j := j') (i' := i) (j' := j)
          hij' hij hlt (by omega) v (Finset.mem_filter.mp hv).2
        linarith
      intro hzero
      have hge := Finset.single_le_sum
        (f := fun v => -((if Before (v i) (v j)
              (Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
                ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩) then (1 : ℚ) else 0)
            - (if Before (v i') (v j') (Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
              ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩) then (1 : ℚ) else 0)))
        (fun v hv => by have := hsign v hv; linarith) hv0mem
      rw [Finset.sum_neg_distrib, hT0, hzero] at hge
      norm_num at hge
    · exact absurd (Fin.ext heq) hne
    · -- Subcase `i' < i`: `σ` swaps `i'` and `j`; all terms `≥ 0`, witness term `1`.
      refine ⟨Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
        ⟨j.val, lt_of_lt_of_le j.isLt hk⟩, ?_⟩
      rw [pair_values_formula i j i' j']
      have hsB : ∀ x : Fin n,
          ((Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
            ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).symm x).val =
          if x.val = i'.val then j.val
          else if x.val = j.val then i'.val else x.val :=
        fun x => swap_symm_val_gen _ _ x
      have hv0i' : (v0 i').val = i'.val := by
        rw [hv0_val i', if_pos (by omega)]
      have hv0j' : (v0 j').val = j'.val := by
        rw [hv0_val j', if_pos (by omega)]
      have hB1 : Before (v0 i) (v0 j) (Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
          ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
        show ((Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
            ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).symm (v0 i)).val <
          ((Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
            ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).symm (v0 j)).val
        rw [hsB (v0 i), hsB (v0 j), hv0i, hv0j, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]
        omega
      have hB2 : ¬ Before (v0 i') (v0 j') (Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
          ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
        show ¬ ((Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
            ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).symm (v0 i')).val <
          ((Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
            ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).symm (v0 j')).val
        rw [hsB (v0 i'), hsB (v0 j'), hv0i', hv0j', if_pos rfl, if_neg (by omega),
          if_neg (by omega)]
        omega
      have hT0 : ((if Before (v0 i) (v0 j) (Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
            ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) then (1 : ℚ) else 0)
          - (if Before (v0 i') (v0 j') (Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
            ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) then (1 : ℚ) else 0)) = 1 := by
        rw [if_pos hB1, if_neg hB2]; norm_num
      have hsign : ∀ v ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v),
          0 ≤ ((if Before (v i) (v j) (Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
              ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) then (1 : ℚ) else 0)
            - (if Before (v i') (v j') (Equiv.swap ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩
              ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) then (1 : ℚ) else 0)) := by
        intro v hv
        exact pair_term_nonneg hk hij hij' hgt hgap v (Finset.mem_filter.mp hv).2
      intro hzero
      have hge := Finset.single_le_sum hsign hv0mem
      rw [hT0, hzero] at hge
      norm_num at hge

end ToricPromotionPath
