import Proofs.MuDiv_LowerCount
import Proofs.MuDiv_LowerCert
import Proofs.Leaper_Bridge
import Proofs.MuDiv_Defs
import Proofs.MuDiv_Upper
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lower bound for `d ≥ 2`: the splice certificate family

紙面证明 `.scratch/r49-conj1/L-gen/proof-L.md`。n = mS + t（S = a+b），
Q = max(0, 2m − ⌊(t−1)/d⌋)，K = aQ；π 在 v < K 取 `(-1)^(v/a)`，
在 v ≥ K 取 `B(n-1-v)`（B 为 b 块棋盘）。gap ≥ 1 分两 regime 证明。
-/

namespace Leaper

/-- Shifting a sum whose first `s` terms vanish (verbatim from MuDiv_Lower). -/
theorem sum_shift_subg (f : ℕ → ℤ) (s n : ℕ) :
    (∑ v ∈ Finset.range n, if s ≤ v then f (v - s) else 0) =
      ∑ u ∈ Finset.range (n - s), f u := by
  by_cases h : n ≤ s
  · have hz : n - s = 0 := by omega
    rw [hz, Finset.sum_range_zero]
    apply Finset.sum_eq_zero
    intro v hv
    rw [Finset.mem_range] at hv
    rw [if_neg (by omega)]
  · have h2 : n = s + (n - s) := by omega
    conv_lhs => rw [h2, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun v hv => by
      rw [Finset.mem_range] at hv
      rw [if_neg (by omega)]), zero_add]
    apply Finset.sum_congr rfl
    intro u hu
    rw [if_pos (by omega)]
    congr 1
    omega

/-- Certificate lemma, general steps `p, q`. A 2-factor forces
`2 * Σ π ≤ Σ_{u<n-p} max 0 (π u + π (u+p)) + Σ_{u<n-q} max 0 (π u + π (u+q))`. -/
theorem cert_two_mul_le_gen (p q n : ℕ) (hpq : p ≠ q) (hp0 : 0 < p) (hq0 : 0 < q)
    (π : ℕ → ℤ) (E : Finset (Sym2 (Fin n))) (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph p q n).edgeFinset) :
    2 * (∑ v ∈ Finset.range n, π v) ≤
      (∑ u ∈ Finset.range (n - p), max 0 (π u + π (u + p))) +
      (∑ u ∈ Finset.range (n - q), max 0 (π u + π (u + q))) := by
  have hstep : ∀ (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (s : ℕ),
      (∑ u ∈ Finset.range (n - s), (f u : ℤ) * (π u + π (u + s))) ≤
        ∑ u ∈ Finset.range (n - s), max 0 (π u + π (u + s)) := by
    intro f hf s
    apply Finset.sum_le_sum
    intro u _
    have h1 : (f u : ℤ) ≤ 1 := by exact_mod_cast hf u
    have hnn : (0 : ℤ) ≤ max 0 (π u + π (u + s)) := le_max_left _ _
    calc (f u : ℤ) * (π u + π (u + s))
        ≤ (f u : ℤ) * max 0 (π u + π (u + s)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Int.ofNat_nonneg _)
      _ ≤ 1 * max 0 (π u + π (u + s)) := mul_le_mul_of_nonneg_right h1 hnn
      _ = max 0 (π u + π (u + s)) := one_mul _
  have hregroup_one : ∀ (f : ℕ → ℕ) (s : ℕ) (hz : ∀ i, n ≤ i + s → f i = 0),
      (∑ v ∈ Finset.range n, (π v * (if s ≤ v then (f (v - s) : ℤ) else 0) +
        π v * (f v : ℤ))) =
        ∑ u ∈ Finset.range (n - s), (f u : ℤ) * (π u + π (u + s)) := by
    intro f s hz
    rw [Finset.sum_add_distrib]
    have e1 : (∑ v ∈ Finset.range n, π v * (if s ≤ v then (f (v - s) : ℤ) else 0)) =
        ∑ u ∈ Finset.range (n - s), π (u + s) * (f u : ℤ) := by
      have step1 : (∑ v ∈ Finset.range n,
          π v * (if s ≤ v then (f (v - s) : ℤ) else 0)) =
          ∑ v ∈ Finset.range n, (if s ≤ v then π v * (f (v - s) : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv1 : s ≤ v <;> simp [hv1]
      rw [step1]
      have step2 : (∑ v ∈ Finset.range n,
            (if s ≤ v then π v * (f (v - s) : ℤ) else 0)) =
          ∑ v ∈ Finset.range n,
            (if s ≤ v then (fun u => π (u + s) * (f u : ℤ)) (v - s) else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv1 : s ≤ v
        · rw [if_pos hv1, if_pos hv1]
          show π v * (f (v - s) : ℤ) = π (v - s + s) * (f (v - s) : ℤ)
          rw [Nat.sub_add_cancel hv1]
        · rw [if_neg hv1, if_neg hv1]
      rw [step2, sum_shift_subg (fun u => π (u + s) * (f u : ℤ)) s n]
    have e2 : (∑ v ∈ Finset.range n, π v * (f v : ℤ)) =
        ∑ u ∈ Finset.range (n - s), π u * (f u : ℤ) := by
      have hsub' : Finset.range (n - s) ⊆ Finset.range n := by
        intro x hx
        rw [Finset.mem_range] at hx ⊢
        omega
      have hf : ∀ v ∈ Finset.range n, v ∉ Finset.range (n - s) →
          π v * (f v : ℤ) = 0 := by
        intro v _ hv2
        simp only [Finset.mem_range, not_lt] at hv2
        rw [hz v (by omega), Nat.cast_zero, mul_zero]
      exact (Finset.sum_subset hsub' hf).symm
    rw [e1, e2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hx0 : ∀ i : ℕ, n ≤ i + p → indA E p i = 0 := by
    intro i hi
    simp only [indA, dif_neg (by omega : ¬ i + p < n)]
  have hy0 : ∀ i : ℕ, n ≤ i + q → indB E q i = 0 := by
    intro i hi
    simp only [indB, dif_neg (by omega : ¬ i + q < n)]
  have key : ∀ v < n, 2 * π v =
      π v * (if p ≤ v then (indA E p (v - p) : ℤ) else 0) +
      π v * (if q ≤ v then (indB E q (v - q) : ℤ) else 0) +
      π v * (indA E p v : ℤ) + π v * (indB E q v : ℤ) := by
    intro v hv
    have h := sweep_four (p := p) (q := q) (E := E) hpq hp0 hq0 hdeg hsub v hv
    have h2 := congrArg (fun k : ℕ => π v * (k : ℤ)) h
    simp only [Nat.cast_add, Nat.cast_ofNat] at h2
    have hc1 : ((if p ≤ v then indA E p (v - p) else 0 : ℕ) : ℤ) =
        (if p ≤ v then (indA E p (v - p) : ℤ) else 0) := by
      by_cases hv1 : p ≤ v <;> simp [hv1]
    have hc2 : ((if q ≤ v then indB E q (v - q) else 0 : ℕ) : ℤ) =
        (if q ≤ v then (indB E q (v - q) : ℤ) else 0) := by
      by_cases hv2 : q ≤ v <;> simp [hv2]
    rw [hc1, hc2] at h2
    linarith
  have hsum2 : 2 * (∑ v ∈ Finset.range n, π v) =
      ∑ v ∈ Finset.range n, (π v * (if p ≤ v then (indA E p (v - p) : ℤ) else 0) +
        π v * (if q ≤ v then (indB E q (v - q) : ℤ) else 0) +
        π v * (indA E p v : ℤ) + π v * (indB E q v : ℤ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_range] at hv
    exact key v hv
  have hA := hregroup_one (fun i => indA E p i) p hx0
  have hB := hregroup_one (fun i => indB E q i) q hy0
  have hbA := hstep (fun i => indA E p i) (fun i => indA_le_one p i) p
  have hbB := hstep (fun i => indB E q i) (fun i => indB_le_one q i) q
  have hregroup : (∑ v ∈ Finset.range n, (π v * (if p ≤ v then (indA E p (v - p) : ℤ) else 0) +
        π v * (if q ≤ v then (indB E q (v - q) : ℤ) else 0) +
        π v * (indA E p v : ℤ) + π v * (indB E q v : ℤ))) =
      (∑ v ∈ Finset.range n, (π v * (if p ≤ v then (indA E p (v - p) : ℤ) else 0) +
        π v * (indA E p v : ℤ))) +
      (∑ v ∈ Finset.range n, (π v * (if q ≤ v then (indB E q (v - q) : ℤ) else 0) +
        π v * (indB E q v : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hsum2, hregroup, hA, hB]
  exact add_le_add hbA hbB

/-! ## Sign functions for general `(a, b)` -/

/-- `A(v) = (-1)^(v/a)`. -/
def sgnAg (a v : ℕ) : ℤ := thSign a v

/-- `B(v) = (-1)^(v/b)`. -/
def sgnBg (b v : ℕ) : ℤ := thSign b v

/-- `Br(v) = B(n-1-v)`. -/
def sgnBrg (b n v : ℕ) : ℤ := thSign b (n - 1 - v)

/-- Splice certificate: `A` below `K`, `Br` from `K` on. -/
def certPig (a b n K v : ℕ) : ℤ := if v < K then sgnAg a v else sgnBrg b n v

theorem sgnAg_cases (a v : ℕ) : sgnAg a v = 1 ∨ sgnAg a v = -1 :=
  thSign_cases a v

theorem sgnBrg_cases (b n v : ℕ) : sgnBrg b n v = 1 ∨ sgnBrg b n v = -1 :=
  thSign_cases b (n - 1 - v)

theorem certPig_cases (a b n K v : ℕ) : certPig a b n K v = 1 ∨ certPig a b n K v = -1 := by
  unfold certPig
  split_ifs
  · exact thSign_cases a v
  · exact thSign_cases b (n - 1 - v)

theorem sgnAg_add_a (ha : 1 ≤ a) (v : ℕ) : sgnAg a (v + a) = - sgnAg a v := by
  unfold sgnAg
  exact thSign_add_L (by omega) v

theorem sgnBg_add_b (hb : 1 ≤ b) (v : ℕ) : sgnBg b (v + b) = - sgnBg b v := by
  unfold sgnBg
  exact thSign_add_L (by omega) v

/-- `max(0, πu+πw) = 2` iff both are `+1`, else `0` (verbatim from MuDiv_LowerCert). -/
theorem max_zero_addg (x y : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    max 0 (x + y) = if x = 1 ∧ y = 1 then 2 else 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

theorem cost_eq_two_mul_cardg (π : ℕ → ℤ) (hπ : ∀ v, π v = 1 ∨ π v = -1)
    (p q n : ℕ) :
    (∑ v ∈ Finset.range (n - p), max 0 (π v + π (v + p))) +
      (∑ v ∈ Finset.range (n - q), max 0 (π v + π (v + q))) =
    2 * (((Finset.range (n - p)).filter (fun v => π v = 1 ∧ π (v + p) = 1)).card +
      ((Finset.range (n - q)).filter
        (fun v => π v = 1 ∧ π (v + q) = 1)).card : ℤ) := by
  have hterm : ∀ (s : Finset ℕ) (d : ℕ),
      (∑ v ∈ s, max 0 (π v + π (v + d))) =
        2 * ((s.filter (fun v => π v = 1 ∧ π (v + d) = 1)).card : ℤ) := by
    intro s d
    rw [Finset.sum_congr rfl (g := fun v => if π v = 1 ∧ π (v + d) = 1 then (2 : ℤ) else 0)
      (fun v _ => max_zero_addg (π v) (π (v + d)) (hπ v) (hπ (v + d)))]
    have hcard : (s.filter (fun v => π v = 1 ∧ π (v + d) = 1)).card =
        ∑ v ∈ s, (if π v = 1 ∧ π (v + d) = 1 then (1 : ℤ) else 0) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hcard, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : π v = 1 ∧ π (v + d) = 1 <;> simp [h]
  rw [hterm, hterm]
  push_cast
  ring

/-! ## Step lemmas -/

/-- `B` at step `a`: same sign iff `r < d` (same b-block), else flips.
Here `b = a + d`. -/
theorem sgnBg_add_a (a d v : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    sgnBg (a + d) (v + a) =
      if v % (a + d) < d then sgnBg (a + d) v else - sgnBg (a + d) v := by
  unfold sgnBg thSign
  have hL : 0 < a + d := by omega
  have hdiv : (v + a) / (a + d) =
      v / (a + d) + (if v % (a + d) < d then 0 else 1) := by
    have hdm := Nat.div_add_mod v (a + d)
    have hmod : v % (a + d) < a + d := Nat.mod_lt v hL
    by_cases hr : v % (a + d) < d
    · rw [if_pos hr]
      have hExp : v + a = (v % (a + d) + a) + (a + d) * (v / (a + d)) := by
        have hv : v = (a + d) * (v / (a + d)) + v % (a + d) := hdm.symm
        omega
      have hdiv0 : (v % (a + d) + a) / (a + d) = 0 :=
        Nat.div_eq_of_lt (by omega)
      rw [hExp, Nat.add_mul_div_left _ _ hL, hdiv0, zero_add, add_zero]
    · rw [if_neg hr]
      have hExp : v + a = (v % (a + d) + a) + (a + d) * (v / (a + d)) := by
        have hv : v = (a + d) * (v / (a + d)) + v % (a + d) := hdm.symm
        omega
      have hdiv1 : (v % (a + d) + a) / (a + d) = 1 := by
        apply Nat.div_eq_of_lt_le
        · have h2 : (1 : ℕ) * (a + d) = a + d := by ring
          rw [h2]; omega
        · have h2 : (1 + 1) * (a + d) = 2 * (a + d) := by ring
          rw [h2]; omega
      rw [hExp, Nat.add_mul_div_left _ _ hL, hdiv1, add_comm]
  rw [hdiv]
  by_cases hr : v % (a + d) < d
  · rw [if_pos hr, if_pos hr]
    simp
  · rw [if_neg hr, if_neg hr]
    by_cases hpar : (v / (a + d)) % 2 = 0
    · have h2 : ¬ ((v / (a + d) + 1) % 2 = 0) := by omega
      simp only [hpar, ↓reduceIte, h2]
    · have h2 : (v / (a + d) + 1) % 2 = 0 := by omega
      simp only [show ¬ ((v / (a + d)) % 2 = 0) from hpar, h2, ↓reduceIte]
      norm_num

/-- `A` at step `b = a + d`: same sign iff `r ≥ a - d` (two-block advance), else flips. -/
theorem sgnAg_add_b (a d v : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a) :
    sgnAg a (v + (a + d)) =
      if a - d ≤ v % a then sgnAg a v else - sgnAg a v := by
  unfold sgnAg thSign
  have ha0 : 0 < a := by omega
  have hdiv : (v + (a + d)) / a =
      v / a + (if a - d ≤ v % a then 2 else 1) := by
    have hdm := Nat.div_add_mod v a
    have hmod : v % a < a := Nat.mod_lt v ha0
    by_cases hr : a - d ≤ v % a
    · rw [if_pos hr]
      have hExp : v + (a + d) = (v % a + (a + d)) + a * (v / a) := by
        have hv : v = a * (v / a) + v % a := hdm.symm
        omega
      have hdiv2 : (v % a + (a + d)) / a = 2 := by
        have h2 : a - d + d = a := Nat.sub_add_cancel hda
        have h3 : a ≤ v % a + d := by omega
        apply Nat.div_eq_of_lt_le
        · omega
        · omega
      rw [hExp, Nat.add_mul_div_left _ _ ha0, hdiv2, add_comm]
    · rw [if_neg hr]
      have hExp : v + (a + d) = (v % a + (a + d)) + a * (v / a) := by
        have hv : v = a * (v / a) + v % a := hdm.symm
        omega
      have hdiv1 : (v % a + (a + d)) / a = 1 := by
        apply Nat.div_eq_of_lt_le
        · have h2 : 1 * a = a := by ring
          rw [h2]; omega
        · have h2 : (1 + 1) * a = 2 * a := by ring
          rw [h2]; omega
      rw [hExp, Nat.add_mul_div_left _ _ ha0, hdiv1, add_comm]
  rw [hdiv]
  by_cases hr : a - d ≤ v % a
  · rw [if_pos hr, if_pos hr]
    by_cases hpar : (v / a) % 2 = 0
    · have h2 : (v / a + 2) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte, h2, if_true]
    · have h2 : ¬ ((v / a + 2) % 2 = 0) := by omega
      simp only [show ¬ ((v / a) % 2 = 0) from hpar, if_false, h2]
  · rw [if_neg hr, if_neg hr]
    by_cases hpar : (v / a) % 2 = 0
    · have h2 : ¬ ((v / a + 1) % 2 = 0) := by omega
      simp only [hpar, ↓reduceIte, h2]
    · have h2 : (v / a + 1) % 2 = 0 := by omega
      simp only [show ¬ ((v / a) % 2 = 0) from hpar, h2, ↓reduceIte]
      norm_num

/-- `Br` at step `b` flips. -/
theorem sgnBrg_add_b (b n v : ℕ) (hb : 1 ≤ b) (hv : v + b < n) :
    sgnBrg b n (v + b) = - sgnBrg b n v := by
  have hExp : n - 1 - (v + b) + b = n - 1 - v := by omega
  have h := thSign_add_L (show 0 < b by omega) (n - 1 - (v + b))
  rw [hExp] at h
  have h1 : sgnBrg b n (v + b) = thSign b (n - 1 - (v + b)) := rfl
  have h2 : sgnBrg b n v = thSign b (n - 1 - v) := rfl
  rw [h1, h2, h]
  simp

/-- `Br` at step `a`: `Br(v+a) = Br(v)` iff the reversed index has `r < d`. -/
theorem sgnBrg_add_a (a d n v : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hv : v + a < n) :
    sgnBrg (a + d) n (v + a) =
      if (n - 1 - (v + a)) % (a + d) < d then sgnBrg (a + d) n v else - sgnBrg (a + d) n v := by
  have hstep := sgnBg_add_a a d (n - 1 - (v + a)) ha hd
  have hId : (n - 1 - (v + a)) + a = n - 1 - v := by omega
  unfold sgnBg at hstep
  rw [hId] at hstep
  have h1 : sgnBrg (a + d) n (v + a) = thSign (a + d) (n - 1 - (v + a)) := rfl
  have h2 : sgnBrg (a + d) n v = thSign (a + d) (n - 1 - v) := rfl
  rw [h1, h2]
  by_cases hr : (n - 1 - (v + a)) % (a + d) < d
  · rw [if_pos hr] at hstep ⊢
    rw [hstep]
  · rw [if_neg hr] at hstep ⊢
    rw [hstep]
    simp

/-! ## Pure-B counts -/

/-- Pure-B `a`-step `++` count (reindexing helper): the filtered set equals
full even blocks `j < T` (all `r < d`) plus the tail block `j = T` when `T` even. -/
theorem cardBgen_tail (a d N : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    ((Finset.range N).filter (fun v => v % (a + d) < d ∧
      (v / (a + d)) % 2 = 0 ∧ v + a < N)).card =
    ((N / (a + d) + 1) / 2) * d +
      (if (N / (a + d)) % 2 = 0 then (N % (a + d) - a) else 0) := by
  have hL : 0 < a + d := by omega
  set T := N / (a + d) with hTdef
  set R := N % (a + d) with hRdef
  have hN : N = (a + d) * T + R := (Nat.div_add_mod ..).symm
  have hRlt : R < a + d := Nat.mod_lt _ hL
  have hset : (Finset.range N).filter (fun v => v % (a + d) < d ∧
        (v / (a + d)) % 2 = 0 ∧ v + a < N) =
      (((((Finset.range T).filter (fun j => j % 2 = 0)) ×ˢ (Finset.range d))).image
        (fun p => (a + d) * p.1 + p.2))
      ∪ ((if T % 2 = 0 then Finset.range (R - a) else (∅ : Finset ℕ)).image
        (fun r => (a + d) * T + r)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_image, Finset.mem_product]
    constructor
    · intro hv
      obtain ⟨hvN, hrm, hpar, hva⟩ := hv
      have hdm : v = (a + d) * (v / (a + d)) + v % (a + d) := (Nat.div_add_mod ..).symm
      have hjle : v / (a + d) ≤ T := by
        by_contra hgt
        push Not at hgt
        have h1 : (a + d) * (T + 1) ≤ v := by
          have h2 : (a + d) * (v / (a + d)) ≤ v := by
            have h3 := Nat.div_add_mod v (a + d); omega
          have h4 : (a + d) * (T + 1) ≤ (a + d) * (v / (a + d)) :=
            Nat.mul_le_mul_left _ hgt
          omega
        have h5 : (a + d) * (T + 1) = (a + d) * T + (a + d) := by ring
        omega
      by_cases hjT : v / (a + d) < T
      · left
        exact ⟨⟨v / (a + d), v % (a + d)⟩, ⟨⟨hjT, hpar⟩, hrm⟩, hdm.symm⟩
      · have hjeq : v / (a + d) = T := by omega
        right
        have hparT : T % 2 = 0 := by rw [← hjeq]; omega
        rw [if_pos hparT]
        refine ⟨v % (a + d), ?_, ?_⟩
        · rw [Finset.mem_range]
          have h1 : (a + d) * T + (v % (a + d)) + a < (a + d) * T + R := by
            have h2 : v = (a + d) * (v / (a + d)) + v % (a + d) := hdm
            rw [hjeq] at h2
            have h3 : v + a < (a + d) * T + R := by rw [hN] at hva; exact hva
            omega
          omega
        · have h2 : v = (a + d) * (v / (a + d)) + v % (a + d) := hdm
          rw [hjeq] at h2
          omega
    · intro hv
      rcases hv with hv | hv
      · obtain ⟨⟨j, r⟩, ⟨⟨hjT, hje⟩, hr⟩, hveq⟩ := hv
        subst hveq
        simp only [Prod.fst, Prod.snd]
        have hrlt : r < d := hr
        have hmodv : ((a + d) * j + r) % (a + d) = r := mod_block _ _ _ (by omega)
        have hdivv : ((a + d) * j + r) / (a + d) = j := div_block _ _ _ (by omega)
        have hmul1 : (a + d) * (j + 1) ≤ (a + d) * T := Nat.mul_le_mul_left _ (by omega)
        have hmul2 : (a + d) * (j + 1) = (a + d) * j + (a + d) := by ring
        have hltN : (a + d) * j + r < N := by omega
        refine ⟨hltN, ?_, ?_, ?_⟩
        · rw [hmodv]; exact hrlt
        · rw [hdivv]; omega
        · omega
      · by_cases hparT : T % 2 = 0
        · rw [if_pos hparT] at hv
          obtain ⟨r, hr, hveq⟩ := hv
          subst hveq
          rw [Finset.mem_range] at hr
          have hmodv : ((a + d) * T + r) % (a + d) = r := by
            rw [add_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by
                have h1 : (a + d) * T + r < (a + d) * T + R := by omega
                have h2 : r < R := by omega
                omega)]
          have hdivv : ((a + d) * T + r) / (a + d) = T := div_block _ _ _ (by omega)
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hmodv]
            have h2 : r < R - a := hr
            have h3 : r < d := by omega
            exact h3
          · rw [hdivv]; exact hparT
        · rw [if_neg hparT] at hv
          simp at hv
  rw [hset]
  have hcard_full : ((((Finset.range T).filter (fun j => j % 2 = 0)) ×ˢ (Finset.range d)).image (fun p => (a + d) * p.1 + p.2)).card =
      ((Finset.range T).filter (fun j => j % 2 = 0)).card * d := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    intro x hx y hy hxy
    simp only [Prod.fst, Prod.snd] at hxy ⊢
    have h1 : x.1 = y.1 := by
      have hdmx : x.1 = (x.1) := rfl
      have hfx : (a + d) * x.1 + x.2 = (a + d) * x.1 + x.2 := rfl
      have hmodlt : x.2 < a + d := by
        have h := Finset.mem_product.mp hx
        rw [Finset.mem_range] at h
        omega
      have hmodlt2 : y.2 < a + d := by
        have h := Finset.mem_product.mp hy
        rw [Finset.mem_range] at h
        omega
      have hq1 : ((a + d) * x.1 + x.2) / (a + d) = x.1 := div_block _ _ _ hmodlt
      have hq2 : ((a + d) * y.1 + y.2) / (a + d) = y.1 := div_block _ _ _ hmodlt2
      have heq : (a + d) * x.1 + x.2 = (a + d) * y.1 + y.2 := hxy
      rw [heq] at hq1
      omega
    have h2 : x.2 = y.2 := by
      have heq : (a + d) * x.1 + x.2 = (a + d) * y.1 + y.2 := hxy
      rw [h1] at heq
      omega
    exact Prod.ext h1 h2
  have hcard_tail : ((if T % 2 = 0 then Finset.range (R - a) else (∅ : Finset ℕ)).image
        (fun r => (a + d) * T + r)).card =
      (if T % 2 = 0 then (R - a) else 0) := by
    by_cases hparT : T % 2 = 0
    · rw [if_pos hparT, Finset.card_image_of_injOn, Finset.card_range, if_pos hparT]
      intro x _ y _ hxy
      simp only at hxy
      omega
    · rw [if_neg hparT, Finset.image_empty, Finset.card_empty, if_neg hparT]
  have hdisj : Disjoint ((((Finset.range T).filter (fun j => j % 2 = 0)) ×ˢ (Finset.range d)).image (fun p => (a + d) * p.1 + p.2))
      ((if T % 2 = 0 then Finset.range (R - a) else (∅ : Finset ℕ)).image
        (fun r => (a + d) * T + r)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨⟨j, r⟩, hx2, hxeq⟩ := hx
    have hxmem := Finset.mem_product.mp hx2
    have hjr : r < d := Finset.mem_range.mp hxmem.2
    by_cases hparT : T % 2 = 0
    · have hy' : ∃ r, r ∈ Finset.range (R - a) ∧ (a + d) * T + r = x := by
        simpa [hparT] using hy
      obtain ⟨r2, hr2mem, hyeq⟩ := hy'
      have heq : (a + d) * j + r = (a + d) * T + r2 := by
        have h1 : (a + d) * (j, r).1 + (j, r).2 = x := hxeq
        have h2 : (a + d) * T + r2 = x := hyeq
        simp only [Prod.fst, Prod.snd] at h1
        omega
      have hq1 : ((a + d) * j + r) / (a + d) = j := by
        have hmodlt : r < a + d := by omega
        exact div_block _ _ _ hmodlt
      have hq2 : ((a + d) * T + r2) / (a + d) = T := by
        have hr2lt : r2 < R - a := Finset.mem_range.mp hr2mem
        have hmodlt : r2 < a + d := by omega
        exact div_block _ _ _ hmodlt
      rw [heq, hq2] at hq1
      have hjT : j < T := by
        have h1 : (j, r).1 ∈ (Finset.range T).filter (fun j => j % 2 = 0) := hxmem.1
        simp only [Finset.mem_filter, Finset.mem_range] at h1
        exact h1.1
      omega
    · obtain ⟨r2, hr2mem, _⟩ := hy
      rw [if_neg hparT] at hr2mem
      exact absurd hr2mem (Finset.notMem_empty r2)
  rw [Finset.card_union_of_disjoint hdisj, hcard_full, hcard_tail, card_even_lt]

/-- Pure-B `a`-step `++` count: `((T+1)/2)*d + [T even]*(R-a)+` (paper's
`d*E(T-1) + [T even]*(R-a)+` since `E(T-1) = (T+1)/2` in Nat division). -/theorem cardBgen (a d N : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    ((Finset.range N).filter (fun v => v % (a + d) < d ∧
      (v / (a + d)) % 2 = 0 ∧ v + a < N)).card =
    ((N / (a + d) + 1) / 2) * d +
      (if (N / (a + d)) % 2 = 0 then (N % (a + d) - a) else 0) :=
  cardBgen_tail a d N ha hd

/-! ## Left segment and reversal -/

/-- LL `a`-step `++` zero. -/
theorem cardLL_a_gen (a K : ℕ) (ha : 1 ≤ a) :
    ((Finset.range K).filter (fun v => v + a < K ∧ sgnAg a v = 1 ∧
      sgnAg a (v + a) = 1)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_range] at hv
  obtain ⟨_, h1, h2, h3⟩ := hv
  have hflip := sgnAg_add_a ha v
  omega

/-- LL `b`-step predicate equals `r ≥ a-d`, block even, `+b < K`. -/
theorem cardLL_b_eq (a d K : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a) :
    ((Finset.range K).filter (fun v => v + (a + d) < K ∧ sgnAg a v = 1 ∧
      sgnAg a (v + (a + d)) = 1)).card =
    ((Finset.range K).filter (fun v => a - d ≤ v % a ∧ (v / a) % 2 = 0 ∧
      v + (a + d) < K)).card := by
  congr 1
  apply Finset.filter_congr
  intro v hv
  have hstep := sgnAg_add_b a d v ha hd hda
  constructor
  · intro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, h1⟩
    · by_contra hr
      rw [ite_eq_right hr] at hstep
      omega
    · have hsign : sgnAg a v = 1 := h2
      unfold sgnAg thSign at hsign
      by_contra hnp
      rw [ite_eq_right hnp] at hsign
      norm_num at hsign
  · intro ⟨hr, hpar, hlt⟩
    have hsign : sgnAg a v = 1 := by
      unfold sgnAg thSign
      rw [ite_eq_left hpar]
    rw [ite_eq_left hr, hsign] at hstep
    exact ⟨hlt, hsign, hstep⟩

/-- LL `b`-step count at aligned `K = a*Q`: `d * ((Q-1)/2)` where `(Q-1)/2`
is Nat division (equals `E(Q-3) = ⌊(Q-3)/2⌋+1` for `Q ≥ 2`, `0` for `Q ≤ 1`).
Reindex `v = a*u + (a-d+s)`, `s < d`: condition becomes `u < Q-2`, `u` even. -/
theorem cardLL_b_aligned (a d Q : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a) :
    ((Finset.range (a * Q)).filter (fun v => a - d ≤ v % a ∧ (v / a) % 2 = 0 ∧
      v + (a + d) < a * Q)).card = d * ((Q - 1) / 2) := by
  have hL : 0 < a := by omega
  by_cases hQ2 : Q ≤ 2
  · have heq : (Q - 1) / 2 = 0 := by omega
    rw [heq, mul_zero]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨hK, hrge, hpar, hlt⟩ := hv
    have hdm : v = a * (v / a) + v % a := (Nat.div_add_mod ..).symm
    have hmodlt : v % a < a := Nat.mod_lt v hL
    have hj : v / a ≤ Q - 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : a * Q ≤ v := by
        have h2 : a * (v / a) ≤ v := by
          have h3 := Nat.div_add_mod v a; omega
        have h4 : a * Q ≤ a * (v / a) := Nat.mul_le_mul_left _ (by omega)
        omega
      omega
    have hltQ : v / a < Q := by
      by_contra hge
      push Not at hge
      have h1 : a * Q ≤ a * (v / a) := Nat.mul_le_mul_left _ hge
      have h2 : a * (v / a) ≤ v := by
        have h3 := Nat.div_add_mod v a; omega
      omega
    have h1 : a * (v / a + 2) ≤ v + (a + d) := by
      have h3 : a - d + d = a := Nat.sub_add_cancel hda
      have h4 : a ≤ v % a + d := by omega
      have h5 : a * (v / a) + a ≤ v + d := by omega
      have h6 : a * (v / a + 2) = a * (v / a) + 2 * a := by ring
      omega
    have hv0 : v / a = 0 := by
      have hle : v / a < 2 := by omega
      interval_cases h : v / a
      · rfl
      · simp at hpar
    have hmul0 : a * (v / a) = 0 := by rw [hv0, mul_zero]
    have h9 : a * (v / a + 1) = a * (v / a) + a := by ring
    have hQa : a * (Q - 1) + a = a * Q := by
      have hQ1 : Q - 1 + 1 = Q := by omega
      calc a * (Q - 1) + a = a * ((Q - 1) + 1) := by ring
        _ = a * Q := by rw [hQ1]
    have hQle : a * (Q - 1) ≤ a * 1 := Nat.mul_le_mul_left _ (by omega)
    have h10 : v + (a + d) < a * Q := hlt
    omega
  · have hset : (Finset.range (a * Q)).filter (fun v => a - d ≤ v % a ∧
          (v / a) % 2 = 0 ∧ v + (a + d) < a * Q) =
        ((((Finset.range (Q - 2)).filter (fun u => u % 2 = 0)) ×ˢ (Finset.range d))).image (fun p => a * p.1 + (a - d + p.2)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image,
        Finset.mem_product]
      constructor
      · intro hv
        obtain ⟨hK, hrge, hpar, hlt⟩ := hv
        have hdm : v = a * (v / a) + v % a := (Nat.div_add_mod ..).symm
        have hmodlt : v % a < a := Nat.mod_lt v hL
        have hu : v / a < Q - 2 := by
          by_contra hge
          push Not at hge
          have h1 : a * (v / a + 2) ≤ v + (a + d) := by
            have h2 : a - d ≤ v % a := hrge
            have hda' : d ≤ a := hda
            have h3 : a - d + d = a := Nat.sub_add_cancel hda'
            have h4 : a ≤ v % a + d := by omega
            have h5 : a * (v / a) + a ≤ v + d := by omega
            have h6 : a * (v / a + 2) = a * (v / a) + 2 * a := by ring
            omega
          have h7 : a * Q ≤ a * (v / a + 2) := by
            have hQ2p : 3 ≤ Q := by omega
            have h8 : Q ≤ v / a + 2 := by omega
            exact Nat.mul_le_mul_left _ h8
          omega
        refine ⟨⟨v / a, v % a - (a - d)⟩, ⟨⟨hu, by omega⟩, by omega⟩, ?_⟩
        simp only [Prod.fst, Prod.snd]
        have h3 : a - d + (v % a - (a - d)) = v % a := by omega
        omega
      · intro hv
        obtain ⟨⟨u, s⟩, ⟨⟨hu, hupar⟩, hs⟩, hveq⟩ := hv
        subst hveq
        simp only [Prod.fst, Prod.snd]
        have hslt : s < d := by omega
        have hmodv : (a * u + (a - d + s)) % a = a - d + s := by
          rw [add_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)]
        have hdivv : (a * u + (a - d + s)) / a = u := by
          rw [add_comm, Nat.add_mul_div_left _ _ hL,
            Nat.div_eq_of_lt (by omega : a - d + s < a), zero_add]
        have hmulT : a * u ≤ a * (Q - 2) := Nat.mul_le_mul_left _ (by omega)
        have hrw : a * Q = a * (Q - 2) + a * 2 := by
          have hQ2p : 2 ≤ Q := by omega
          have hsub : Q - 2 + 2 = Q := Nat.sub_add_cancel hQ2p
          have h9 : a * (Q - 2 + 2) = a * (Q - 2) + a * 2 := by ring
          rw [hsub] at h9
          exact h9
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [hmodv]; omega
        · rw [hdivv]; omega
        · have h1 : a * (u + 2) ≤ a * (Q - 2) + a * 2 := by
            have h2 : u + 2 ≤ Q := by omega
            have h3 : a * (u + 2) ≤ a * Q := Nat.mul_le_mul_left _ h2
            omega
          have h2' : a * (u + 2) = a * u + 2 * a := by ring
          have h3 : a - d + s < a := by omega
          have hsub2 : a - d + d = a := Nat.sub_add_cancel hda
          have h3u : u + 3 ≤ Q := by omega
          have h4 : a * (u + 3) ≤ a * Q := Nat.mul_le_mul_left _ h3u
          have h5 : a * (u + 3) = a * (u + 2) + a := by ring
          have heq : (a - d + s) + (a + d) = 2 * a + s := by omega
          omega
    rw [hset, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
      card_even_lt _]
    · have h1 : (Q - 2 + 1) / 2 = (Q - 1) / 2 := by omega
      rw [h1, mul_comm]
    · intro x hx y hy hxy
      simp only [Prod.fst, Prod.snd] at hxy ⊢
      have hxmem := Finset.mem_product.mp hx
      have hymem := Finset.mem_product.mp hy
      have hxs : x.2 < d := Finset.mem_range.mp hxmem.2
      have hys : y.2 < d := Finset.mem_range.mp hymem.2
      have hltx : a - d + x.2 < a := by omega
      have hlty : a - d + y.2 < a := by omega
      have hq1 : (a * x.1 + (a - d + x.2)) / a = x.1 := div_block _ _ _ hltx
      have hq2 : (a * y.1 + (a - d + y.2)) / a = y.1 := div_block _ _ _ hlty
      have heq : a * x.1 + (a - d + x.2) = a * y.1 + (a - d + y.2) := hxy
      rw [heq] at hq1
      have h1 : x.1 = y.1 := by omega
      have hmul : a * x.1 = a * y.1 := by rw [h1]
      have h2 : x.2 = y.2 := by omega
      exact Prod.ext h1 h2

/-! ## Segment sums and reversal -/

/-- `SA(K)` in closed form. -/
theorem segSumA_gen (a K : ℕ) (ha : 1 ≤ a) :
    (∑ v ∈ Finset.range K, sgnAg a v) =
      (a : ℤ) * (if (K / a) % 2 = 1 then 1 else 0) +
        (K % a : ℤ) * thSign a (a * (K / a)) := by
  unfold sgnAg
  exact sum_thSign_range a K (by omega)

/-- Sum of `Brg` over `[L, R)` equals sum of `B` over reflected interval. -/
theorem sum_sgnBrg_Ico (b n L R : ℕ) (hLR : L ≤ R) (hRn : R ≤ n) (hn : 0 < n) :
    (∑ v ∈ Finset.Ico L R, sgnBrg b n v) =
      ∑ w ∈ Finset.Ico (n - R) (n - L), thSign b w := by
  have h : (∑ j ∈ Finset.Ico L R, thSign b (n - 1 - j)) =
      ∑ j ∈ Finset.Ico (n - R) (n - L), thSign b j := by
    have hreflect := Finset.sum_Ico_reflect (fun w => thSign b w) L
      (m := R) (n := n - 1) (by omega)
    have h1 : n - 1 + 1 - R = n - R := by omega
    have h2 : n - 1 + 1 - L = n - L := by omega
    rw [h1, h2] at hreflect
    exact hreflect
  rw [← h]
  apply Finset.sum_congr rfl
  intro v _
  rfl

/-- `SB` over the right segment. -/
theorem segSumBrg (b n K : ℕ) (_hb : 1 ≤ b) (hK : K ≤ n) (hn : 0 < n) :
    (∑ v ∈ Finset.Ico K n, sgnBrg b n v) =
      ∑ w ∈ Finset.range (n - K), thSign b w := by
  rw [sum_sgnBrg_Ico b n K n hK le_rfl hn]
  have h1 : n - n = 0 := by omega
  rw [h1, Nat.Ico_zero_eq_range]

/-- Full sum of the splice certificate splits at `K`. -/
theorem sum_certPig_split (a b n K : ℕ) (hK : K ≤ n) :
    (∑ v ∈ Finset.range n, certPig a b n K v) =
      (∑ v ∈ Finset.range K, sgnAg a v) + ∑ v ∈ Finset.Ico K n, sgnBrg b n v := by
  have hsplit : (∑ v ∈ Finset.range n, certPig a b n K v) =
      (∑ v ∈ Finset.Ico 0 K, certPig a b n K v) +
        ∑ v ∈ Finset.Ico K n, certPig a b n K v := by
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le K) hK]
    simp [Nat.Ico_zero_eq_range]
  rw [hsplit]
  congr 1
  · rw [Nat.Ico_zero_eq_range]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_range] at hv
    unfold certPig sgnAg
    rw [if_pos hv]
  · apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_Ico] at hv
    unfold certPig
    rw [if_neg (by omega)]

/-- RR `b`-step `++` zero. -/
theorem cardRR_b_gen (b n K : ℕ) (hb : 1 ≤ b) :
    ((Finset.range n).filter (fun v => K ≤ v ∧ v + b < n ∧
      sgnBrg b n v = 1 ∧ sgnBrg b n (v + b) = 1)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_range] at hv
  obtain ⟨_, _, hvlt, h1, h2⟩ := hv
  have hflip := sgnBrg_add_b b n v hb (by omega)
  omega

/-- The total `++` count of the splice certificate at step `a` splits into
LL / X / RR. -/
theorem certPig_pp_a_gen (a b n K : ℕ) (ha : 1 ≤ a) (hK : K ≤ n) (hK1 : 1 ≤ K) :
    ((Finset.range (n - a)).filter (fun v => certPig a b n K v = 1 ∧
      certPig a b n K (v + a) = 1)).card =
    ((Finset.range K).filter (fun v => v + a < K ∧ sgnAg a v = 1 ∧
      sgnAg a (v + a) = 1)).card +
    ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
      sgnAg a v = 1 ∧ sgnBrg b n (v + a) = 1)).card +
    ((Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
      sgnBrg b n v = 1 ∧ sgnBrg b n (v + a) = 1)).card := by
  have hset : (Finset.range (n - a)).filter (fun v => certPig a b n K v = 1 ∧
        certPig a b n K (v + a) = 1) =
      ((Finset.range K).filter (fun v => v + a < K ∧ sgnAg a v = 1 ∧
        sgnAg a (v + a) = 1)) ∪
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
        sgnAg a v = 1 ∧ sgnBrg b n (v + a) = 1)) ∪
      ((Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
        sgnBrg b n v = 1 ∧ sgnBrg b n (v + a) = 1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · intro ⟨hv, h1, h2⟩
      have hva : v + a < n := by omega
      by_cases hvK : v < K
      · by_cases hv2K : v + a < K
        · left; left
          have e1 : certPig a b n K v = sgnAg a v := by
            unfold certPig; rw [ite_eq_left hvK]
          have e2 : certPig a b n K (v + a) = sgnAg a (v + a) := by
            unfold certPig; rw [ite_eq_left hv2K]
          exact ⟨by omega, hv2K, by rw [← e1]; exact h1, by rw [← e2]; exact h2⟩
        · left; right
          have e1 : certPig a b n K v = sgnAg a v := by
            unfold certPig; rw [ite_eq_left hvK]
          have e2 : certPig a b n K (v + a) = sgnBrg b n (v + a) := by
            unfold certPig; rw [ite_eq_right (by omega : ¬ (v + a < K))]
          exact ⟨by omega, hvK, by omega, hva, by rw [← e1]; exact h1,
            by rw [← e2]; exact h2⟩
      · right
        have e1 : certPig a b n K v = sgnBrg b n v := by
          unfold certPig; rw [ite_eq_right hvK]
        have e2 : certPig a b n K (v + a) = sgnBrg b n (v + a) := by
          unfold certPig; rw [ite_eq_right (by omega : ¬ (v + a < K))]
        exact ⟨by omega, by omega, hva, by rw [← e1]; exact h1,
          by rw [← e2]; exact h2⟩
    · intro hmem
      rcases hmem with (hL | hX) | hR
      · obtain ⟨hvK, hvlt, h1, h2⟩ := hL
        have e1 : certPig a b n K v = sgnAg a v := by
          unfold certPig; rw [ite_eq_left (by omega : v < K)]
        have e2 : certPig a b n K (v + a) = sgnAg a (v + a) := by
          unfold certPig; rw [ite_eq_left hvlt]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
      · obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hX
        have e1 : certPig a b n K v = sgnAg a v := by
          unfold certPig; rw [ite_eq_left hvK]
        have e2 : certPig a b n K (v + a) = sgnBrg b n (v + a) := by
          unfold certPig; rw [ite_eq_right (by omega : ¬ (v + a < K))]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
      · obtain ⟨hvn, hKv, hva, h1, h2⟩ := hR
        have e1 : certPig a b n K v = sgnBrg b n v := by
          unfold certPig; rw [ite_eq_right (by omega : ¬ (v < K))]
        have e2 : certPig a b n K (v + a) = sgnBrg b n (v + a) := by
          unfold certPig; rw [ite_eq_right (by omega : ¬ (v + a < K))]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
  rw [hset]
  have hd1 : Disjoint ((Finset.range K).filter (fun v => v + a < K ∧
        sgnAg a v = 1 ∧ sgnAg a (v + a) = 1))
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
        sgnAg a v = 1 ∧ sgnBrg b n (v + a) = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    omega
  have hd2 : Disjoint (((Finset.range K).filter (fun v => v + a < K ∧
        sgnAg a v = 1 ∧ sgnAg a (v + a) = 1)) ∪
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
        sgnAg a v = 1 ∧ sgnBrg b n (v + a) = 1)))
      ((Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
        sgnBrg b n v = 1 ∧ sgnBrg b n (v + a) = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hx hy
    rcases hx with hx | hx <;> omega
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-- The total `++` count of the splice certificate at step `b` splits into
LL / X / RR. -/
theorem certPig_pp_b_gen (a b n K : ℕ) (ha : 1 ≤ a) (hK : K ≤ n) (hK1 : 1 ≤ K) :
    ((Finset.range (n - b)).filter (fun v => certPig a b n K v = 1 ∧
      certPig a b n K (v + b) = 1)).card =
    ((Finset.range K).filter (fun v => v + b < K ∧ sgnAg a v = 1 ∧
      sgnAg a (v + b) = 1)).card +
    ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + b ∧
      v + b < n ∧ sgnAg a v = 1 ∧ sgnBrg b n (v + b) = 1)).card +
    ((Finset.range n).filter (fun v => K ≤ v ∧ v + b < n ∧
      sgnBrg b n v = 1 ∧ sgnBrg b n (v + b) = 1)).card := by
  have hset : (Finset.range (n - b)).filter (fun v => certPig a b n K v = 1 ∧
        certPig a b n K (v + b) = 1) =
      ((Finset.range K).filter (fun v => v + b < K ∧ sgnAg a v = 1 ∧
        sgnAg a (v + b) = 1)) ∪
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + b ∧
        v + b < n ∧ sgnAg a v = 1 ∧ sgnBrg b n (v + b) = 1)) ∪
      ((Finset.range n).filter (fun v => K ≤ v ∧ v + b < n ∧
        sgnBrg b n v = 1 ∧ sgnBrg b n (v + b) = 1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · intro ⟨hv, h1, h2⟩
      have hva : v + b < n := by omega
      by_cases hvK : v < K
      · by_cases hv2K : v + b < K
        · left; left
          have e1 : certPig a b n K v = sgnAg a v := by
            unfold certPig; rw [ite_eq_left hvK]
          have e2 : certPig a b n K (v + b) = sgnAg a (v + b) := by
            unfold certPig; rw [ite_eq_left hv2K]
          exact ⟨by omega, hv2K, by rw [← e1]; exact h1, by rw [← e2]; exact h2⟩
        · left; right
          have e1 : certPig a b n K v = sgnAg a v := by
            unfold certPig; rw [ite_eq_left hvK]
          have e2 : certPig a b n K (v + b) = sgnBrg b n (v + b) := by
            unfold certPig; rw [ite_eq_right (by omega : ¬ (v + b < K))]
          exact ⟨by omega, hvK, by omega, hva, by rw [← e1]; exact h1,
            by rw [← e2]; exact h2⟩
      · right
        have e1 : certPig a b n K v = sgnBrg b n v := by
          unfold certPig; rw [ite_eq_right hvK]
        have e2 : certPig a b n K (v + b) = sgnBrg b n (v + b) := by
          unfold certPig; rw [ite_eq_right (by omega : ¬ (v + b < K))]
        exact ⟨by omega, by omega, hva, by rw [← e1]; exact h1,
          by rw [← e2]; exact h2⟩
    · intro hmem
      rcases hmem with (hL | hX) | hR
      · obtain ⟨hvK, hvlt, h1, h2⟩ := hL
        have e1 : certPig a b n K v = sgnAg a v := by
          unfold certPig; rw [ite_eq_left (by omega : v < K)]
        have e2 : certPig a b n K (v + b) = sgnAg a (v + b) := by
          unfold certPig; rw [ite_eq_left hvlt]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
      · obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hX
        have e1 : certPig a b n K v = sgnAg a v := by
          unfold certPig; rw [ite_eq_left hvK]
        have e2 : certPig a b n K (v + b) = sgnBrg b n (v + b) := by
          unfold certPig; rw [ite_eq_right (by omega : ¬ (v + b < K))]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
      · obtain ⟨hvn, hKv, hva, h1, h2⟩ := hR
        have e1 : certPig a b n K v = sgnBrg b n v := by
          unfold certPig; rw [ite_eq_right (by omega : ¬ (v < K))]
        have e2 : certPig a b n K (v + b) = sgnBrg b n (v + b) := by
          unfold certPig; rw [ite_eq_right (by omega : ¬ (v + b < K))]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
  rw [hset]
  have hd1 : Disjoint ((Finset.range K).filter (fun v => v + b < K ∧
        sgnAg a v = 1 ∧ sgnAg a (v + b) = 1))
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + b ∧
        v + b < n ∧ sgnAg a v = 1 ∧ sgnBrg b n (v + b) = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    omega
  have hd2 : Disjoint (((Finset.range K).filter (fun v => v + b < K ∧
        sgnAg a v = 1 ∧ sgnAg a (v + b) = 1)) ∪
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + b ∧
        v + b < n ∧ sgnAg a v = 1 ∧ sgnBrg b n (v + b) = 1)))
      ((Finset.range n).filter (fun v => K ≤ v ∧ v + b < n ∧
        sgnBrg b n v = 1 ∧ sgnBrg b n (v + b) = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hx hy
    rcases hx with hx | hx <;> omega
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
/-- RR `a`-step count equals the pure-B count `cardBgen` on `N = n - K` (reversal bijection). -/
theorem cardRR_a_gen (a d n K : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hK : K ≤ n) :
    ((Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
      sgnBrg (a + d) n v = 1 ∧ sgnBrg (a + d) n (v + a) = 1)).card =
    ((Finset.range (n - K)).filter (fun w => w % (a + d) < d ∧
      (w / (a + d)) % 2 = 0 ∧ w + a < n - K)).card := by
  have hL : 0 < a + d := by omega
  set N := n - K with hNdef
  have hset : (Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
        sgnBrg (a + d) n v = 1 ∧ sgnBrg (a + d) n (v + a) = 1) =
      ((Finset.range N).filter (fun w => w % (a + d) < d ∧
        (w / (a + d)) % 2 = 0 ∧ w + a < N)).image (fun w => n - 1 - (w + a)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hv
      obtain ⟨hvn, hKv, hva, h1, h2⟩ := hv
      set w := n - 1 - (v + a) with hwdef
      have hBrv : sgnBrg (a + d) n v = thSign (a + d) (w + a) := by
        unfold sgnBrg
        congr 2
        omega
      have hBrva : sgnBrg (a + d) n (v + a) = thSign (a + d) w := rfl
      have hstep : thSign (a + d) (w + a) =
          if w % (a + d) < d then thSign (a + d) w else - thSign (a + d) w :=
        sgnBg_add_a a d w ha hd
      rw [hBrv] at h1
      rw [hBrva] at h2
      have hw : w % (a + d) < d := by
        by_contra hw0
        rw [ite_eq_right hw0, h2] at hstep
        rw [h1] at hstep
        norm_num at hstep
      have hpar : (w / (a + d)) % 2 = 0 := by
        unfold thSign at h2
        by_contra hnp
        rw [ite_eq_right hnp] at h2
        norm_num at h2
      have hwN : w < N := by omega
      have hwaN : w + a < N := by omega
      refine ⟨w, ⟨hwN, hw, hpar, hwaN⟩, ?_⟩
      omega
    · intro hv
      obtain ⟨w, ⟨hwN, hwmod, hwpar, hwaN⟩, hveq⟩ := hv
      subst hveq
      have hrev : n - 1 - (n - 1 - (w + a) + a) = w := by omega
      have hva : n - 1 - (w + a) + a < n := by omega
      have hBrv : sgnBrg (a + d) n (n - 1 - (w + a)) = thSign (a + d) (w + a) := by
        unfold sgnBrg
        congr 2
        omega
      have hBrva : sgnBrg (a + d) n (n - 1 - (w + a) + a) = thSign (a + d) w := by
        unfold sgnBrg
        congr 2
      have hstep : thSign (a + d) (w + a) =
          if w % (a + d) < d then thSign (a + d) w else - thSign (a + d) w :=
        sgnBg_add_a a d w ha hd
      have hBrw : thSign (a + d) w = 1 := by
        unfold thSign
        rw [ite_eq_left hwpar]
      rw [ite_eq_left hwmod, hBrw] at hstep
      refine ⟨by omega, by omega, hva, ?_, ?_⟩
      · rw [hBrv, hstep]
      · rw [hBrva, hBrw]
  rw [hset, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  have hx2 := Finset.mem_filter.mp hx
  have hy2 := Finset.mem_filter.mp hy
  have hxN : x < N := Finset.mem_range.mp hx2.1
  have hyN : y < N := Finset.mem_range.mp hy2.1
  have hxa : x + a < N := hx2.2.2.2
  have hya : y + a < N := hy2.2.2.2
  have hxy2 : n - 1 - (x + a) = n - 1 - (y + a) := hxy
  omega
/-- `Brg` block of the reversed index: `w / b` where `w = n-1-(v+s)`. -/
theorem div_block_of_mem {b lo : ℕ} {w : ℕ}
    (h1 : b * lo ≤ w) (h2 : w < b * (lo + 1)) : w / b = lo := by
  apply Nat.div_eq_of_lt_le
  · have h : lo * b = b * lo := by ring
    omega
  · have h : (lo + 1) * b = b * (lo + 1) := by ring
    omega

/-- Cross `a`-step endpoint sign, `rB ≥ a` case: `Brg(v+a) = ε(T)`. -/
theorem sgnBrg_cross_a_ge (a d n K v : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hK : K ≤ n) (hv : K - a ≤ v) (hvK : v < K) (hva : v + a < n)
    (hrB : a ≤ (n - K) % (a + d)) :
    sgnBrg (a + d) n (v + a) = thSign (a + d) ((a + d) * ((n - K) / (a + d))) := by
  have hN : n - K = (a + d) * ((n - K) / (a + d)) + (n - K) % (a + d) :=
    (Nat.div_add_mod ..).symm
  have hN2 : n = K + ((a + d) * ((n - K) / (a + d)) + (n - K) % (a + d)) := by omega
  have hexp : (a + d) * (((n - K) / (a + d)) + 1) =
      (a + d) * ((n - K) / (a + d)) + (a + d) := by ring
  have hmodlt : (n - K) % (a + d) < a + d := Nat.mod_lt _ (by omega)
  have hw1 : (a + d) * ((n - K) / (a + d)) ≤ n - 1 - (v + a) := by omega
  have hw2 : n - 1 - (v + a) < (a + d) * (((n - K) / (a + d)) + 1) := by omega
  unfold sgnBrg thSign
  rw [div_block_of_mem hw1 hw2,
    Nat.mul_div_cancel_left _ (by omega)]

/-- Cross `a`-step endpoint sign, `rB < a` case, block `T` part
(small `v`, i.e. `v - (K-a) < rB`): `Brg(v+a) = ε(T)`. -/
theorem sgnBrg_cross_a_lt_T (a d n K v : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hK : K ≤ n) (hv : K - a ≤ v) (hvK : v < K) (hva : v + a < n)
    (hrB : (n - K) % (a + d) < a) (hvT : v - (K - a) < (n - K) % (a + d)) (hKa : a ≤ K) :
    sgnBrg (a + d) n (v + a) = thSign (a + d) ((a + d) * ((n - K) / (a + d))) := by
  have hN : n - K = (a + d) * ((n - K) / (a + d)) + (n - K) % (a + d) :=
    (Nat.div_add_mod ..).symm
  have hN2 : n = K + ((a + d) * ((n - K) / (a + d)) + (n - K) % (a + d)) := by omega
  have hexp : (a + d) * (((n - K) / (a + d)) + 1) =
      (a + d) * ((n - K) / (a + d)) + (a + d) := by ring
  have hmodlt : (n - K) % (a + d) < a + d := Nat.mod_lt _ (by omega)
  have hsub : v = (K - a) + (v - (K - a)) := by omega
  have hw1 : (a + d) * ((n - K) / (a + d)) ≤ n - 1 - (v + a) := by omega
  have hw2 : n - 1 - (v + a) < (a + d) * (((n - K) / (a + d)) + 1) := by
    have h1 : n - 1 - (v + a) = ((a + d) * ((n - K) / (a + d)) + (n - K) % (a + d)) - 1 - (v - (K - a)) := by omega
    have h2 : v - (K - a) < (n - K) % (a + d) := hvT
    omega
  unfold sgnBrg thSign
  rw [div_block_of_mem hw1 hw2,
    Nat.mul_div_cancel_left _ (by omega)]

/-- Cross `a`-step endpoint sign, `rB < a` case, block `T-1` part
(large `v`, i.e. `rB ≤ v - (K-a)`): `Brg(v+a) = ε(T-1)`. -/
theorem sgnBrg_cross_a_lt_Tm1 (a d n K v : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hK : K ≤ n) (hv : K - a ≤ v) (hvK : v < K) (hva : v + a < n)
    (hrB : (n - K) % (a + d) < a) (hvT : (n - K) % (a + d) ≤ v - (K - a))
    (hT : 1 ≤ (n - K) / (a + d)) (hKa : a ≤ K) :
    sgnBrg (a + d) n (v + a) =
      thSign (a + d) ((a + d) * (((n - K) / (a + d)) - 1)) := by
  have hN : n - K = (a + d) * ((n - K) / (a + d)) + (n - K) % (a + d) :=
    (Nat.div_add_mod ..).symm
  have hN2 : n = K + ((a + d) * ((n - K) / (a + d)) + (n - K) % (a + d)) := by omega
  have hexp : (a + d) * ((n - K) / (a + d)) =
      (a + d) * (((n - K) / (a + d)) - 1) + (a + d) := by
    have h1 : ((n - K) / (a + d)) - 1 + 1 = (n - K) / (a + d) := by omega
    calc (a + d) * ((n - K) / (a + d)) = (a + d) * ((((n - K) / (a + d)) - 1) + 1) := by rw [h1]
      _ = (a + d) * (((n - K) / (a + d)) - 1) + (a + d) := by ring
  have hmodlt : (n - K) % (a + d) < a + d := Nat.mod_lt _ (by omega)
  have hsub : v = (K - a) + (v - (K - a)) := by omega
  have hw1 : (a + d) * (((n - K) / (a + d)) - 1) ≤ n - 1 - (v + a) := by omega
  have hw2 : n - 1 - (v + a) < (a + d) * ((((n - K) / (a + d)) - 1) + 1) := by
    have h1 : n - 1 - (v + a) = ((a + d) * ((n - K) / (a + d)) + (n - K) % (a + d)) - 1 - (v - (K - a)) := by omega
    have h2 : (n - K) % (a + d) ≤ v - (K - a) := hvT
    have h3 : (((n - K) / (a + d)) - 1) + 1 = (n - K) / (a + d) := by omega
    have h4 : (a + d) * ((((n - K) / (a + d)) - 1) + 1) = (a + d) * ((n - K) / (a + d)) := by rw [h3]
    omega
  unfold sgnBrg thSign
  rw [div_block_of_mem hw1 hw2,
    Nat.mul_div_cancel_left _ (by omega)]
/-- `sgnAg` sign helper: `thSign a (a*j) = if j%2=0 then 1 else -1`. -/
theorem sgnAg_Lj (a j : ℕ) (ha : 0 < a) :
    sgnAg a (a * j) = (if j % 2 = 0 then (1 : ℤ) else -1) := thSign_Lj a j ha

/-- `A` is constant `ε(Q-1)` on `[K-a, K)` for aligned `K = a*Q`, `Q ≥ 1`. -/
theorem sgnAg_eq_on_aligned (a Q v : ℕ) (ha : 0 < a) (hQ : 1 ≤ Q)
    (hv1 : a * Q - a ≤ v) (hv2 : v < a * Q) :
    sgnAg a v = thSign a (a * (Q - 1)) := by
  have h3 : Q - 1 + 1 = Q := by omega
  have h6 : a * (Q - 1) + a = a * Q := by
    have h7 : a * ((Q - 1) + 1) = a * (Q - 1) + a := by ring
    rw [h3] at h7
    exact h7.symm
  have hdiv : v / a = Q - 1 := by
    apply Nat.div_eq_of_lt_le
    · have h1 : (Q - 1) * a = a * (Q - 1) := by ring
      omega
    · have h2 : ((Q - 1) + 1) * a = a * Q := by rw [h3]; ring
      omega
  have hL : 0 < a := ha
  have h5 : (a * (Q - 1)) / a = Q - 1 := Nat.mul_div_cancel_left _ hL
  unfold sgnAg thSign
  rw [hdiv, h5]

/-- `sgnAg a v = 1` iff `(v/a) % 2 = 0`. -/
theorem sgnAg_eq_one_iff (a v : ℕ) : sgnAg a v = 1 ↔ (v / a) % 2 = 0 := by
  unfold sgnAg thSign
  constructor
  · intro h
    by_contra hnp
    rw [ite_eq_right hnp] at h
    norm_num at h
  · intro h
    rw [ite_eq_left h]

/-- `thSign b (b*j) = 1` iff `j % 2 = 0`. -/
theorem thSign_Lj_eq_one_iff (b j : ℕ) (hb : 0 < b) :
    thSign b (b * j) = 1 ↔ j % 2 = 0 := by
  constructor
  · intro h
    rw [thSign_Lj b j hb] at h
    by_contra hnp
    rw [ite_eq_right hnp] at h
    norm_num at h
  · intro h
    rw [thSign_Lj b j hb, ite_eq_left h]
/-- Cross `a`-step count at aligned `K = a*Q` (`Q ≥ 1`). -/
theorem cardX_a_gen (a d n Q : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    (hQ : 1 ≤ Q) (hK : a * Q ≤ n) (hNa : a ≤ n - a * Q) :
    ((Finset.range n).filter (fun v => v < a * Q ∧ a * Q ≤ v + a ∧ v + a < n ∧
      sgnAg a v = 1 ∧ sgnBrg (a + d) n (v + a) = 1)).card =
    (if Q % 2 = 1 then
      (if (n - a * Q) % (a + d) ≥ a then
        (if ((n - a * Q) / (a + d)) % 2 = 0 then a else 0)
      else
        (if ((n - a * Q) / (a + d)) % 2 = 0 then (n - a * Q) % (a + d)
        else a - (n - a * Q) % (a + d)))
    else 0) := by
  set K := a * Q with hKdef
  set N := n - K with hNdef
  set T := N / (a + d) with hTdef
  set rB := N % (a + d) with hrBdef
  have hL : 0 < a + d := by omega
  have hKn : K + a ≤ n := by omega
  have hKa : a ≤ K := by
    have h1 : a * 1 ≤ a * Q := Nat.mul_le_mul_left _ hQ
    omega
  have hAconst : ∀ v ∈ Finset.Ico (K - a) K, sgnAg a v = thSign a (a * (Q - 1)) := by
    intro v hv
    rw [Finset.mem_Ico] at hv
    have hv1 : a * Q - a ≤ v := by omega
    have hv2 : v < a * Q := by omega
    exact sgnAg_eq_on_aligned a Q v (by omega) hQ hv1 hv2
  have hset : (Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
        sgnAg a v = 1 ∧ sgnBrg (a + d) n (v + a) = 1) =
      ((Finset.Ico (K - a) K).filter (fun v => sgnAg a v = 1)).filter
        (fun v => sgnBrg (a + d) n (v + a) = 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · intro hv
      obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hv
      exact ⟨⟨⟨by omega, hvK⟩, h1⟩, h2⟩
    · intro hv
      obtain ⟨⟨⟨hvlo, hvK⟩, h1⟩, h2⟩ := hv
      have hva : v + a < n := by omega
      refine ⟨by omega, hvK, by omega, hva, h1, h2⟩
  rw [hset]
  by_cases hQodd : Q % 2 = 1
  · rw [ite_eq_left hQodd]
    by_cases hrBa : a ≤ rB
    · rw [ite_eq_left hrBa]
      have hsignT : ∀ v ∈ Finset.Ico (K - a) K, sgnBrg (a + d) n (v + a) =
          thSign (a + d) ((a + d) * T) := by
        intro v hv
        rw [Finset.mem_Ico] at hv
        have hva : v + a < n := by omega
        have hrB' : a ≤ (n - K) % (a + d) := hrBa
        exact sgnBrg_cross_a_ge a d n K v ha hd hK hv.1 hv.2 hva hrB'
      by_cases hTeven : T % 2 = 0
      · rw [ite_eq_left hTeven]
        have hA1 : thSign a (a * (Q - 1)) = 1 := by
          rw [thSign_Lj _ _ (by omega : 0 < a)]
          rw [ite_eq_left (by omega : (Q - 1) % 2 = 0)]
        have hB1 : thSign (a + d) ((a + d) * T) = 1 := by
          rw [thSign_Lj _ _ (by omega : 0 < a + d), ite_eq_left hTeven]
        have hset2 : (((Finset.Ico (K - a) K).filter (fun v => sgnAg a v = 1)).filter
              (fun v => sgnBrg (a + d) n (v + a) = 1)) = Finset.Ico (K - a) K := by
          apply Finset.eq_of_subset_of_card_le
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_Ico] at hv ⊢
            exact hv.1.1
          · have hsetA : (Finset.Ico (K - a) K).filter (fun v => sgnAg a v = 1) =
                Finset.Ico (K - a) K := by
              apply Finset.filter_true_of_mem
              intro v hv
              have hA := hAconst v hv
              rw [hA, hA1]
            rw [hsetA, Finset.card_filter]
            have hsum : (∑ v ∈ Finset.Ico (K - a) K,
                  (if sgnBrg (a + d) n (v + a) = 1 then (1 : ℕ) else 0)) =
                ∑ v ∈ Finset.Ico (K - a) K, (1 : ℕ) := by
              apply Finset.sum_congr rfl
              intro v hv
              have hB := hsignT v hv
              rw [if_pos (by rw [hB, hB1])]
            rw [hsum, Finset.sum_const, Nat.card_Ico]
            simp
        rw [hset2, Nat.card_Ico]
        have : K - (K - a) = a := by omega
        rw [this]
      · rw [ite_eq_right hTeven]
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_of_forall_notMem
        intro v hv
        have hv2 := Finset.mem_filter.mp hv
        have hv1 := Finset.mem_filter.mp hv2.1
        have hvIco := Finset.mem_Ico.mp hv1.1
        have h1 : sgnAg a v = 1 := hv1.2
        have h2 : sgnBrg (a + d) n (v + a) = 1 := hv2.2
        have hB := hsignT v (Finset.mem_Ico.mpr hvIco)
        have hB1 : ¬ thSign (a + d) ((a + d) * T) = 1 := by
          rw [thSign_Lj_eq_one_iff _ _ (by omega : 0 < a + d)]
          exact hTeven
        rw [hB] at h2
        exact hB1 h2
    · rw [ite_eq_right hrBa]
      have hrBlt : rB < a := by omega
      have hA1 : thSign a (a * (Q - 1)) = 1 := by
        rw [thSign_Lj _ _ (by omega : 0 < a)]
        rw [ite_eq_left (by omega : (Q - 1) % 2 = 0)]
      have hsetA : (Finset.Ico (K - a) K).filter (fun v => sgnAg a v = 1) =
          Finset.Ico (K - a) K := by
        apply Finset.filter_true_of_mem
        intro v hv
        have hA := hAconst v hv
        rw [hA, hA1]
      rw [hsetA]
      by_cases hTeven : T % 2 = 0
      · rw [ite_eq_left hTeven]
        have hT1 : 1 ≤ T := by
          by_contra hcon
          push Not at hcon
          have hT0 : T = 0 := Nat.eq_zero_of_not_pos (by omega : ¬ 0 < T)
          have hrB : rB = N := by
            have hdm : N = (a + d) * T + rB := (Nat.div_add_mod N (a + d)).symm
            rw [hT0] at hdm
            simp only [mul_zero, zero_add] at hdm
            omega
          omega
        have hsetB : (Finset.Ico (K - a) K).filter
              (fun v => sgnBrg (a + d) n (v + a) = 1) =
            Finset.Ico (K - a) (K - a + rB) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · intro hv
            obtain ⟨hvIco, hvB⟩ := hv
            have hva : v + a < n := by omega
            by_cases hvT : v - (K - a) < rB
            · exact ⟨hvIco.1, by omega⟩
            · exfalso
              have hvT' : rB ≤ v - (K - a) := by omega
              have hB := sgnBrg_cross_a_lt_Tm1 a d n K v ha hd hK hvIco.1 hvIco.2 hva
                hrBlt hvT' hT1 hKa
              have hBm1 : thSign (a + d) ((a + d) * (T - 1)) = -1 := by
                rw [thSign_Lj _ _ (by omega : 0 < a + d)]
                rw [ite_eq_right (by omega : ¬ ((T - 1) % 2 = 0))]
              rw [hB, hBm1] at hvB
              norm_num at hvB
          · intro hv
            obtain ⟨hvlo, hvhi⟩ := hv
            have hvIco : K - a ≤ v ∧ v < K := ⟨hvlo, by omega⟩
            refine ⟨hvIco, ?_⟩
            have hva : v + a < n := by omega
            have hvT : v - (K - a) < rB := by omega
            have hB := sgnBrg_cross_a_lt_T a d n K v ha hd hK hvIco.1 hvIco.2 hva
              hrBlt hvT hKa
            have hB1 : thSign (a + d) ((a + d) * T) = 1 := by
              rw [thSign_Lj _ _ (by omega : 0 < a + d), ite_eq_left hTeven]
            rw [hB, hB1]
        rw [hsetB, Nat.card_Ico]
        have : K - a + rB - (K - a) = rB := by omega
        rw [this]
      · rw [ite_eq_right hTeven]
        have hsetB : (Finset.Ico (K - a) K).filter
              (fun v => sgnBrg (a + d) n (v + a) = 1) =
            Finset.Ico (K - a + rB) K := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · intro hv
            obtain ⟨hvIco, hvB⟩ := hv
            have hva : v + a < n := by omega
            by_cases hvT : v - (K - a) < rB
            · exfalso
              have hB := sgnBrg_cross_a_lt_T a d n K v ha hd hK hvIco.1 hvIco.2 hva
                hrBlt hvT hKa
              have hBm1 : thSign (a + d) ((a + d) * T) = -1 := by
                rw [thSign_Lj _ _ (by omega : 0 < a + d)]
                rw [ite_eq_right hTeven]
              rw [hB, hBm1] at hvB
              norm_num at hvB
            · exact ⟨by omega, hvIco.2⟩
          · intro hv
            obtain ⟨hvlo, hvhi⟩ := hv
            have hvIco : K - a ≤ v ∧ v < K := ⟨by omega, hvhi⟩
            refine ⟨hvIco, ?_⟩
            have hva : v + a < n := by omega
            have hvT : rB ≤ v - (K - a) := by omega
            have hT1 : 1 ≤ T := by
              by_contra hcon
              push Not at hcon
              have hT0 : T = 0 := Nat.eq_zero_of_not_pos (by omega : ¬ 0 < T)
              rw [hT0] at hTeven
              simp at hTeven
            have hB := sgnBrg_cross_a_lt_Tm1 a d n K v ha hd hK hvIco.1 hvIco.2 hva
              hrBlt hvT hT1 hKa
            have hB1 : thSign (a + d) ((a + d) * (T - 1)) = 1 := by
              rw [thSign_Lj _ _ (by omega : 0 < a + d)]
              rw [ite_eq_left (by omega : (T - 1) % 2 = 0)]
            rw [hB, hB1]
        rw [hsetB, Nat.card_Ico]
        have : K - (K - a + rB) = a - rB := by omega
        rw [this]
  · rw [ite_eq_right hQodd]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    have hvouter := Finset.mem_filter.mp hv
    have hv1 := Finset.mem_filter.mp hvouter.1
    have hvIco := Finset.mem_Ico.mp hv1.1
    have hvK : v < K := hvIco.2
    have h1 : sgnAg a v = 1 := hv1.2
    have hA := hAconst v (Finset.mem_Ico.mpr hvIco)
    have hAm1 : thSign a (a * (Q - 1)) = -1 := by
      rw [thSign_Lj _ _ (by omega : 0 < a)]
      rw [ite_eq_right (by omega : ¬ ((Q - 1) % 2 = 0))]
    have hcontra : (1 : ℤ) = -1 := by
      have := h1.symm.trans hA
      rw [hAm1] at this
      exact this
    norm_num at hcontra
/-- Cross `b`-step endpoint sign, block `T` part: `v - (K-b) < rB` gives `ε(T)`. -/
theorem sgnBrg_cross_b_T (a d n K v : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    (hK : K ≤ n) (hv : K - (a + d) ≤ v) (hvK : v < K) (hva : v + (a + d) < n)
    (hvT : v - (K - (a + d)) < (n - K) % (a + d)) (hKb : a + d ≤ K) :
    sgnBrg (a + d) n (v + (a + d)) = thSign (a + d) ((a + d) * ((n - K) / (a + d))) := by
  have hN : n - K = (a + d) * ((n - K) / (a + d)) + (n - K) % (a + d) :=
    (Nat.div_add_mod ..).symm
  have hN2 : n = K + ((a + d) * ((n - K) / (a + d)) + (n - K) % (a + d)) := by omega
  have hexp : (a + d) * (((n - K) / (a + d)) + 1) =
      (a + d) * ((n - K) / (a + d)) + (a + d) := by ring
  have hmodlt : (n - K) % (a + d) < a + d := Nat.mod_lt _ (by omega)
  have hsub : v = (K - (a + d)) + (v - (K - (a + d))) := by omega
  have hw1 : (a + d) * ((n - K) / (a + d)) ≤ n - 1 - (v + (a + d)) := by omega
  have hw2 : n - 1 - (v + (a + d)) < (a + d) * (((n - K) / (a + d)) + 1) := by
    have h1 : n - 1 - (v + (a + d)) =
        ((a + d) * ((n - K) / (a + d)) + (n - K) % (a + d)) - 1 - (v - (K - (a + d))) := by omega
    omega
  unfold sgnBrg thSign
  rw [div_block_of_mem hw1 hw2,
    Nat.mul_div_cancel_left _ (by omega)]

/-- Cross `b`-step endpoint sign, block `T-1` part: `rB ≤ v - (K-b)` gives `ε(T-1)`. -/
theorem sgnBrg_cross_b_Tm1 (a d n K v : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    (hK : K ≤ n) (hv : K - (a + d) ≤ v) (hvK : v < K) (hva : v + (a + d) < n)
    (hvT : (n - K) % (a + d) ≤ v - (K - (a + d)))
    (hT : 1 ≤ (n - K) / (a + d)) (hKb : a + d ≤ K) :
    sgnBrg (a + d) n (v + (a + d)) =
      thSign (a + d) ((a + d) * (((n - K) / (a + d)) - 1)) := by
  have hN : n - K = (a + d) * ((n - K) / (a + d)) + (n - K) % (a + d) :=
    (Nat.div_add_mod ..).symm
  have hN2 : n = K + ((a + d) * ((n - K) / (a + d)) + (n - K) % (a + d)) := by omega
  have hexp : (a + d) * ((n - K) / (a + d)) =
      (a + d) * (((n - K) / (a + d)) - 1) + (a + d) := by
    have h1 : ((n - K) / (a + d)) - 1 + 1 = (n - K) / (a + d) := by omega
    calc (a + d) * ((n - K) / (a + d)) = (a + d) * ((((n - K) / (a + d)) - 1) + 1) := by rw [h1]
      _ = (a + d) * (((n - K) / (a + d)) - 1) + (a + d) := by ring
  have hmodlt : (n - K) % (a + d) < a + d := Nat.mod_lt _ (by omega)
  have hsub : v = (K - (a + d)) + (v - (K - (a + d))) := by omega
  have hw1 : (a + d) * (((n - K) / (a + d)) - 1) ≤ n - 1 - (v + (a + d)) := by omega
  have hw2 : n - 1 - (v + (a + d)) < (a + d) * ((((n - K) / (a + d)) - 1) + 1) := by
    have h1 : n - 1 - (v + (a + d)) =
        ((a + d) * ((n - K) / (a + d)) + (n - K) % (a + d)) - 1 - (v - (K - (a + d))) := by omega
    have h3 : (((n - K) / (a + d)) - 1) + 1 = (n - K) / (a + d) := by omega
    have h4 : (a + d) * ((((n - K) / (a + d)) - 1) + 1) = (a + d) * ((n - K) / (a + d)) := by rw [h3]
    omega
  unfold sgnBrg thSign
  rw [div_block_of_mem hw1 hw2,
    Nat.mul_div_cancel_left _ (by omega)]
/-- Cross `b`-step count at aligned `K = a*Q`: equals `cnt1` (`T` even) or `cnt2` (`T` odd). -/
theorem cardX_b_gen (a d n Q : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    (hQ : 2 ≤ Q) (hK : a * Q ≤ n) (hNb : a + d ≤ n - a * Q) :
    ((Finset.range n).filter (fun v => v < a * Q ∧ a * Q ≤ v + (a + d) ∧ v + (a + d) < n ∧
      sgnAg a v = 1 ∧ sgnBrg (a + d) n (v + (a + d)) = 1)).card =
    (if ((n - a * Q) / (a + d)) % 2 = 0 then
      ((Finset.Ico (a * Q - (a + d)) (a * Q - (a + d) + (n - a * Q) % (a + d))).filter
        (fun v => sgnAg a v = 1)).card
    else
      ((Finset.Ico (a * Q - (a + d) + (n - a * Q) % (a + d)) (a * Q)).filter
        (fun v => sgnAg a v = 1)).card) := by
  set K := a * Q with hKdef
  set N := n - K with hNdef
  set T := N / (a + d) with hTdef
  set rB := N % (a + d) with hrBdef
  have hKb : a + d ≤ K := by
    have h1 : a * 2 ≤ a * Q := Nat.mul_le_mul_left _ hQ
    have h2 : a + d ≤ a + a := by omega
    omega
  have hKn : K + (a + d) ≤ n := by omega
  have hset : (Finset.range n).filter (fun v => v < K ∧ K ≤ v + (a + d) ∧
        v + (a + d) < n ∧ sgnAg a v = 1 ∧ sgnBrg (a + d) n (v + (a + d)) = 1) =
      ((Finset.Ico (K - (a + d)) K).filter (fun v => sgnAg a v = 1)).filter
        (fun v => sgnBrg (a + d) n (v + (a + d)) = 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · intro hv
      obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hv
      exact ⟨⟨⟨by omega, hvK⟩, h1⟩, h2⟩
    · intro hv
      obtain ⟨⟨⟨hvlo, hvK⟩, h1⟩, h2⟩ := hv
      have hva : v + (a + d) < n := by omega
      refine ⟨by omega, hvK, by omega, hva, h1, h2⟩
  rw [hset]
  by_cases hTeven : T % 2 = 0
  · rw [ite_eq_left hTeven]
    have hsetB : ((Finset.Ico (K - (a + d)) K).filter (fun v => sgnAg a v = 1)).filter
          (fun v => sgnBrg (a + d) n (v + (a + d)) = 1) =
        ((Finset.Ico (K - (a + d)) (K - (a + d) + rB)).filter
          (fun v => sgnAg a v = 1)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · intro hv
        have hvIco : K - (a + d) ≤ v ∧ v < K := hv.1.1
        have h1 : sgnAg a v = 1 := hv.1.2
        have h2 : sgnBrg (a + d) n (v + (a + d)) = 1 := hv.2
        have hva : v + (a + d) < n := by omega
        by_cases hvT : v - (K - (a + d)) < rB
        · exact ⟨⟨hvIco.1, by omega⟩, h1⟩
        · exfalso
          have hvT' : rB ≤ v - (K - (a + d)) := by omega
          have hT1 : 1 ≤ T := by
            by_contra hcon
            push Not at hcon
            have hT0 : T = 0 := Nat.eq_zero_of_not_pos (by omega : ¬ 0 < T)
            have hdm : N = (a + d) * T + rB := (Nat.div_add_mod N (a + d)).symm
            rw [hT0] at hdm
            simp only [mul_zero, zero_add] at hdm
            have hrBlt : rB < a + d := Nat.mod_lt _ (by omega)
            omega
          have hB := sgnBrg_cross_b_Tm1 a d n K v ha hd hda hK hvIco.1 hvIco.2 hva
            hvT' hT1 hKb
          have hBm1 : thSign (a + d) ((a + d) * (T - 1)) = -1 := by
            have hT1 : 1 ≤ T := by
              by_contra hcon
              push Not at hcon
              have hT0 : T = 0 := Nat.eq_zero_of_not_pos (by omega : ¬ 0 < T)
              have hdm : N = (a + d) * T + rB := (Nat.div_add_mod N (a + d)).symm
              rw [hT0] at hdm
              simp only [mul_zero, zero_add] at hdm
              have hrBlt : rB < a + d := Nat.mod_lt _ (by omega)
              omega
            rw [thSign_Lj _ _ (by omega : 0 < a + d)]
            rw [ite_eq_right (by omega : ¬ ((T - 1) % 2 = 0))]
          rw [hB, hBm1] at h2
          norm_num at h2
      · intro hv
        have hvIco : K - (a + d) ≤ v ∧ v < K - (a + d) + rB := hv.1
        have h1 : sgnAg a v = 1 := hv.2
        have hrB2 : rB < a + d := Nat.mod_lt _ (by omega)
        have hvK2 : v < K := by omega
        refine ⟨⟨⟨hvIco.1, hvK2⟩, h1⟩, ?_⟩
        have hva : v + (a + d) < n := by omega
        have hvT : v - (K - (a + d)) < rB := by omega
        have hB := sgnBrg_cross_b_T a d n K v ha hd hda hK hvIco.1 hvK2 hva hvT hKb
        have hB1 : thSign (a + d) ((a + d) * T) = 1 := by
          rw [thSign_Lj _ _ (by omega : 0 < a + d), ite_eq_left hTeven]
        rw [hB, hB1]
    rw [hsetB]
  · rw [ite_eq_right hTeven]
    have hsetB : ((Finset.Ico (K - (a + d)) K).filter (fun v => sgnAg a v = 1)).filter
          (fun v => sgnBrg (a + d) n (v + (a + d)) = 1) =
        ((Finset.Ico (K - (a + d) + rB) K).filter
          (fun v => sgnAg a v = 1)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · intro hv
        have hvIco : K - (a + d) ≤ v ∧ v < K := hv.1.1
        have h1 : sgnAg a v = 1 := hv.1.2
        have h2 : sgnBrg (a + d) n (v + (a + d)) = 1 := hv.2
        have hva : v + (a + d) < n := by omega
        by_cases hvT : v - (K - (a + d)) < rB
        · exfalso
          have hB := sgnBrg_cross_b_T a d n K v ha hd hda hK hvIco.1 hvIco.2 hva hvT hKb
          have hBm1 : thSign (a + d) ((a + d) * T) = -1 := by
            rw [thSign_Lj _ _ (by omega : 0 < a + d)]
            rw [ite_eq_right hTeven]
          rw [hB, hBm1] at h2
          norm_num at h2
        · exact ⟨⟨by omega, hvIco.2⟩, h1⟩
      · intro hv
        have hvIco : K - (a + d) + rB ≤ v ∧ v < K := hv.1
        have h1 : sgnAg a v = 1 := hv.2
        refine ⟨⟨⟨by omega, hvIco.2⟩, h1⟩, ?_⟩
        have hva : v + (a + d) < n := by omega
        have hvT : rB ≤ v - (K - (a + d)) := by omega
        have hT1 : 1 ≤ T := by
          by_contra hcon
          push Not at hcon
          have hT0 : T = 0 := Nat.eq_zero_of_not_pos (by omega : ¬ 0 < T)
          rw [hT0] at hTeven
          simp at hTeven
        have hvlo : K - (a + d) ≤ v := by omega
        have hB := sgnBrg_cross_b_Tm1 a d n K v ha hd hda hK hvlo hvIco.2 hva
          hvT hT1 hKb
        have hB1 : thSign (a + d) ((a + d) * (T - 1)) = 1 := by
          rw [thSign_Lj _ _ (by omega : 0 < a + d)]
          rw [ite_eq_left (by omega : (T - 1) % 2 = 0)]
        rw [hB, hB1]
    rw [hsetB]
/-- `ε(T)` sign value. -/
theorem thSign_Lj_value (b T : ℕ) (hb : 0 < b) :
    thSign b (b * T) = (if T % 2 = 0 then (1 : ℤ) else -1) := thSign_Lj b T hb

/-- Count of `A = +1` on `[lo, hi)` via prefix counts. -/
theorem cntAg_Ico (a lo hi : ℕ) (ha : 0 < a) (hlo : lo ≤ hi) :
    ((Finset.Ico lo hi).filter (fun v => sgnAg a v = 1)).card =
      ((Finset.range hi).filter (fun v => thSign a v = 1)).card -
      ((Finset.range lo).filter (fun v => thSign a v = 1)).card :=
  cntTh_Ico a lo hi ha hlo

/-- Prefix count of `A = +1` on `[0, N)`. -/
theorem cntAg_prefix (a N : ℕ) (ha : 0 < a) :
    ((Finset.range N).filter (fun v => sgnAg a v = 1)).card =
      a * ((N / a + 1) / 2) + (if (N / a) % 2 = 0 then N % a else 0) :=
  cntTh_prefix a N ha

/-- Prefix count at aligned points: `#{v < a*Q : A v = 1} = a * ((Q+1)/2)`. -/
theorem cntAg_prefix_aligned (a Q : ℕ) (ha : 0 < a) :
    ((Finset.range (a * Q)).filter (fun v => sgnAg a v = 1)).card =
      a * ((Q + 1) / 2) := by
  have h1 : (a * Q) / a = Q := Nat.mul_div_cancel_left Q ha
  have h2 : (a * Q) % a = 0 := Nat.mul_mod_right a Q
  rw [cntAg_prefix a (a * Q) ha, h1, h2]
  by_cases hpar : Q % 2 = 0
  · rw [ite_eq_left hpar]
    simp
  · rw [ite_eq_right hpar]
    simp

/-- `cnt1`+`cnt2` at aligned `K = a*Q`. -/
theorem cnt1_cnt2_aligned (a d Q rB : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    (hQ : 2 ≤ Q) (hrB : rB < a + d) :
    ((Finset.Ico (a * Q - (a + d)) (a * Q - (a + d) + rB)).filter
      (fun v => sgnAg a v = 1)).card =
    (if Q % 2 = 0 then min rB d else rB - d) ∧
    ((Finset.Ico (a * Q - (a + d) + rB) (a * Q)).filter
      (fun v => sgnAg a v = 1)).card =
    (if Q % 2 = 0 then d - min rB d else a - (rB - d)) := by
  have hL : 0 < a := by omega
  set K := a * Q with hKdef
  have hKb : a + d ≤ K := by
    have h1 : a * 2 ≤ a * Q := Nat.mul_le_mul_left _ hQ
    omega
  have hKm1 : K - (a + d) = a * (Q - 2) + (a - d) := by
    have h4 : Q - 2 + 2 = Q := Nat.sub_add_cancel (by omega : 2 ≤ Q)
    have h5 : a * (Q - 2 + 2) = a * (Q - 2) + a * 2 := by ring
    rw [h4] at h5
    have h6 : a - d + d = a := Nat.sub_add_cancel hda
    omega
  have hpreK : ((Finset.range K).filter (fun v => sgnAg a v = 1)).card =
      a * ((Q + 1) / 2) := cntAg_prefix_aligned a Q hL
  have hpreKb : ((Finset.range (K - (a + d))).filter (fun v => sgnAg a v = 1)).card =
      a * ((Q - 1) / 2) + (if (Q - 2) % 2 = 0 then a - d else 0) := by
    have h1 : K - (a + d) = a * (Q - 2) + (a - d) := hKm1
    rw [h1, cntAg_prefix a (a * (Q - 2) + (a - d)) hL]
    have hdiv1 : (a * (Q - 2) + (a - d)) / a = Q - 2 := by
      rw [add_comm, Nat.add_mul_div_left _ _ hL,
        Nat.div_eq_of_lt (by omega : a - d < a), zero_add]
    have hmod1 : (a * (Q - 2) + (a - d)) % a = a - d := by
      rw [add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : a - d < a)]
    rw [hdiv1, hmod1]
    have hQ2 : (Q - 2 + 1) / 2 = (Q - 1) / 2 := by omega
    rw [hQ2]
  have hpreMid : ((Finset.range (K - (a + d) + rB)).filter (fun v => sgnAg a v = 1)).card =
      a * ((Q - 1) / 2) + (if (Q - 2) % 2 = 0 then min (a - d + rB) a else
        (if rB ≤ d then 0 else rB - d)) := by
    have hNm : K - (a + d) + rB = a * (Q - 2) + (a - d + rB) := by omega
    rw [hNm, cntAg_prefix a (a * (Q - 2) + (a - d + rB)) hL]
    by_cases hcase1 : a - d + rB < a
    · have hdiv1 : (a * (Q - 2) + (a - d + rB)) / a = Q - 2 := by
        rw [add_comm, Nat.add_mul_div_left _ _ hL,
          Nat.div_eq_of_lt hcase1, zero_add]
      have hmod1 : (a * (Q - 2) + (a - d + rB)) % a = a - d + rB := by
        rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcase1]
      rw [hdiv1, hmod1]
      have hQ2 : (Q - 2 + 1) / 2 = (Q - 1) / 2 := by omega
      rw [hQ2]
      by_cases hpar : (Q - 2) % 2 = 0
      · rw [ite_eq_left hpar, ite_eq_left hpar]
        have h1 : min (a - d + rB) a = a - d + rB := by omega
        rw [h1]
      · rw [ite_eq_right hpar, ite_eq_right hpar]
        have h1 : rB ≤ d := by omega
        rw [ite_eq_left h1]
    · have h2 : a ≤ a - d + rB := by omega
      have hlt : rB < a + d := hrB
      have h3 : a - d + rB = (rB - d) + a := by omega
      have hdiv1 : (a * (Q - 2) + (a - d + rB)) / a = Q - 1 := by
        rw [h3]
        have hExp : a * (Q - 2) + ((rB - d) + a) = (rB - d) + a * (Q - 1) := by
          have h4 : Q - 2 + 1 = Q - 1 := by omega
          calc a * (Q - 2) + ((rB - d) + a) = (rB - d) + (a * (Q - 2) + a) := by ring
            _ = (rB - d) + a * (Q - 2 + 1) := by ring
            _ = (rB - d) + a * (Q - 1) := by rw [h4]
        rw [hExp, Nat.add_mul_div_left _ _ hL,
          Nat.div_eq_of_lt (by have h6 : a - d + d = a := Nat.sub_add_cancel hda; omega : rB - d < a), zero_add]
      have hmod1 : (a * (Q - 2) + (a - d + rB)) % a = rB - d := by
        rw [h3]
        have hExp : a * (Q - 2) + ((rB - d) + a) = (rB - d) + a * (Q - 1) := by
          have h4 : Q - 2 + 1 = Q - 1 := by omega
          calc a * (Q - 2) + ((rB - d) + a) = (rB - d) + (a * (Q - 2) + a) := by ring
            _ = (rB - d) + a * (Q - 2 + 1) := by ring
            _ = (rB - d) + a * (Q - 1) := by rw [h4]
        rw [hExp, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by have h6 : a - d + d = a := Nat.sub_add_cancel hda; omega : rB - d < a)]
      rw [hdiv1, hmod1]
      by_cases hpar : (Q - 2) % 2 = 0
      · have hQeven : Q % 2 = 0 := by omega
        have h1 : (Q - 1 + 1) / 2 = (Q - 1) / 2 + 1 := by omega
        have h2 : ¬ ((Q - 1) % 2 = 0) := by omega
        rw [h1, ite_eq_right h2, ite_eq_left hpar]
        have h3 : min (a - d + rB) a = a := by omega
        rw [h3]
        have hmul : a * ((Q - 1) / 2 + 1) = a * ((Q - 1) / 2) + a := by ring
        rw [hmul]
        simp
      · have hQodd : ¬ (Q % 2 = 0) := by omega
        have h1 : (Q - 1 + 1) / 2 = (Q - 1) / 2 := by omega
        have h2 : (Q - 1) % 2 = 0 := by omega
        rw [h1, ite_eq_left h2, ite_eq_right hpar]
        by_cases hrBd : rB ≤ d
        · rw [ite_eq_left hrBd]
          have h3 : rB - d = 0 := by omega
          rw [h3]
        · rw [ite_eq_right hrBd]
  have hcnt1 : ((Finset.Ico (K - (a + d)) (K - (a + d) + rB)).filter
        (fun v => sgnAg a v = 1)).card =
      ((Finset.range (K - (a + d) + rB)).filter (fun v => sgnAg a v = 1)).card -
      ((Finset.range (K - (a + d))).filter (fun v => sgnAg a v = 1)).card :=
    cntAg_Ico a (K - (a + d)) (K - (a + d) + rB) hL (by omega)
  have hcnt2 : ((Finset.Ico (K - (a + d) + rB) K).filter
        (fun v => sgnAg a v = 1)).card =
      ((Finset.range K).filter (fun v => sgnAg a v = 1)).card -
      ((Finset.range (K - (a + d) + rB)).filter (fun v => sgnAg a v = 1)).card :=
    cntAg_Ico a (K - (a + d) + rB) K hL (by omega)
  rw [hpreMid] at hcnt1 hcnt2
  rw [hpreKb] at hcnt1
  rw [hpreK] at hcnt2
  constructor
  · rw [hcnt1]
    by_cases hQpar : Q % 2 = 0
    · rw [ite_eq_left hQpar, ite_eq_left (by omega : (Q - 2) % 2 = 0), ite_eq_left (by omega : (Q - 2) % 2 = 0)]
      have h1 : min (a - d + rB) a - (a - d) = min rB d := by
        by_cases hrBd : rB ≤ d
        · have h2 : a - d + rB ≤ a := by omega
          rw [min_eq_left (by omega : a - d + rB ≤ a)]
          have h3 : min rB d = rB := min_eq_left hrBd
          rw [h3]
          omega
        · have h2 : d ≤ rB := by omega
          rw [min_eq_right (by omega : a ≤ a - d + rB)]
          have h3 : min rB d = d := min_eq_right h2
          rw [h3]
          have h6 : a - d + d = a := Nat.sub_add_cancel hda
          omega
      have hge : a - d ≤ min (a - d + rB) a := by omega
      have h2 : a * ((Q - 1) / 2) + min (a - d + rB) a -
          (a * ((Q - 1) / 2) + (a - d)) = min (a - d + rB) a - (a - d) := by omega
      rw [h2, h1]
    · rw [ite_eq_right hQpar, ite_eq_right (by omega : ¬ ((Q - 2) % 2 = 0)), ite_eq_right (by omega : ¬ ((Q - 2) % 2 = 0))]
      by_cases hrBd : rB ≤ d
      · rw [ite_eq_left hrBd]
        have hX : (0 : ℕ) = rB - d := by omega
        omega
      · rw [ite_eq_right hrBd]
        omega
  · rw [hcnt2]
    by_cases hQpar : Q % 2 = 0
    · rw [ite_eq_left hQpar, ite_eq_left (by omega : (Q - 2) % 2 = 0)]
      have h1 : (Q + 1) / 2 = (Q - 1) / 2 + 1 := by omega
      rw [h1]
      have hmul : a * ((Q - 1) / 2 + 1) = a * ((Q - 1) / 2) + a := by ring
      rw [hmul]
      have hge : min (a - d + rB) a ≤ a := by omega
      have h2 : a * ((Q - 1) / 2) + a - (a * ((Q - 1) / 2) + min (a - d + rB) a) =
          a - min (a - d + rB) a := by omega
      rw [h2]
      have h3 : a - min (a - d + rB) a = d - min rB d := by
        by_cases hrBd : rB ≤ d
        · have h4 : min (a - d + rB) a = a - d + rB := by omega
          rw [h4, min_eq_left hrBd]
          omega
        · have h4 : min (a - d + rB) a = a := by omega
          rw [h4, min_eq_right (by omega : d ≤ rB)]
          omega
      rw [h3]
    · rw [ite_eq_right hQpar, ite_eq_right (by omega : ¬ ((Q - 2) % 2 = 0))]
      have h1 : (Q + 1) / 2 = (Q - 1) / 2 + 1 := by omega
      rw [h1]
      have hmul : a * ((Q - 1) / 2 + 1) = a * ((Q - 1) / 2) + a := by ring
      rw [hmul]
      by_cases hrBd : rB ≤ d
      · rw [ite_eq_left hrBd]
        have h3 : rB - d = 0 := by omega
        rw [h3]
        simp
      · rw [ite_eq_right hrBd]
        have hge : a * ((Q - 1) / 2) ≤ a * ((Q - 1) / 2) + (rB - d) := by omega
        have h2 : a * ((Q - 1) / 2) + a - (a * ((Q - 1) / 2) + (rB - d)) =
            a - (rB - d) := by omega
        rw [h2]
/-- Sign value helper for segment sums. -/
theorem thSign_Lj_int (b j : ℕ) (hb : 0 < b) :
    thSign b (b * j) = (if j % 2 = 0 then (1 : ℤ) else -1) := thSign_Lj b j hb

/-- Half-gap closed form at aligned splice `K = a*Q` (`Q ≥ 2`). -/
theorem gap_closed_form (a d n Q : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    (hQ : 2 ≤ Q) (hK : a * Q ≤ n) (hNa : a ≤ n - a * Q) (hNb : a + d ≤ n - a * Q) :
    (∑ v ∈ Finset.range n, certPig a (a + d) n (a * Q) v) -
      (((Finset.range (n - a)).filter (fun v => certPig a (a + d) n (a * Q) v = 1 ∧
        certPig a (a + d) n (a * Q) (v + a) = 1)).card : ℤ) -
      (((Finset.range (n - (a + d))).filter (fun v => certPig a (a + d) n (a * Q) v = 1 ∧
        certPig a (a + d) n (a * Q) (v + (a + d)) = 1)).card : ℤ) =
    (a : ℤ) * (if Q % 2 = 1 then 1 else 0) +
    (a + d : ℤ) * (if ((n - a * Q) / (a + d)) % 2 = 1 then 1 else 0) +
    (((n - a * Q) % (a + d) : ℕ) : ℤ) * thSign (a + d) ((a + d) * ((n - a * Q) / (a + d))) -
    (d : ℤ) * ((((n - a * Q) / (a + d) + 1) / 2 : ℕ) : ℤ) -
    (if ((n - a * Q) / (a + d)) % 2 = 0 then ((n - a * Q) % (a + d) - a : ℕ) else 0) -
    (if Q % 2 = 1 then
      (if (n - a * Q) % (a + d) ≥ a then
        (if ((n - a * Q) / (a + d)) % 2 = 0 then a else 0)
      else
        (if ((n - a * Q) / (a + d)) % 2 = 0 then (n - a * Q) % (a + d)
        else a - (n - a * Q) % (a + d)))
    else 0) -
    (d : ℤ) * (((Q - 1) / 2 : ℕ) : ℤ) -
    (if ((n - a * Q) / (a + d)) % 2 = 0 then
      (if Q % 2 = 0 then min ((n - a * Q) % (a + d)) d else (n - a * Q) % (a + d) - d)
    else
      (if Q % 2 = 0 then d - min ((n - a * Q) % (a + d)) d else a - ((n - a * Q) % (a + d) - d))) := by
  set b := a + d with hbdef
  set K := a * Q with hKdef
  set N := n - K with hNdef
  set T := N / b with hTdef
  set rB := N % b with hrBdef
  have hNb' : b ≤ N := hNb
  have hsum := sum_certPig_split a b n K hK
  have hSA : (∑ v ∈ Finset.range K, sgnAg a v) =
      (a : ℤ) * (if Q % 2 = 1 then 1 else 0) := by
    rw [segSumA_gen a K ha]
    have h1 : K / a = Q := Nat.mul_div_cancel_left Q (by omega)
    rw [h1]
    have h2z : (K : ℤ) % (a : ℤ) = 0 := by
      rw [hKdef]
      push_cast
      exact Int.mul_emod_right _ _
    rw [h2z]
    simp
  have hSB : (∑ v ∈ Finset.Ico K n, sgnBrg b n v) =
      (b : ℤ) * (if T % 2 = 1 then 1 else 0) +
        (rB : ℤ) * thSign b (b * T) := by
    have hn0 : 0 < n := by
      have e1 : a * 1 ≤ a * Q := Nat.mul_le_mul_left _ (by omega : 1 ≤ Q)
      omega
    rw [segSumBrg b n K (by omega) hK hn0, sum_thSign_range b N (by omega)]
    push_cast
    rfl
  have hK1 : 1 ≤ K := by
    have h1 : a * 1 ≤ a * Q := Nat.mul_le_mul_left _ (by omega : 1 ≤ Q)
    rw [← hKdef] at h1
    omega
  have hpp_a := certPig_pp_a_gen a b n K ha hK hK1
  have hpp_b := certPig_pp_b_gen a b n K ha hK hK1
  have hLL_a := cardLL_a_gen a K ha
  have hLL_b : ((Finset.range K).filter (fun v => v + b < K ∧ sgnAg a v = 1 ∧
      sgnAg a (v + b) = 1)).card = d * ((Q - 1) / 2) := by
    have h1 : ((Finset.range K).filter (fun v => v + b < K ∧ sgnAg a v = 1 ∧
        sgnAg a (v + b) = 1)).card =
      ((Finset.range K).filter (fun v => a - d ≤ v % a ∧ (v / a) % 2 = 0 ∧
        v + b < K)).card := cardLL_b_eq a d K ha hd hda
    rw [h1]
    exact cardLL_b_aligned a d Q ha hd hda
  have hRR_a : ((Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
      sgnBrg b n v = 1 ∧ sgnBrg b n (v + a) = 1)).card =
      ((T + 1) / 2) * d + (if T % 2 = 0 then (rB - a) else 0) := by
    rw [cardRR_a_gen a d n K ha hd hK, cardBgen_tail a d N ha hd]
  have hRR_b := cardRR_b_gen b n K (by omega)
  have hX_a0 := cardX_a_gen a d n Q ha hd hda (by omega) hK (by omega)
  have hX_a : ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
        sgnAg a v = 1 ∧ sgnBrg b n (v + a) = 1)).card =
      (if Q % 2 = 1 then
        (if rB ≥ a then (if T % 2 = 0 then a else 0)
        else (if T % 2 = 0 then rB else a - rB))
      else 0) := hX_a0
  have hrBlt : rB < a + d := Nat.mod_lt N (by omega)
  have hX_b := cardX_b_gen a d n Q ha hd hda hQ hK (by omega)
  have hcnt := cnt1_cnt2_aligned a d Q rB ha hd hda hQ hrBlt
  have hX_b_val : ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + b ∧ v + b < n ∧
        sgnAg a v = 1 ∧ sgnBrg b n (v + b) = 1)).card =
      (if T % 2 = 0 then (if Q % 2 = 0 then min rB d else rB - d)
      else (if Q % 2 = 0 then d - min rB d else a - (rB - d))) := by
    rw [hX_b]
    by_cases hTeven : T % 2 = 0
    · rw [ite_eq_left hTeven, ite_eq_left hTeven]
      exact hcnt.1
    · rw [ite_eq_right hTeven, ite_eq_right hTeven]
      exact hcnt.2
  clear hX_a0 hX_b
  rw [hsum, hSA, hSB, hpp_a, hpp_b, hLL_a, hLL_b, hRR_a, hRR_b, hX_a, hX_b_val]
  push_cast
  have hQ1 : (Q % 2 = 1) ↔ Q % 2 ≠ 0 := by omega
  have hT1 : (T % 2 = 1) ↔ T % 2 ≠ 0 := by omega
  by_cases hQpar : Q % 2 = 0 <;> by_cases hTpar : T % 2 = 0 <;> by_cases hrBa : a ≤ rB <;>
    simp [hQ1, hT1, ge_iff_le, hQpar, hTpar, hrBa] <;> ring_nf <;> omega



/-- Cross `a`-step endpoint sign when `N < a` and `Q = 1` (so `K = a` and the
tsub in `v - (K - a)` is `v`): `Brg(v+a) = ε(T)` for `v < rB`, else `ε(T-1)`.
Here `N < a ≤ b` forces `T = 0` and `rB = N`. -/
theorem sgnBrg_cross_a_small (a d n v : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hK : a ≤ n) (hNa : n - a < a) (hv1 : 0 ≤ v) (hv2 : v < a)
    (hva : v + a < n) :
    sgnBrg (a + d) n (v + a) = (1 : ℤ) := by
  have hT0 : (n - a) / (a + d) = 0 := by
    apply Nat.div_eq_of_lt
    omega
  have hrB : (n - a) % (a + d) = n - a := Nat.mod_eq_of_lt (by omega)
  have hdiv0 : (n - 1 - (v + a)) / (a + d) = 0 := by
    apply Nat.div_eq_of_lt
    omega
  unfold sgnBrg thSign
  rw [hdiv0]
  simp

/-- Cross `b`-step endpoint sign when `K = a` (`Q = 1`) and `N ≥ b`: the
starts in `[0, a)` split at `N - b`, i.e. `v - 0 < (N % b) - d` hits block `T`,
else block `T - 1`. -/
theorem sgnBrg_cross_b_Q1 (a d n v : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hK : a ≤ n) (hNb : a + d ≤ n - a) (hv2 : v + (a + d) < n)
    (hvT : v < (n - a) % (a + d) - d) :
    sgnBrg (a + d) n (v + (a + d)) =
      thSign (a + d) ((a + d) * ((n - a) / (a + d))) := by
  have hN : n - a = (a + d) * ((n - a) / (a + d)) + (n - a) % (a + d) :=
    (Nat.div_add_mod ..).symm
  have hN2 : n = a + ((a + d) * ((n - a) / (a + d)) + (n - a) % (a + d)) := by omega
  have hmodlt : (n - a) % (a + d) < a + d := Nat.mod_lt _ (by omega)
  have h1 : n - 1 - (v + (a + d)) =
      ((a + d) * ((n - a) / (a + d)) + (n - a) % (a + d)) - 1 - (v + d) := by omega
  have hw1 : (a + d) * ((n - a) / (a + d)) ≤ n - 1 - (v + (a + d)) := by omega
  have hexp : (a + d) * (((n - a) / (a + d)) + 1) =
      (a + d) * ((n - a) / (a + d)) + (a + d) := by ring
  have hw2 : n - 1 - (v + (a + d)) < (a + d) * (((n - a) / (a + d)) + 1) := by omega
  unfold sgnBrg thSign
  rw [div_block_of_mem hw1 hw2, Nat.mul_div_cancel_left _ (by omega)]

/-- Cross `b`-step endpoint sign when `K = a` (`Q = 1`) and `N ≥ b`, other
part: `(n - a) % (a + d) - d ≤ v` gives block `T - 1`. -/
theorem sgnBrg_cross_b_Q1m1 (a d n v : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hK : a ≤ n) (hNb : a + d ≤ n - a) (hv2 : v + (a + d) < n)
    (hvT : (n - a) % (a + d) - d ≤ v) (hvK : v < a) :
    sgnBrg (a + d) n (v + (a + d)) =
      thSign (a + d) ((a + d) * (((n - a) / (a + d)) - 1)) := by
  have hN : n - a = (a + d) * ((n - a) / (a + d)) + (n - a) % (a + d) :=
    (Nat.div_add_mod ..).symm
  have hN2 : n = a + ((a + d) * ((n - a) / (a + d)) + (n - a) % (a + d)) := by omega
  have hmodlt : (n - a) % (a + d) < a + d := Nat.mod_lt _ (by omega)
  have hT1 : 1 ≤ (n - a) / (a + d) := by
    by_contra hcon
    push Not at hcon
    have hT0 : (n - a) / (a + d) = 0 := Nat.eq_zero_of_not_pos (by omega : ¬ 0 < (n - a) / (a + d))
    rw [hT0] at hN
    simp only [mul_zero, zero_add] at hN
    omega
  have hexp : (a + d) * ((n - a) / (a + d)) =
      (a + d) * (((n - a) / (a + d)) - 1) + (a + d) := by
    have h1 : ((n - a) / (a + d)) - 1 + 1 = (n - a) / (a + d) := by omega
    calc (a + d) * ((n - a) / (a + d)) = (a + d) * ((((n - a) / (a + d)) - 1) + 1) := by rw [h1]
      _ = (a + d) * (((n - a) / (a + d)) - 1) + (a + d) := by ring
  have h1 : n - 1 - (v + (a + d)) =
      ((a + d) * ((n - a) / (a + d)) + (n - a) % (a + d)) - 1 - (v + d) := by omega
  have hrBlt3 : (n - a) % (a + d) < a + d := Nat.mod_lt _ (by omega)
  have hvT2 : (n - a) % (a + d) ≤ v + d := by omega
  have hw1eq : (a + d) * (((n - a) / (a + d)) - 1) + (a + d) =
      (a + d) * ((n - a) / (a + d)) := by omega
  have hv1 : v + 1 ≤ a + (n - a) % (a + d) := by omega
  have hw1 : (a + d) * (((n - a) / (a + d)) - 1) ≤ n - 1 - (v + (a + d)) := by
    rw [h1, hexp]
    omega
  have h3 : (((n - a) / (a + d)) - 1) + 1 = (n - a) / (a + d) := by omega
  have h4 : (a + d) * ((((n - a) / (a + d)) - 1) + 1) = (a + d) * ((n - a) / (a + d)) := by rw [h3]
  have hw2 : n - 1 - (v + (a + d)) < (a + d) * ((((n - a) / (a + d)) - 1) + 1) := by
    rw [h1, h4]
    omega
  unfold sgnBrg thSign
  rw [div_block_of_mem hw1 hw2, Nat.mul_div_cancel_left _ (by omega)]

theorem gap_closed_form_Q0 (a d n : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    (∑ v ∈ Finset.range n, certPig a (a + d) n 0 v) -
      (((Finset.range (n - a)).filter (fun v => certPig a (a + d) n 0 v = 1 ∧
        certPig a (a + d) n 0 (v + a) = 1)).card : ℤ) -
      (((Finset.range (n - (a + d))).filter (fun v => certPig a (a + d) n 0 v = 1 ∧
        certPig a (a + d) n 0 (v + (a + d)) = 1)).card : ℤ) =
    (a + d : ℤ) * (if (n / (a + d)) % 2 = 1 then 1 else 0) +
    (((n % (a + d)) : ℕ) : ℤ) * thSign (a + d) ((a + d) * (n / (a + d))) -
    (d : ℤ) * ((((n / (a + d) + 1) / 2 : ℕ)) : ℤ) -
    (if (n / (a + d)) % 2 = 0 then ((n % (a + d) - a : ℕ) : ℤ) else 0) := by
  have hpid : ∀ v : ℕ, certPig a (a + d) n 0 v = sgnBrg (a + d) n v := by
    intro v
    unfold certPig
    rw [ite_eq_right (by omega : ¬ v < 0)]
  have hsum : (∑ v ∈ Finset.range n, certPig a (a + d) n 0 v) =
      ∑ v ∈ Finset.range n, sgnBrg (a + d) n v := by
    apply Finset.sum_congr rfl
    intro v _
    exact hpid v
  have hsumB : (∑ v ∈ Finset.range n, sgnBrg (a + d) n v) =
      ∑ w ∈ Finset.range n, thSign (a + d) w := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hnpos : 0 < n := by omega
      have h := segSumBrg (a + d) n 0 (by omega) (by omega) hnpos
      rw [Nat.sub_zero] at h
      rw [← h]
      simp only [Nat.Ico_zero_eq_range]
  have hSB : (∑ w ∈ Finset.range n, thSign (a + d) w) =
      (a + d : ℤ) * (if (n / (a + d)) % 2 = 1 then 1 else 0) +
        (((n % (a + d)) : ℕ) : ℤ) * thSign (a + d) ((a + d) * (n / (a + d))) := by
    rw [sum_thSign_range (a + d) n (by omega)]
    push_cast
    ring
  have hTa : ((Finset.range (n - a)).filter (fun v => certPig a (a + d) n 0 v = 1 ∧
        certPig a (a + d) n 0 (v + a) = 1)).card =
      ((n / (a + d) + 1) / 2) * d +
        (if (n / (a + d)) % 2 = 0 then (n % (a + d) - a) else 0) := by
    have hset : (Finset.range (n - a)).filter (fun v => certPig a (a + d) n 0 v = 1 ∧
          certPig a (a + d) n 0 (v + a) = 1) =
        (Finset.range n).filter (fun v => 0 ≤ v ∧ v + a < n ∧
          sgnBrg (a + d) n v = 1 ∧ sgnBrg (a + d) n (v + a) = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hv
        obtain ⟨hv, h1, h2⟩ := hv
        exact ⟨by omega, by omega, by omega, by rw [← hpid v]; exact h1,
          by rw [← hpid (v + a)]; exact h2⟩
      · intro hv
        obtain ⟨hvn, h0v, hva, h1, h2⟩ := hv
        exact ⟨by omega, by rw [hpid v]; exact h1, by rw [hpid (v + a)]; exact h2⟩
    rw [hset]
    have hRR := cardRR_a_gen a d n 0 ha hd (by omega)
    rw [hRR]
    have hN0 : n - 0 = n := by omega
    rw [hN0]
    exact cardBgen_tail a d n ha hd
  have hTb : ((Finset.range (n - (a + d))).filter (fun v => certPig a (a + d) n 0 v = 1 ∧
        certPig a (a + d) n 0 (v + (a + d)) = 1)).card = 0 := by
    have hset : (Finset.range (n - (a + d))).filter
          (fun v => certPig a (a + d) n 0 v = 1 ∧ certPig a (a + d) n 0 (v + (a + d)) = 1) =
        (Finset.range n).filter (fun v => 0 ≤ v ∧ v + (a + d) < n ∧
          sgnBrg (a + d) n v = 1 ∧ sgnBrg (a + d) n (v + (a + d)) = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hv
        obtain ⟨hv, h1, h2⟩ := hv
        exact ⟨by omega, by omega, by omega, by rw [← hpid v]; exact h1,
          by rw [← hpid (v + (a + d))]; exact h2⟩
      · intro hv
        obtain ⟨hvn, h0v, hva, h1, h2⟩ := hv
        exact ⟨by omega, by rw [hpid v]; exact h1, by rw [hpid (v + (a + d))]; exact h2⟩
    rw [hset]
    exact cardRR_b_gen (a + d) n 0 (by omega)
  rw [hsum, hsumB, hSB, hTa, hTb]
  push_cast
  by_cases hpar : (n / (a + d)) % 2 = 0 <;> by_cases hpar1 : (n / (a + d)) % 2 = 1 <;>
    simp [hpar, hpar1] <;> ring

/-- Cross `b`-step count at aligned `K = a` (`Q = 1`), `N ≥ b` case. -/
theorem cardX_b_Q1 (a d n : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hK : a ≤ n) (hNb : a + d ≤ n - a) :
    ((Finset.range n).filter (fun v => v < a ∧ a ≤ v + (a + d) ∧ v + (a + d) < n ∧
      sgnAg a v = 1 ∧ sgnBrg (a + d) n (v + (a + d)) = 1)).card =
    (if ((n - a) / (a + d)) % 2 = 0 then
      ((Finset.Ico 0 ((n - a) % (a + d) - d)).filter (fun v => sgnAg a v = 1)).card
    else
      ((Finset.Ico ((n - a) % (a + d) - d) a).filter (fun v => sgnAg a v = 1)).card) := by
  set N := n - a with hNdef
  set T := N / (a + d) with hTdef
  set rB := N % (a + d) with hrBdef
  have hset : (Finset.range n).filter (fun v => v < a ∧ a ≤ v + (a + d) ∧
        v + (a + d) < n ∧ sgnAg a v = 1 ∧ sgnBrg (a + d) n (v + (a + d)) = 1) =
      ((Finset.Ico 0 a).filter (fun v => sgnAg a v = 1)).filter
        (fun v => sgnBrg (a + d) n (v + (a + d)) = 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · intro hv
      obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hv
      exact ⟨⟨⟨by omega, hvK⟩, h1⟩, h2⟩
    · intro hv
      obtain ⟨⟨⟨hvlo, hvK⟩, h1⟩, h2⟩ := hv
      have hva : v + (a + d) < n := by omega
      refine ⟨by omega, hvK, by omega, hva, h1, h2⟩
  rw [hset]
  by_cases hTeven : T % 2 = 0
  · rw [ite_eq_left hTeven]
    have hsetB : ((Finset.Ico 0 a).filter (fun v => sgnAg a v = 1)).filter
          (fun v => sgnBrg (a + d) n (v + (a + d)) = 1) =
        (Finset.Ico 0 (rB - d)).filter (fun v => sgnAg a v = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · intro hv
        have hvIco : (0 : ℕ) ≤ v ∧ v < a := hv.1.1
        have h1 : sgnAg a v = 1 := hv.1.2
        have h2 : sgnBrg (a + d) n (v + (a + d)) = 1 := hv.2
        have hva : v + (a + d) < n := by omega
        by_cases hvT : v < rB - d
        · exact ⟨⟨by omega, hvT⟩, h1⟩
        · exfalso
          have hvT' : rB - d ≤ v := by omega
          have hvK2 : v < a := hvIco.2
          have hB := sgnBrg_cross_b_Q1m1 a d n v ha hd hK hNb hva hvT' hvK2
          have hBm1 : thSign (a + d) ((a + d) * (T - 1)) = -1 := by
            have hT1 : 1 ≤ T := by
              by_contra hcon
              push Not at hcon
              have hT0 : T = 0 := Nat.eq_zero_of_not_pos (by omega : ¬ 0 < T)
              have hdm : N = (a + d) * T + rB := (Nat.div_add_mod N (a + d)).symm
              rw [hT0] at hdm
              simp only [mul_zero, zero_add] at hdm
              have hrBlt : rB < a + d := Nat.mod_lt _ (by omega)
              omega
            rw [thSign_Lj _ _ (by omega : 0 < a + d)]
            rw [ite_eq_right (by omega : ¬ ((T - 1) % 2 = 0))]
          rw [hB, hBm1] at h2
          norm_num at h2
      · intro hv
        have hvIco : (0 : ℕ) ≤ v ∧ v < rB - d := hv.1
        have h1 : sgnAg a v = 1 := hv.2
        have hvK2 : v < a := by
          have hrBlt : rB < a + d := Nat.mod_lt _ (by omega)
          omega
        refine ⟨⟨⟨by omega, hvK2⟩, h1⟩, ?_⟩
        have hva : v + (a + d) < n := by omega
        have hvT : v < rB - d := hvIco.2
        have hB := sgnBrg_cross_b_Q1 a d n v ha hd hK hNb hva hvT
        have hB1 : thSign (a + d) ((a + d) * T) = 1 := by
          rw [thSign_Lj _ _ (by omega : 0 < a + d), ite_eq_left hTeven]
        rw [hB, hB1]
    rw [hsetB]
  · rw [ite_eq_right hTeven]
    have hsetB : ((Finset.Ico 0 a).filter (fun v => sgnAg a v = 1)).filter
          (fun v => sgnBrg (a + d) n (v + (a + d)) = 1) =
        (Finset.Ico (rB - d) a).filter (fun v => sgnAg a v = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · intro hv
        have hvIco : (0 : ℕ) ≤ v ∧ v < a := hv.1.1
        have h1 : sgnAg a v = 1 := hv.1.2
        have h2 : sgnBrg (a + d) n (v + (a + d)) = 1 := hv.2
        have hva : v + (a + d) < n := by omega
        by_cases hvT : v < rB - d
        · exfalso
          have hB := sgnBrg_cross_b_Q1 a d n v ha hd hK hNb hva hvT
          have hBm1 : thSign (a + d) ((a + d) * T) = -1 := by
            rw [thSign_Lj _ _ (by omega : 0 < a + d)]
            rw [ite_eq_right hTeven]
          rw [hB, hBm1] at h2
          norm_num at h2
        · exact ⟨⟨by omega, hvIco.2⟩, h1⟩
      · intro hv
        have hvIco : rB - d ≤ v ∧ v < a := hv.1
        have h1 : sgnAg a v = 1 := hv.2
        refine ⟨⟨⟨by omega, hvIco.2⟩, h1⟩, ?_⟩
        have hva : v + (a + d) < n := by omega
        have hvT : rB - d ≤ v := hvIco.1
        have hvK2 : v < a := hvIco.2
        have hB := sgnBrg_cross_b_Q1m1 a d n v ha hd hK hNb hva hvT hvK2
        have hT1 : 1 ≤ T := by
          by_contra hcon
          push Not at hcon
          have hT0 : T = 0 := Nat.eq_zero_of_not_pos (by omega : ¬ 0 < T)
          rw [hT0] at hTeven
          simp at hTeven
        have hB1 : thSign (a + d) ((a + d) * (T - 1)) = 1 := by
          rw [thSign_Lj _ _ (by omega : 0 < a + d)]
          rw [ite_eq_left (by omega : (T - 1) % 2 = 0)]
        rw [hB, hB1]
    rw [hsetB]


/-- Cross `a`-step count at `Q = 1`, small `N < a` part: starts `v ∈ [0,a)`
with `v + a < n`, i.e. `v < N`; endpoint sign is constantly `+1` and `A = +1`
on all of `[0, a)`, so the count is `N`. -/
theorem cardX_a_Q1_small (a d n : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hK : a ≤ n) (hNa : n - a < a) :
    ((Finset.range n).filter (fun v => v < a ∧ a ≤ v + a ∧ v + a < n ∧
      sgnAg a v = 1 ∧ sgnBrg (a + d) n (v + a) = 1)).card = n - a := by
  have hset : (Finset.range n).filter (fun v => v < a ∧ a ≤ v + a ∧ v + a < n ∧
        sgnAg a v = 1 ∧ sgnBrg (a + d) n (v + a) = 1) =
      Finset.Ico 0 (n - a) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · intro hv
      obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hv
      exact ⟨by omega, by omega⟩
    · intro hv
      obtain ⟨hvlo, hvhi⟩ := hv
      have hvK : v < a := by
        have h1 : v < n - a := hvhi
        omega
      have hva : v + a < n := by omega
      have hA1 : sgnAg a v = 1 := by
        have hdiv0 : v / a = 0 := Nat.div_eq_of_lt hvK
        unfold sgnAg thSign
        rw [hdiv0]
        simp
      have hB1 : sgnBrg (a + d) n (v + a) = 1 :=
        sgnBrg_cross_a_small a d n v ha hd hK hNa hvlo hvK hva
      exact ⟨by omega, hvK, by omega, hva, hA1, hB1⟩
  rw [hset, Nat.card_Ico]
  simp

/-- Cross `a`-step count at `Q = 1`, `N ≥ a` part: this is `cardX_a_gen`
specialized. -/
theorem cardX_a_Q1 (a d n : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    (hK : a ≤ n) (hNa : a ≤ n - a) :
    ((Finset.range n).filter (fun v => v < a ∧ a ≤ v + a ∧ v + a < n ∧
      sgnAg a v = 1 ∧ sgnBrg (a + d) n (v + a) = 1)).card =
    (if (n - a) % (a + d) ≥ a then
      (if ((n - a) / (a + d)) % 2 = 0 then a else 0)
    else
      (if ((n - a) / (a + d)) % 2 = 0 then (n - a) % (a + d)
      else a - (n - a) % (a + d))) := by
  have h := cardX_a_gen a d n 1 ha hd hda (by omega) (by omega) (by omega)
  simpa using h

/-- Cross `b`-step count at aligned `K = a*Q`, `Q ≥ 2`, small `N < b` part
(`T = 0`, `rB = N`): live starts are `[K-b, min K (n-b))`, the first `N` of
them hit block `0` (sign `+1`), the rest would hit block `-1` (none). -/
theorem cardX_b_small (a d n Q : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    (hQ : 2 ≤ Q) (hK : a * Q ≤ n) (hNb : n - a * Q < a + d) :
    ((Finset.range n).filter (fun v => v < a * Q ∧ a * Q ≤ v + (a + d) ∧
      v + (a + d) < n ∧ sgnAg a v = 1 ∧ sgnBrg (a + d) n (v + (a + d)) = 1)).card =
    ((Finset.Ico (a * Q - (a + d)) (min (a * Q) (n - (a + d)))).filter
      (fun v => sgnAg a v = 1 ∧ v - (a * Q - (a + d)) < n - a * Q)).card := by
  set K := a * Q with hKdef
  set N := n - K with hNdef
  have hT0 : N / (a + d) = 0 := Nat.div_eq_of_lt hNb
  have hrB : N % (a + d) = N := Nat.mod_eq_of_lt hNb
  have hKb : a + d ≤ K := by
    have h1 : a * 2 ≤ a * Q := Nat.mul_le_mul_left _ hQ
    omega
  have hset : (Finset.range n).filter (fun v => v < K ∧ K ≤ v + (a + d) ∧
        v + (a + d) < n ∧ sgnAg a v = 1 ∧ sgnBrg (a + d) n (v + (a + d)) = 1) =
      ((Finset.Ico (K - (a + d)) (min K (n - (a + d)))).filter
        (fun v => sgnAg a v = 1 ∧ v - (K - (a + d)) < N)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, min_def]
    constructor
    · intro hv
      obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hv
      have hvT : v - (K - (a + d)) < N := by omega
      refine ⟨⟨by omega, ?_⟩, h1, hvT⟩
      by_cases hle : K ≤ n - (a + d)
      · rw [if_pos hle]; exact hvK
      · rw [if_neg hle]; omega
    · intro hv
      obtain ⟨⟨hvlo, hvhi⟩, h1, hvT⟩ := hv
      have hvK : v < K := by
        by_cases hle : K ≤ n - (a + d)
        · rw [if_pos hle] at hvhi; omega
        · rw [if_neg hle] at hvhi; omega
      have hva : v + (a + d) < n := by
        by_cases hle : K ≤ n - (a + d)
        · rw [if_pos hle] at hvhi
          omega
        · rw [if_neg hle] at hvhi
          omega
      -- endpoint in block 0: sign +1
      have hB1 : thSign (a + d) ((a + d) * (N / (a + d))) = 1 := by
        rw [hT0]; simp [thSign]
      have hB : sgnBrg (a + d) n (v + (a + d)) =
          thSign (a + d) ((a + d) * (N / (a + d))) := by
        have hvT' : v - (K - (a + d)) < N % (a + d) := by rw [hrB]; exact hvT
        exact sgnBrg_cross_b_T a d n K v ha hd hda hK hvlo hvK hva hvT' hKb
      exact ⟨by omega, hvK, by omega, hva, h1, by rw [hB, hB1]⟩
  rw [hset]


/-- Unified half-gap closed form at aligned splice `K = a*Q` (`Q ≥ 1`),
valid for all `N` (the small-`N` cross terms are stated with truncated
intervals). -/
theorem gap_closed_form_all (a d n Q : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    (hQ : 1 ≤ Q) (hK : a * Q ≤ n) :
    (∑ v ∈ Finset.range n, certPig a (a + d) n (a * Q) v) -
      (((Finset.range (n - a)).filter (fun v => certPig a (a + d) n (a * Q) v = 1 ∧
        certPig a (a + d) n (a * Q) (v + a) = 1)).card : ℤ) -
      (((Finset.range (n - (a + d))).filter (fun v => certPig a (a + d) n (a * Q) v = 1 ∧
        certPig a (a + d) n (a * Q) (v + (a + d)) = 1)).card : ℤ) =
    (a : ℤ) * (if Q % 2 = 1 then 1 else 0) +
    (a + d : ℤ) * (if ((n - a * Q) / (a + d)) % 2 = 1 then 1 else 0) +
    (((n - a * Q) % (a + d) : ℕ) : ℤ) * thSign (a + d) ((a + d) * ((n - a * Q) / (a + d))) -
    (d : ℤ) * ((((n - a * Q) / (a + d) + 1) / 2 : ℕ) : ℤ) -
    (if ((n - a * Q) / (a + d)) % 2 = 0 then ((n - a * Q) % (a + d) - a : ℕ) else 0) -
    (if Q % 2 = 1 then
      (if (n - a * Q) % (a + d) ≥ a then
        (if ((n - a * Q) / (a + d)) % 2 = 0 then a else 0)
      else
        (if ((n - a * Q) / (a + d)) % 2 = 0 then (n - a * Q) % (a + d)
        else a - (n - a * Q) % (a + d)))
    else 0) -
    (d : ℤ) * (((Q - 1) / 2 : ℕ) : ℤ) -
    (if ((n - a * Q) / (a + d)) % 2 = 0 then
      (if Q % 2 = 0 then min ((n - a * Q) % (a + d)) d else (n - a * Q) % (a + d) - d)
    else
      (if Q % 2 = 0 then d - min ((n - a * Q) % (a + d)) d else a - ((n - a * Q) % (a + d) - d))) := by
  set b := a + d with hbdef
  set K := a * Q with hKdef
  set N := n - K with hNdef
  set T := N / b with hTdef
  set rB := N % b with hrBdef
  have hsum := sum_certPig_split a b n K hK
  have hSA : (∑ v ∈ Finset.range K, sgnAg a v) =
      (a : ℤ) * (if Q % 2 = 1 then 1 else 0) := by
    rw [segSumA_gen a K ha]
    have h1 : K / a = Q := Nat.mul_div_cancel_left Q (by omega)
    rw [h1]
    have h2z : (K : ℤ) % (a : ℤ) = 0 := by
      rw [hKdef]
      push_cast
      exact Int.mul_emod_right _ _
    rw [h2z]
    simp
  have hSB : (∑ v ∈ Finset.Ico K n, sgnBrg b n v) =
      (b : ℤ) * (if T % 2 = 1 then 1 else 0) +
        (rB : ℤ) * thSign b (b * T) := by
    have hn0 : 0 < n := by
      have e1 : a * 1 ≤ a * Q := Nat.mul_le_mul_left _ hQ
      omega
    rw [segSumBrg b n K (by omega) hK hn0, sum_thSign_range b N (by omega)]
    push_cast
    rfl
  have hK1 : 1 ≤ K := by
    have h1 : a * 1 ≤ a * Q := Nat.mul_le_mul_left _ hQ
    rw [← hKdef] at h1
    omega
  have hpp_a := certPig_pp_a_gen a b n K ha hK hK1
  have hpp_b := certPig_pp_b_gen a b n K ha hK hK1
  have hLL_a := cardLL_a_gen a K ha
  have hLL_b : ((Finset.range K).filter (fun v => v + b < K ∧ sgnAg a v = 1 ∧
      sgnAg a (v + b) = 1)).card = d * ((Q - 1) / 2) := by
    have h1 : ((Finset.range K).filter (fun v => v + b < K ∧ sgnAg a v = 1 ∧
        sgnAg a (v + b) = 1)).card =
      ((Finset.range K).filter (fun v => a - d ≤ v % a ∧ (v / a) % 2 = 0 ∧
        v + b < K)).card := cardLL_b_eq a d K ha hd hda
    rw [h1]
    exact cardLL_b_aligned a d Q ha hd hda
  have hRR_a : ((Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
      sgnBrg b n v = 1 ∧ sgnBrg b n (v + a) = 1)).card =
      ((T + 1) / 2) * d + (if T % 2 = 0 then (rB - a) else 0) := by
    rw [cardRR_a_gen a d n K ha hd hK, cardBgen_tail a d N ha hd]
  have hRR_b := cardRR_b_gen b n K (by omega)
  have hrBlt : rB < a + d := Nat.mod_lt N (by omega)
  -- cross a-step, unified value
  have hX_a : ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
        sgnAg a v = 1 ∧ sgnBrg b n (v + a) = 1)).card =
      (if Q % 2 = 1 then
        (if rB ≥ a then (if T % 2 = 0 then a else 0)
        else (if T % 2 = 0 then rB else a - rB))
      else 0) := by
    by_cases hQ1 : Q = 1
    · subst hQ1
      have hKa : K = a := by rw [hKdef, mul_one]
      by_cases hNa : a ≤ N
      · have h := cardX_a_Q1 a d n ha hd hda (by omega) (by omega)
        rw [hKa]
        have hN' : n - a = N := by omega
        rw [hN'] at h
        exact h
      · have hNlt : N < a := by omega
        have h := cardX_a_Q1_small a d n ha hd (by omega) (by omega)
        rw [hKa, h, show n - a = N by omega]
        have hT0 : T = 0 := by
          rw [hTdef]
          exact Nat.div_eq_of_lt (by omega)
        have hrB' : rB = N := Nat.mod_eq_of_lt (by omega)
        rw [hT0, hrB']
        simp only [Nat.mod_zero, ↓reduceIte]
        rw [ite_eq_right (by omega : ¬ (N ≥ a))]
    · have hQ2 : 2 ≤ Q := by omega
      by_cases hNa : a ≤ N
      · have h := cardX_a_gen a d n Q ha hd hda hQ (by omega) (by omega)
        have hK' : a * Q = K := rfl
        rw [hK'] at h
        exact h
      · -- N < a, Q ≥ 2: the harvest starts are only v < n - a(K part); use Q>=2 small-N variant via emptiness/structure:
        -- starts are v ∈ [K-a, K) with v+a<n i.e. v < N, and Brg(v+a) = +1 (block 0), A(v) const ε(Q-1)
        by_cases hQodd : Q % 2 = 1
        · -- A = +1 on [K-a,K); count = #{v ∈ [K-a, K) : v < n-a} = N (since n-a = K+N-a < K as N<a)
          have hsetA : ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
                sgnAg a v = 1 ∧ sgnBrg b n (v + a) = 1)) =
              Finset.Ico (K - a) (n - a) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            constructor
            · intro hv
              obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hv
              exact ⟨by omega, by omega⟩
            · intro hv
              obtain ⟨hvlo, hvhi⟩ := hv
              have hvK : v < K := by omega
              have hva : v + a < n := by omega
              have hA1 : sgnAg a v = 1 := by
                have hA := sgnAg_eq_on_aligned a Q v (by omega) hQ (by omega) (by omega)
                rw [hA, thSign_Lj _ _ (by omega : 0 < a)]
                rw [ite_eq_left (by omega : (Q - 1) % 2 = 0)]
              have hB1 : sgnBrg b n (v + a) = 1 := by
                have hdiv0 : (n - 1 - (v + a)) / b = 0 := by
                  apply Nat.div_eq_of_lt
                  have hNlt : N < a := by omega
                  omega
                unfold sgnBrg thSign
                rw [hdiv0]
                simp
              exact ⟨by omega, hvK, by omega, hva, hA1, hB1⟩
          rw [hsetA, Nat.card_Ico]
          have hT0 : T = 0 := by
            rw [hTdef]; exact Nat.div_eq_of_lt (by omega)
          have hrB' : rB = N := Nat.mod_eq_of_lt (by
            have h1 : N < a := by omega
            have h2 : N < a + d := by omega
            exact h2)
          have hcard : n - a - (K - a) = N := by
            have hKa2 : a ≤ K := by
              have e1 : a * 1 ≤ a * Q := Nat.mul_le_mul_left _ hQ
              omega
            omega
          rw [hT0, hrB']
          rw [ite_eq_left hQodd, ite_eq_right (by omega : ¬ (N ≥ a))]
          exact hcard
        · -- Q even: A = -1 on [K-a,K), count 0
          have hempty : ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
                sgnAg a v = 1 ∧ sgnBrg b n (v + a) = 1)) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro v hv
            have hv2 := Finset.mem_filter.mp hv
            have hvK : v < K := hv2.2.1
            have h1 : sgnAg a v = 1 := hv2.2.2.2.2.1
            have hvlo : K - a ≤ v := by omega
            have hA := sgnAg_eq_on_aligned a Q v (by omega) hQ (by omega) hvK
            rw [hA, thSign_Lj _ _ (by omega : 0 < a)] at h1
            rw [ite_eq_right (by omega : ¬ ((Q - 1) % 2 = 0))] at h1
            norm_num at h1
          rw [hempty]
          simp [hQodd]
  -- cross b-step, unified value
  have hX_b_val : ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + b ∧ v + b < n ∧
        sgnAg a v = 1 ∧ sgnBrg b n (v + b) = 1)).card =
      (if T % 2 = 0 then (if Q % 2 = 0 then min rB d else rB - d)
      else (if Q % 2 = 0 then d - min rB d else a - (rB - d))) := by
    by_cases hQ1 : Q = 1
    · subst hQ1
      have hKa : K = a := by rw [hKdef, mul_one]
      by_cases hNb : b ≤ N
      · have h := cardX_b_Q1 a d n ha hd (by omega) (by omega)
        rw [hKa, h]
        have hN' : n - a = N := by omega
        rw [hN']
        have hcnt1 : ((Finset.Ico 0 (rB - d)).filter (fun v => sgnAg a v = 1)).card = rB - d := by
          have hset : (Finset.Ico 0 (rB - d)).filter (fun v => sgnAg a v = 1) =
              Finset.Ico 0 (rB - d) := by
            apply Finset.filter_true_of_mem
            intro v hv
            rw [Finset.mem_Ico] at hv
            have hdiv0 : v / a = 0 := Nat.div_eq_of_lt (by omega)
            unfold sgnAg thSign
            rw [hdiv0]
            simp
          rw [hset, Nat.card_Ico]
          simp
        have hcnt2 : ((Finset.Ico (rB - d) a).filter (fun v => sgnAg a v = 1)).card =
            a - (rB - d) := by
          have hset : (Finset.Ico (rB - d) a).filter (fun v => sgnAg a v = 1) =
              Finset.Ico (rB - d) a := by
            apply Finset.filter_true_of_mem
            intro v hv
            rw [Finset.mem_Ico] at hv
            have hdiv0 : v / a = 0 := Nat.div_eq_of_lt (by omega)
            unfold sgnAg thSign
            rw [hdiv0]
            simp
          rw [hset, Nat.card_Ico]
        by_cases hTeven : T % 2 = 0
        · rw [ite_eq_left hTeven, ite_eq_left hTeven, hcnt1]
          simp
        · rw [ite_eq_right hTeven, ite_eq_right hTeven, hcnt2]
          simp
      · -- N < b, Q = 1: live starts v with v+b<n i.e. v < N-d (tsub); all in block 0, A=+1; count N-d.
        -- T=0 even, Q odd: unified value is rB - d = N - d.
        have hNlt : N < b := by omega
        have hT0 : T = 0 := by
          rw [hTdef]; exact Nat.div_eq_of_lt hNlt
        have hrB' : rB = N := Nat.mod_eq_of_lt hNlt
        have hsetQ1 : ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + b ∧ v + b < n ∧
              sgnAg a v = 1 ∧ sgnBrg b n (v + b) = 1)) =
            Finset.Ico 0 (N - d) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          constructor
          · intro hv
            obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hv
            have hKeq : K = a := hKa
            refine ⟨by omega, by omega⟩
          · intro hv
            obtain ⟨hvlo, hvhi⟩ := hv
            have hvK : v < K := by rw [hKa]; omega
            have hva : v + b < n := by omega
            have hA1 : sgnAg a v = 1 := by
              have hdiv0 : v / a = 0 := Nat.div_eq_of_lt (by omega)
              unfold sgnAg thSign
              rw [hdiv0]
              simp
            have hB1 : sgnBrg b n (v + b) = 1 := by
              have hN2 : n = K + N := by omega
              have hw : n - 1 - (v + b) = N - 1 - (v + d) := by omega
              have hdiv0 : (n - 1 - (v + b)) / b = 0 := by
                apply Nat.div_eq_of_lt
                rw [hw]
                omega
              unfold sgnBrg thSign
              rw [hdiv0]
              simp
            refine ⟨by omega, hvK, by omega, hva, hA1, hB1⟩
        rw [hsetQ1, Nat.card_Ico, hT0, hrB']
        simp only [Nat.zero_sub, Nat.zero_mod, ↓reduceIte]
        rw [ite_eq_right (by decide : ¬ ((1 : ℕ) % 2 = 0)), Nat.sub_zero]
    · have hQ2 : 2 ≤ Q := by omega
      by_cases hNb : b ≤ N
      · have hX_b := cardX_b_gen a d n Q ha hd hda hQ2 (by omega) (by omega)
        have hcnt := cnt1_cnt2_aligned a d Q rB ha hd hda hQ2 hrBlt
        rw [hX_b]
        have hK' : a * Q = K := rfl
        rw [hK'] at hcnt ⊢
        by_cases hTeven : T % 2 = 0
        · rw [ite_eq_left hTeven, ite_eq_left hTeven]
          exact hcnt.1
        · rw [ite_eq_right hTeven, ite_eq_right hTeven]
          exact hcnt.2
      · -- N < b, Q ≥ 2: truncated count; T=0, rB=N, value = cntL = if Q even then min N d else N-d... 
        -- BUT live interval may be truncated at n-b: length min(b,N)=N (N<b), split at rB=N covers all live starts.
        -- So cntL = #{w<N: A(K-b+w)=1} with w<N... and A=+1 blocks give: Q even: min N d; Q odd: N-d (tsub form)
        have hNlt : N < b := by omega
        have h := cardX_b_small a d n Q ha hd hda hQ2 (by omega) (by omega)
        have hK' : a * Q = K := rfl
        rw [hK'] at h
        have hN'' : n - a * Q = N := rfl
        rw [hN''] at h
        rw [h]
        have hT0 : T = 0 := by
          rw [hTdef]; exact Nat.div_eq_of_lt hNlt
        have hrB' : rB = N := Nat.mod_eq_of_lt hNlt
        rw [hT0, hrB']
        simp only [Nat.zero_mod, ↓reduceIte]
        -- interval [K-b, min K (n-b)); n-b = K+N-b; min = K+N-b iff N<b
        have hmin : min K (n - (a + d)) = K - (a + d) + N := by
          have h1 : n - (a + d) = K - (a + d) + N := by
            have e1 : n = K + N := by omega
            have e2 : a + d ≤ K := by
              have ee : a * 2 ≤ a * Q := Nat.mul_le_mul_left _ hQ2
              omega
            omega
          rw [h1]
          apply min_eq_right
          have hKb2 : a + d ≤ K := by
            have e1 : a * 2 ≤ a * Q := Nat.mul_le_mul_left _ hQ2
            omega
          have hNlt2 : N < a + d := hNlt
          have e1 : K - (a + d) + (a + d) = K := Nat.sub_add_cancel hKb2
          omega
        rw [hmin]
        -- filter A=1 ∧ w<N over w∈[0,N) is just A=1 count over [K-b, K-b+N)
        have hfilter : ((Finset.Ico (K - (a + d)) (K - (a + d) + N)).filter
              (fun v => sgnAg a v = 1 ∧ v - (K - (a + d)) < N)) =
            (Finset.Ico (K - (a + d)) (K - (a + d) + N)).filter (fun v => sgnAg a v = 1) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · intro hv
            exact ⟨hv.1, hv.2.1⟩
          · intro hv
            obtain ⟨hvIco, h1⟩ := hv
            exact ⟨hvIco, h1, by omega⟩
        rw [hfilter]
        -- count A=+1 over [K-b, K-b+N): split at block boundary K-b+d = a(Q-2)+(a-d)+d... K-b = a(Q-2)+(a-d)
        have hKb : K - (a + d) = a * (Q - 2) + (a - d) := by
          have h4 : Q - 2 + 2 = Q := Nat.sub_add_cancel (by omega)
          have h5 : a * (Q - 2 + 2) = a * (Q - 2) + a * 2 := by ring
          rw [h4] at h5
          have h6 : a - d + d = a := Nat.sub_add_cancel hda
          omega
        -- cnt over [lo, lo+N) where lo = a*(Q-2)+(a-d): two cases on a-d+N vs a.
        have hcntIco := cntAg_Ico a (K - (a + d)) (K - (a + d) + N) (by omega) (by omega)
        have hpre1 := cntTh_prefix a (K - (a + d) + N) (by omega)
        have hpre2 := cntTh_prefix a (K - (a + d)) (by omega)
        rw [hcntIco, hpre1, hpre2]
        rw [hKb] at *
        have hNlt2 : N < a + d := hNlt
        have hdiv2 : (a * (Q - 2) + (a - d)) / a = Q - 2 := by
          apply Nat.div_eq_of_lt_le
          · have e1 : (Q - 2) * a = a * (Q - 2) := by ring
            omega
          · have e1 : ((Q - 2) + 1) * a = a * (Q - 2) + a := by ring
            have e2 : a - d ≤ a := by omega
            omega
        have hmod2 : (a * (Q - 2) + (a - d)) % a = a - d := by
          have e1 : a - d < a := by omega
          have e0 : (a * (Q - 2) + (a - d)) % a = ((a * (Q - 2)) % a + (a - d) % a) % a := Nat.add_mod _ _ _
          rw [e0, Nat.mul_mod_right, Nat.mod_eq_of_lt e1]
          simp only [zero_add]
          exact Nat.mod_eq_of_lt e1
        rw [hdiv2, hmod2]
        by_cases hcase : a - d + N < a
        · have hdiv1 : (a * (Q - 2) + (a - d) + N) / a = Q - 2 := by
            apply Nat.div_eq_of_lt_le
            · have e1 : (Q - 2) * a = a * (Q - 2) := by ring
              omega
            · have e1 : ((Q - 2) + 1) * a = a * (Q - 2) + a := by ring
              omega
          have hmod1 : (a * (Q - 2) + (a - d) + N) % a = a - d + N := by
            have e0 : (a * (Q - 2) + (a - d) + N) % a = (a - d + N) % a := by
              have e1 : a * (Q - 2) + (a - d) + N = (a - d + N) + a * (Q - 2) := by ring
              rw [e1, Nat.add_mul_mod_self_left]
            rw [e0, Nat.mod_eq_of_lt hcase]
          rw [hdiv1, hmod1]
          by_cases hQeven : Q % 2 = 0
          · rw [ite_eq_left hQeven, ite_eq_left (by omega : (Q - 2) % 2 = 0),
              ite_eq_left (by omega : (Q - 2) % 2 = 0)]
            have hminN : min N d = N := by omega
            rw [hminN]
            omega
          · rw [ite_eq_right hQeven, ite_eq_right (by omega : ¬ ((Q - 2) % 2 = 0)),
              ite_eq_right (by omega : ¬ ((Q - 2) % 2 = 0))]
            omega
        · have hge : a ≤ a - d + N := by omega
          have hlt2a : a - d + N < 2 * a := by omega
          have hdiv1 : (a * (Q - 2) + (a - d) + N) / a = Q - 1 := by
            apply Nat.div_eq_of_lt_le
            · have e1 : (Q - 1) * a = a * (Q - 2) + a := by
                have h1 : Q - 1 = (Q - 2) + 1 := by omega
                rw [h1]; ring
              omega
            · have e2 : (Q - 1 + 1) * a = a * (Q - 2) + 2 * a := by
                have h1 : Q - 1 + 1 = (Q - 2) + 2 := by omega
                rw [h1]; ring
              omega
          have hmod1 : (a * (Q - 2) + (a - d) + N) % a = a - d + N - a := by
            have e0 : (a * (Q - 2) + (a - d) + N) % a = (a - d + N) % a := by
              have e1 : a * (Q - 2) + (a - d) + N = (a - d + N) + a * (Q - 2) := by ring
              rw [e1, Nat.add_mul_mod_self_left]
            rw [e0]
            have hlt : a - d + N - a < a := by omega
            have e3 : a - d + N = (a - d + N - a) + a := by omega
            conv_lhs => rw [e3]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          rw [hdiv1, hmod1]
          by_cases hQeven : Q % 2 = 0
          · rw [ite_eq_left hQeven, ite_eq_right (by omega : ¬ ((Q - 1) % 2 = 0)),
              ite_eq_left (by omega : (Q - 2) % 2 = 0)]
            have hminN : min N d = d := by omega
            rw [hminN]
            have hdivQ : (Q - 1 + 1) / 2 = (Q - 2 + 1) / 2 + 1 := by omega
            rw [hdivQ]
            have hmul : a * ((Q - 2 + 1) / 2 + 1) = a * ((Q - 2 + 1) / 2) + a := by ring
            rw [hmul]
            omega
          · rw [ite_eq_right hQeven, ite_eq_left (by omega : (Q - 1) % 2 = 0),
              ite_eq_right (by omega : ¬ ((Q - 2) % 2 = 0))]
            have hdivQ : (Q - 1 + 1) / 2 = (Q - 2 + 1) / 2 := by omega
            rw [hdivQ]
            omega
  rw [hsum, hSA, hSB, hpp_a, hpp_b, hLL_a, hLL_b, hRR_a, hRR_b, hX_a, hX_b_val]
  push_cast
  have hQ1 : (Q % 2 = 1) ↔ Q % 2 ≠ 0 := by omega
  have hT1 : (T % 2 = 1) ↔ T % 2 ≠ 0 := by omega
  by_cases hQpar : Q % 2 = 0 <;> by_cases hTpar : T % 2 = 0 <;> by_cases hrBa : a ≤ rB <;>
    simp [hQ1, hT1, ge_iff_le, hQpar, hTpar, hrBa] <;> ring_nf <;> omega





/-- Parameter analysis for the certificate: with `α = b/(b-a)`, `S = a+b`,
`n = m*S + t`, `Q = max(0, 2m - (t-1)/(b-a))`, `md < a`, and the two regimes
give closed forms for `(n - a*Q)` and `n` itself. -/
theorem param_analysis (a b n : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) (hn : 0 < n)
    (hlt : n < b / (b - a) * (a + b)) (hnd : ¬ (a + b) ∣ n) :
    ∃ m t j u Q : ℕ,
      n = m * (a + b) + t ∧ t < a + b ∧ 1 ≤ t ∧
      m ≤ b / (b - a) - 1 ∧
      j = (t - 1) / (b - a) ∧ u = (t - 1) % (b - a) ∧
      Q = max 0 (2 * m - j) ∧
      m * (b - a) < a ∧
      (0 < Q → n - a * Q = j * b + (m * (b - a) + u + 1) ∧ m * (b - a) + u + 1 < b ∧
        (n - a * Q) / b = j ∧ (n - a * Q) % b = m * (b - a) + u + 1 ∧ 1 ≤ n - a * Q) ∧
      (Q = 0 → ∃ W : ℕ, W ≤ 1 ∧ n = 2 * m * b + (t - m * (b - a)) ∧
        n / b = 2 * m + W ∧ n % b = (t - m * (b - a)) - W * b) := by
  set d := b - a with hddef
  set S := a + b with hSdef
  set α := b / d with hαdef
  have hdpos : 0 < d := by omega
  have hb_eq : b = a + d := by omega
  have hαd : α * d ≤ b := Nat.div_mul_le_self b d
  have hαpos0 : 1 ≤ α := Nat.div_pos (by omega) hdpos
  have hSpos : 0 < S := by omega
  set m := n / S with hmdef
  set t := n % S with htdef
  have hnt : n = m * S + t := by
    have h := Nat.div_add_mod n S
    have e1 : m = n / S := rfl
    have e2 : t = n % S := rfl
    rw [e1, e2, mul_comm]
    exact h.symm
  have hmlt : m * S ≤ n := Nat.div_mul_le_self n S
  have htlt : t < S := Nat.mod_lt n hSpos
  have htpos : 1 ≤ t := by
    by_contra hcon
    push Not at hcon
    have ht0 : t = 0 := by omega
    apply hnd
    have e1 : n = m * (a + b) := by rw [hnt, ht0, add_zero]
    rw [e1]
    exact dvd_mul_left _ _
  have hmα : m + 1 ≤ α := by
    by_contra hcon
    push Not at hcon
    have h1 : α * S ≤ m * S := Nat.mul_le_mul_right S (by omega)
    have h2 : α * S ≤ n := by omega
    have h3 : α * S = b / (b - a) * (a + b) := rfl
    omega
  have hmα' : m ≤ α - 1 := by omega
  set j := (t - 1) / d with hjdef
  set u := (t - 1) % d with hudef
  have htu : t - 1 = j * d + u := by
    have h := Nat.div_add_mod (t - 1) d
    have e1 : j = (t - 1) / d := rfl
    have e2 : u = (t - 1) % d := rfl
    rw [e1, e2, mul_comm]
    exact h.symm
  have hult : u < d := Nat.mod_lt _ hdpos
  have hmd_le : m * d ≤ (α - 1) * d := Nat.mul_le_mul_right d hmα'
  have hα1d : (α - 1) * d ≤ a := by
    have h1 : α * d ≤ b := hαd
    have hαpos : 1 ≤ α := hαpos0
    have e1 : α * d = (α - 1) * d + d := by
      have hh : (α - 1 + 1) * d = (α - 1) * d + d * 1 := by ring
      rw [Nat.sub_add_cancel hαpos] at hh
      omega
    have hb2' : b = a + d := hb_eq
    omega
  have hmd_lt : m * d < a := by
    by_contra hcon
    push Not at hcon
    have hmd_eq : m * d = a := by omega
    have hdvd_a : d ∣ a := ⟨m, by rw [mul_comm]; exact hmd_eq.symm⟩
    have hαd_eq : α * d = b := by
      have h1 : (α - 1) * d ≤ a := hα1d
      have h2 : m * d ≤ (α - 1) * d := hmd_le
      have h3 : (α - 1) * d = a := by omega
      have e1 : α * d = (α - 1) * d + d := by
        have hαpos : 1 ≤ α := hαpos0
        have hh : (α - 1) * d + d = α * d := by
          have e2 : (α - 1 + 1) * d = (α - 1) * d + d * 1 := by ring
          rw [Nat.sub_add_cancel hαpos] at e2
          simpa using e2.symm
        omega
      rw [e1, h3]
      omega
    have hdvd_b : d ∣ b := ⟨α, by rw [mul_comm]; exact hαd_eq.symm⟩
    have hdvd_gcd : d ∣ Nat.gcd a b := Nat.dvd_gcd hdvd_a hdvd_b
    rw [hcop] at hdvd_gcd
    have : d ≤ 1 := Nat.le_of_dvd (by omega) hdvd_gcd
    omega
  set Q := max 0 (2 * m - j) with hQdef
  refine ⟨m, t, j, u, Q, hnt, htlt, htpos, hmα', rfl, rfl, rfl, hmd_lt, ?_, ?_⟩
  · intro hQpos
    have hQeq : Q = 2 * m - j := by
      have hQdef' : Q = max 0 (2 * m - j) := rfl
      rw [hQdef', max_eq_right (by omega : 0 ≤ 2 * m - j)]
    have hmpos : 1 ≤ m := by
      by_contra hcon
      push Not at hcon
      have hm0 : m = 0 := by omega
      rw [hQeq, hm0] at hQpos
      simp at hQpos
    have hN_eq : n - a * Q = j * b + (m * d + u + 1) := by
      have e1 : n = m * (a + b) + (j * d + u + 1) := by
        have h2 : t = j * d + u + 1 := by omega
        rw [hnt, h2]
      have e2 : a * Q = a * (2 * m - j) := by rw [hQeq]
      have hjm : j ≤ 2 * m := by omega
      have e3 : n - a * Q = m * (a + b) + (j * d + u + 1) - a * (2 * m - j) := by omega
      have hsub : a * (2 * m - j) + (j * b + (m * d + u + 1)) = m * (a + b) + (j * d + u + 1) := by
        have h1 : a * (2 * m - j) = a * (2 * m) - a * j := by
          rw [Nat.mul_sub]
        have h2 : j * b = j * a + j * d := by rw [hb_eq]; ring
        have h3 : m * (a + b) = m * (2 * a + d) := by rw [hb_eq]; ring
        have h4 : a * (2 * m) = m * (2 * a) := by ring
        have h5 : a * j ≤ a * (2 * m) := Nat.mul_le_mul_left a hjm
        have h6 : m * (2 * a + d) = m * (2 * a) + m * d := by ring
        calc a * (2 * m - j) + (j * b + (m * d + u + 1))
            = (a * (2 * m) - a * j) + (j * a + j * d + (m * d + u + 1)) := by rw [h1, h2]
          _ = a * (2 * m) + (j * d + (m * d + (u + 1))) := by
              have h7 : a * j = j * a := by ring
              rw [h7]
              omega
          _ = m * (a + b) + (j * d + u + 1) := by rw [h3, h6, h4]; ring
      omega
    have hRlt : m * d + u + 1 < b := by
      by_contra hcon
      push Not at hcon
      have h1 : m * d + u + 1 ≤ (m + 1) * d := by
        have e1 : (m + 1) * d = m * d + d := by ring
        omega
      have h2 : (m + 1) * d ≤ α * d := Nat.mul_le_mul_right d hmα
      have h3 : α * d ≤ b := hαd
      have hmd_ge : a ≤ m * d := by omega
      omega
    refine ⟨hN_eq, hRlt, ?_, ?_, by omega⟩
    · rw [hN_eq]
      apply Nat.div_eq_of_lt_le
      · have e1 : j * b = b * j := by ring
        omega
      · have e1 : (j + 1) * b = j * b + b := by ring
        omega
    · rw [hN_eq]
      have e1 : j * b + (m * d + u + 1) = (m * d + u + 1) + b * j := by ring
      rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hRlt]
  · intro hQ0
    have hjge : 2 * m ≤ j := by
      have h1 : max 0 (2 * m - j) = 0 := hQ0
      omega
    set V := t - m * d with hVdef
    have h2mb : n = 2 * m * b + V := by
      have e1 : n = m * (a + b) + t := hnt
      have h2 : 2 * m * b = m * (a + b) + m * d := by rw [hb_eq]; ring
      have e3 : t = m * d + V := by
        have e5 : 2 * (m * d) ≤ j * d := by
          have e6 : (2 * m) * d ≤ j * d := Nat.mul_le_mul_right d hjge
          have e7 : (2 * m) * d = 2 * (m * d) := by ring
          omega
        have e4 : m * d ≤ t := by omega
        omega
      omega
    have hVlt : V < 2 * b := by
      have h1 : t ≤ a + b - 1 := by omega
      omega
    set W := V / b with hWdef
    have hWle : W ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have h1 : 2 * b ≤ V := by
        have e1 : (W) * b ≥ 2 * b := Nat.mul_le_mul_right b (by omega)
        have e2 : W * b ≤ V := Nat.div_mul_le_self V b
        omega
      omega
    refine ⟨W, hWle, h2mb, ?_, ?_⟩
    rw [h2mb]
    have hVeq : V = W * b + V % b := by
      have h := (Nat.div_add_mod V b).symm
      have e1 : W * b = b * (V / b) := by ring
      omega
    have h1 : (2 * m * b + V) / b = 2 * m + W := by
      rw [hVeq]
      have e1 : 2 * m * b + (W * b + V % b) = (2 * m + W) * b + V % b := by ring
      rw [e1]
      apply Nat.div_eq_of_lt_le
      · have ee : (2 * m + W) * b = b * (2 * m + W) := by ring
        have hmod : V % b < b := Nat.mod_lt V (by omega)
        omega
      · have ee : (2 * m + W + 1) * b = (2 * m + W) * b + b := by ring
        have hmod : V % b < b := Nat.mod_lt V (by omega)
        omega
    rw [h1]
    have hmod1 : (2 * m * b + V) % b = V % b := by
      have e1 : 2 * m * b + V = V + b * (2 * m) := by ring
      rw [e1, Nat.add_mul_mod_self_left]
    rw [h2mb, hmod1]
    have hVW : V % b = V - W * b := by
      have e1 : W * b = b * (V / b) := by ring
      have e2 : V = b * (V / b) + V % b := (Nat.div_add_mod V b).symm
      omega
    rw [hVW]

/-- Gap lower bound from a closed form: if the half-gap equals `g` (given in the
displayed closed form) and `1 ≤ g`, then no 2-factor exists at `n` with the
splice certificate at `K = a*Q`. -/
theorem no_twoFactor_of_gap_pos_gen (a b n K : ℕ) (hab : a < b) (ha : 0 < a) (hn : 0 < n)
    (hK : K ≤ n)
    (hgap : (1 : ℤ) ≤ (∑ v ∈ Finset.range n, certPig a b n K v) -
      (((Finset.range (n - a)).filter (fun v => certPig a b n K v = 1 ∧
        certPig a b n K (v + a) = 1)).card : ℤ) -
      (((Finset.range (n - b)).filter (fun v => certPig a b n K v = 1 ∧
        certPig a b n K (v + b) = 1)).card : ℤ)) :
    ∀ E : Finset (Sym2 (Fin n)), (∀ v : Fin n, degIn E v = 2) →
      E ⊆ (piGraph a b n).edgeFinset → False := by
  intro E hdeg hsub
  have hdpos : 0 < b - a := by omega
  have habne : a ≠ b := by omega
  have hcert := cert_two_mul_le_gen a b n habne (by omega) (by omega)
    (certPig a b n K) E hdeg hsub
  have hcost := cost_eq_two_mul_cardg (certPig a b n K) (fun v => certPig_cases a b n K v) a b n
  rw [hcost] at hcert
  have hgap2 : (∑ v ∈ Finset.range n, certPig a b n K v) =
      (((Finset.range (n - a)).filter (fun v => certPig a b n K v = 1 ∧
        certPig a b n K (v + a) = 1)).card : ℤ) +
      (((Finset.range (n - b)).filter (fun v => certPig a b n K v = 1 ∧
        certPig a b n K (v + b) = 1)).card : ℤ) +
      ((∑ v ∈ Finset.range n, certPig a b n K v) -
        (((Finset.range (n - a)).filter (fun v => certPig a b n K v = 1 ∧
          certPig a b n K (v + a) = 1)).card : ℤ) -
        (((Finset.range (n - b)).filter (fun v => certPig a b n K v = 1 ∧
          certPig a b n K (v + b) = 1)).card : ℤ)) := by ring
  rw [hgap2] at hcert
  have h1 : (2 : ℤ) * (↑(((Finset.range (n - a)).filter (fun v => certPig a b n K v = 1 ∧
        certPig a b n K (v + a) = 1)).card +
      ((Finset.range (n - b)).filter (fun v => certPig a b n K v = 1 ∧
        certPig a b n K (v + b) = 1)).card : ℤ)) <
      2 * (↑(((Finset.range (n - a)).filter (fun v => certPig a b n K v = 1 ∧
        certPig a b n K (v + a) = 1)).card : ℤ) +
      ↑(((Finset.range (n - b)).filter (fun v => certPig a b n K v = 1 ∧
        certPig a b n K (v + b) = 1)).card)) := by
    have h2 : (0 : ℤ) < 1 := by norm_num
    have h3 : (1 : ℤ) ≤ (∑ v ∈ Finset.range n, certPig a b n K v) -
        (((Finset.range (n - a)).filter (fun v => certPig a b n K v = 1 ∧
          certPig a b n K (v + a) = 1)).card : ℤ) -
        (((Finset.range (n - b)).filter (fun v => certPig a b n K v = 1 ∧
          certPig a b n K (v + b) = 1)).card : ℤ) := hgap
    linarith
  omega

theorem no_twoFactor_below_gen (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) (n : ℕ) (hn : 0 < n)
    (hlt : n < b / (b - a) * (a + b)) (hnd : ¬ (a + b) ∣ n) :
    ∀ E : Finset (Sym2 (Fin n)), (∀ v : Fin n, degIn E v = 2) →
      E ⊆ (piGraph a b n).edgeFinset → False := by
  set d := b - a with hddef
  have hb_eq : b = a + d := by omega
  have ha1 : 1 ≤ a := by omega
  have hd1 : 1 ≤ d := by omega
  have hda : d ≤ a := by omega
  obtain ⟨m, t, j, u, Q, hnt, htlt, htpos, hmα', hjdef, hudef, hQdef, hmdlt, huncap, hcap⟩ :=
    param_analysis a b n hab hb2 hcop hd hn hlt hnd
  by_cases hQpos : 0 < Q
  · -- uncapped regime
    have hKle : a * Q ≤ n := by
      obtain ⟨hN_eq, hRlt, hTj, hrBR, hNpos⟩ := huncap hQpos
      omega
    apply no_twoFactor_of_gap_pos_gen a b n (a * Q) hab (by omega) hn hKle
    have hgap := gap_closed_form_all a d n Q ha1 hd1 hda hQpos hKle
    obtain ⟨hN_eq, hRlt, hTj, hrBR, hNpos⟩ := huncap hQpos
    rw [hb_eq]
    rw [hgap]
    have hTeq : (n - a * Q) / (a + d) = j := by
      have h1 : (n - a * Q) / b = j := hTj
      rwa [hb_eq] at h1
    have hrBeq : (n - a * Q) % (a + d) = m * d + u + 1 := by
      have h1 : (n - a * Q) % b = m * d + u + 1 := hrBR
      rwa [hb_eq] at h1
    rw [hTeq, hrBeq]
    have hmd : m * d < a := hmdlt
    have hu : u < d := by
      have h1 : u = (t - 1) % d := hudef
      rw [h1]
      exact Nat.mod_lt _ (by omega)
    have hmpos : 1 ≤ m := by
      by_contra hcon
      push Not at hcon
      have hm0 : m = 0 := by omega
      rw [hQdef, hm0] at hQpos
      simp at hQpos
    have hRge : d < m * d + u + 1 := by
      have h1 : 1 * d ≤ m * d := Nat.mul_le_mul_right d hmpos
      omega
    have hQeq : Q = 2 * m - j := by
      have h2 : Q = max 0 (2 * m - j) := hQdef
      rw [h2, max_eq_right (by omega : 0 ≤ 2 * m - j)]
    have hjm : j ≤ 2 * m := by omega
    have hQpar : Q % 2 = j % 2 := by omega
    have hsign : thSign (a + d) ((a + d) * j) = (if j % 2 = 0 then (1 : ℤ) else -1) :=
      thSign_Lj_int (a + d) j (by omega)

    have hmain : (1 : ℤ) ≤ (a : ℤ) * (if Q % 2 = 1 then 1 else 0) +
        (a + d : ℤ) * (if j % 2 = 1 then 1 else 0) +
        ((m * d + u + 1 : ℕ) : ℤ) * thSign (a + d) ((a + d) * j) -
        (d : ℤ) * (((j + 1) / 2 : ℕ) : ℤ) -
        ((if j % 2 = 0 then (m * d + u + 1 - a : ℕ) else 0 : ℕ) : ℤ) -
        (if Q % 2 = 1 then
          (if m * d + u + 1 ≥ a then (if j % 2 = 0 then a else 0)
          else (if j % 2 = 0 then m * d + u + 1 else a - (m * d + u + 1)))
        else 0) -
        (d : ℤ) * (((Q - 1) / 2 : ℕ) : ℤ) -
        (if j % 2 = 0 then
          (if Q % 2 = 0 then min (m * d + u + 1) d else m * d + u + 1 - d)
        else
          (if Q % 2 = 0 then d - min (m * d + u + 1) d else a - (m * d + u + 1 - d))) := by
      by_cases hjeven : j % 2 = 0
      · have hj1 : (j + 1) / 2 = j / 2 := by omega
        have hQ1 : (Q - 1) / 2 = m - j / 2 - 1 := by omega
        have hmul1 : d * ((j + 1) / 2) = d * (j / 2) := by rw [hj1]
        have hmul2 : d * ((Q - 1) / 2) = d * (m - j / 2 - 1) := by rw [hQ1]
        have hsum : d * (j / 2) + d * (m - j / 2 - 1) = m * d - d := by
          have e1 : j / 2 + (m - j / 2 - 1) = m - 1 := by omega
          calc d * (j / 2) + d * (m - j / 2 - 1)
              = d * (j / 2 + (m - j / 2 - 1)) := (Nat.mul_add d _ _).symm
            _ = d * (m - 1) := by rw [e1]
            _ = m * d - d := by
                rw [Nat.mul_sub]
                simp [mul_comm d m]
        by_cases hRle : m * d + u + 1 ≤ a <;>
          simp [hQpar, hjeven, hRle, hsign, ge_iff_le] <;> (
            have hmd1 : d ≤ m * d := by
              have e1 : 1 * d ≤ m * d := Nat.mul_le_mul_right d hmpos
              omega
            have hsumI := congrArg (fun x : ℕ => (x : ℤ)) hsum
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hmd1] at hsumI
            have hdiv1 : ((j : ℤ) + 1) / 2 = ((j / 2 : ℕ) : ℤ) := by
              have e1 : ((j : ℤ) + 1) / 2 = (((j + 1) / 2 : ℕ) : ℤ) := by
                rw [Int.natCast_ediv]; push_cast; ring
              rw [e1, hj1]
            have hdiv2 : (((Q - 1 : ℕ) : ℤ) / 2) = ((m - j / 2 - 1 : ℕ) : ℤ) := by
              have e1 : (((Q - 1 : ℕ) : ℤ) / 2) = (((Q - 1) / 2 : ℕ) : ℤ) := by
                rw [Int.natCast_ediv]
                norm_num
              rw [e1, hQ1]
            rw [hdiv1, hdiv2]
            omega)



      · have hj1 : (j + 1) / 2 = j / 2 + 1 := by omega
        have hQ1 : (Q - 1) / 2 = m - j / 2 - 1 := by omega
        have hmul1 : d * ((j + 1) / 2) = d * (j / 2 + 1) := by rw [hj1]
        have hmul2 : d * ((Q - 1) / 2) = d * (m - j / 2 - 1) := by rw [hQ1]
        have hsum : d * (j / 2 + 1) + d * (m - j / 2 - 1) = m * d := by
          have e1 : (j / 2 + 1) + (m - j / 2 - 1) = m := by omega
          calc d * (j / 2 + 1) + d * (m - j / 2 - 1)
              = d * ((j / 2 + 1) + (m - j / 2 - 1)) := (Nat.mul_add d _ _).symm
            _ = d * m := by rw [e1]
            _ = m * d := by ring
        by_cases hRle : m * d + u + 1 ≤ a <;>
          simp [hQpar, hjeven, hRle, hsign, ge_iff_le] <;> (
            have hmd1 : d ≤ m * d := by
              have e1 : 1 * d ≤ m * d := Nat.mul_le_mul_right d hmpos
              omega
            have hsumI := congrArg (fun x : ℕ => (x : ℤ)) hsum
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hmd1] at hsumI
            have hdiv1 : ((j : ℤ) + 1) / 2 = ((j / 2 + 1 : ℕ) : ℤ) := by
              have e1 : ((j : ℤ) + 1) / 2 = (((j + 1) / 2 : ℕ) : ℤ) := by
                rw [Int.natCast_ediv]; push_cast; ring
              rw [e1, hj1]
            have hdiv2 : (((Q - 1 : ℕ) : ℤ) / 2) = ((m - j / 2 - 1 : ℕ) : ℤ) := by
              have e1 : (((Q - 1 : ℕ) : ℤ) / 2) = (((Q - 1) / 2 : ℕ) : ℤ) := by
                rw [Int.natCast_ediv]
                norm_num
              rw [e1, hQ1]
            rw [hdiv1, hdiv2]
            omega)


    exact hmain
  · -- capped regime, Q = 0
    have hQ0 : Q = 0 := by omega
    obtain ⟨W, hWle, hnexp, hTexp, hrBexp⟩ := hcap hQ0
    apply no_twoFactor_of_gap_pos_gen a b n (a * Q) hab (by omega) hn (by
      have h1 : a * Q = 0 := by rw [hQ0]; simp
      omega)
    have hgap := gap_closed_form_Q0 a d n ha1 hd1
    have hK0 : a * Q = 0 := by rw [hQ0]; simp
    simp only [hb_eq, hK0] at hgap ⊢
    rw [hgap]
    have hTeq : n / (a + d) = 2 * m + W := by
      have h1 : n / b = 2 * m + W := hTexp
      rwa [hb_eq] at h1
    have hrBeq : n % (a + d) = (t - m * d) - W * (a + d) := by
      have h1 : n % b = (t - m * (b - a)) - W * b := hrBexp
      rw [hb_eq] at h1
      have e1 : a + d - a = d := by omega
      rwa [e1] at h1
    rw [hTeq, hrBeq]
    have hmd : m * d < a := hmdlt
    have hVlt : t - m * d < 2 * (a + d) := by omega
    have hW01 : W = 0 ∨ W = 1 := by omega
    have hjge : 2 * m ≤ j := by
      by_contra hcon
      push Not at hcon
      have h1 : max 0 (2 * m - j) = 2 * m - j := max_eq_right (by omega)
      have h2 : Q = 2 * m - j := by rw [hQdef, h1]
      omega
    have h5 : 2 * (m * d) ≤ j * d := by
      have e6 : (2 * m) * d ≤ j * d := Nat.mul_le_mul_right d hjge
      have e7 : (2 * m) * d = 2 * (m * d) := by ring
      omega
    have htu : t - 1 = j * d + u := by
      have h1 : j * d + u = (t - 1) := by
        have e1 : j = (t - 1) / d := hjdef
        have e2 : u = (t - 1) % d := hudef
        rw [e1, e2, mul_comm]
        exact Nat.div_add_mod (t - 1) d
      omega
    rcases hW01 with rfl | rfl
    · have hsign : thSign (a + d) ((a + d) * (2 * m)) = 1 := by
        rw [thSign_Lj _ _ (by omega : 0 < a + d), ite_eq_left (by omega : (2 * m) % 2 = 0)]
      have hdiv : ((2 * m + 1) / 2 : ℕ) = m := by omega
      have hmul : (d : ℤ) * (((2 * m + 1) / 2 : ℕ) : ℤ) = ((m * d : ℕ) : ℤ) := by
        rw [hdiv]; push_cast; ring
      simp only [Nat.add_zero, mul_zero, sub_zero, zero_mul]
      rw [hsign, hmul]
      have hNat : 1 + m * d + (t - m * d - a) ≤ t - m * d := by omega
      have hgoalI : ((1 + m * d + (t - m * d - a) : ℕ) : ℤ) ≤ ((t - m * d : ℕ) : ℤ) := by
        exact_mod_cast hNat
      push_cast at hgoalI
      rw [ite_eq_left (by omega : (2 * m) % 2 = 0),
        ite_eq_right (by omega : ¬ ((2 * m) % 2 = 1))]
      simp only [mul_zero, add_zero, mul_one, sub_zero]
      have hcastmd : ((m * d : ℕ) : ℤ) = (m : ℤ) * (d : ℤ) := by push_cast; ring
      rw [hcastmd]
      show (1 : ℤ) ≤ 0 + ((t - m * d : ℕ) : ℤ) - (m : ℤ) * (d : ℤ) - ((t - m * d - a : ℕ) : ℤ)
      linarith
    · have hsign : thSign (a + d) ((a + d) * (2 * m + 1)) = -1 := by
        rw [thSign_Lj _ _ (by omega : 0 < a + d), ite_eq_right (by omega : ¬ ((2 * m + 1) % 2 = 0))]
      have hdiv : ((2 * m + 1 + 1) / 2 : ℕ) = m + 1 := by omega
      have hmul : (d : ℤ) * (((2 * m + 1 + 1) / 2 : ℕ) : ℤ) = ((m * d + d : ℕ) : ℤ) := by
        rw [hdiv]; push_cast; ring
      rw [hsign, hmul]
      have hNat : 1 + (t - m * d - (a + d)) + (m * d + d) ≤ a + d := by omega
      have hgoalI : ((1 + (t - m * d - (a + d)) + (m * d + d) : ℕ) : ℤ) ≤ ((a + d : ℕ) : ℤ) := by
        exact_mod_cast hNat
      push_cast at hgoalI
      rw [ite_eq_left (by omega : (2 * m + 1) % 2 = 1),
        ite_eq_right (by omega : ¬ ((2 * m + 1) % 2 = 0))]
      simp only [mul_one, add_zero, zero_mul]
      have hcastmd : ((m * d + d : ℕ) : ℤ) = (m : ℤ) * (d : ℤ) + (d : ℤ) := by push_cast; ring
      have e0 : t - m * d - 1 * (a + d) = t - m * d - (a + d) := by omega
      rw [hcastmd, e0]
      linarith

theorem lt_muDiv_gen (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) :
    ((b / (b - a) * (a + b) + 1 : ℕ) : WithTop ℕ) ≤ muDiv a b := by
  apply le_muDiv_of_no_tour
  intro n hn hlt hnd E
  have hlt' : n < b / (b - a) * (a + b) := by
    by_contra hcon
    push Not at hcon
    have heq : n = b / (b - a) * (a + b) := by omega
    apply hnd
    rw [heq]
    exact dvd_mul_left _ _
  apply no_tour_of_no_twoFactor
  exact no_twoFactor_below_gen a b hab hb2 hcop hd n hn hlt' hnd

end Leaper
