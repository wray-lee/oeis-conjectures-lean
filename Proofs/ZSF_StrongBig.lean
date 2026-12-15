import Proofs.ZSF_Cat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Linarith

/-!
# Strong product, `p ≥ 4`: the `θ`/`u` two-labelling product

`thetaVal p d` / `uVal p d` are closed rules, evaluated at
cyclic distance `d ∈ {1, …, ⌊p/2⌋}`. With `e = -thetaC p`, the factor
`T k k' = e` on the diagonal and `θ_d` off it has vanishing row sums `(★)`,
and `u` has vanishing incident sums; the strong flow is then `Y · T` on the
non-pure-`K` blocks and `u` on the pure-`K` block. On ordered
pairs both rules read the canonical endpoint first, exactly as in
`ZSF_Cat`.
-/

namespace ZSFlow

open Finset SimpleGraph

/-- Cyclic distance on `Fin p` at the value level: `min ((b-a) mod p) ((a-b) mod p)`. -/
def cycDist (p a b : ℕ) : ℕ := min ((b + p - a % p) % p) ((a + p - b % p) % p)

/-- The `θ` table at cyclic distance `d`, as an
if-chain on the parity cases of `p` (`t = ⌊p/2⌋`). -/
def thetaVal (p d : ℕ) : ℤ :=
  if p % 2 = 0 then
    if p / 2 = 2 then if d = 1 then -2 else 2
    else if (p / 2) % 2 = 1 then if d < p / 2 then (if d % 2 = 1 then 1 else -1) else 1
    else if d = 1 then 2 else if d = 2 then -1 else if d = 3 then -1
      else if d % 2 = 0 then 1 else -1
  else
    if p / 2 = 2 then if d = 1 then -2 else 1
    else if (p / 2) % 2 = 1 then
      if d = 1 then -2 else if d = 2 then 2 else if d ≤ (p / 2 + 1) / 2 then 1 else -1
    else if d = 1 then -2 else if d ≤ p / 2 / 2 + 2 then 1 else -1

/-- The `u` table at cyclic distance `d`. -/
def uVal (p d : ℕ) : ℤ :=
  if p % 2 = 0 then
    if p / 2 = 2 then if d = 1 then -1 else 2
    else if (p / 2) % 2 = 1 then
      if d = 1 then -2 else if d = p / 2 then 2 else if d = 2 then 1
        else if d % 2 = 1 then 1 else -1
    else if d = 1 then -2 else if d = 2 then 2 else if d = p / 2 then 2
      else if d ≤ p / 2 / 2 then 1 else -1
  else
    if p / 2 = 2 then if d = 1 then 1 else -1
    else if (p / 2) % 2 = 0 then if d % 2 = 1 then 1 else -1
    else if d = 1 then 2 else if d = 2 then -1 else if d = 3 then -1
      else if d % 2 = 0 then 1 else -1

/-- The constant `c` (the incident `θ`-sum at every vertex is
`c`; `e = -c` is the diagonal filler of `T`). -/
def thetaC (p : ℕ) : ℤ :=
  if p % 2 = 0 then (if p / 2 = 2 then -2 else 1)
  else if p / 2 = 2 then -2 else if (p / 2) % 2 = 1 then -2 else 2

/-- `T k k'`: the diagonal filler `e = -c`, else `θ` at the cyclic distance. -/
def Tfun (p : ℕ) (k k' : Fin p) : ℤ :=
  if k = k' then -thetaC p else thetaVal p (cycDist p k.val k'.val)

/-- `U k k'`: the pure-`K` labelling `u` at the cyclic distance. -/
def Ufun (p : ℕ) (k k' : Fin p) : ℤ :=
  uVal p (cycDist p k.val k'.val)

/-- The block sign `Y`: `+1` when the canonical cycle step is `=`, `+1`, or
the wrap step read backwards; `-1` on the wrap step `0 → m-1`. -/
def Yfun (m a b : ℕ) : ℤ :=
  if a = b ∨ b = a + 1 ∨ (a + 1 = m ∧ b = 0) then 1 else -1

/-- Ordered-pair value function of the `p ≥ 4` strong construction. -/
def strongBigG {n m p : ℕ} (v w : Fin n × Fin m × Fin p) : ℤ :=
  let a := canon v w
  let b := if lexLe v w then w else v
  if a.1.val = b.1.val ∧ a.2.1.val = b.2.1.val then Ufun p a.2.2 b.2.2
  else Yfun m a.2.1.val b.2.1.val * Tfun p a.2.2 b.2.2

/-- `cycDist` is symmetric. -/
theorem cycDist_symm (p a b : ℕ) : cycDist p a b = cycDist p b a := by
  unfold cycDist
  rw [min_comm]

/-- `Tfun` is symmetric. -/
theorem Tfun_symm (p : ℕ) (k k' : Fin p) : Tfun p k k' = Tfun p k' k := by
  unfold Tfun
  by_cases h : k = k'
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun he => h he.symm), cycDist_symm]

/-- `Ufun` is symmetric. -/
theorem Ufun_symm (p : ℕ) (k k' : Fin p) : Ufun p k k' = Ufun p k' k := by
  unfold Ufun
  rw [cycDist_symm]

/-- `strongBigG` is symmetric (it only reads the unordered pair). -/
theorem strongBigG_symm {n m p : ℕ} (v w : Fin n × Fin m × Fin p) :
    strongBigG v w = strongBigG w v := by
  obtain ⟨hcanon, hother⟩ := canon_swap v w
  unfold strongBigG
  rw [hcanon, hother]

/-- The `p ≥ 4` strong flow as a function on unordered edges. -/
noncomputable def strongBigFlow {n m p : ℕ} : Sym2 (Fin n × Fin m × Fin p) → ℤ :=
  Sym2.lift ⟨strongBigG, strongBigG_symm⟩

/-- `strongBigFlow` agrees with `strongBigG` on ordered edges. -/
theorem strongBigFlow_mk {n m p : ℕ} (v w : Fin n × Fin m × Fin p) :
    strongBigFlow s(v, w) = strongBigG v w := by
  rw [strongBigFlow, Sym2.lift_mk]

/-- Every `θ`-value lies in `{±1, ±2}`. -/
theorem thetaVal_mem {p d : ℕ} (hp : 4 ≤ p) (hd : 1 ≤ d) (hd2 : d ≤ p / 2) :
    thetaVal p d = 1 ∨ thetaVal p d = -1 ∨ thetaVal p d = 2 ∨ thetaVal p d = -2 := by
  unfold thetaVal
  split_ifs <;> simp

/-- Every `u`-value lies in `{±1, ±2}`. -/
theorem uVal_mem {p d : ℕ} (hp : 4 ≤ p) (hd : 1 ≤ d) (hd2 : d ≤ p / 2) :
    uVal p d = 1 ∨ uVal p d = -1 ∨ uVal p d = 2 ∨ uVal p d = -2 := by
  unfold uVal
  split_ifs <;> simp

/-- `|thetaC p| ≤ 2` (in fact `thetaC p ∈ {±1, ±2}`), so the diagonal filler
`e = -thetaC p` also lies in `{±1, ±2}`. -/
theorem abs_thetaC_le (p : ℕ) : |thetaC p| ≤ 2 := by
  unfold thetaC
  split_ifs <;> norm_num

/-- Pair-cancellation: a sum over `2s` consecutive integers starting at `a`
vanishes if consecutive pairs cancel. -/
theorem sum_pair_cancel (a s : ℕ) (f : ℕ → ℤ)
    (hf : ∀ j, j < s → f (a + 2 * j) + f (a + 2 * j + 1) = 0) :
    ∑ d ∈ Finset.Ico a (a + 2 * s), f d = 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : Finset.Ico a (a + 2 * (s + 1)) =
        Finset.Ico a (a + 2 * s) ∪ {a + 2 * s, a + 2 * s + 1} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      omega
    have h2 : Disjoint (Finset.Ico a (a + 2 * s)) {a + 2 * s, a + 2 * s + 1} := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      simp only [Finset.mem_Ico] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      omega
    rw [h1, Finset.sum_union h2,
      ih (fun j hj => hf j (by omega)),
      Finset.sum_pair (by omega : a + 2 * s ≠ a + 2 * s + 1),
      hf s (by omega)]
    simp

/-- Constant block sum over an interval. -/
theorem sum_Ico_const (a b : ℕ) (c : ℤ) :
    ∑ d ∈ Finset.Ico a b, c = ((b - a : ℕ) : ℤ) * c := by
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- Split an interval sum at an interior point. -/
theorem sum_Ico_split (a b c : ℕ) (f : ℕ → ℤ) (h1 : a ≤ b) (h2 : b ≤ c) :
    ∑ d ∈ Finset.Ico a c, f d =
      (∑ d ∈ Finset.Ico a b, f d) + ∑ d ∈ Finset.Ico b c, f d := by
  rw [← Finset.sum_Ico_consecutive f h1 h2]

/-- Head of an interval sum: `Ico a (a+1)`, `Ico a (a+2)`, `Ico a (a+3)` values. -/
theorem sum_Ico_one (a : ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ Finset.Ico a (a + 1), f d = f a := by simp

theorem sum_Ico_two (a : ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ Finset.Ico a (a + 2), f d = f a + f (a + 1) := by
  rw [show a + 2 = (a + 1) + 1 by ring, sum_Ico_split a (a + 1) (a + 1 + 1) f
    (by omega) (by omega), sum_Ico_one, sum_Ico_one]

theorem sum_Ico_three (a : ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ Finset.Ico a (a + 3), f d = f a + f (a + 1) + f (a + 2) := by
  rw [show a + 3 = (a + 2) + 1 by ring, sum_Ico_split a (a + 2) (a + 2 + 1) f
    (by omega) (by omega), sum_Ico_two, sum_Ico_one]
    <;> ring_nf

/-- Closed `θ`-sum over distances, in layer form: for odd `p` twice the full
sum `d = 1..t`; for even `p` twice `d = 1..t-1` plus the antipode `θ_t`.
Equals `thetaC p` in all six parity cases. -/
theorem theta_layer_sum {p : ℕ} (hp : 4 ≤ p) :
    (if p % 2 = 1 then 2 * (∑ d ∈ Finset.Ico 1 (p / 2 + 1), thetaVal p d)
     else 2 * (∑ d ∈ Finset.Ico 1 (p / 2), thetaVal p d) + thetaVal p (p / 2)) =
    thetaC p := by
  by_cases heven : p % 2 = 0
  · rw [if_neg (by omega : ¬ p % 2 = 1)]
    by_cases ht2 : p / 2 = 2
    · have hp4 : p = 4 := by omega
      subst hp4
      norm_num [thetaVal, thetaC, Finset.sum_Ico_succ_top]
    · by_cases htodd : (p / 2) % 2 = 1
      · -- Case T2: p even, t odd ≥ 3. θ_d alternating for d < t, θ_t = 1, c = 1.
        have ht3 : 3 ≤ p / 2 := by omega
        have hpt : ∀ d, 1 ≤ d → d < p / 2 →
            thetaVal p d = (if d % 2 = 1 then (1 : ℤ) else -1) := by
          intro d hd1 hd2
          unfold thetaVal
          rw [if_pos heven, if_neg ht2, if_pos htodd, if_pos hd2]
        have hsum : ∑ d ∈ Finset.Ico 1 (p / 2), thetaVal p d = 0 := by
          have hteq : p / 2 = 1 + 2 * ((p / 2 - 1) / 2) := by omega
          conv_lhs => rw [hteq]
          rw [Finset.sum_congr rfl (g := fun d => if d % 2 = 1 then (1 : ℤ) else -1)
            (fun d hd => hpt d (Finset.mem_Ico.mp hd).1 (by
              have := (Finset.mem_Ico.mp hd).2; omega))]
          exact sum_pair_cancel 1 ((p / 2 - 1) / 2)
            (fun d => if d % 2 = 1 then (1 : ℤ) else -1) (by
              intro j _
              have e1 : (1 + 2 * j) % 2 = 1 := by omega
              have e2 : (1 + 2 * j + 1) % 2 = 0 := by omega
              rw [if_pos e1, if_neg (by omega : ¬ (1 + 2 * j + 1) % 2 = 1)]
              norm_num)
        have htt : thetaVal p (p / 2) = 1 := by
          unfold thetaVal
          rw [if_pos heven, if_neg ht2, if_pos htodd,
            if_neg (by omega : ¬ p / 2 < p / 2)]
        have hc : thetaC p = 1 := by
          unfold thetaC
          rw [if_pos heven, if_neg ht2]
        rw [hsum, htt, hc]
        norm_num
      · -- Case T3: p even, t even ≥ 4. Head (2,-1,-1), alternating tail, θ_t = 1, c = 1.
        have ht4 : 4 ≤ p / 2 := by omega
        have htev : (p / 2) % 2 = 0 := by omega
        have hpt : ∀ d, 4 ≤ d → d < p / 2 →
            thetaVal p d = (if d % 2 = 0 then (1 : ℤ) else -1) := by
          intro d hd4 hd2
          unfold thetaVal
          rw [if_pos heven, if_neg ht2, if_neg htodd,
            if_neg (by omega : ¬ d = 1), if_neg (by omega : ¬ d = 2),
            if_neg (by omega : ¬ d = 3)]
        have hhead : thetaVal p 1 = 2 ∧ thetaVal p 2 = -1 ∧ thetaVal p 3 = -1 := by
          refine ⟨?_, ?_, ?_⟩ <;>
            (unfold thetaVal;
             rw [if_pos heven, if_neg ht2, if_neg htodd] <;> norm_num)
        have hsum : ∑ d ∈ Finset.Ico 1 (p / 2), thetaVal p d = 0 := by
          have hsplit := sum_Ico_split 1 4 (p / 2) (fun d => thetaVal p d)
            (by omega) (by omega)
          rw [hsplit]
          have hheadsum : ∑ d ∈ Finset.Ico 1 4, thetaVal p d = 0 := by
            have e : Finset.Ico 1 4 = Finset.Ico 1 (1 + 3) := rfl
            rw [e, sum_Ico_three]
            rw [hhead.1, hhead.2.1, hhead.2.2]
            norm_num
          rw [hheadsum, zero_add]
          have hteq : p / 2 = 4 + 2 * ((p / 2 - 4) / 2) := by omega
          conv_lhs => rw [hteq]
          rw [Finset.sum_congr rfl (g := fun d => if d % 2 = 0 then (1 : ℤ) else -1)
            (fun d hd => hpt d (Finset.mem_Ico.mp hd).1 (by
              have := (Finset.mem_Ico.mp hd).2; omega))]
          exact sum_pair_cancel 4 ((p / 2 - 4) / 2)
            (fun d => if d % 2 = 0 then (1 : ℤ) else -1) (by
              intro j _
              have e1 : (4 + 2 * j) % 2 = 0 := by omega
              have e2 : ¬ (4 + 2 * j + 1) % 2 = 0 := by omega
              rw [if_pos e1, if_neg e2]
              norm_num)
        have htt : thetaVal p (p / 2) = 1 := by
          unfold thetaVal
          rw [if_pos heven, if_neg ht2, if_neg htodd,
            if_neg (by omega : ¬ p / 2 = 1), if_neg (by omega : ¬ p / 2 = 2),
            if_neg (by omega : ¬ p / 2 = 3), if_pos htev]
        have hc : thetaC p = 1 := by
          unfold thetaC
          rw [if_pos heven, if_neg ht2]
        rw [hsum, htt, hc]
        norm_num
  · -- p odd.
    have hodd : p % 2 = 1 := by omega
    rw [if_pos hodd]
    by_cases ht2 : p / 2 = 2
    · have hp5 : p = 5 := by omega
      subst hp5
      norm_num [thetaVal, thetaC, Finset.sum_Ico_succ_top]
    · by_cases htodd : (p / 2) % 2 = 1
      · -- Case T5: p odd, t odd ≥ 3. Head (-2, 2), then 1-block then (-1)-block; sum = -1, c = -2.
        have ht3 : 3 ≤ p / 2 := by omega
        have hpt : ∀ d, 3 ≤ d → d ≤ p / 2 →
            thetaVal p d = (if d ≤ (p / 2 + 1) / 2 then (1 : ℤ) else -1) := by
          intro d hd3 _
          unfold thetaVal
          rw [if_neg heven, if_neg ht2, if_pos htodd,
            if_neg (by omega : ¬ d = 1), if_neg (by omega : ¬ d = 2)]
        have hhead : thetaVal p 1 = -2 ∧ thetaVal p 2 = 2 := by
          constructor <;>
            (unfold thetaVal;
             rw [if_neg heven, if_neg ht2, if_pos htodd] <;> norm_num)
        have hsum : ∑ d ∈ Finset.Ico 1 (p / 2 + 1), thetaVal p d = -1 := by
          have hsplit1 := sum_Ico_split 1 3 (p / 2 + 1) (fun d => thetaVal p d)
            (by omega) (by omega)
          rw [hsplit1]
          have hheadsum : ∑ d ∈ Finset.Ico 1 3, thetaVal p d = 0 := by
            have e : Finset.Ico 1 3 = Finset.Ico 1 (1 + 2) := rfl
            rw [e, sum_Ico_two, hhead.1, hhead.2]
            norm_num
          rw [hheadsum, zero_add]
          set s := (p / 2 + 1) / 2 with hs
          have hsplit2 := sum_Ico_split 3 (s + 1) (p / 2 + 1) (fun d => thetaVal p d)
            (by omega) (by omega)
          rw [hsplit2]
          have h1 : (∑ d ∈ Finset.Ico 3 (s + 1), thetaVal p d) = ((s - 2 : ℕ) : ℤ) := by
            rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun d hd => by
              have hd' := Finset.mem_Ico.mp hd
              rw [hpt d hd'.1 (by omega), if_pos (by omega)])]
            rw [sum_Ico_const]
            have hxx : s + 1 - 3 = s - 2 := by omega
            rw [hxx, mul_one]
          have h2 : (∑ d ∈ Finset.Ico (s + 1) (p / 2 + 1), thetaVal p d) =
              -((p / 2 - s : ℕ) : ℤ) := by
            rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) (fun d hd => by
              have hd' := Finset.mem_Ico.mp hd
              rw [hpt d (by omega) (by omega), if_neg (by omega)])]
            rw [sum_Ico_const]
            push_cast
            ring_nf
            try congr 1 <;> omega
          rw [h1, h2]
          have hs2 : 2 * s = p / 2 + 1 := by omega
          have hcast : ((s - 2 : ℕ) : ℤ) = (s : ℤ) - 2 := by
            have : 2 ≤ s := by omega
            exact Nat.cast_sub this
          have hcast2 : ((p / 2 - s : ℕ) : ℤ) = (p / 2 : ℤ) - s := by
            have : s ≤ p / 2 := by omega
            exact Nat.cast_sub this
          rw [hcast, hcast2]
          omega
        have hc : thetaC p = -2 := by
          unfold thetaC
          rw [if_neg heven, if_neg ht2, if_pos htodd]
        rw [hsum, hc]
        norm_num
      · -- Case T6: p odd, t even ≥ 4. Head (-2), then 1-block then (-1)-block; sum = 1, c = 2.
        have ht4 : 4 ≤ p / 2 := by omega
        have htev : (p / 2) % 2 = 0 := by omega
        have hpt : ∀ d, 2 ≤ d → d ≤ p / 2 →
            thetaVal p d = (if d ≤ p / 2 / 2 + 2 then (1 : ℤ) else -1) := by
          intro d hd2 _
          unfold thetaVal
          rw [if_neg heven, if_neg ht2, if_neg htodd,
            if_neg (by omega : ¬ d = 1)]
        have hhead : thetaVal p 1 = -2 := by
          unfold thetaVal
          rw [if_neg heven, if_neg ht2, if_neg htodd, if_pos rfl]
        have hsum : ∑ d ∈ Finset.Ico 1 (p / 2 + 1), thetaVal p d = 1 := by
          have hsplit1 := sum_Ico_split 1 2 (p / 2 + 1) (fun d => thetaVal p d)
            (by omega) (by omega)
          rw [hsplit1]
          have hheadsum : ∑ d ∈ Finset.Ico 1 2, thetaVal p d = -2 := by
            have e : Finset.Ico 1 2 = Finset.Ico 1 (1 + 1) := rfl
            rw [e, sum_Ico_one, hhead]
          rw [hheadsum]
          set s := p / 2 / 2 with hs
          have hsplit2 := sum_Ico_split 2 (s + 3) (p / 2 + 1) (fun d => thetaVal p d)
            (by omega) (by omega)
          rw [hsplit2]
          have h1 : (∑ d ∈ Finset.Ico 2 (s + 3), thetaVal p d) = ((s + 1 : ℕ) : ℤ) := by
            rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun d hd => by
              have hd' := Finset.mem_Ico.mp hd
              rw [hpt d hd'.1 (by omega), if_pos (by omega)])]
            rw [sum_Ico_const]
            have hxx : s + 3 - 2 = s + 1 := by omega
            rw [hxx, mul_one]
          have h2 : (∑ d ∈ Finset.Ico (s + 3) (p / 2 + 1), thetaVal p d) =
              -((p / 2 - s - 2 : ℕ) : ℤ) := by
            rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) (fun d hd => by
              have hd' := Finset.mem_Ico.mp hd
              rw [hpt d (by omega) (by omega), if_neg (by omega)])]
            rw [sum_Ico_const]
            push_cast
            ring_nf
            try congr 1 <;> omega
          rw [h1, h2]
          have hs2 : 2 * s = p / 2 := by omega
          have hcast : ((p / 2 - s - 2 : ℕ) : ℤ) = (p / 2 : ℤ) - s - 2 := by
            have : s + 2 ≤ p / 2 := by omega
            have h3 : p / 2 - s - 2 = p / 2 - (s + 2) := by omega
            rw [h3, Nat.cast_sub this]
            push_cast
            ring
          rw [hcast]
          push_cast
          omega
        have hc : thetaC p = 2 := by
          unfold thetaC
          rw [if_neg heven, if_neg ht2, if_neg htodd]
        rw [hsum, hc]
        norm_num

/-- Closed `u`-sum over distances equals `0` in layer form. -/
theorem u_layer_sum {p : ℕ} (hp : 4 ≤ p) :
    (if p % 2 = 1 then 2 * (∑ d ∈ Finset.Ico 1 (p / 2 + 1), uVal p d)
     else 2 * (∑ d ∈ Finset.Ico 1 (p / 2), uVal p d) + uVal p (p / 2)) = 0 := by
  by_cases heven : p % 2 = 0
  · rw [if_neg (by omega : ¬ p % 2 = 1)]
    by_cases ht2 : p / 2 = 2
    · have hp4 : p = 4 := by omega
      subst hp4
      norm_num [uVal, Finset.sum_Ico_succ_top]
    · by_cases htodd : (p / 2) % 2 = 1
      · -- Case U2: p even, t odd ≥ 3. Head (-2, 1), alternating tail, u_t = 2.
        have ht3 : 3 ≤ p / 2 := by omega
        have hpt : ∀ d, 3 ≤ d → d < p / 2 →
            uVal p d = (if d % 2 = 1 then (1 : ℤ) else -1) := by
          intro d hd3 hd2
          unfold uVal
          rw [if_pos heven, if_neg ht2, if_pos htodd,
            if_neg (by omega : ¬ d = 1), if_neg (by omega : ¬ d = p / 2),
            if_neg (by omega : ¬ d = 2)]
        have hhead : uVal p 1 = -2 ∧ uVal p 2 = 1 := by
          constructor
          · unfold uVal
            rw [if_pos heven, if_neg ht2, if_pos htodd, if_pos rfl]
          · unfold uVal
            rw [if_pos heven, if_neg ht2, if_pos htodd,
              if_neg (by norm_num : ¬ (2 : ℕ) = 1),
              if_neg (by omega : ¬ (2 : ℕ) = p / 2), if_pos rfl]
        have hsum : ∑ d ∈ Finset.Ico 1 (p / 2), uVal p d = -1 := by
          have hsplit := sum_Ico_split 1 3 (p / 2) (fun d => uVal p d)
            (by omega) (by omega)
          rw [hsplit]
          have hheadsum : ∑ d ∈ Finset.Ico 1 3, uVal p d = -1 := by
            have e : Finset.Ico 1 3 = Finset.Ico 1 (1 + 2) := rfl
            rw [e, sum_Ico_two, hhead.1, hhead.2]
            norm_num
          rw [hheadsum]
          have hteq : p / 2 = 3 + 2 * ((p / 2 - 3) / 2) := by omega
          have htail : (∑ d ∈ Finset.Ico 3 (p / 2), uVal p d) = 0 := by
            conv_lhs => rw [hteq]
            rw [Finset.sum_congr rfl (g := fun d => if d % 2 = 1 then (1 : ℤ) else -1)
              (fun d hd => hpt d (Finset.mem_Ico.mp hd).1 (by
                have := (Finset.mem_Ico.mp hd).2; omega))]
            exact sum_pair_cancel 3 ((p / 2 - 3) / 2)
              (fun d => if d % 2 = 1 then (1 : ℤ) else -1) (by
                intro j _
                have e1 : (3 + 2 * j) % 2 = 1 := by omega
                have e2 : ¬ (3 + 2 * j + 1) % 2 = 1 := by omega
                rw [if_pos e1, if_neg e2]
                norm_num)
          rw [htail]
          norm_num
        have htt : uVal p (p / 2) = 2 := by
          unfold uVal
          rw [if_pos heven, if_neg ht2, if_pos htodd,
            if_neg (by omega : ¬ p / 2 = 1), if_pos rfl]
        rw [hsum, htt]
        norm_num
      · -- Case U3: p even, t even ≥ 4. Head (-2, 2), 1-block, (-1)-block, u_t = 2.
        have ht4 : 4 ≤ p / 2 := by omega
        have hpt : ∀ d, 3 ≤ d → d < p / 2 →
            uVal p d = (if d ≤ p / 2 / 2 then (1 : ℤ) else -1) := by
          intro d hd3 hd2
          unfold uVal
          rw [if_pos heven, if_neg ht2, if_neg htodd,
            if_neg (by omega : ¬ d = 1), if_neg (by omega : ¬ d = 2),
            if_neg (by omega : ¬ d = p / 2)]
        have hhead : uVal p 1 = -2 ∧ uVal p 2 = 2 := by
          constructor <;>
            (unfold uVal;
             rw [if_pos heven, if_neg ht2, if_neg htodd] <;> norm_num)
        have hsum : ∑ d ∈ Finset.Ico 1 (p / 2), uVal p d = -1 := by
          have hsplit1 := sum_Ico_split 1 3 (p / 2) (fun d => uVal p d)
            (by omega) (by omega)
          rw [hsplit1]
          have hheadsum : ∑ d ∈ Finset.Ico 1 3, uVal p d = 0 := by
            have e : Finset.Ico 1 3 = Finset.Ico 1 (1 + 2) := rfl
            rw [e, sum_Ico_two, hhead.1, hhead.2]
            norm_num
          rw [hheadsum, zero_add]
          set s := p / 2 / 2 with hs
          have hsplit2 := sum_Ico_split 3 (s + 1) (p / 2) (fun d => uVal p d)
            (by omega) (by omega)
          rw [hsplit2]
          have h1 : (∑ d ∈ Finset.Ico 3 (s + 1), uVal p d) = ((s - 2 : ℕ) : ℤ) := by
            rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun d hd => by
              have hd' := Finset.mem_Ico.mp hd
              rw [hpt d hd'.1 (by omega), if_pos (by omega)])]
            rw [sum_Ico_const]
            have hxx : s + 1 - 3 = s - 2 := by omega
            rw [hxx, mul_one]
          have h2 : (∑ d ∈ Finset.Ico (s + 1) (p / 2), uVal p d) =
              -((p / 2 - s - 1 : ℕ) : ℤ) := by
            rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) (fun d hd => by
              have hd' := Finset.mem_Ico.mp hd
              rw [hpt d (by omega) (by omega), if_neg (by omega)])]
            rw [sum_Ico_const]
            push_cast
            ring_nf
            try congr 1 <;> omega
          rw [h1, h2]
          have hs2 : 2 * s = p / 2 := by omega
          have hcast : ((s - 2 : ℕ) : ℤ) = (s : ℤ) - 2 := by
            have : 2 ≤ s := by omega
            exact Nat.cast_sub this
          have hcast2 : ((p / 2 - s - 1 : ℕ) : ℤ) = (p / 2 : ℤ) - s - 1 := by
            have : s + 1 ≤ p / 2 := by omega
            have h3 : p / 2 - s - 1 = p / 2 - (s + 1) := by omega
            rw [h3, Nat.cast_sub this]
            push_cast
            ring
          rw [hcast, hcast2]
          omega
        have htt : uVal p (p / 2) = 2 := by
          unfold uVal
          rw [if_pos heven, if_neg ht2, if_neg htodd,
            if_neg (by omega : ¬ p / 2 = 1), if_neg (by omega : ¬ p / 2 = 2),
            if_pos rfl]
        rw [hsum, htt]
        norm_num
  · have hodd : p % 2 = 1 := by omega
    rw [if_pos hodd]
    by_cases ht2 : p / 2 = 2
    · have hp5 : p = 5 := by omega
      subst hp5
      norm_num [uVal, Finset.sum_Ico_succ_top]
    · by_cases htev : (p / 2) % 2 = 0
      · -- Case U6: p odd, t even ≥ 4. Fully alternating; sum over d=1..t is 0.
        have ht4 : 4 ≤ p / 2 := by omega
        have hpt : ∀ d, 1 ≤ d → d ≤ p / 2 →
            uVal p d = (if d % 2 = 1 then (1 : ℤ) else -1) := by
          intro d _ _
          unfold uVal
          rw [if_neg heven, if_neg ht2, if_pos htev]
        have hsum : ∑ d ∈ Finset.Ico 1 (p / 2 + 1), uVal p d = 0 := by
          have hteq : p / 2 + 1 = 1 + 2 * (p / 2 / 2) := by omega
          conv_lhs => rw [hteq]
          rw [Finset.sum_congr rfl (g := fun d => if d % 2 = 1 then (1 : ℤ) else -1)
            (fun d hd => hpt d (Finset.mem_Ico.mp hd).1 (by
              have := (Finset.mem_Ico.mp hd).2; omega))]
          exact sum_pair_cancel 1 (p / 2 / 2)
            (fun d => if d % 2 = 1 then (1 : ℤ) else -1) (by
              intro j _
              have e1 : (1 + 2 * j) % 2 = 1 := by omega
              have e2 : ¬ (1 + 2 * j + 1) % 2 = 1 := by omega
              rw [if_pos e1, if_neg e2]
              norm_num)
        rw [hsum]
        norm_num
      · -- Case U5: p odd, t odd ≥ 3. Head (2,-1,-1), alternating tail; sum = 0.
        have ht3 : 3 ≤ p / 2 := by omega
        have htodd : (p / 2) % 2 = 1 := by omega
        have hpt : ∀ d, 4 ≤ d → d ≤ p / 2 →
            uVal p d = (if d % 2 = 0 then (1 : ℤ) else -1) := by
          intro d hd4 _
          unfold uVal
          rw [if_neg heven, if_neg ht2, if_neg htev,
            if_neg (by omega : ¬ d = 1), if_neg (by omega : ¬ d = 2),
            if_neg (by omega : ¬ d = 3)]
        have hhead : uVal p 1 = 2 ∧ uVal p 2 = -1 ∧ uVal p 3 = -1 := by
          refine ⟨?_, ?_, ?_⟩ <;>
            (unfold uVal;
             rw [if_neg heven, if_neg ht2, if_neg htev] <;> norm_num)
        have hsum : ∑ d ∈ Finset.Ico 1 (p / 2 + 1), uVal p d = 0 := by
          have hsplit := sum_Ico_split 1 4 (p / 2 + 1) (fun d => uVal p d)
            (by omega) (by omega)
          rw [hsplit]
          have hheadsum : ∑ d ∈ Finset.Ico 1 4, uVal p d = 0 := by
            have e : Finset.Ico 1 4 = Finset.Ico 1 (1 + 3) := rfl
            rw [e, sum_Ico_three, hhead.1, hhead.2.1, hhead.2.2]
            norm_num
          rw [hheadsum, zero_add]
          have hteq : p / 2 + 1 = 4 + 2 * ((p / 2 - 3) / 2) := by omega
          conv_lhs => rw [hteq]
          rw [Finset.sum_congr rfl (g := fun d => if d % 2 = 0 then (1 : ℤ) else -1)
            (fun d hd => hpt d (Finset.mem_Ico.mp hd).1 (by
              have := (Finset.mem_Ico.mp hd).2; omega))]
          exact sum_pair_cancel 4 ((p / 2 - 3) / 2)
            (fun d => if d % 2 = 0 then (1 : ℤ) else -1) (by
              intro j _
              have e1 : (4 + 2 * j) % 2 = 0 := by omega
              have e2 : ¬ (4 + 2 * j + 1) % 2 = 0 := by omega
              rw [if_pos e1, if_neg e2]
              norm_num)
        rw [hsum]
        norm_num

/-- `cycDist` below the diagonal: `b < a` gives `min (p - (a-b)) (a-b)`. -/
theorem cycDist_lt {p a b : ℕ} (ha : a < p) (hb : b < p) (h : b < a) :
    cycDist p a b = min (p - (a - b)) (a - b) := by
  unfold cycDist
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have e1 : (b + p - a) % p = p - (a - b) := by
    have heq : b + p - a = p - (a - b) := by omega
    rw [heq]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (a + p - b) % p = a - b := by
    have heq : a + p - b = (a - b) + p := by omega
    rw [heq, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e1, e2]

/-- `cycDist` above the diagonal: `a < b` gives `min (b-a) (p - (b-a))`. -/
theorem cycDist_gt {p a b : ℕ} (ha : a < p) (hb : b < p) (h : a < b) :
    cycDist p a b = min (b - a) (p - (b - a)) := by
  unfold cycDist
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have e1 : (b + p - a) % p = b - a := by
    have heq : b + p - a = (b - a) + p := by omega
    rw [heq, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (a + p - b) % p = p - (b - a) := by
    have heq : a + p - b = p - (b - a) := by omega
    rw [heq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e1, e2]

/-- Reflection of a distance sum: `∑ d ∈ Ico A p, F (min d (p-d))` equals
`∑ e ∈ Ico 1 (p-A+1), F (min e (p-e))` (substitute `e = p - d`). -/
theorem sum_reflect_dist (p A : ℕ) (F : ℕ → ℤ) (hA : A ≤ p) :
    ∑ d ∈ Finset.Ico A p, F (min d (p - d)) =
      ∑ e ∈ Finset.Ico 1 (p - A + 1), F (min e (p - e)) := by
  apply Finset.sum_bij (fun d _ => p - d)
  · intro d hd
    have hd' := Finset.mem_Ico.mp hd
    simp only [Finset.mem_Ico]
    omega
  · intro d1 hd1 d2 hd2 hdd
    have h1 := Finset.mem_Ico.mp hd1
    have h2 := Finset.mem_Ico.mp hd2
    omega
  · intro e he
    have he' := Finset.mem_Ico.mp he
    refine ⟨p - e, by simp only [Finset.mem_Ico]; omega, ?_⟩
    omega
  · intro d hd
    have hd' := Finset.mem_Ico.mp hd
    have e1 : min (p - d) (p - (p - d)) = min d (p - d) := by
      have h2 : p - (p - d) = d := by omega
      rw [h2, min_comm]
    rw [e1]

/-- Layer bridge: summing a distance function over all residues `b ≠ a`
in `Fin p` gives the full distance sum `d = 1..p-1`. -/
theorem layer_bridge {p : ℕ} (hp : 4 ≤ p) (F : ℕ → ℤ) (a : Fin p) :
    (∑ k' ∈ Finset.univ.filter (· ≠ a), F (cycDist p a.val k'.val)) =
      ∑ d ∈ Finset.Ico 1 p, F (min d (p - d)) := by
  classical
  have ha : a.val < p := a.isLt
  -- Rewrite the filtered `Fin p` sum as a range sum excluding `a.val`.
  have h1 : (∑ k' ∈ Finset.univ.filter (· ≠ a), F (cycDist p a.val k'.val)) =
      ∑ b ∈ (Finset.range p).filter (· ≠ a.val), F (cycDist p a.val b) := by
    apply Finset.sum_bij (fun k' _ => k'.val)
    · intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨k'.isLt, fun he => hk' (Fin.eq_of_val_eq he)⟩
    · intro k1 _ k2 _ hkk
      exact Fin.eq_of_val_eq hkk
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun he => hb.2 (congrArg Fin.val he), rfl⟩
    · intro k' _
      rfl
  rw [h1]
  -- Split the range sum at `a.val`: below, the point itself, above.
  have hsplit : (Finset.range p).filter (· ≠ a.val) =
      Finset.Ico 0 a.val ∪ Finset.Ico (a.val + 1) p := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico 0 a.val) (Finset.Ico (a.val + 1) p) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    have h2 := Finset.mem_Ico.mp hx
    have h3 := Finset.mem_Ico.mp hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Below part: substitute `d = a - b`.
  have hbelow : ∑ b ∈ Finset.Ico 0 a.val, F (cycDist p a.val b) =
      ∑ d ∈ Finset.Ico 1 (a.val + 1), F (min d (p - d)) := by
    have hbij : ∀ b ∈ Finset.Ico 0 a.val,
        F (cycDist p a.val b) = F (min (a.val - b) (p - (a.val - b))) := by
      intro b hb
      have hb' := Finset.mem_Ico.mp hb
      rw [cycDist_lt ha (by omega) (by omega), min_comm]
    rw [Finset.sum_congr rfl hbij]
    apply Finset.sum_bij (fun b _ => a.val - b)
    · intro b hb
      have hb' := Finset.mem_Ico.mp hb
      simp only [Finset.mem_Ico]
      omega
    · intro b1 hb1 b2 hb2 hbb
      have h1 := Finset.mem_Ico.mp hb1
      have h2 := Finset.mem_Ico.mp hb2
      omega
    · intro d hd
      have hd' := Finset.mem_Ico.mp hd
      exact ⟨a.val - d, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro b hb
      rfl
  -- Above part: substitute `d = b - a`.
  have habove : ∑ b ∈ Finset.Ico (a.val + 1) p, F (cycDist p a.val b) =
      ∑ d ∈ Finset.Ico 1 (p - a.val), F (min d (p - d)) := by
    have hbij : ∀ b ∈ Finset.Ico (a.val + 1) p,
        F (cycDist p a.val b) = F (min (b - a.val) (p - (b - a.val))) := by
      intro b hb
      have hb' := Finset.mem_Ico.mp hb
      rw [cycDist_gt ha (by omega) (by omega)]
    rw [Finset.sum_congr rfl hbij]
    apply Finset.sum_bij (fun b _ => b - a.val)
    · intro b hb
      have hb' := Finset.mem_Ico.mp hb
      simp only [Finset.mem_Ico]
      omega
    · intro b1 hb1 b2 hb2 hbb
      have h1 := Finset.mem_Ico.mp hb1
      have h2 := Finset.mem_Ico.mp hb2
      omega
    · intro d hd
      have hd' := Finset.mem_Ico.mp hd
      exact ⟨d + a.val, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro b hb
      rfl
  rw [hbelow, habove]
  -- Glue: the below part ℝ equals the reflected above part over Ico (p-a) p.
  have hpart : (∑ d ∈ Finset.Ico (p - a.val) p, F (min d (p - d))) =
      ∑ d ∈ Finset.Ico 1 (a.val + 1), F (min d (p - d)) := by
    have h := sum_reflect_dist p (p - a.val) F (by omega)
    have e2 : p - (p - a.val) = a.val := by omega
    rw [e2] at h
    calc (∑ d ∈ Finset.Ico (p - a.val) p, F (min d (p - d)))
        = ∑ d ∈ Finset.Ico 1 (a.val + 1), F (min (p - d) d) := by
          rw [h]
          apply Finset.sum_congr rfl
          intro d _
          rw [min_comm]
      _ = ∑ d ∈ Finset.Ico 1 (a.val + 1), F (min d (p - d)) := by
          apply Finset.sum_congr rfl
          intro d _
          rw [min_comm]
  have hglue := sum_Ico_split 1 (p - a.val) p (fun d => F (min d (p - d)))
    (by omega) (by omega)
  rw [hpart] at hglue
  linarith [hglue]

/-- Fold the full distance sum `d = 1..p-1` of `F (min d (p-d))` into the
layer form: twice the distances below `t = p/2`, plus the antipode when
`p` is even. -/
theorem fold_dist_sum {p : ℕ} (hp : 4 ≤ p) (F : ℕ → ℤ) :
    (∑ d ∈ Finset.Ico 1 p, F (min d (p - d))) =
      (if p % 2 = 1 then 2 * (∑ d ∈ Finset.Ico 1 (p / 2 + 1), F d)
       else 2 * (∑ d ∈ Finset.Ico 1 (p / 2), F d) + F (p / 2)) := by
  by_cases hodd : p % 2 = 1
  · rw [if_pos hodd]
    have ht : p = 2 * (p / 2) + 1 := by omega
    have hsplit := sum_Ico_split 1 (p / 2 + 1) p (fun d => F (min d (p - d)))
      (by omega) (by omega)
    rw [hsplit]
    have hleft : (∑ d ∈ Finset.Ico 1 (p / 2 + 1), F (min d (p - d))) =
        ∑ d ∈ Finset.Ico 1 (p / 2 + 1), F d := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Finset.mem_Ico.mp hd
      have : min d (p - d) = d := by omega
      rw [this]
    have hright : (∑ d ∈ Finset.Ico (p / 2 + 1) p, F (min d (p - d))) =
        ∑ d ∈ Finset.Ico 1 (p / 2 + 1), F d := by
      have h := sum_reflect_dist p (p / 2 + 1) F (by omega)
      have e1 : p - (p / 2 + 1) + 1 = p / 2 + 1 := by omega
      rw [e1] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Finset.mem_Ico.mp hd
      have : min d (p - d) = d := by omega
      rw [this]
    rw [hleft, hright]
    ring
  · rw [if_neg hodd]
    have heven : p % 2 = 0 := by omega
    have ht : p = 2 * (p / 2) := by omega
    have hsplit := sum_Ico_split 1 (p / 2) p (fun d => F (min d (p - d)))
      (by omega) (by omega)
    rw [hsplit]
    have hleft : (∑ d ∈ Finset.Ico 1 (p / 2), F (min d (p - d))) =
        ∑ d ∈ Finset.Ico 1 (p / 2), F d := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Finset.mem_Ico.mp hd
      have : min d (p - d) = d := by omega
      rw [this]
    have hmid : F (min (p / 2) (p - p / 2)) = F (p / 2) := by
      have : min (p / 2) (p - p / 2) = p / 2 := by omega
      rw [this]
    have hright : (∑ d ∈ Finset.Ico (p / 2) p, F (min d (p - d))) =
        (∑ d ∈ Finset.Ico 1 (p / 2), F d) + F (p / 2) := by
      have hsplit2 := sum_Ico_split (p / 2) (p / 2 + 1) p (fun d => F (min d (p - d)))
        (by omega) (by omega)
      rw [hsplit2]
      have h1 : (∑ d ∈ Finset.Ico (p / 2) (p / 2 + 1), F (min d (p - d))) = F (p / 2) := by
        have e : Finset.Ico (p / 2) (p / 2 + 1) = Finset.Ico (p / 2) (p / 2 + 1) := rfl
        rw [sum_Ico_one, hmid]
      have h2 : (∑ d ∈ Finset.Ico (p / 2 + 1) p, F (min d (p - d))) =
          ∑ d ∈ Finset.Ico 1 (p / 2), F d := by
        have h := sum_reflect_dist p (p / 2 + 1) F (by omega)
        have e1 : p - (p / 2 + 1) + 1 = p / 2 := by omega
        rw [e1] at h
        rw [h]
        apply Finset.sum_congr rfl
        intro d hd
        have hd' := Finset.mem_Ico.mp hd
        have : min d (p - d) = d := by omega
        rw [this]
      rw [h1, h2]
      ring
    rw [hleft, hright]
    ring

/-- The `θ` row-sum identity `(★)`: `∑ k', T k k' = 0` for every `k`
(from the `θ` table). -/
theorem Tfun_row_sum {p : ℕ} (hp : 4 ≤ p) (k : Fin p) :
    ∑ k' : Fin p, Tfun p k k' = 0 := by
  classical
  have hsplit : (∑ k' : Fin p, Tfun p k k') =
      (-thetaC p) + ∑ k' ∈ Finset.univ.filter (· ≠ k), Tfun p k k' := by
    have h2 := Finset.add_sum_erase Finset.univ (fun k' => Tfun p k k')
      (Finset.mem_univ k)
    have hmem : k ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ k
    have h3 : Tfun p k k = -thetaC p := by
      unfold Tfun
      rw [if_pos rfl]
    have herase : Finset.univ.erase k = Finset.univ.filter (· ≠ k) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, trivial⟩
    rw [herase] at h2
    rw [h3] at h2
    linarith [h2]
  rw [hsplit]
  have hterm : ∀ k' ∈ Finset.univ.filter (· ≠ k),
      Tfun p k k' = thetaVal p (cycDist p k.val k'.val) := by
    intro k' hk'
    have hk'' : k' ≠ k := by
      simpa using hk'
    unfold Tfun
    rw [if_neg (fun he => hk'' he.symm)]
  rw [Finset.sum_congr rfl hterm, layer_bridge hp (thetaVal p) k,
    fold_dist_sum hp (thetaVal p), theta_layer_sum hp]
  simp

/-- The `u` incident-sum identity: `∑ k' ≠ k, U k k' = 0`. -/
theorem Ufun_sum {p : ℕ} (hp : 4 ≤ p) (k : Fin p) :
    ∑ k' ∈ Finset.univ.filter (· ≠ k), Ufun p k k' = 0 := by
  classical
  have hterm : ∀ k' ∈ Finset.univ.filter (· ≠ k),
      Ufun p k k' = uVal p (cycDist p k.val k'.val) := fun k' _ => rfl
  rw [Finset.sum_congr rfl hterm, layer_bridge hp (uVal p) k,
    fold_dist_sum hp (uVal p), u_layer_sum hp]

/-- `thetaC p ∈ {±1, ±2}` (stronger than `abs_thetaC_le`). -/
theorem thetaC_mem (p : ℕ) :
    thetaC p = 1 ∨ thetaC p = -1 ∨ thetaC p = 2 ∨ thetaC p = -2 := by
  unfold thetaC
  split_ifs <;> simp

/-- Cyclic distance of two distinct residues in `Fin p` lies in
`1 … ⌊p/2⌋`. -/
theorem cycDist_mem {p a b : ℕ} (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    1 ≤ cycDist p a b ∧ cycDist p a b ≤ p / 2 := by
  unfold cycDist
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hp0 : 0 < p := by omega
  by_cases hlt : a < b
  · have e1 : (b + p - a) % p = b - a := by
      have hlt' : b - a < p := by omega
      have heq : b + p - a = (b - a) + p := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
    have e2 : (a + p - b) % p = p - (b - a) := by
      have heq : a + p - b = p - (b - a) := by omega
      have hlt' : p - (b - a) < p := by omega
      rw [heq, Nat.mod_eq_of_lt hlt']
    rw [e1, e2]
    constructor <;> omega
  · have hgt : b < a := by omega
    have e1 : (b + p - a) % p = p - (a - b) := by
      have heq : b + p - a = p - (a - b) := by omega
      have hlt' : p - (a - b) < p := by omega
      rw [heq, Nat.mod_eq_of_lt hlt']
    have e2 : (a + p - b) % p = a - b := by
      have hlt' : a - b < p := by omega
      have heq : a + p - b = (a - b) + p := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
    rw [e1, e2]
    constructor <;> omega

/-- On a strong edge the `p ≥ 4` construction takes values in `{±1, ±2}`. -/
theorem strongBigG_mem {n m p : ℕ} (hp : 4 ≤ p) (hm : 3 ≤ m)
    {v w : Fin n × Fin m × Fin p} (h : (strongProd n m p).Adj v w) :
    strongBigG v w = 1 ∨ strongBigG v w = -1 ∨
      strongBigG v w = 2 ∨ strongBigG v w = -2 := by
  rw [strongProd_adj] at h
  unfold strongBigG
  by_cases hpure : (canon v w).1.val = (if lexLe v w then w else v).1.val ∧
      (canon v w).2.1.val = (if lexLe v w then w else v).2.1.val
  · rw [if_pos hpure]
    have hkne : (canon v w).2.2 ≠ (if lexLe v w then w else v).2.2 := by
      intro hkeq
      have hcanon : canon v w = (if lexLe v w then w else v) := by
        apply Prod.ext
        · exact Fin.eq_of_val_eq hpure.1
        · apply Prod.ext
          · exact Fin.eq_of_val_eq hpure.2
          · exact hkeq
      by_cases hlex : lexLe v w
      · rw [if_pos hlex] at hcanon
        rw [canon, if_pos hlex] at hcanon
        exact h.1 hcanon
      · rw [if_neg hlex] at hcanon
        rw [canon, if_neg hlex] at hcanon
        exact h.1 hcanon.symm
    have hdist := cycDist_mem (canon v w).2.2.isLt
      (if lexLe v w then w else v).2.2.isLt
      (fun he => hkne (Fin.eq_of_val_eq he))
    unfold Ufun
    exact uVal_mem hp hdist.1 hdist.2
  · rw [if_neg hpure]
    have hY : Yfun m (canon v w).2.1.val
        (if lexLe v w then w else v).2.1.val = 1 ∨
        Yfun m (canon v w).2.1.val (if lexLe v w then w else v).2.1.val = -1 := by
      unfold Yfun
      split_ifs <;> simp
    have hT : Tfun p (canon v w).2.2 (if lexLe v w then w else v).2.2 = 1 ∨
        Tfun p (canon v w).2.2 (if lexLe v w then w else v).2.2 = -1 ∨
        Tfun p (canon v w).2.2 (if lexLe v w then w else v).2.2 = 2 ∨
        Tfun p (canon v w).2.2 (if lexLe v w then w else v).2.2 = -2 := by
      unfold Tfun
      by_cases hkeq : (canon v w).2.2 = (if lexLe v w then w else v).2.2
      · rw [if_pos hkeq]
        rcases thetaC_mem p with h1 | h1 | h1 | h1 <;> rw [h1] <;> norm_num
      · rw [if_neg hkeq]
        have hdist := cycDist_mem (canon v w).2.2.isLt
          (if lexLe v w then w else v).2.2.isLt
          (fun he => hkeq (Fin.eq_of_val_eq he))
        exact thetaVal_mem hp hdist.1 hdist.2
    rcases hY with hY | hY <;> rcases hT with hT | hT | hT | hT <;>
      rw [hY, hT] <;> norm_num

/-- `lexLe` decided by first-coordinate comparison (local copy; the
`ZSF_StrongSmall` versions are downstream of this file). -/
theorem lexLe_of_fst_ltB {n m p : ℕ} {v w : Fin n × Fin m × Fin p}
    (h : v.1.val < w.1.val) : lexLe v w :=
  Or.inl h

theorem not_lexLe_of_fst_gtB {n m p : ℕ} {v w : Fin n × Fin m × Fin p}
    (h : w.1.val < v.1.val) : ¬lexLe v w := by
  unfold lexLe
  omega

theorem lexLe_of_fst_eq_snd_ltB {n m p : ℕ} {v w : Fin n × Fin m × Fin p}
    (h1 : v.1.val = w.1.val) (h2 : v.2.1.val < w.2.1.val) : lexLe v w := by
  unfold lexLe
  exact Or.inr ⟨h1, Or.inl h2⟩

theorem not_lexLe_of_fst_eq_snd_gtB {n m p : ℕ} {v w : Fin n × Fin m × Fin p}
    (h1 : v.1.val = w.1.val) (h2 : w.2.1.val < v.2.1.val) : ¬lexLe v w := by
  unfold lexLe
  omega

/-- Block-wise vertex sum for the `p ≥ 4` construction: fixing `(i', j')`
different from `(i, j)`, the canonical direction is constant over the block,
the pure-`K` guard is false throughout, and the values factor as
`Y · T k k'`; the sum then vanishes by `(★)` (`Tfun_row_sum`). -/
theorem strongBig_block_sum {n m p : ℕ} (hp : 4 ≤ p) (hm : 3 ≤ m)
    (v : Fin n × Fin m × Fin p) (i' : Fin n) (j' : Fin m)
    (hblock : ¬(i' = v.1 ∧ j' = v.2.1)) :
    ∑ k' : Fin p, strongBigFlow s(v, (i', j', k')) = 0 := by
  classical
  -- Step 1: value formula per `k'`, by trichotomy on `(i', j')` vs `(i, j)`.
  have hval : ∀ k' : Fin p, strongBigFlow s(v, (i', j', k')) =
      (if i'.val < v.1.val ∨ (i'.val = v.1.val ∧ j'.val < v.2.1.val)
       then Yfun m j'.val v.2.1.val else Yfun m v.2.1.val j'.val) *
        Tfun p v.2.2 k' := by
    intro k'
    rw [strongBigFlow_mk]
    by_cases hi'lt : i'.val < v.1.val
    · -- w-first: canonical endpoint is `(i', j', k')`.
      have hlex : ¬lexLe v (i', j', k') :=
        not_lexLe_of_fst_gtB hi'lt
      unfold strongBigG canon
      simp only []
      rw [if_neg hlex, if_neg hlex]
      simp only [Prod.fst, Prod.snd]
      have hguard : ¬(i'.val = v.1.val ∧ j'.val = v.2.1.val) := by
        omega
      rw [if_neg hguard]
      rw [Tfun_symm, if_pos (Or.inl hi'lt)]
    · by_cases hiv : i'.val < v.1.val ∨ i'.val = v.1.val
      · -- i' = i: direction decided by `(j', k')` vs `(j, k)`.
        have hieq : i'.val = v.1.val := by omega
        have hjeq_or : (i' = v.1 ∧ j' = v.2.1) ∨ (j'.val < v.2.1.val ∨
            v.2.1.val < j'.val ∨ j'.val = v.2.1.val) := by
          by_cases hj' : j' = v.2.1
          · exact Or.inl ⟨Fin.eq_of_val_eq hieq, hj'⟩
          · right
            have hneq : j'.val ≠ v.2.1.val :=
              fun he => hj' (Fin.eq_of_val_eq he)
            omega
        rcases hjeq_or with hbad | hcases
        · exact absurd hbad hblock
        · rcases hcases with hjlt | hjgt | hjeq
          · -- j' < j: w-first.
            have hlex : ¬lexLe v (i', j', k') :=
              not_lexLe_of_fst_eq_snd_gtB hieq.symm hjlt
            unfold strongBigG canon
            simp only []
            rw [if_neg hlex, if_neg hlex]
            simp only [Prod.fst, Prod.snd]
            have hguard : ¬(i'.val = v.1.val ∧ j'.val = v.2.1.val) := by
              omega
            rw [if_neg hguard]
            rw [Tfun_symm, if_pos (Or.inr ⟨hieq, hjlt⟩)]
          · -- j < j': v-first.
            have hlex : lexLe v (i', j', k') :=
              lexLe_of_fst_eq_snd_ltB hieq.symm hjgt
            unfold strongBigG canon
            rw [if_pos hlex, if_pos hlex]
            simp only [Prod.fst, Prod.snd]
            have hguard : ¬(v.1.val = (i', j', k').1.val ∧
                v.2.1.val = (i', j', k').2.1.val) := by
              simp only [Prod.fst, Prod.snd]
              omega
            rw [if_neg hguard,
              if_neg (by omega : ¬ (i'.val < v.1.val ∨
                (i'.val = v.1.val ∧ j'.val < v.2.1.val)))]

          · -- j' = j, i' = i: excluded by hblock unless k' decides... actually hblock
            -- rules out (i'=i ∧ j'=j) as Fin equalities; hieq/hjeq force them.
            exfalso
            apply hblock
            exact ⟨Fin.eq_of_val_eq hieq, Fin.eq_of_val_eq hjeq⟩
      · -- i < i': v-first.
        have hilt : v.1.val < i'.val := by omega
        have hlex : lexLe v (i', j', k') :=
          lexLe_of_fst_ltB hilt
        unfold strongBigG canon
        rw [if_pos hlex, if_pos hlex]
        simp only [Prod.fst, Prod.snd]
        have hguard : ¬(v.1.val = (i', j', k').1.val ∧
            v.2.1.val = (i', j', k').2.1.val) := by
          simp only [Prod.fst, Prod.snd]
          omega
        rw [if_neg hguard,
          if_neg (by omega : ¬ (i'.val < v.1.val ∨
            (i'.val = v.1.val ∧ j'.val < v.2.1.val)))]

  -- Step 2: factor the constant `Y` out and apply `(★)`.
  rw [Finset.sum_congr rfl (fun k' _ => hval k')]
  rw [← Finset.mul_sum, Tfun_row_sum hp v.2.2]
  simp

theorem lexLe_of_all_eq_third_leB {n m p : ℕ} {v w : Fin n × Fin m × Fin p}
    (h1 : v.1.val = w.1.val) (h2 : v.2.1.val = w.2.1.val)
    (h3 : v.2.2.val ≤ w.2.2.val) : lexLe v w := by
  unfold lexLe
  exact Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩

theorem not_lexLe_of_third_gtB {n m p : ℕ} {v w : Fin n × Fin m × Fin p}
    (h1 : v.1.val = w.1.val) (h2 : v.2.1.val = w.2.1.val)
    (h3 : w.2.2.val < v.2.2.val) : ¬lexLe v w := by
  unfold lexLe
  omega

/-- Pure-`K` block value: on `(v.1, v.2.1, k')` with `k' ≠ k` the guard holds
and the value is `Ufun p v.2.2 k'` (in either canonical direction, by
`Ufun_symm`). -/
theorem strongBigG_pureK {n m p : ℕ} (v : Fin n × Fin m × Fin p) (k' : Fin p)
    (hkk : k' ≠ v.2.2) :
    strongBigG v (v.1, v.2.1, k') = Ufun p v.2.2 k' := by
  by_cases hle : v.2.2.val ≤ k'.val
  · have hlex : lexLe v (v.1, v.2.1, k') :=
      lexLe_of_all_eq_third_leB rfl rfl hle
    unfold strongBigG canon
    simp only []
    rw [if_pos hlex, if_pos hlex]
    simp only [Prod.fst, Prod.snd]
    rw [if_pos (And.intro trivial trivial)]
  · have hgt : k'.val < v.2.2.val := by omega
    have hlex : ¬lexLe v (v.1, v.2.1, k') :=
      not_lexLe_of_third_gtB rfl rfl hgt
    unfold strongBigG canon
    simp only []
    rw [if_neg hlex, if_neg hlex]
    simp only [Prod.fst, Prod.snd]
    rw [if_pos (And.intro trivial trivial), Ufun_symm]

/-- The `p ≥ 4` construction is a zero-sum 3-flow:
values in `{±1, ±2}` by `strongBigG_mem`; vertex sums by splitting the
closed neighbourhood product over `(i', j')` blocks — the pure-`K` block
vanishes by `Ufun_sum`, every other block by `strongBig_block_sum`. -/
theorem strongBig_isFlow {n m p : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 4 ≤ p) :
    IsZeroSumFlow (strongProd n m p) 3 strongBigFlow := by
  classical
  constructor
  · intro a b hab
    rw [strongBigFlow_mk]
    have hmem := strongBigG_mem hp hm hab
    rcases hmem with h | h | h | h <;> rw [h] <;> norm_num
  · intro v
    -- Closed neighbourhoods as inserts, as in `small3_vertex_sum`.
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
    have heqK : Finset.univ.filter (AdjOrEq (completeG p) v.2.2) =
        (Finset.univ : Finset (Fin p)) := by
      apply Finset.eq_univ_of_forall
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x = v.2.2
      · exact Or.inl hx.symm
      · right
        rw [completeG_adj]
        exact fun he => hx he.symm
    have hmem : v ∈ (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
        ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
          (Finset.univ.filter (AdjOrEq (completeG p) v.2.2))) := by
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    have hsplit := Finset.sum_sdiff (s₁ := ({v} :
        Finset (Fin n × Fin m × Fin p)))
      (s₂ := (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
        ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
          (Finset.univ.filter (AdjOrEq (completeG p) v.2.2))))
      (f := fun u => strongBigFlow s(v, u))
      (Finset.singleton_subset_iff.mpr hmem)
    rw [strong_ne_filter]
    rw [Finset.sum_singleton] at hsplit
    have hgoal : (∑ u ∈ (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
          ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
            (Finset.univ.filter (AdjOrEq (completeG p) v.2.2))) \ {v},
        strongBigFlow s(v, u)) =
        (∑ u ∈ (Finset.univ.filter (AdjOrEq (pathG n) v.1)) ×ˢ
          ((Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
            (Finset.univ.filter (AdjOrEq (completeG p) v.2.2))),
          strongBigFlow s(v, u)) - strongBigFlow s(v, v) := by
      linarith [hsplit]
    rw [hgoal, Finset.sum_product]
    have hinner : ∀ i' : Fin n, (∑ y ∈ (Finset.univ.filter (AdjOrEq (cycleG m) v.2.1)) ×ˢ
          (Finset.univ.filter (AdjOrEq (completeG p) v.2.2)), strongBigFlow s(v, (i', y))) =
        ∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1),
          ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG p) v.2.2),
            strongBigFlow s(v, (i', j', k')) := by
      intro i'
      rw [Finset.sum_product]
    rw [Finset.sum_congr rfl (fun i' _ => hinner i')]
    rw [heqP, Finset.sum_insert hnotP]
    -- The `i' = v.1` block: split `j'` closed into `j` itself (pure-`K`,
    -- via `Ufun_sum`) plus cycle neighbours (via `strongBig_block_sum`).
    have hpure : (∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG p) v.2.2),
          strongBigFlow s(v, (v.1, v.2.1, k'))) =
        (∑ k' ∈ Finset.univ.filter ((completeG p).Adj v.2.2),
          strongBigFlow s(v, (v.1, v.2.1, k'))) + strongBigFlow s(v, v) := by
      have hfilter : Finset.univ.filter ((completeG p).Adj v.2.2) =
          Finset.univ.filter (· ≠ v.2.2) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, completeG_adj]
        constructor
        · intro h; exact Ne.symm h
        · intro h; exact Ne.symm h
      rw [heqK, hfilter]
      have h2 := Finset.add_sum_erase Finset.univ
        (fun k' => strongBigFlow s(v, (v.1, v.2.1, k'))) (Finset.mem_univ v.2.2)
      have herase : Finset.univ.erase v.2.2 = Finset.univ.filter (· ≠ v.2.2) := by
        ext x
        simp [Finset.mem_erase]
      rw [herase] at h2
      have hdiag : strongBigFlow s(v, (v.1, v.2.1, v.2.2)) =
          strongBigFlow s(v, v) := rfl
      rw [hdiag] at h2
      linarith [h2]
    have hpure0 : (∑ k' ∈ Finset.univ.filter ((completeG p).Adj v.2.2),
          strongBigFlow s(v, (v.1, v.2.1, k'))) = 0 := by
      have h3 : ∀ k' ∈ Finset.univ.filter ((completeG p).Adj v.2.2),
          strongBigFlow s(v, (v.1, v.2.1, k')) = Ufun p v.2.2 k' := by
        intro k' hk'
        have hne : k' ≠ v.2.2 := by
          have hmem2 : (completeG p).Adj v.2.2 k' := by simpa using hk'
          rw [completeG_adj] at hmem2
          exact Ne.symm hmem2
        rw [strongBigFlow_mk]
        exact strongBigG_pureK v k' hne
      rw [Finset.sum_congr rfl h3]
      have h4 : Finset.univ.filter ((completeG p).Adj v.2.2) =
          Finset.univ.filter (· ≠ v.2.2) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, completeG_adj]
        constructor
        · intro h; exact Ne.symm h
        · intro h; exact Ne.symm h
      rw [h4]
      exact Ufun_sum hp v.2.2
    have hblock_self : (∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1),
          ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG p) v.2.2),
            strongBigFlow s(v, (v.1, j', k'))) =
        (∑ k' ∈ Finset.univ.filter ((completeG p).Adj v.2.2),
          strongBigFlow s(v, (v.1, v.2.1, k'))) +
        (∑ j' ∈ Finset.univ.filter ((cycleG m).Adj v.2.1), ∑ k' : Fin p,
          strongBigFlow s(v, (v.1, j', k'))) + strongBigFlow s(v, v) := by
      rw [heqC, Finset.sum_insert hnotC, hpure]
      have hcc : (∑ j' ∈ Finset.univ.filter ((cycleG m).Adj v.2.1),
            ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG p) v.2.2),
              strongBigFlow s(v, (v.1, j', k'))) =
          (∑ j' ∈ Finset.univ.filter ((cycleG m).Adj v.2.1), ∑ k' : Fin p,
            strongBigFlow s(v, (v.1, j', k'))) := by
        apply Finset.sum_congr rfl
        intro j' _
        rw [heqK]
      rw [hcc]
      ring
    have hblock_cross : ∀ i' ∈ Finset.univ.filter ((pathG n).Adj v.1),
        (∑ j' ∈ Finset.univ.filter (AdjOrEq (cycleG m) v.2.1),
          ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG p) v.2.2),
            strongBigFlow s(v, (i', j', k'))) = 0 := by
      intro i' hi'
      have hi'' : (pathG n).Adj v.1 i' := by simpa using hi'
      rw [heqC, Finset.sum_insert hnotC]
      have hz1 : (∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG p) v.2.2),
            strongBigFlow s(v, (i', v.2.1, k'))) = 0 := by
        rw [heqK]
        apply strongBig_block_sum hp hm v i' v.2.1
        intro hbad
        have hival : i'.val ≠ v.1.val := by
          rw [pathG_adj] at hi''
          rcases hi''.2 with h | h <;> omega
        exact hival (congrArg Fin.val hbad.1)
      have hz2 : (∑ j' ∈ Finset.univ.filter ((cycleG m).Adj v.2.1),
            ∑ k' ∈ Finset.univ.filter (AdjOrEq (completeG p) v.2.2),
              strongBigFlow s(v, (i', j', k'))) = 0 := by
        apply Finset.sum_eq_zero
        intro j' hj'
        have hj'' : (cycleG m).Adj v.2.1 j' := by simpa using hj'
        rw [heqK]
        apply strongBig_block_sum hp hm v i' j'
        intro hbad
        have hjeq : j' = v.2.1 := hbad.2
        rw [hjeq, cycleG_adj] at hj''
        exact hj''.1 rfl
      rw [hz1, hz2, add_zero]
    rw [hblock_self, hpure0, Finset.sum_congr rfl (fun i' hi' => hblock_cross i' hi'),
      Finset.sum_eq_zero (fun j' hj' => by
        have hj'' : (cycleG m).Adj v.2.1 j' := by simpa using hj'
        apply strongBig_block_sum hp hm v v.1 j'
        intro hbad
        have hjeq : j' = v.2.1 := hbad.2
        rw [hjeq, cycleG_adj] at hj''
        exact hj''.1 rfl)]
    simp

end ZSFlow
