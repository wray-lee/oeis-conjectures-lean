import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Type-B stack-sorting: definitions

We follow Defant, *Stack-sorting for Coxeter groups*, arXiv:2104.03215, Section 7.

The hyperoctahedral group `B_n` is the subgroup of `S_{2n}` commuting with the half-turn
`rev i = 2n - 1 - i` (`α(w) = w₀ w w₀` in the paper).  We encode an element of `B_n` by its
signed left half `f : Fin n → ℤ`, where `f i = sig (w i)` takes the values `±1, …, ±n` with
distinct absolute values; the full word is `f_1 … f_n (-f_n) … (-f_1)`.

The map `s_B` is defined from the permutree postorder rule of the paper (Section 6.2 and
equation (4)): for positions `i < j` of the full word, the pair is comparable when the monotone
path between the two values crosses no red wall, i.e. when `v j < v i` and
`max{v j} ∪ {v k : i < k < j, k right} < min{v i} ∪ {v k : i < k < j, k left}`.
Comparable pairs are reversed in `s_B(w)` and all other pairs keep their relative order.
-/

namespace StackB

open Finset

/-- The half-turn `i ↦ 2n - 1 - i` on `Fin (2 * n)`. -/
def rev (n : ℕ) (i : Fin (2 * n)) : Fin (2 * n) := ⟨2 * n - 1 - i.val, by omega⟩

@[simp] lemma rev_val (n : ℕ) (i : Fin (2 * n)) : (rev n i).val = 2 * n - 1 - i.val := rfl

lemma rev_rev (n : ℕ) (i : Fin (2 * n)) : rev n (rev n i) = i := by
  ext; simp [rev]; omega

lemma rev_lt (n : ℕ) (i : Fin (2 * n)) : (rev n i).val < n ↔ ¬ i.val < n := by
  simp only [rev_val]; omega

lemma rev_involutive (n : ℕ) : Function.Involutive (rev n) := rev_rev n

lemma rev_injective (n : ℕ) : Function.Injective (rev n) := (rev_involutive n).injective

/-- Elements of `B_n`: permutations of `Fin (2 * n)` commuting with the half-turn. -/
def IsB (n : ℕ) (w : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ i, w (rev n i) = rev n (w i)

/-- Signed value of an entry of `Fin (2 * n)`: `0..n-1 ↦ -n..-1`, `n..2n-1 ↦ 1..n`. -/
def sig (n : ℕ) (x : Fin (2 * n)) : ℤ :=
  if x.val < n then (x.val : ℤ) - n else (x.val : ℤ) - n + 1

lemma sig_neg (n : ℕ) (x : Fin (2 * n)) : sig n (rev n x) = - sig n x := by
  unfold sig
  by_cases h : x.val < n
  · have h' : ¬ (rev n x).val < n := by rw [rev_lt]; omega
    simp [h, h', rev_val]; omega
  · have h' : (rev n x).val < n := by rw [rev_lt]; omega
    simp [h, h', rev_val]; omega

lemma sig_inj (n : ℕ) {x y : Fin (2 * n)} (h : sig n x = sig n y) : x = y := by
  unfold sig at h
  have hx := x.isLt
  have hy := y.isLt
  apply Fin.ext
  by_cases hx' : x.val < n <;> by_cases hy' : y.val < n <;>
    simp only [hx', hy', ite_true, ite_false] at h <;> omega

lemma sig_pos (n : ℕ) (x : Fin (2 * n)) : 0 < sig n x ↔ n ≤ x.val := by
  unfold sig
  by_cases h : x.val < n <;> simp [h] <;> omega

lemma sig_abs_le (n : ℕ) (x : Fin (2 * n)) : |sig n x| ≤ n := by
  unfold sig
  have hx := x.isLt
  by_cases h : x.val < n
  · rw [if_pos h, abs_of_nonpos (by omega)]
    omega
  · rw [if_neg h, abs_of_pos (by omega)]
    omega

lemma sig_ne_zero (n : ℕ) (x : Fin (2 * n)) : sig n x ≠ 0 := by
  unfold sig
  by_cases h : x.val < n <;> simp [h] <;> omega

lemma sig_abs_pos (n : ℕ) (x : Fin (2 * n)) : 1 ≤ |sig n x| := by
  have h := sig_ne_zero n x
  rcases lt_or_gt_of_ne (by omega : sig n x ≠ 0) with h' | h'
  · rw [abs_of_neg h']; omega
  · rw [abs_of_pos h']; omega

/-- Full word of a signed left half `f`: `f_1 … f_n (-f_n) … (-f_1)`. -/
def fullVal (n : ℕ) (f : Fin n → ℤ) (z : Fin (2 * n)) : ℤ :=
  if h : z.val < n then f ⟨z.val, h⟩ else - f ⟨2 * n - 1 - z.val, by omega⟩

lemma fullVal_rev (n : ℕ) (f : Fin n → ℤ) (z : Fin (2 * n)) :
    fullVal n f (rev n z) = - fullVal n f z := by
  by_cases h : z.val < n
  · have h' : ¬ (rev n z).val < n := by rw [rev_lt]; omega
    have hz : (rev n z).val = 2 * n - 1 - z.val := rfl
    rw [fullVal, dif_neg h', fullVal, dif_pos h]
    congr 1
    congr 1
    apply Fin.ext; simp only [hz]; omega
  · have h' : (rev n z).val < n := by rw [rev_lt]; omega
    have hz : (rev n z).val = 2 * n - 1 - z.val := rfl
    rw [fullVal, dif_pos h', fullVal, dif_neg h, neg_neg]
    congr 1

/-- Largest value at `j` or at a right-half position strictly between `i` and `j`. -/
def hiMax (n : ℕ) (v : Fin (2 * n) → ℤ) (i j : Fin (2 * n)) : ℤ :=
  ((insert j (univ.filter (fun k : Fin (2 * n) => i < k ∧ k < j ∧ n ≤ k.val))).image v).max'
    (by simp)

/-- Smallest value at `i` or at a left-half position strictly between `i` and `j`. -/
def loMin (n : ℕ) (v : Fin (2 * n) → ℤ) (i j : Fin (2 * n)) : ℤ :=
  ((insert i (univ.filter (fun k : Fin (2 * n) => i < k ∧ k < j ∧ k.val < n))).image v).min'
    (by simp)

lemma le_hiMax (n : ℕ) (v : Fin (2 * n) → ℤ) (i j k : Fin (2 * n))
    (hk : k = j ∨ (i < k ∧ k < j ∧ n ≤ k.val)) : v k ≤ hiMax n v i j := by
  unfold hiMax
  apply le_max'
  apply mem_image.mpr
  refine ⟨k, mem_insert.mpr ?_, rfl⟩
  rcases hk with rfl | hk
  · exact Or.inl rfl
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hk⟩)

lemma hiMax_le (n : ℕ) (v : Fin (2 * n) → ℤ) (i j : Fin (2 * n)) {b : ℤ}
    (hj : v j ≤ b) (hk : ∀ k, i < k → k < j → n ≤ k.val → v k ≤ b) : hiMax n v i j ≤ b := by
  unfold hiMax
  apply max'_le
  intro x hx
  rw [mem_image] at hx
  rcases hx with ⟨k, hk', rfl⟩
  rw [mem_insert] at hk'
  rcases hk' with rfl | hk'
  · exact hj
  · rw [mem_filter] at hk'
    exact hk k hk'.2.1 hk'.2.2.1 hk'.2.2.2

lemma loMin_le (n : ℕ) (v : Fin (2 * n) → ℤ) (i j k : Fin (2 * n))
    (hk : k = i ∨ (i < k ∧ k < j ∧ k.val < n)) : loMin n v i j ≤ v k := by
  unfold loMin
  apply min'_le
  apply mem_image.mpr
  refine ⟨k, mem_insert.mpr ?_, rfl⟩
  rcases hk with rfl | hk
  · exact Or.inl rfl
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hk⟩)

lemma le_loMin (n : ℕ) (v : Fin (2 * n) → ℤ) (i j : Fin (2 * n)) {b : ℤ}
    (hi : b ≤ v i) (hk : ∀ k, i < k → k < j → k.val < n → b ≤ v k) : b ≤ loMin n v i j := by
  unfold loMin
  apply le_min'
  intro x hx
  rw [mem_image] at hx
  rcases hx with ⟨k, hk', rfl⟩
  rw [mem_insert] at hk'
  rcases hk' with rfl | hk'
  · exact hi
  · rw [mem_filter] at hk'
    exact hk k hk'.2.1 hk'.2.2.1 hk'.2.2.2

/-- Comparability of the positions `i < j` in the permutree poset of the full word `v`. -/
def comp (n : ℕ) (v : Fin (2 * n) → ℤ) (i j : Fin (2 * n)) : Prop :=
  v j < v i ∧ hiMax n v i j < loMin n v i j

instance (n : ℕ) (v : Fin (2 * n) → ℤ) : DecidableRel (comp n v) := fun i j =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- `i` precedes `j` in the postorder reading of the full word `v`. -/
def before (n : ℕ) (v : Fin (2 * n) → ℤ) (i j : Fin (2 * n)) : Prop :=
  if i.val < j.val then ¬ comp n v i j else comp n v j i

instance (n : ℕ) (v : Fin (2 * n) → ℤ) : DecidableRel (before n v) := fun i j =>
  if h : i.val < j.val then
    decidable_of_iff (¬ comp n v i j) (by simp [before, h])
  else
    decidable_of_iff (comp n v j i) (by simp [before, h])

/-- Rank of `i` in the postorder reading: the number of positions preceding `i`. -/
def rank (n : ℕ) (v : Fin (2 * n) → ℤ) (i : Fin (2 * n)) : ℕ :=
  (univ.filter (fun j : Fin (2 * n) => before n v j i)).card

/-- The value of the postorder reading of `v` at position `k`: the value at the unique
    position of rank `k` (defaulting to `k` itself if no such position exists). -/
def sBVal (n : ℕ) (v : Fin (2 * n) → ℤ) (k : Fin (2 * n)) : ℤ :=
  v (((List.finRange (2 * n)).filter (fun p : Fin (2 * n) => rank n v p == k.val)).headD k)

/-- The signed left half of `s_B` applied to the signed left half `f`. -/
def sBf (n : ℕ) (f : Fin n → ℤ) (i : Fin n) : ℤ :=
  sBVal n (fullVal n f) ⟨i.val, by omega⟩

end StackB
