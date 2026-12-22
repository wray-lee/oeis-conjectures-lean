import Proofs.LehmerHomomesy_Obstruction4

/-!
Orbit sums of all 24 classical patterns of length four on `S_8`, computed at once.

`orb l s k` is a single natural number whose base-`2 ^ 22` digits are the sums of the 24
counts over `k` consecutive steps of the Lehmer rotation orbit with code list `l`.
-/

namespace LehmerLin4

open LehmerHomomesy Finset

def s3 (x a b c : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: t => Nat.pow 2 (22 * (x + 6 * ((a + 7 - d) / 8) + 2 * ((b + 7 - d) / 8) +
      (c + 7 - d) / 8)) + s3 x a b c t

def s2 (x a b : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: t => s3 (x + 6 * ((a + 7 - c) / 8) + 2 * ((b + 7 - c) / 8)) a b c t + s2 x a b t

def s1 (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: t => s2 (6 * ((a + 7 - b) / 8)) a b t + s1 a t

/-- Sum of `2 ^ (22 q)` over all increasing position quadruples, `q` the pattern index. -/
def s0 : List ℕ → ℕ
  | [] => 0
  | a :: t => s1 a t + s0 t

/-- The code list `k` rotation steps later. -/
def rk (k : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, m => (d + k) % m :: rk k ds (m - 1)

def orb (l : List ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => s0 (WitnessData.decode 8 (rk (s + k) l 8)) + orb l s k

theorem orb_add (l : List ℕ) (s a b : ℕ) : orb l s (a + b) = orb l (s + a) b + orb l s a := by
  induction b with
  | zero => simp [orb]
  | succ b ih => rw [← Nat.add_assoc, orb, orb, ih]; ring_nf

theorem orb_eq_sum (l : List ℕ) (k : ℕ) :
    orb l 0 k = ∑ j ∈ range k, s0 (WitnessData.decode 8 (rk j l 8)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, orb, ih, Nat.zero_add, Nat.add_comm]

/-! ### The packed count as a sum over positions -/

/-- Pattern index from the comparisons used in `s0`. -/
def ix (a b c d : ℕ) : ℕ :=
  6 * ((a + 7 - b) / 8) + 6 * ((a + 7 - c) / 8) + 2 * ((b + 7 - c) / 8) +
    6 * ((a + 7 - d) / 8) + 2 * ((b + 7 - d) / 8) + (c + 7 - d) / 8

theorem s3_ofFn (x a b c : ℕ) : ∀ {n : ℕ} (f : Fin n → ℕ),
    s3 x a b c (List.ofFn f) = ∑ d, 2 ^ (22 * (x + 6 * ((a + 7 - f d) / 8) +
      2 * ((b + 7 - f d) / 8) + (c + 7 - f d) / 8))
  | 0, f => by simp [s3]
  | n + 1, f => by
    rw [List.ofFn_succ, s3, s3_ofFn x a b c, Fin.sum_univ_succ]
    rfl

theorem s2_ofFn (x a b : ℕ) : ∀ {n : ℕ} (f : Fin n → ℕ),
    s2 x a b (List.ofFn f) = ∑ c, ∑ d, if c < d then
      2 ^ (22 * (x + 6 * ((a + 7 - f c) / 8) + 2 * ((b + 7 - f c) / 8) +
        6 * ((a + 7 - f d) / 8) + 2 * ((b + 7 - f d) / 8) + (f c + 7 - f d) / 8)) else 0
  | 0, f => by simp [s2]
  | n + 1, f => by
    rw [List.ofFn_succ, s2, s3_ofFn, s2_ofFn x a b]
    simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, if_true, lt_irrefl, if_false,
      Fin.not_lt_zero, zero_add]

theorem s1_ofFn (a : ℕ) : ∀ {n : ℕ} (f : Fin n → ℕ),
    s1 a (List.ofFn f) = ∑ b, ∑ c, ∑ d, if b < c ∧ c < d then
      2 ^ (22 * ix a (f b) (f c) (f d)) else 0
  | 0, f => by simp [s1]
  | n + 1, f => by
    rw [List.ofFn_succ, s1, s2_ofFn, s1_ofFn a]
    simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, true_and, lt_irrefl,
      false_and, if_false, Fin.not_lt_zero, and_false, sum_const_zero, zero_add]
    rfl

theorem s0_ofFn : ∀ {n : ℕ} (f : Fin n → ℕ),
    s0 (List.ofFn f) = ∑ a, ∑ b, ∑ c, ∑ d, if a < b ∧ b < c ∧ c < d then
      2 ^ (22 * ix (f a) (f b) (f c) (f d)) else 0
  | 0, f => by simp [s0]
  | n + 1, f => by
    rw [List.ofFn_succ, s0, s1_ofFn, s0_ofFn]
    simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, true_and, lt_irrefl,
      false_and, if_false, Fin.not_lt_zero, and_false, sum_const_zero, zero_add]

theorem ix_eq : ∀ a b c d : Fin 8, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ix a.1 b.1 c.1 d.1 = WitnessData.patIdx4 a.1 b.1 c.1 d.1 ∧
      ix a.1 b.1 c.1 d.1 < 24 := by
  decide +kernel

theorem s0_permList (σ : Equiv.Perm (Fin 8)) :
    s0 (permList σ) = ∑ q : Fin 24, (2 ^ 22) ^ q.1 * occClassical (pat4 q) σ := by
  have h : (s0 (permList σ) : ℤ) =
      ∑ q : Fin 24, (2 ^ 22 : ℤ) ^ q.1 * (occClassical (pat4 q) σ : ℤ) := by
    unfold permList
    rw [s0_ofFn]
    simp only [occClassical4_sum, quadSum, mul_sum]
    push_cast
    rw [sum_comm (s := (univ : Finset (Fin 24)))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm (s := (univ : Finset (Fin 24)))]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm (s := (univ : Finset (Fin 24)))]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm (s := (univ : Finset (Fin 24)))]
    refine sum_congr rfl fun d _ => ?_
    by_cases hc : a < b ∧ b < c ∧ c < d
    · obtain ⟨h1, h2, h3⟩ := hc
      have hne : ∀ {u v : Fin 8}, u < v → σ u ≠ σ v := fun h e => (ne_of_lt h) (σ.injective e)
      obtain ⟨e, hlt⟩ := ix_eq (σ a) (σ b) (σ c) (σ d) (hne h1) (hne (h1.trans h2))
        (hne (h1.trans (h2.trans h3))) (hne h2) (hne (h2.trans h3)) (hne h3)
      rw [if_pos ⟨h1, h2, h3⟩, Finset.sum_eq_single (⟨_, hlt⟩ : Fin 24)]
      · rw [if_pos ⟨h1, h2, h3, e.symm⟩, mul_one, pow_mul]; rfl
      · intro q _ hq
        rw [if_neg, mul_zero]
        rintro ⟨_, _, _, h⟩
        exact hq (Fin.ext (h.symm.trans e.symm))
      · exact fun h => absurd (mem_univ _) h
    · rw [if_neg hc, sum_eq_zero]
      intro q _
      rw [if_neg fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩, mul_zero]
  exact_mod_cast h

/-! ### Reading off the digits -/

theorem digit_sum {W : ℕ} (hW : 0 < W) : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ i, f i < W) →
    ∀ q < m, (∑ i ∈ range m, W ^ i * f i) / W ^ q % W = f q
  | 0, _, _, q, hq => absurd hq (Nat.not_lt_zero q)
  | m + 1, f, hf, q, hq => by
    have e : ∑ i ∈ range (m + 1), W ^ i * f i =
        f 0 + W * ∑ i ∈ range m, W ^ i * f (i + 1) := by
      rw [sum_range_succ', mul_sum, Nat.add_comm, pow_zero, one_mul]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    cases q with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    | succ q =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hW,
        Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      exact digit_sum hW m (fun i => f (i + 1)) (fun i => hf _) q (by omega)

theorem occClassical_le (q : Fin 24) (σ : Equiv.Perm (Fin 8)) :
    occClassical (pat4 q) σ ≤ 4096 := by
  unfold occClassical occGen
  refine (card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

theorem rk_eq_codeList (c : LehmerCode 8) (k : ℕ) :
    rk k (codeList c) 8 =
      codeList (lehmerCodeOf ((lehmerRot ^ k) ((lehmerEquiv 8).symm c))) := by
  have h : ∀ i, (lehmerCodeOf ((lehmerRot ^ k) ((lehmerEquiv 8).symm c)) i).1 =
      ((c i).1 + k) % (8 - i.1) := by
    intro i
    rw [lehmerRot_pow_apply, ← lehmerEquiv_apply, Equiv.apply_symm_apply]
  unfold codeList
  simp only [h]
  simp [List.ofFn_succ, rk]

theorem decode_codeList (σ : Equiv.Perm (Fin 8)) :
    WitnessData.decode 8 (codeList (lehmerCodeOf σ)) = permList σ := by
  rw [← permList_decodePerm, ← lehmerEquiv_symm_apply, ← lehmerEquiv_apply,
    Equiv.symm_apply_apply]

/-- Base-`2 ^ 22` digit `q` of the packed orbit sum is the orbit sum of pattern `q`. -/
theorem orbit_count (c : LehmerCode 8) {N : ℕ} (hN : orb (codeList c) 0 840 = N) (q : Fin 24) :
    (∑ k ∈ range 840, occClassical (pat4 q) ((lehmerRot ^ k) ((lehmerEquiv 8).symm c))) =
      N / (2 ^ 22) ^ q.1 % 2 ^ 22 := by
  let f : ℕ → ℕ := fun i => if h : i < 24 then
    ∑ k ∈ range 840, occClassical (pat4 ⟨i, h⟩) ((lehmerRot ^ k) ((lehmerEquiv 8).symm c)) else 0
  have hf : ∀ i, f i < 2 ^ 22 := by
    intro i
    dsimp only [f]
    split_ifs with h
    · refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 4096 fun k _ => occClassical_le _ _) ?_
      rw [card_range, smul_eq_mul]
      norm_num
    · norm_num
  have e : N = ∑ i ∈ range 24, (2 ^ 22) ^ i * f i := by
    rw [← hN, orb_eq_sum, sum_range fun i => (2 ^ 22) ^ i * f i]
    simp only [rk_eq_codeList, decode_codeList, s0_permList]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum]
    dsimp only [f]
    rw [dite_eq_left q.2]
  rw [e, digit_sum (by norm_num) 24 f hf q.1 q.2]
  dsimp only [f]
  rw [dite_eq_left q.2]

end LehmerLin4
