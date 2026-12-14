import Proofs.DE_Step

/-!
# Theorem DE: assembly by induction (Theorem 6)

The statement of `sc_de` is the theorem proved below. The proof is assembled
from `sc_coprime`/`sc_coprime0` (the case `z=0`) and the step lemmas
`sc_step_j1`/`sc_step_j1_0`/`sc_step_jge2` by induction on `z`; the Finset-sum expansion of `scDE`
and the chain identity `[q0_j=e] ↔ [k·e ≤ a < k·(e+1)]` are in `chain_id` and `scDE_expand`. All statements are proved, with no `sorry`.
`#print axioms DE.sc_de` is in `Proofs/Check/DE.lean`.
-/

namespace DE

open EJC28P12

/-- Expansion for `z=0`: `scDE 0 r = M*(k+1) + [u1<u2<k]·M + 2·[u1<r0<u2]` (`e≥1`). -/
lemma scDE_zero (b d e M k r : ℕ) (he1 : 1 ≤ e) :
    scDE b d e M k 0 r = M * (k + 1) +
      (if u1Of b e k < u2Of b e k ∧ u2Of b e k < k then M else 0) +
      (if u1Of b e k < r ∧ r < u2Of b e k then 2 else 0) := by
  unfold scDE u1Of u2Of
  dsimp only []
  rw [if_pos he1, if_pos rfl]
  simp

/-- Expansion for `z=0` (`e=0` case). -/
lemma scDE0_zero (b d M k r : ℕ) :
    scDE b d 0 M k 0 r = M * (k + 1) +
      (if r < sOf b k then 2 else 0) := by
  unfold scDE sOf
  dsimp only []
  rw [if_neg (by omega : ¬ (0:ℕ) ≥ 1), if_pos rfl]
  simp

/-- The single-step term of `scDE` (`j = i + 1`): `1 + [q0=e] - corr`, identical to the
lambda in the definition of `scDE` (named only to allow reindexing the sum). -/
def stepDE (b d e k z r i : ℕ) : ℕ :=
  1 + (if (r / b ^ (z - (i + 1))) / (k * b ^ (i + 1 - 1)) = e then 1 else 0) -
    (if (i + 1 = 1 ∧ (r / b ^ (z - (i + 1))) / (k * b ^ (i + 1 - 1)) = d ∧
        (if e ≥ 1 then (r / b ^ (z - (i + 1))) % (k * b ^ (i + 1 - 1)) = k * e / b ∨
          (r / b ^ (z - (i + 1))) % (k * b ^ (i + 1 - 1)) = k * (e + 1) / b
         else (r / b ^ (z - (i + 1))) % (k * b ^ (i + 1 - 1)) = k / b)) then 1 else 0)

lemma stepDE_eq (b d e k z r i : ℕ) :
    stepDE b d e k z r i =
      1 + (if (r / b ^ (z - (i + 1))) / (k * b ^ (i + 1 - 1)) = e then 1 else 0) -
        (if (i + 1 = 1 ∧ (r / b ^ (z - (i + 1))) / (k * b ^ (i + 1 - 1)) = d ∧
            (if e ≥ 1 then (r / b ^ (z - (i + 1))) % (k * b ^ (i + 1 - 1)) = k * e / b ∨
              (r / b ^ (z - (i + 1))) % (k * b ^ (i + 1 - 1)) = k * (e + 1) / b
             else (r / b ^ (z - (i + 1))) % (k * b ^ (i + 1 - 1)) = k / b)) then 1 else 0) := rfl

/-- Expansion of `scDE` for `z ≠ 0`: the base term (with `r0 = r / b^z`) plus the step sum. -/
lemma scDE_expand (b d e M k z r : ℕ) (hz : z ≠ 0) :
    scDE b d e M k z r =
      (if e ≥ 1 then
        M * (k + 1) + (if k * e / b < k * (e + 1) / b ∧ k * (e + 1) / b < k then M else 0) +
          (if k * e / b < r / b ^ z ∧ r / b ^ z < k * (e + 1) / b then 2 else 0)
       else
        M * (k + 1) + (if r / b ^ z < k / b then 2 else 0)) +
      ∑ i ∈ Finset.range z, stepDE b d e k z r i := by
  unfold scDE
  dsimp only []
  rw [if_neg hz, if_neg hz]
  simp only [← stepDE_eq]
  split_ifs <;> ring

/-- Arithmetic step (`z=0→1`, `e≥1` case): `scDE 1 r = scDE 0 (r/b) + Δ₁(r)`. -/
lemma arith_step_zero (b d e M k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e) (he1 : 1 ≤ e)
    (hk : Nat.Coprime k b) (hr : r < k * b) :
    scDE b d e M k 1 r = scDE b d e M k 0 (r / b) +
      (1 + (if r / k = e then 1 else 0) -
        (if r / k = d ∧ (r % k = u1Of b e k ∨ (r % k = u2Of b e k ∧ u2Of b e k < k)) then 1 else 0)) := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  rw [scDE_zero b d e M k (r / b) he1, scDE_expand b d e M k 1 r (by norm_num)]
  unfold u1Of u2Of
  rw [if_pos he1, pow_one, Finset.sum_range_one]
  have hs0lt : r % k < k := Nat.mod_lt _ hk0
  have hstep0 : stepDE b d e k 1 r 0 =
      (1 + (if r / k = e then 1 else 0) -
        (if r / k = d ∧ (r % k = k * e / b ∨ (r % k = k * (e + 1) / b ∧ k * (e + 1) / b < k)) then 1 else 0)) := by
    rw [stepDE_eq]
    simp only [show ((0 : ℕ) + 1) = 1 from rfl, show (1 : ℕ) - 1 = 0 from rfl,
      pow_zero, Nat.div_one, Nat.mul_one]
    simp only [if_pos he1]
    by_cases hc : (r / k = d ∧ (r % k = k * e / b ∨
        (r % k = k * (e + 1) / b ∧ k * (e + 1) / b < k)))
    · have hc1 : (True ∧ r / k = d ∧ (r % k = k * e / b ∨ r % k = k * (e + 1) / b)) := by
        refine ⟨True.intro, hc.1, ?_⟩
        rcases hc.2 with h | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
      simp only [if_pos hc1, if_pos hc]
    · have hconv : ∀ h : (True ∧ r / k = d ∧ (r % k = k * e / b ∨ r % k = k * (e + 1) / b)),
          (r / k = d ∧ (r % k = k * e / b ∨
            (r % k = k * (e + 1) / b ∧ k * (e + 1) / b < k))) := by
        rintro ⟨_, h1, h2⟩
        refine ⟨h1, ?_⟩
        rcases h2 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, by omega⟩
      simp only [if_neg (fun h => hc (hconv h)), if_neg hc]
  rw [hstep0]

/-- Arithmetic step (`z=0→1`, `e=0` case). -/
lemma arith_step_zero0 (b d M k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hde : d ≠ 0)
    (hk : Nat.Coprime k b) (hr : r < k * b) :
    scDE b d 0 M k 1 r = scDE b d 0 M k 0 (r / b) +
      (1 + (if r / k = 0 then 1 else 0) -
        (if r / k = d ∧ r % k = sOf b k then 1 else 0)) := by
  rw [scDE0_zero b d M k (r / b), scDE_expand b d 0 M k 1 r (by norm_num)]
  unfold sOf
  rw [if_neg (by norm_num : ¬ ((0 : ℕ) ≥ 1)), pow_one, Finset.sum_range_one]
  have hstep0 : stepDE b d 0 k 1 r 0 =
      (1 + (if r / k = 0 then 1 else 0) -
        (if r / k = d ∧ r % k = k / b then 1 else 0)) := by
    rw [stepDE_eq]
    simp only [show ((0 : ℕ) + 1) = 1 from rfl, show (1 : ℕ) - 1 = 0 from rfl,
      pow_zero, Nat.div_one, Nat.mul_one]
    simp only [if_neg (by norm_num : ¬ ((0 : ℕ) ≥ 1))]
    by_cases hc : (r / k = d ∧ r % k = k / b)
    · have hc1 : (True ∧ r / k = d ∧ r % k = k / b) := ⟨True.intro, hc⟩
      simp only [if_pos hc1, if_pos hc]
    · have hconv : ∀ h : (True ∧ r / k = d ∧ r % k = k / b), (r / k = d ∧ r % k = k / b) :=
        fun h => ⟨h.2.1, h.2.2⟩
      simp only [if_neg (fun h => hc (hconv h)), if_neg hc]
  rw [hstep0]

/-- Arithmetic step (`z≥1→z+1`, `e≥1` case): `scDE (z+1) r = scDE z (r/b) + (1+[ke≤a<k(e+1)])`. -/
lemma arith_step_succ (b d e M k z r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e) (he1 : 1 ≤ e)
    (hk : Nat.Coprime k b) (hz : 1 ≤ z) (hr : r < k * b ^ (z + 1)) :
    scDE b d e M k (z + 1) r = scDE b d e M k z (r / b) +
      (1 + (if k * e ≤ r / b ^ z ∧ r / b ^ z < k * (e + 1) then 1 else 0)) := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  rw [scDE_expand b d e M k (z + 1) r (by omega), scDE_expand b d e M k z (r / b) (by omega),
    if_pos he1, if_pos he1, Finset.sum_range_succ]
  have hbase : (r / b) / b ^ z = r / b ^ (z + 1) := by
    rw [pow_succ', Nat.div_div_eq_div_mul]
  rw [hbase]
  have hrw : ∀ i : ℕ, i < z → r / b ^ (z + 1 - (i + 1)) = (r / b) / b ^ (z - (i + 1)) := by
    intro i hi
    have h1 : z + 1 - (i + 1) = (z - (i + 1)) + 1 := by omega
    rw [h1, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm b (b ^ (z - (i + 1)))]
  have hsum : (∑ i ∈ Finset.range z, stepDE b d e k (z + 1) r i) =
      ∑ i ∈ Finset.range z, stepDE b d e k z (r / b) i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [stepDE_eq, stepDE_eq, hrw i (Finset.mem_range.1 hi)]
  have hlast : stepDE b d e k (z + 1) r z =
      1 + (if r / (k * b ^ z) = e then 1 else 0) := by
    rw [stepDE_eq]
    have h1 : z + 1 - (z + 1) = 0 := Nat.sub_self _
    have h2 : z + 1 - 1 = z := by omega
    rw [h1, h2]
    simp only [pow_zero, Nat.div_one]
    simp only [if_neg (fun h : (z + 1 = 1 ∧ r / (k * b ^ z) = d ∧
      (if e ≥ 1 then r % (k * b ^ z) = k * e / b ∨ r % (k * b ^ z) = k * (e + 1) / b
       else r % (k * b ^ z) = k / b)) => absurd h.1 (by omega)), Nat.sub_zero]
  rw [hsum, hlast]
  have hqeq : r / (k * b ^ z) = (r / b ^ z) / k := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm k (b ^ z)]
  have hiff : (r / (k * b ^ z) = e) ↔ (k * e ≤ r / b ^ z ∧ r / b ^ z < k * (e + 1)) := by
    rw [hqeq]
    constructor
    · intro hq
      have hle : k * (r / b ^ z / k) ≤ r / b ^ z := Nat.mul_div_le _ _
      rw [hq] at hle
      have hdm := Nat.div_add_mod (r / b ^ z) k
      rw [hq] at hdm
      have hmodlt : (r / b ^ z) % k < k := Nat.mod_lt _ hk0
      have e1 : k * (e + 1) = k * e + k := by ring
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      have hle1 : e ≤ (r / b ^ z) / k := (Nat.le_div_iff_mul_le hk0).2 (by
        rw [Nat.mul_comm]; exact h1)
      have hle2 : (r / b ^ z) / k ≤ e := by
        by_contra hgt
        have hge : e + 1 ≤ (r / b ^ z) / k := by omega
        have hmul : k * (e + 1) ≤ k * ((r / b ^ z) / k) := Nat.mul_le_mul_left k hge
        have hle : k * ((r / b ^ z) / k) ≤ r / b ^ z := Nat.mul_div_le _ _
        omega
      omega
  by_cases hq : r / (k * b ^ z) = e
  · rw [if_pos hq, if_pos (hiff.1 hq)]
    omega
  · rw [if_neg hq, if_neg (fun hh => hq (hiff.2 hh))]
    omega

/-- Arithmetic step (`z≥1→z+1`, `e=0` case). -/
lemma arith_step_succ0 (b d M k z r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hde : d ≠ 0)
    (hk : Nat.Coprime k b) (hz : 1 ≤ z) (hr : r < k * b ^ (z + 1)) :
    scDE b d 0 M k (z + 1) r = scDE b d 0 M k z (r / b) +
      (1 + (if r / b ^ z < k * 1 ∧ True then 1 else 0)) := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  rw [scDE_expand b d 0 M k (z + 1) r (by omega), scDE_expand b d 0 M k z (r / b) (by omega),
    if_neg (by norm_num : ¬ ((0 : ℕ) ≥ 1)), if_neg (by norm_num : ¬ ((0 : ℕ) ≥ 1)),
    Finset.sum_range_succ]
  have hbase : (r / b) / b ^ z = r / b ^ (z + 1) := by
    rw [pow_succ', Nat.div_div_eq_div_mul]
  rw [hbase]
  have hrw : ∀ i : ℕ, i < z → r / b ^ (z + 1 - (i + 1)) = (r / b) / b ^ (z - (i + 1)) := by
    intro i hi
    have h1 : z + 1 - (i + 1) = (z - (i + 1)) + 1 := by omega
    rw [h1, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm b (b ^ (z - (i + 1)))]
  have hsum : (∑ i ∈ Finset.range z, stepDE b d 0 k (z + 1) r i) =
      ∑ i ∈ Finset.range z, stepDE b d 0 k z (r / b) i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [stepDE_eq, stepDE_eq, hrw i (Finset.mem_range.1 hi)]
  have hlast : stepDE b d 0 k (z + 1) r z =
      1 + (if r / (k * b ^ z) = 0 then 1 else 0) := by
    rw [stepDE_eq]
    have h1 : z + 1 - (z + 1) = 0 := Nat.sub_self _
    have h2 : z + 1 - 1 = z := by omega
    rw [h1, h2]
    simp only [pow_zero, Nat.div_one]
    simp only [if_neg (fun h : (z + 1 = 1 ∧ r / (k * b ^ z) = d ∧
      (if (0 : ℕ) ≥ 1 then r % (k * b ^ z) = k * 0 / b ∨ r % (k * b ^ z) = k * (0 + 1) / b
       else r % (k * b ^ z) = k / b)) => absurd h.1 (by omega)), Nat.sub_zero]
  rw [hsum, hlast]
  have hqeq : r / (k * b ^ z) = (r / b ^ z) / k := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm k (b ^ z)]
  have hiff : (r / (k * b ^ z) = 0) ↔ (r / b ^ z < k * 1 ∧ True) := by
    rw [hqeq, Nat.mul_one, and_true]
    constructor
    · intro hq
      have hdm := Nat.div_add_mod (r / b ^ z) k
      rw [hq] at hdm
      have hmodlt : (r / b ^ z) % k < k := Nat.mod_lt _ hk0
      omega
    · intro hq
      exact Nat.div_eq_of_lt hq
  by_cases hq : r / (k * b ^ z) = 0
  · rw [if_pos hq, if_pos (hiff.1 hq)]
    omega
  · rw [if_neg hq, if_neg (fun hh => hq (hiff.2 hh))]
    omega

/-- Chain identity (Theorem 6): `[q0_j=e] = [ke≤a<k(e+1)]` with `a=r/b^(z-1)`. -/
lemma chain_id (b e k z r : ℕ) (hb : 3 ≤ b) (he : e < b) (hk : Nat.Coprime k b)
    (hz : 1 ≤ z) (j : ℕ) (hj : 1 ≤ j) (hjz : j ≤ z) (hr : r < k * b ^ z) :
    ((r / b ^ (z - j)) / (k * b ^ (j - 1)) = e) ↔
      (k * e ≤ r / b ^ (z - 1) ∧ r / b ^ (z - 1) < k * (e + 1)) := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hpow1 : 0 < b ^ (z - 1) := by positivity
  have hpow2 : 0 < b ^ (z - j) := by positivity
  have hpow3 : 0 < b ^ (j - 1) := by positivity
  have hdecomp : b ^ z = b ^ (z - j) * b ^ (j - 1) * b := by
    have h1 : z - j + (j - 1) + 1 = z := by omega
    have h2 : b ^ z = b ^ (z - j + (j - 1) + 1) := by rw [h1]
    rw [h2, pow_add, pow_add]
    ring
  -- a := r / b^(z-1) = (r / b^(z-j)) / b^(j-1)
  have ha : r / b ^ (z - 1) = (r / b ^ (z - j)) / b ^ (j - 1) := by
    have h3 : b ^ (z - 1) = b ^ (z - j) * b ^ (j - 1) := by
      have h4 : z - j + (j - 1) = z - 1 := by omega
      rw [← h4, pow_add]
    rw [h3, Nat.div_div_eq_div_mul]
  rw [ha]
  have hdiv : (r / b ^ (z - j)) / (k * b ^ (j - 1)) = ((r / b ^ (z - j)) / b ^ (j - 1)) / k := by
    have e1 : (r / b ^ (z - j)) / (k * b ^ (j - 1)) =
        (r / b ^ (z - j)) / (k * b ^ (j - 1)) := rfl
    have e2 : (r / b ^ (z - j)) / (k * b ^ (j - 1)) =
        r / (b ^ (z - j) * (k * b ^ (j - 1))) := by
      rw [Nat.div_div_eq_div_mul]
    have e3 : r / (b ^ (z - j) * (k * b ^ (j - 1))) =
        r / (b ^ (z - j) * (b ^ (j - 1) * k)) := by
      have hcc : k * b ^ (j - 1) = b ^ (j - 1) * k := Nat.mul_comm _ _
      rw [hcc]
    have e4 : r / (b ^ (z - j) * (b ^ (j - 1) * k)) =
        ((r / b ^ (z - j)) / b ^ (j - 1)) / k := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact e2.trans (e3.trans e4)
  rw [hdiv]
  constructor
  · intro hq
    have hle : k * (((r / b ^ (z - j)) / b ^ (j - 1)) / k) ≤ (r / b ^ (z - j)) / b ^ (j - 1) :=
      Nat.mul_div_le _ _
    rw [hq] at hle
    have hdm := Nat.div_add_mod ((r / b ^ (z - j)) / b ^ (j - 1)) k
    rw [hq] at hdm
    have hmodlt : ((r / b ^ (z - j)) / b ^ (j - 1)) % k < k := Nat.mod_lt _ hk0
    have e3 : k * (e + 1) = k * e + k := by ring
    have e4 : k * e = k * e := rfl
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have hle1 : e ≤ ((r / b ^ (z - j)) / b ^ (j - 1)) / k := by
      apply (Nat.le_div_iff_mul_le hk0).2
      calc e * k = k * e := by ring
        _ ≤ (r / b ^ (z - j)) / b ^ (j - 1) := h1
    have hle2 : ((r / b ^ (z - j)) / b ^ (j - 1)) / k ≤ e := by
      by_contra hgt
      have hge : e + 1 ≤ ((r / b ^ (z - j)) / b ^ (j - 1)) / k := by omega
      have hmul : k * (e + 1) ≤ k * (((r / b ^ (z - j)) / b ^ (j - 1)) / k) :=
        Nat.mul_le_mul_left k hge
      have hle3 : k * (((r / b ^ (z - j)) / b ^ (j - 1)) / k) ≤ (r / b ^ (z - j)) / b ^ (j - 1) :=
        Nat.mul_div_le _ _
      omega
    omega

/-- Theorem DE: for `3 ≤ b`, `1 ≤ d < b`, `e < b`, `d ≠ e`, `2 ≤ M`,
`R < M`, `Nat.Coprime k b` and `r < k * b ^ z`,
`sc (LDE b d e M R (k * b ^ z) r) = scDE b d e M k z r` (in particular independent of `R`). -/
theorem sc_de (b d e M R k z r : ℕ)
    (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd2 : d < b) (he : e < b) (hde : d ≠ e)
    (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k * b ^ z) :
    sc (LDE b d e M R (k * b ^ z) r) = scDE b d e M k z r := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  induction z generalizing r with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hr ⊢
    by_cases he1 : 1 ≤ e
    · rw [sc_coprime b d e M R k r hb hd1 hd2 he hde hM hR hk hr he1]
      rw [scDE_zero b d e M k r he1]
    · have he0 : e = 0 := by omega
      subst he0
      have hde0 : d ≠ 0 := hde
      rw [sc_coprime0 b d M R k r hb hd1 hd2 hM hR hk hr hde0]
      rw [scDE0_zero b d M k r]
  | succ z ih =>
    have hmpos : 0 < k * b ^ z := Nat.mul_pos hkpos (by positivity)
    have hr0 : r / b < k * b ^ z := by
      have h1 : k * b ^ (z + 1) = (k * b ^ z) * b := by rw [pow_succ]; ring
      rw [h1] at hr
      exact (Nat.div_lt_iff_lt_mul (by omega : (0:ℕ) < b)).2 (by omega)
    have hdecomp : b * (r / b) + r % b = r := Nat.div_add_mod r b
    have hm2 : b * (k * b ^ z) = k * b ^ (z + 1) := by rw [pow_succ]; ring
    have hd0lt : r % b < b := Nat.mod_lt _ (by omega : (0:ℕ) < b)
    have hmodlt : r % (k * b ^ z) < k * b ^ z := Nat.mod_lt _ hmpos
    by_cases he1 : 1 ≤ e
    · -- case `e ≥ 1`
      by_cases hz0 : z = 0
      · subst hz0
        have hkm : k * b ^ 0 = k := by simp
        have hrk : r / b < k := by
          have h1 : k * b ^ (0 + 1) = k * b := by simp
          rw [h1] at hr
          exact (Nat.div_lt_iff_lt_mul (show (0:ℕ) < b by omega)).2 (by
            calc r < k * b := hr
              _ = k * b := rfl)
        have hstep := sc_step_j1 b d e M R k (r / b) (r % b) hb hd1 hd2 he hde he1 hM hR hk
          hrk hd0lt
        rw [hdecomp] at hstep
        have hgoal : k * b ^ (0 + 1) = b * k := by simp; ring
        rw [hgoal, hstep]
        have hbase : sc (LDE b d e M R k (r / b)) = scDE b d e M k 0 (r / b) := by
          rw [sc_coprime b d e M R k (r / b) hb hd1 hd2 he hde hM hR hk hrk he1]
          rw [scDE_zero b d e M k (r / b) he1]
        rw [hbase]
        have hr1 : r < k * b := by
          have h1 : b ^ (0 + 1) = b := by simp
          rw [h1] at hr
          exact hr
        have harith := arith_step_zero b d e M k r hb hd1 hd2 he hde he1 hk hr1
        have hq : (b * (r / b) + r % b) / k = r / k := by rw [hdecomp]
        have hmod : (b * (r / b) + r % b) % k = r % k := by rw [hdecomp]
        rw [hq, hmod] at *
        exact harith.symm
      · have hz1 : 1 ≤ z := by omega
        have hbdivm : b ∣ k * b ^ z := by
          rcases Nat.eq_zero_or_pos z with rfl | hzpos
          · omega
          · obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
            refine ⟨k * b ^ z', by rw [pow_succ]; ring⟩
        have hstep := sc_step_jge2 b d e M R (k * b ^ z) (r / b) (r % b) hb hd1 hd2 he hde
          hM hR hmpos hr0 hd0lt hbdivm
        rw [hdecomp, hm2] at hstep
        rw [hstep, ih (r / b) hr0]
        have harith := arith_step_succ b d e M k z r hb hd1 hd2 he hde he1 hk hz1 hr
        have hq : (b * (r / b) + r % b) / (k * b ^ z) = r / (k * b ^ z) := by rw [hdecomp]
        have hqeq : r / (k * b ^ z) = (r / b ^ z) / k := by
          rw [Nat.div_div_eq_div_mul, Nat.mul_comm k (b ^ z)]
        have hiff : (r / (k * b ^ z) = e) ↔ (k * e ≤ r / b ^ z ∧ r / b ^ z < k * (e + 1)) := by
          rw [hqeq]
          constructor
          · intro hq2
            have hle : k * (r / b ^ z / k) ≤ r / b ^ z := Nat.mul_div_le _ _
            rw [hq2] at hle
            have hdm := Nat.div_add_mod (r / b ^ z) k
            rw [hq2] at hdm
            have hmodlt2 : (r / b ^ z) % k < k := Nat.mod_lt _ hkpos
            have e1 : k * (e + 1) = k * e + k := by ring
            constructor <;> omega
          · rintro ⟨h1, h2⟩
            have hle1 : e ≤ (r / b ^ z) / k := (Nat.le_div_iff_mul_le hkpos).2 (by
              rw [Nat.mul_comm]; exact h1)
            have hle2 : (r / b ^ z) / k ≤ e := by
              by_contra hgt
              have hge : e + 1 ≤ (r / b ^ z) / k := by omega
              have hmul : k * (e + 1) ≤ k * ((r / b ^ z) / k) := Nat.mul_le_mul_left k hge
              have hle : k * ((r / b ^ z) / k) ≤ r / b ^ z := Nat.mul_div_le _ _
              omega
            omega
        by_cases hq2 : r / (k * b ^ z) = e
        · rw [if_pos hq2]
          rw [if_pos (hiff.1 hq2)] at harith
          exact harith.symm
        · rw [if_neg hq2]
          rw [if_neg (fun hh => hq2 (hiff.2 hh))] at harith
          exact harith.symm
    · -- case `e = 0`
      have he0 : e = 0 := by omega
      subst he0
      have hde0 : d ≠ 0 := hde
      by_cases hz0 : z = 0
      · subst hz0
        have hkm : k * b ^ 0 = k := by simp
        have hrk : r / b < k := by
          have h1 : k * b ^ (0 + 1) = k * b := by simp
          rw [h1] at hr
          exact (Nat.div_lt_iff_lt_mul (show (0:ℕ) < b by omega)).2 (by
            calc r < k * b := hr
              _ = k * b := rfl)
        have hstep := sc_step_j1_0 b d M R k (r / b) (r % b) hb hd1 hd2 hde0 hM hR hk
          hrk hd0lt
        rw [hdecomp] at hstep
        have hgoal : k * b ^ (0 + 1) = b * k := by simp; ring
        rw [hgoal, hstep]
        have hbase : sc (LDE b d 0 M R k (r / b)) = scDE b d 0 M k 0 (r / b) := by
          rw [sc_coprime0 b d M R k (r / b) hb hd1 hd2 hM hR hk hrk hde0]
          rw [scDE0_zero b d M k (r / b)]
        rw [hbase]
        have hr1 : r < k * b := by
          have h1 : b ^ (0 + 1) = b := by simp
          rw [h1] at hr
          exact hr
        have harith := arith_step_zero0 b d M k r hb hd1 hd2 hde0 hk hr1
        have hq : (b * (r / b) + r % b) / k = r / k := by rw [hdecomp]
        have hmod : (b * (r / b) + r % b) % k = r % k := by rw [hdecomp]
        rw [hq, hmod] at *
        exact harith.symm
      · have hz1 : 1 ≤ z := by omega
        have hbdivm : b ∣ k * b ^ z := by
          rcases Nat.eq_zero_or_pos z with rfl | hzpos
          · omega
          · obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
            refine ⟨k * b ^ z', by rw [pow_succ]; ring⟩
        have hstep := sc_step_jge2 b d 0 M R (k * b ^ z) (r / b) (r % b) hb hd1 hd2 he hde
          hM hR hmpos hr0 hd0lt hbdivm
        rw [hdecomp, hm2] at hstep
        rw [hstep, ih (r / b) hr0]
        have harith := arith_step_succ0 b d M k z r hb hd1 hd2 hde0 hk hz1 hr
        have hq : (b * (r / b) + r % b) / (k * b ^ z) = r / (k * b ^ z) := by rw [hdecomp]
        have hqeq : r / (k * b ^ z) = (r / b ^ z) / k := by
          rw [Nat.div_div_eq_div_mul, Nat.mul_comm k (b ^ z)]
        have hiff : (r / (k * b ^ z) = 0) ↔ (r / b ^ z < k * 1 ∧ True) := by
          rw [hqeq, Nat.mul_one, and_true]
          constructor
          · intro hq2
            have hdm := Nat.div_add_mod (r / b ^ z) k
            rw [hq2] at hdm
            have hmodlt2 : (r / b ^ z) % k < k := Nat.mod_lt _ hkpos
            omega
          · intro hq2
            exact Nat.div_eq_of_lt hq2
        by_cases hq2 : r / (k * b ^ z) = 0
        · rw [if_pos hq2]
          rw [if_pos (hiff.1 hq2)] at harith
          exact harith.symm
        · rw [if_neg hq2]
          rw [if_neg (fun hh => hq2 (hiff.2 hh))] at harith
          exact harith.symm

end DE
