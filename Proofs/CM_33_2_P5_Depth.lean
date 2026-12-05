import Proofs.CM_33_2_P5_Complement

/-!
# Nesting depth of Dyck factors of the paperfolding sequence

First half of the formalization of the main theorem of `proof6.md`; the A014577 side and the
combined main theorem `nest_main` are in `Proofs.CM_33_2_P5_Upper`.
Formalized here:

* §0–§1: the nesting depth of a window is `max R - min R` (equal to
  `max_j |R(a+j) - R(a)|` for a Dyck window), and **Theorem 1**: every Dyck window of
  length `n ≥ 2`, in either orientation, has depth at most `⌊log₂ n⌋` (`depth_le_log`);
* §2.1: for `n = 2^k - 2^i` (`1 ≤ i < k`, the A014707 spectrum) the window at
  `a = 2^i - 1` is a lower-type Dyck factor of depth `k - 1` (`lower_witness`), giving the
  master theorem `nest_lower` for the A014707 spectrum: `Nest n (Nat.log 2 n)`.

§2.3 Theorem W (attainability for the A014577 spectrum) is proved in existence form in
`Proofs.CM_33_2_P5_Upper` (`upper_witness`); its explicit witness formula is not formalized.

A window `a, a+1, …, a+n` has profile `bal a, …, bal (a+n)`, where `bal = R` is the binary
run count.
-/

namespace PFDyck


/-! ### Window extrema and depth -/

/-- Maximum of `bal` on the window `a, a+1, …, a+n`. -/
def winMax (a : ℕ) : ℕ → ℤ
  | 0 => bal a
  | n + 1 => max (winMax a n) (bal (a + n + 1))

/-- Minimum of `bal` on the window `a, a+1, …, a+n`. -/
def winMin (a : ℕ) : ℕ → ℤ
  | 0 => bal a
  | n + 1 => min (winMin a n) (bal (a + n + 1))

/-- Nesting depth of the window of length `n` starting at `a`: the range of `R = bal` over
the window. For a Dyck window this is `max_j |R(a+j) - R(a)|` of proof6.md §0. -/
def depth (a n : ℕ) : ℤ := winMax a n - winMin a n

lemma bal_le_winMax (a n j : ℕ) (hj : j ≤ n) : bal (a + j) ≤ winMax a n := by
  induction n with
  | zero =>
    have h : j = 0 := by omega
    rw [h, winMax.eq_1]
    simp
  | succ n ih =>
    rw [winMax.eq_2]
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [h]
      exact le_max_right _ _
    · exact le_trans (ih (by omega)) (le_max_left _ _)

lemma winMax_le (a n : ℕ) (c : ℤ) (h : ∀ j ≤ n, bal (a + j) ≤ c) : winMax a n ≤ c := by
  induction n with
  | zero => rw [winMax.eq_1]; simpa using h 0 (le_refl 0)
  | succ n ih =>
    rw [winMax.eq_2]
    exact max_le (ih fun j hj => h j (by omega)) (h (n + 1) le_rfl)

lemma winMin_le_bal (a n j : ℕ) (hj : j ≤ n) : winMin a n ≤ bal (a + j) := by
  induction n with
  | zero =>
    have h : j = 0 := by omega
    rw [h, winMin.eq_1]
    simp
  | succ n ih =>
    rw [winMin.eq_2]
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [h]
      exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (ih (by omega))

lemma le_winMin (a n : ℕ) (c : ℤ) (h : ∀ j ≤ n, c ≤ bal (a + j)) : c ≤ winMin a n := by
  induction n with
  | zero => rw [winMin.eq_1]; simpa using h 0 (le_refl 0)
  | succ n ih =>
    rw [winMin.eq_2]
    exact le_min (ih fun j hj => h j (by omega)) (h (n + 1) le_rfl)

lemma winMin_le_winMax (a n : ℕ) : winMin a n ≤ winMax a n :=
  le_trans (winMin_le_bal a n 0 (Nat.zero_le n)) (bal_le_winMax a n 0 (Nat.zero_le n))

lemma depth_nonneg (a n : ℕ) : 0 ≤ depth a n := by
  unfold depth; linarith [winMin_le_winMax a n]

/-! ### Basic run-count facts (proof6.md §0.1, Lemmas B and C) -/

lemma runCount_zero_iff {t : ℕ} : runCount t = 0 ↔ t = 0 := by
  constructor
  · intro h
    by_contra ht
    have := runCount_pos t (by omega)
    omega
  · rintro rfl
    exact runCount.eq_1

lemma runCount_lt_two_pow_le (b u : ℕ) (hu : u < 2 ^ b) : runCount u ≤ b := by
  have h := runCount_le_size u
  have h2 : Nat.size u ≤ b := Nat.size_le.mpr hu
  omega

/-- `R(t) = 1` iff `t = 2^s - 1` with `s ≥ 1` (Lemma C of proof6.md §0.1). -/
lemma runCount_one_iff {t : ℕ} : runCount t = 1 ↔ ∃ s, 1 ≤ s ∧ t = 2 ^ s - 1 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [runCount.eq_1] at h; omega
    · obtain ⟨a, ha⟩ := eq_mersenne_of_bal_eq_one t ht (by
        have h2 := runCount_cast_bal t
        rw [h] at h2
        push_cast at h2
        omega)
      exact ⟨a + 1, by omega, by omega⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact runCount_mersenne s'

/-- Consecutive run counts differ by `±1` (proof6.md §0.1, consequence of Lemma B). -/
lemma runCount_step {q : ℕ} (hq : 1 ≤ q) :
    runCount q = runCount (q - 1) + 1 ∨ runCount (q - 1) = runCount q + 1 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
    · obtain ⟨v, hqr⟩ : ∃ v, q = 2 * v := ⟨q / 2, by omega⟩
      have hv : 1 ≤ v := by omega
      have h1 := runCount_even v
      have h2 := runCount_odd (v - 1)
      have hvq : 2 * v - 1 = 2 * (v - 1) + 1 := by omega
      have hih := ih v (by omega) hv
      have hk : (if v % 2 = 0 then 0 else 1) = (if (v - 1) % 2 = 0 then 1 else 0) := by
        rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2
        · have h3 : (v - 1) % 2 = 1 := by omega
          simp [hv2, h3]
        · have h3 : (v - 1) % 2 = 0 := by omega
          simp [hv2, h3]
      have e1 : runCount (2 * v) = runCount v + (if v % 2 = 0 then 0 else 1) := h1
      have e2 : runCount (2 * v - 1) = runCount (v - 1) + (if v % 2 = 0 then 0 else 1) := by
        rw [hvq, h2, ← hk]
      rw [hqr, e1, e2]
      omega
    · obtain ⟨v, rfl⟩ : ∃ v, q = 2 * v + 1 := ⟨q / 2, by omega⟩
      have h1 := runCount_odd v
      have h2 := runCount_even v
      have hq1 : 2 * v + 1 - 1 = 2 * v := by omega
      rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2
      · left
        rw [hq1, h1, h2, hv2]
        simp
      · right
        rw [hq1, h1, h2, hv2]
        simp

lemma runCount_le_pred_succ {q : ℕ} (hq : 1 ≤ q) : runCount q ≤ runCount (q - 1) + 1 := by
  have := runCount_step hq; omega

lemma runCount_pred_le_succ {q : ℕ} (hq : 1 ≤ q) : runCount (q - 1) ≤ runCount q + 1 := by
  have := runCount_step hq; omega

/-- In `[0, 2^b)` the value `b` of the run count is attained only at the alternating
number `A b = P_b` (Lemma C of proof6.md §0.1). -/
lemma runCount_eq_A_of_lt : ∀ (b u : ℕ), u < 2 ^ b → runCount u = b → u = A b := by
  intro b
  induction b with
  | zero =>
    intro u hu h
    have : u = 0 := by omega
    subst this
    exact A_zero.symm
  | succ b ih =>
    intro u hu h
    by_cases hbzero : b = 0
    · have hu1 : u < 2 := by simpa [hbzero] using hu
      interval_cases u
      · have h0 : runCount 0 = 0 := runCount.eq_1
        omega
      · have h1 : runCount (1:ℕ) = 1 := by simpa using runCount_mersenne 0
        rw [hbzero]
        simpa [A] using h1.symm
    obtain ⟨v, e, he, huv⟩ : ∃ v e, e < 2 ∧ u = 2 * v + e :=
      ⟨u / 2, u % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hp : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    have hv : v < 2 ^ b := by omega
    have hrec := runCount_rec v e he
    rw [huv] at h
    rw [hrec] at h
    have hle : runCount v ≤ b := runCount_lt_two_pow_le b v hv
    have hif : (if e = v % 2 then 0 else 1) ≤ 1 := by split_ifs <;> omega
    have hvb : runCount v = b := by omega
    have hk1 : (if e = v % 2 then 0 else 1) = 1 := by omega
    have hne : e ≠ v % 2 := by
      intro hc
      rw [hc] at hk1
      simp at hk1
    have hva : v = A b := ih v hv hvb
    subst hva
    rw [huv]
    have hAmod : A b % 2 = if b % 2 = 1 then 1 else 0 := A_mod_two b
    have he2 : e = 0 ∨ e = 1 := by omega
    rcases he2 with he0 | he1
    · subst he0
      have h0 : A b % 2 ≠ 0 := fun hc => hne hc.symm
      have hbodd : b % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
        · exfalso
          have h' : A b % 2 = 0 := by simp [hAmod, hb2]
          exact h0 h'
        · exact hb2
      have hAs : A (b + 1) = 2 * A b := by
        rw [A_succ, if_neg (by omega), Nat.add_zero]
      rw [hAs]
      simp

    · subst he1
      have h1 : A b % 2 ≠ 1 := fun hc => hne hc.symm
      have hbeven : b % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
        · exact hb2
        · exfalso
          have h' : A b % 2 = 1 := by simp [hAmod, hb2]
          exact h1 h'
      have hAs : A (b + 1) = 2 * A b + 1 := by
        rw [A_succ, if_pos hbeven]
      rw [hAs]

/-! ### The block profile formula (Lemma K of proof6.md §1.1) -/

lemma runCount_block_aux : ∀ (b q u : ℕ), u < 2 ^ (b + 1) →
    (u < 2 ^ b → runCount (2 ^ (b + 1) * q + u) =
      runCount q + runCount u + (if q % 2 = 1 then 1 else 0)) ∧
    (2 ^ b ≤ u → runCount (2 ^ (b + 1) * q + u) + (if q % 2 = 1 then 1 else 0) =
      runCount q + runCount u) := by
  intro b
  induction b with
  | zero =>
    intro q u hu
    have hp1 : (2:ℕ) ^ (0 + 1) = 2 := by norm_num
    constructor
    · intro hlt
      have hu0 : u = 0 := by
        have : u < 1 := by simpa using hlt
        omega
      subst hu0
      rw [hp1, Nat.add_zero, runCount_even q, runCount.eq_1]
      rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]
    · intro hge
      have hu1 : u = 1 := by
        have h1 : 1 ≤ u := by simpa using hge
        have h2 : u < 2 := by simpa using hu
        omega
      subst hu1
      have h1 : runCount (1:ℕ) = 1 := by simpa using runCount_mersenne 0
      rw [hp1, runCount_odd q, h1]
      rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]
  | succ b ih =>
    intro q u hu
    have hp2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    have hpp : 2 ^ (b + 1 + 1) = 2 * 2 ^ (b + 1) := by rw [pow_succ]; ring
    obtain ⟨v, e, he, huv⟩ : ∃ v e, e < 2 ∧ u = 2 * v + e :=
      ⟨u / 2, u % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hv : v < 2 ^ (b + 1) := by omega
    have hpar : (2 ^ (b + 1) * q + v) % 2 = v % 2 := by
      have h2b : 2 ^ (b + 1) % 2 = 0 := by
        rw [pow_succ, Nat.mul_mod]
        simp
      have h2b' : (2 ^ (b + 1) * q) % 2 = 0 := by
        rw [Nat.mul_mod, h2b, Nat.zero_mul]
      rw [Nat.add_mod, h2b', Nat.zero_add, Nat.mod_mod]

    have hstep : runCount (2 ^ (b + 1 + 1) * q + u) + runCount v =
        runCount (2 ^ (b + 1) * q + v) + runCount u := by
      have h1 := runCount_rec (2 ^ (b + 1) * q + v) e he
      have h2 := runCount_rec v e he
      have harg : 2 * (2 ^ (b + 1) * q + v) + e = 2 ^ (b + 1 + 1) * q + u := by
        rw [huv, hpp]; ring
      rw [harg, hpar] at h1
      rw [← huv] at h2
      omega
    constructor
    · intro hlt
      have hvlt : v < 2 ^ b := by omega
      have hI := (ih q v hv).1 hvlt
      rw [hI] at hstep
      omega
    · intro hge
      have hvge : 2 ^ b ≤ v := by omega
      have hI := (ih q v hv).2 hvge
      omega

/-- Block profile, lower half: `u < 2^(b-1)`. -/
lemma runCount_block_lt (b q u : ℕ) (hb : 1 ≤ b) (hu : u < 2 ^ b)
    (h : u < 2 ^ (b - 1)) :
    runCount (2 ^ b * q + u) = runCount q + runCount u + (if q % 2 = 1 then 1 else 0) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h' : u < 2 ^ b' := by simpa using h
  have hu' : u < 2 ^ (b' + 1) := by simpa using hu
  simpa using (runCount_block_aux b' q u hu').1 h'

/-- Block profile, upper half: `2^(b-1) ≤ u`. -/
lemma runCount_block_ge (b q u : ℕ) (hb : 1 ≤ b) (hu : u < 2 ^ b)
    (h : 2 ^ (b - 1) ≤ u) :
    runCount (2 ^ b * q + u) + (if q % 2 = 1 then 1 else 0) = runCount q + runCount u := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h' : 2 ^ b' ≤ u := by simpa using h
  have hu' : u < 2 ^ (b' + 1) := by simpa using hu
  simpa using (runCount_block_aux b' q u hu').2 h'

/-- In a block, `R(q)` is a lower bound. -/
lemma runCount_block_min_le (b q u : ℕ) (hb : 1 ≤ b) (hu : u < 2 ^ b) :
    runCount q ≤ runCount (2 ^ b * q + u) := by
  rcases lt_or_ge u (2 ^ (b - 1)) with h | h
  · rw [runCount_block_lt b q u hb hu h]; omega
  · have h1 := runCount_block_ge b q u hb hu h
    have hu1 : 1 ≤ u := by
      have : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
      omega
    have hpos : 1 ≤ runCount u := runCount_pos u hu1
    have hodd : (if q % 2 = 1 then 1 else 0) ≤ runCount u := by split_ifs <;> omega
    omega

/-- In a block, `R(q) + b` is an upper bound. -/
lemma runCount_block_le_max (b q u : ℕ) (hb : 1 ≤ b) (hu : u < 2 ^ b) :
    runCount (2 ^ b * q + u) ≤ runCount q + b := by
  have hk : (if q % 2 = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  rcases lt_or_ge u (2 ^ (b - 1)) with h | h
  · rw [runCount_block_lt b q u hb hu h]
    have h2 : runCount u ≤ b - 1 := runCount_lt_two_pow_le (b - 1) u h
    omega
  · have h1 := runCount_block_ge b q u hb hu h
    have h2 : runCount u ≤ b := runCount_lt_two_pow_le b u hu
    by_cases hodd : q % 2 = 1
    · rw [if_pos hodd] at h1
      omega
    · rw [if_neg hodd, Nat.add_zero] at h1
      omega

lemma mersenne_eq_of_interval {b s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s)
    (h1 : 2 ^ (b - 1) ≤ 2 ^ s - 1) (h2 : 2 ^ s - 1 < 2 ^ b) : s = b := by
  have hp : 1 < (2:ℕ) := by norm_num
  have hf : 0 < 2 ^ s := Nat.pow_pos (by norm_num)
  have hd : 0 < 2 ^ (b - 1) := Nat.pow_pos (by norm_num)
  have hlt : 2 ^ (b - 1) < 2 ^ s := by omega
  have hle : 2 ^ s ≤ 2 ^ b := by omega
  have hsb : b - 1 < s := (Nat.pow_lt_pow_iff_right hp).1 hlt
  have hsb2 : s ≤ b := (Nat.pow_le_pow_iff_right hp).1 hle
  omega

/-- Uniqueness of the block minimum (Corollary K' of proof6.md §1.1). -/
lemma runCount_block_eq_min (b q u : ℕ) (hb : 1 ≤ b) (hu : u < 2 ^ b)
    (h : runCount (2 ^ b * q + u) = runCount q) :
    (q % 2 = 0 ∧ u = 0) ∨ (q % 2 = 1 ∧ u = 2 ^ b - 1) := by
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · left
    refine ⟨hq, ?_⟩
    have hval : runCount (2 ^ b * q + u) = runCount q + runCount u := by
      rcases lt_or_ge u (2 ^ (b - 1)) with hlt | hge
      · rw [runCount_block_lt b q u hb hu hlt, if_neg (by omega), Nat.add_zero]
      · have h1 := runCount_block_ge b q u hb hu hge
        rw [if_neg (by omega), Nat.add_zero] at h1
        omega
    have : runCount u = 0 := by omega
    exact runCount_zero_iff.mp this
  · right
    refine ⟨hq, ?_⟩
    rcases lt_or_ge u (2 ^ (b - 1)) with hlt | hge
    · have h1 := runCount_block_lt b q u hb hu hlt
      rw [if_pos hq] at h1
      omega
    · have h1 := runCount_block_ge b q u hb hu hge
      rw [if_pos hq] at h1
      have hu1 : runCount u = 1 := by omega
      obtain ⟨s, hs, hsu⟩ := runCount_one_iff.mp hu1
      have hsb : s = b := mersenne_eq_of_interval hb hs (by omega) (by omega)
      rw [hsu, hsb]

/-- Uniqueness of the block maximum (Corollary K' of proof6.md §1.1). -/
lemma runCount_block_eq_max (b q u : ℕ) (hb : 1 ≤ b) (hu : u < 2 ^ b)
    (h : runCount (2 ^ b * q + u) = runCount q + b) :
    (q % 2 = 0 ∧ u = A b) ∨ (q % 2 = 1 ∧ u = A (b - 1)) := by
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · left
    refine ⟨hq, ?_⟩
    have hval : runCount (2 ^ b * q + u) = runCount q + runCount u := by
      rcases lt_or_ge u (2 ^ (b - 1)) with hlt | hge
      · rw [runCount_block_lt b q u hb hu hlt, if_neg (by omega), Nat.add_zero]
      · have h1 := runCount_block_ge b q u hb hu hge
        rw [if_neg (by omega), Nat.add_zero] at h1
        omega
    have : runCount u = b := by omega
    exact runCount_eq_A_of_lt b u hu this
  · right
    refine ⟨hq, ?_⟩
    rcases lt_or_ge u (2 ^ (b - 1)) with hlt | hge
    · have h1 := runCount_block_lt b q u hb hu hlt
      rw [if_pos hq] at h1
      have h2 : runCount u = b - 1 := by omega
      exact runCount_eq_A_of_lt (b - 1) u hlt h2
    · have h1 := runCount_block_ge b q u hb hu hge
      rw [if_pos hq] at h1
      have h2 : runCount u ≤ b := runCount_lt_two_pow_le b u hu
      omega

/-! ### Lemma H: a lower-type window does not cross a block boundary -/

/-- The lower-type crossing analysis, `q` even (proof6.md §1.2, case `q` even). -/
lemma lower_cross_even {b q u0 j : ℕ} (hb : 2 ≤ b) (hq : 1 ≤ q) (hq2 : q % 2 = 0)
    (hu0 : 1 ≤ u0) (hu0' : u0 < 2 ^ b) (hj : j < 2 ^ b) (hjn : j < u0)
    (hbal : runCount (2 ^ b * q + j) = runCount (2 ^ b * (q - 1) + u0))
    (hmin : ∀ t, 2 ^ b * (q - 1) + u0 ≤ t → t ≤ 2 ^ b * q + j →
      runCount (2 ^ b * (q - 1) + u0) ≤ runCount t) : False := by
  have hb1 : 1 ≤ b := by omega
  have hmul : 2 ^ b * q = 2 ^ b * (q - 1) + 2 ^ b := by
    calc
      2 ^ b * q = 2 ^ b * ((q - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ b * (q - 1) + 2 ^ b := by rw [Nat.mul_add, Nat.mul_one]
  have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
    calc
      2 ^ b = 2 ^ ((b - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (b - 1) := by rw [pow_succ]; ring
  have hp1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
  have hu0le : u0 ≤ 2 ^ b - 1 := by omega
  have h2bm1 : runCount (2 ^ b - 1) = 1 := by
    have h := runCount_mersenne (b - 1)
    rwa [show b - 1 + 1 = b by omega] at h
  have hq1par : (q - 1) % 2 = 1 := by omega
  have ht1 : 2 ^ b * q - 1 = 2 ^ b * (q - 1) + (2 ^ b - 1) := by omega
  have hR1 : runCount (2 ^ b * q - 1) = runCount (q - 1) := by
    have hge : 2 ^ (b - 1) ≤ 2 ^ b - 1 := by omega
    have hlt : 2 ^ b - 1 < 2 ^ b := by omega
    have h := runCount_block_ge b (q - 1) (2 ^ b - 1) hb1 hlt hge
    rw [if_pos hq1par, h2bm1] at h
    rw [ht1]
    omega
  have hcR : runCount (2 ^ b * (q - 1) + u0) ≤ runCount (q - 1) := by
    have h := hmin (2 ^ b * q - 1) (by omega) (by omega)
    rwa [hR1] at h
  rcases lt_or_ge u0 (2 ^ (b - 1)) with hu | hu
  · have hRa := runCount_block_lt b (q - 1) u0 hb1 hu0' hu
    rw [if_pos hq1par] at hRa
    omega
  · have hRa := runCount_block_ge b (q - 1) u0 hb1 hu0' hu
    rw [if_pos hq1par] at hRa
    have hpos : 1 ≤ runCount u0 := runCount_pos u0 hu0
    have hRu1 : runCount u0 = 1 := by omega
    have hc' : runCount (2 ^ b * (q - 1) + u0) = runCount (q - 1) := by omega
    obtain ⟨s, hs, hsu⟩ := runCount_one_iff.mp hRu1
    have hsb : s = b := mersenne_eq_of_interval hb1 hs (by omega) (by omega)
    have hu0eq : u0 = 2 ^ b - 1 := by rw [hsu, hsb]
    have hRe : runCount (2 ^ b * q + j) = runCount q + runCount j := by
      rcases lt_or_ge j (2 ^ (b - 1)) with hlt | hge
      · have h := runCount_block_lt b q j hb1 hj hlt
        rw [if_neg (by omega), Nat.add_zero] at h
        exact h
      · have h := runCount_block_ge b q j hb1 hj hge
        rw [if_neg (by omega), Nat.add_zero] at h
        omega
    have hRt : runCount (2 ^ b * q + 0) = runCount q := by
      have h := runCount_block_lt b q 0 hb1 (by omega) (by omega)
      rw [if_neg (by omega), Nat.add_zero, Nat.add_zero, runCount.eq_1] at h
      simpa using h
    have hct : runCount (2 ^ b * (q - 1) + u0) ≤ runCount q := by
      have h := hmin (2 ^ b * q) (by omega) (by omega)
      rwa [show 2 ^ b * q = 2 ^ b * q + 0 by omega, hRt] at h
    have hqeq : runCount q = runCount (q - 1) + 1 := by
      have := runCount_step hq; omega
    rw [hRe] at hbal
    omega

/-- The lower-type crossing analysis, `q` odd (proof6.md §1.2, case `q` odd). -/
lemma lower_cross_odd {b q u0 j : ℕ} (hb : 2 ≤ b) (hq : 1 ≤ q) (hq2 : q % 2 = 1)
    (hu0 : 1 ≤ u0) (hu0' : u0 < 2 ^ b) (hj : j < 2 ^ b) (hjn : j < u0)
    (hbal : runCount (2 ^ b * q + j) = runCount (2 ^ b * (q - 1) + u0))
    (hmin : ∀ t, 2 ^ b * (q - 1) + u0 ≤ t → t ≤ 2 ^ b * q + j →
      runCount (2 ^ b * (q - 1) + u0) ≤ runCount t) : False := by
  have hb1 : 1 ≤ b := by omega
  have hmul : 2 ^ b * q = 2 ^ b * (q - 1) + 2 ^ b := by
    calc
      2 ^ b * q = 2 ^ b * ((q - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ b * (q - 1) + 2 ^ b := by rw [Nat.mul_add, Nat.mul_one]
  have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
    calc
      2 ^ b = 2 ^ ((b - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (b - 1) := by rw [pow_succ]; ring
  have hp1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
  have hu0le : u0 ≤ 2 ^ b - 1 := by omega
  have h2bm1 : runCount (2 ^ b - 1) = 1 := by
    have h := runCount_mersenne (b - 1)
    rwa [show b - 1 + 1 = b by omega] at h
  have hq1par : (q - 1) % 2 = 0 := by omega
  have ht1 : 2 ^ b * q - 1 = 2 ^ b * (q - 1) + (2 ^ b - 1) := by omega
  have hR1 : runCount (2 ^ b * q - 1) = runCount (q - 1) + 1 := by
    have hge : 2 ^ (b - 1) ≤ 2 ^ b - 1 := by omega
    have hlt : 2 ^ b - 1 < 2 ^ b := by omega
    have h := runCount_block_ge b (q - 1) (2 ^ b - 1) hb1 hlt hge
    rw [if_neg (by omega), h2bm1] at h
    rw [ht1]
    omega
  have hcR : runCount (2 ^ b * (q - 1) + u0) ≤ runCount (q - 1) + 1 := by
    have h := hmin (2 ^ b * q - 1) (by omega) (by omega)
    rwa [hR1] at h
  have hRa : runCount (2 ^ b * (q - 1) + u0) = runCount (q - 1) + runCount u0 := by
    rcases lt_or_ge u0 (2 ^ (b - 1)) with hu | hu
    · have h := runCount_block_lt b (q - 1) u0 hb1 hu0' hu
      rw [if_neg (by omega), Nat.add_zero] at h
      exact h
    · have h := runCount_block_ge b (q - 1) u0 hb1 hu0' hu
      rw [if_neg (by omega), Nat.add_zero] at h
      omega
  have hpos : 1 ≤ runCount u0 := runCount_pos u0 hu0
  have hRu1 : runCount u0 = 1 := by omega
  have hRt : runCount (2 ^ b * q + 0) = runCount q + 1 := by
    have h := runCount_block_lt b q 0 hb1 (by omega) (by omega)
    rw [if_pos hq2, Nat.add_zero, runCount.eq_1] at h
    simpa using h
  have hct : runCount (2 ^ b * (q - 1) + u0) ≤ runCount q + 1 := by
    have h := hmin (2 ^ b * q) (by omega) (by omega)
    rw [show 2 ^ b * q = 2 ^ b * q + 0 by omega, hRt] at h
    exact h
  have hqeq : runCount q = runCount (q - 1) + 1 := by
    have := runCount_step hq; omega
  have hc' : runCount (2 ^ b * (q - 1) + u0) = runCount q := by omega
  rcases lt_or_ge j (2 ^ (b - 1)) with hjlt | hjge
  · have hRe := runCount_block_lt b q j hb1 hj hjlt
    rw [if_pos hq2] at hRe
    omega
  · have hRe := runCount_block_ge b q j hb1 hj hjge
    rw [if_pos hq2] at hRe
    have hRj1 : runCount j = 1 := by omega
    obtain ⟨s2, hs2, hsu2⟩ := runCount_one_iff.mp hRj1
    have hsb2 : s2 = b := mersenne_eq_of_interval hb1 hs2 (by omega) (by omega)
    have hjeq : j = 2 ^ b - 1 := by rw [hsu2, hsb2]
    omega

lemma lower_cross_false {b q u0 j : ℕ} (hb : 2 ≤ b) (hq : 1 ≤ q)
    (hu0 : 1 ≤ u0) (hu0' : u0 < 2 ^ b) (hj : j < 2 ^ b) (hjn : j < u0)
    (hbal : runCount (2 ^ b * q + j) = runCount (2 ^ b * (q - 1) + u0))
    (hmin : ∀ t, 2 ^ b * (q - 1) + u0 ≤ t → t ≤ 2 ^ b * q + j →
      runCount (2 ^ b * (q - 1) + u0) ≤ runCount t) : False := by
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · exact lower_cross_even hb hq h hu0 hu0' hj hjn hbal hmin
  · exact lower_cross_odd hb hq h hu0 hu0' hj hjn hbal hmin

/-- **Lemma H (lower type)**: a lower-bound Dyck window of length `n` with
`2^(b-1) ≤ n < 2^b` does not cross a `2^b` block boundary (proof6.md §1.2). -/
lemma lower_no_cross {a n b : ℕ} (hb : 2 ≤ b) (hn : 2 ^ (b - 1) ≤ n) (hn2 : n < 2 ^ b)
    (hbal : bal (a + n) = bal a) (hmin : ∀ j ≤ n, bal a ≤ bal (a + j)) :
    a / 2 ^ b = (a + n) / 2 ^ b := by
  by_contra hne
  have hp : 0 < 2 ^ b := Nat.pow_pos (by norm_num)
  have hle1 : a / 2 ^ b ≤ (a + n) / 2 ^ b := Nat.div_le_div_right (by omega)
  set q := a / 2 ^ b + 1 with hqdef
  have hlt : a / 2 ^ b < (a + n) / 2 ^ b := Nat.lt_of_le_of_ne hle1 hne
  have hqle : q ≤ (a + n) / 2 ^ b := Nat.succ_le_iff.mpr hlt
  have hq : 1 ≤ q := by simp [hqdef]
  have hdecomp' : 2 ^ b * (q - 1) + a % 2 ^ b = a := by
    have h := Nat.div_add_mod a (2 ^ b)
    have hq1 : q - 1 = a / 2 ^ b := by omega
    rw [hq1]
    exact h
  set u0 := a % 2 ^ b with hu0def
  have hdecomp : a = 2 ^ b * (q - 1) + u0 := hdecomp'.symm
  have hu0' : u0 < 2 ^ b := by rw [hu0def]; exact Nat.mod_lt _ hp
  have hmul : 2 ^ b * q = 2 ^ b * (q - 1) + 2 ^ b := by
    calc
      2 ^ b * q = 2 ^ b * ((q - 1) + 1) := by
        have hq1 : q - 1 + 1 = q := by omega
        exact congrArg (fun t => 2 ^ b * t) hq1.symm
      _ = 2 ^ b * (q - 1) + 2 ^ b := by rw [Nat.mul_add, Nat.mul_one]
  have hlt_a : a < 2 ^ b * q := by
    rw [hdecomp, hmul]
    omega
  have hcross : 2 ^ b * q ≤ a + n := by
    have h1 : 2 ^ b * ((a + n) / 2 ^ b) ≤ a + n := by
      rw [mul_comm]
      exact Nat.div_mul_le_self (a + n) (2 ^ b)
    have h2 : 2 ^ b * q ≤ 2 ^ b * ((a + n) / 2 ^ b) := Nat.mul_le_mul_left _ hqle
    exact le_trans h2 h1
  have hu0pos : 1 ≤ u0 := by
    by_contra h0
    have h0' : u0 = 0 := by omega
    have : a + n < 2 ^ b * q := by omega
    omega
  set j := (a + n) - 2 ^ b * q with hjdef
  have hend : a + n = 2 ^ b * q + j := by omega
  have hn_eq : n = 2 ^ b + j - u0 := by omega
  have hjn : j < u0 := by omega
  have hjlt : j < 2 ^ b := by
    have : a + n < 2 ^ b * q + 2 ^ b := by omega
    omega
  have hbal' : runCount (2 ^ b * q + j) = runCount (2 ^ b * (q - 1) + u0) := by
    have h1 : (runCount (a + n) : ℤ) = (runCount a : ℤ) := by
      rw [runCount_cast_bal, runCount_cast_bal]
      exact hbal
    have h2 : runCount (a + n) = runCount a := by exact_mod_cast h1
    rwa [hend, hdecomp] at h2
  have hmin' : ∀ t, 2 ^ b * (q - 1) + u0 ≤ t → t ≤ 2 ^ b * q + j →
      runCount (2 ^ b * (q - 1) + u0) ≤ runCount t := by
    intro t ht1 ht2
    have h1 : bal a ≤ bal t := by
      have h := hmin (t - a) (by omega)
      rwa [show a + (t - a) = t by omega] at h
    have h2 : (runCount a : ℤ) ≤ (runCount t : ℤ) := by
      rw [runCount_cast_bal, runCount_cast_bal]
      exact h1
    have h3 : runCount a ≤ runCount t := by exact_mod_cast h2
    rwa [hdecomp] at h3
  exact lower_cross_false hb hq hu0pos hu0' hjlt hjn hbal' hmin'

/-- In a block with `q-1` even, points after the block start have `R > R(q-1)`. -/
lemma runCount_left_strict {b q u0 t : ℕ} (hb : 1 ≤ b) (hu0 : 1 ≤ u0) (hu0' : u0 < 2 ^ b)
    (hq2 : (q - 1) % 2 = 0) (ht1 : 2 ^ b * (q - 1) + u0 ≤ t) (ht2 : t < 2 ^ b * q) :
    runCount (q - 1) + 1 ≤ runCount t := by
  have hqpos : 1 ≤ q := by
    by_contra hq
    have hq0 : q = 0 := by omega
    have : t < 0 := by simpa [hq0] using ht2
    omega
  have hmul : 2 ^ b * q = 2 ^ b * (q - 1) + 2 ^ b := by
    calc
      2 ^ b * q = 2 ^ b * ((q - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ b * (q - 1) + 2 ^ b := by rw [Nat.mul_add, Nat.mul_one]
  set u := t - 2 ^ b * (q - 1) with hu
  have ht : t = 2 ^ b * (q - 1) + u := by omega
  have hu_lt : u < 2 ^ b := by
    have h : t < 2 ^ b * (q - 1) + 2 ^ b := by rwa [← hmul]
    omega
  have hu_ge : u0 ≤ u := by
    have ht1' : 2 ^ b * (q - 1) + u0 ≤ 2 ^ b * (q - 1) + u := by rwa [← ht]
    exact Nat.add_le_add_iff_left.mp ht1'
  by_contra hcon
  push_neg at hcon
  have hcon' : runCount (2 ^ b * (q - 1) + u) ≤ runCount (q - 1) := by
    have ht' : runCount t < runCount (q - 1) + 1 := hcon
    rw [ht] at ht'
    omega
  have hmin := runCount_block_min_le b (q - 1) u hb hu_lt
  have hEq : runCount (2 ^ b * (q - 1) + u) = runCount (q - 1) := le_antisymm hcon' hmin
  have hres := runCount_block_eq_min b (q - 1) u hb hu_lt hEq
  rcases hres with ⟨_, h0⟩ | ⟨hodd, _⟩
  · rw [ht, h0] at ht1
    omega
  · exact (by omega : (q - 1) % 2 ≠ 1) hodd

/-- In a block with `q` odd, right-block points before the block end have `R > R(q)`. -/
lemma runCount_right_strict {b q j t : ℕ} (hb : 1 ≤ b) (hj : j < 2 ^ b - 1) (hq2 : q % 2 = 1)
    (ht1 : 2 ^ b * q ≤ t) (ht2 : t ≤ 2 ^ b * q + j) : runCount q + 1 ≤ runCount t := by
  set j2 := t - 2 ^ b * q with hj2
  have hj2le : j2 ≤ j := by omega
  have hj2lt : j2 < 2 ^ b := by omega
  have ht : t = 2 ^ b * q + j2 := by omega
  by_contra hcon
  push_neg at hcon
  have hmin := runCount_block_min_le b q j2 hb hj2lt
  have hEq : runCount (2 ^ b * q + j2) = runCount q := by
    have ht' : runCount t = runCount (2 ^ b * q + j2) := by rw [← ht]
    omega
  have hres := runCount_block_eq_min b q j2 hb hj2lt hEq
  rcases hres with ⟨heven, _⟩ | ⟨_, hlast⟩
  · exact (by omega : q % 2 ≠ 0) heven
  · omega

/-! ### Upper-type crossing analysis (proof6.md §1.4) -/

/-- Depth bound for an upper-type window crossing one block boundary, `q` even. -/
lemma upper_cross_even {b q u0 j : ℕ} (hb : 2 ≤ b) (hq : 1 ≤ q) (hq2 : q % 2 = 0)
    (hu0 : 1 ≤ u0) (hu0' : u0 < 2 ^ b) (hj : j < 2 ^ b) (hjn : j < u0)
    (hbal : runCount (2 ^ b * q + j) = runCount (2 ^ b * (q - 1) + u0)) :
    ∀ t, 2 ^ b * (q - 1) + u0 ≤ t → t ≤ 2 ^ b * q + j →
      runCount (2 ^ b * (q - 1) + u0) ≤ runCount t + (b - 1) := by
  have hb1 : 1 ≤ b := by omega
  have hmul : 2 ^ b * q = 2 ^ b * (q - 1) + 2 ^ b := by
    calc
      2 ^ b * q = 2 ^ b * ((q - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ b * (q - 1) + 2 ^ b := by rw [Nat.mul_add, Nat.mul_one]
  have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
    calc
      2 ^ b = 2 ^ ((b - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (b - 1) := by rw [pow_succ]; ring
  have hp1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
  have hAle : 2 ^ (b - 1) ≤ A b := pow_half_le_A hb1
  have hAlow : A (b - 1) < 2 ^ (b - 1) := A_lt_two_pow (b - 1)
  set c := runCount (2 ^ b * (q - 1) + u0) with hc
  set d := runCount (q - 1) with hd
  set e1 := runCount q with he1
  have hca : c ≤ d + b := by rw [hc, hd]; exact runCount_block_le_max b (q - 1) u0 hb1 hu0'
  have hce : c ≤ e1 + b := by
    change runCount (2 ^ b * (q - 1) + u0) ≤ e1 + b
    have hb := runCount_block_le_max b q j hb1 hj
    rwa [hbal] at hb
  have hleft : ∀ s, 2 ^ b * (q - 1) + u0 ≤ s → s < 2 ^ b * q → d ≤ runCount s := by
    intro s hs1 hs2
    have h := runCount_block_min_le b (q - 1) (s - 2 ^ b * (q - 1)) hb1 (by omega)
    have hs : s = 2 ^ b * (q - 1) + (s - 2 ^ b * (q - 1)) := by omega
    rw [← hs] at h
    rw [hd]
    exact h
  have hright : ∀ s, 2 ^ b * q ≤ s → s ≤ 2 ^ b * q + j → e1 ≤ runCount s := by
    intro s hs1 hs2
    have h := runCount_block_min_le b q (s - 2 ^ b * q) hb1 (by omega)
    have hs : s = 2 ^ b * q + (s - 2 ^ b * q) := by omega
    rw [← hs] at h
    rw [he1]
    exact h
  have hq1par : (q - 1) % 2 = 1 := by omega
  have hRe : runCount (2 ^ b * q + j) = e1 + runCount j := by
    rcases lt_or_ge j (2 ^ (b - 1)) with hjlt | hjge
    · have h := runCount_block_lt b q j hb1 hj hjlt
      rw [if_neg (by omega), Nat.add_zero] at h
      rw [he1]; exact h
    · have h := runCount_block_ge b q j hb1 hj hjge
      rw [if_neg (by omega), Nat.add_zero] at h
      rw [he1]; omega
  intro t ht1 ht2
  rcases runCount_step hq with hA | hB
  · by_cases hc1 : c ≤ d + (b - 1)
    · have htlow : d ≤ runCount t := by
        rcases lt_or_ge t (2 ^ b * q) with hL | hR
        · exact hleft t ht1 hL
        · have h := hright t hR ht2; omega
      omega
    · push_neg at hc1
      have hcb : c = d + b := by omega
      have hRj : runCount j = b - 1 := by
        rw [hRe] at hbal
        omega
      rcases lt_or_ge u0 (2 ^ (b - 1)) with hu | hu
      · have h := runCount_block_lt b (q - 1) u0 hb1 hu0' hu
        rw [if_pos hq1par] at h
        have hRu : runCount u0 = b - 1 := by omega
        have huA : u0 = A (b - 1) := runCount_eq_A_of_lt (b - 1) u0 hu hRu
        have hjlt : j < 2 ^ (b - 1) := by omega
        have hja : j = A (b - 1) := runCount_eq_A_of_lt (b - 1) j hjlt hRj
        omega
      · have h := runCount_block_ge b (q - 1) u0 hb1 hu0' hu
        rw [if_pos hq1par] at h
        have hRu : runCount u0 = b + 1 := by omega
        have hle : runCount u0 ≤ b := runCount_lt_two_pow_le b u0 hu0'
        omega
  · by_cases hc1 : c ≤ e1 + (b - 1)
    · have htlow : e1 ≤ runCount t := by
        rcases lt_or_ge t (2 ^ b * q) with hL | hR
        · have h := hleft t ht1 hL; omega
        · exact hright t hR ht2
      omega
    · push_neg at hc1
      have hcb : c = e1 + b := by omega
      have hRjmax : runCount (2 ^ b * q + j) = e1 + b := by omega
      rw [he1] at hRjmax
      have hjeq : j = A b := by
        have h := runCount_block_eq_max b q j hb1 hj hRjmax
        rcases h with ⟨_, h'⟩ | ⟨hodd, _⟩
        · exact h'
        · exact absurd hodd (by omega)
      rcases lt_or_ge u0 (2 ^ (b - 1)) with hu | hu
      · have h := runCount_block_lt b (q - 1) u0 hb1 hu0' hu
        rw [if_pos hq1par] at h
        have hRu : runCount u0 = b - 2 := by omega
        omega
      · have h := runCount_block_ge b (q - 1) u0 hb1 hu0' hu
        rw [if_pos hq1par] at h
        have hRu : runCount u0 = b := by omega
        have huA : u0 = A b := runCount_eq_A_of_lt b u0 hu0' hRu
        omega

/-- Depth bound for an upper-type window crossing one block boundary, `q` odd. -/
lemma upper_cross_odd {b q u0 j : ℕ} (hb : 2 ≤ b) (hq : 1 ≤ q) (hq2 : q % 2 = 1)
    (hu0 : 1 ≤ u0) (hu0' : u0 < 2 ^ b) (hj : j < 2 ^ b) (hjn : j < u0)
    (hbal : runCount (2 ^ b * q + j) = runCount (2 ^ b * (q - 1) + u0)) :
    ∀ t, 2 ^ b * (q - 1) + u0 ≤ t → t ≤ 2 ^ b * q + j →
      runCount (2 ^ b * (q - 1) + u0) ≤ runCount t + (b - 1) := by
  have hb1 : 1 ≤ b := by omega
  have hmul : 2 ^ b * q = 2 ^ b * (q - 1) + 2 ^ b := by
    calc
      2 ^ b * q = 2 ^ b * ((q - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ b * (q - 1) + 2 ^ b := by rw [Nat.mul_add, Nat.mul_one]
  have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
    calc
      2 ^ b = 2 ^ ((b - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (b - 1) := by rw [pow_succ]; ring
  have hp1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
  have hAle : 2 ^ (b - 1) ≤ A b := pow_half_le_A hb1
  set c := runCount (2 ^ b * (q - 1) + u0) with hc
  set d := runCount (q - 1) with hd
  set e1 := runCount q with he1
  have hca : c ≤ d + b := by rw [hc, hd]; exact runCount_block_le_max b (q - 1) u0 hb1 hu0'
  have hce : c ≤ e1 + b := by
    change runCount (2 ^ b * (q - 1) + u0) ≤ e1 + b
    have hb := runCount_block_le_max b q j hb1 hj
    rwa [hbal] at hb
  have hq1par : (q - 1) % 2 = 0 := by omega
  have hRa : c = d + runCount u0 := by
    rcases lt_or_ge u0 (2 ^ (b - 1)) with hu | hu
    · have h := runCount_block_lt b (q - 1) u0 hb1 hu0' hu
      rw [if_neg (by omega), Nat.add_zero] at h
      rw [hc]; rw [hd]; exact h
    · have h := runCount_block_ge b (q - 1) u0 hb1 hu0' hu
      rw [if_neg (by omega), Nat.add_zero] at h
      rw [hc, hd]; omega
  have hleft : ∀ s, 2 ^ b * (q - 1) + u0 ≤ s → s < 2 ^ b * q → d ≤ runCount s := by
    intro s hs1 hs2
    have h := runCount_block_min_le b (q - 1) (s - 2 ^ b * (q - 1)) hb1 (by omega)
    have hs : s = 2 ^ b * (q - 1) + (s - 2 ^ b * (q - 1)) := by omega
    rw [← hs] at h
    rw [hd]
    exact h
  have hright : ∀ s, 2 ^ b * q ≤ s → s ≤ 2 ^ b * q + j → e1 ≤ runCount s := by
    intro s hs1 hs2
    have h := runCount_block_min_le b q (s - 2 ^ b * q) hb1 (by omega)
    have hs : s = 2 ^ b * q + (s - 2 ^ b * q) := by omega
    rw [← hs] at h
    rw [he1]
    exact h
  have hleft_strict : ∀ s, 2 ^ b * (q - 1) + u0 ≤ s → s < 2 ^ b * q → d + 1 ≤ runCount s :=
    fun s hs1 hs2 => runCount_left_strict hb1 hu0 hu0' hq1par hs1 hs2
  intro t ht1 ht2
  rcases runCount_step hq with hA | hB
  · by_cases hc1 : c ≤ d + (b - 1)
    · have htlow : d ≤ runCount t := by
        rcases lt_or_ge t (2 ^ b * q) with hL | hR
        · exact hleft t ht1 hL
        · have h := hright t hR ht2; omega
      omega
    · push_neg at hc1
      have hcb : c = d + b := by omega
      have hRau' : runCount (2 ^ b * (q - 1) + u0) = runCount (q - 1) + b := by omega
      have huA : u0 = A b := by
        have h := runCount_block_eq_max b (q - 1) u0 hb1 hu0' hRau'
        rcases h with ⟨_, h'⟩ | ⟨hodd, _⟩
        · exact h'
        · exact absurd hodd (by omega)
      have htlow : d + 1 ≤ runCount t := by
        rcases lt_or_ge t (2 ^ b * q) with hL | hR
        · exact hleft_strict t ht1 hL
        · have h := hright t hR ht2; omega
      omega
  · by_cases hc1 : c ≤ e1 + (b - 1)
    · have htlow : e1 ≤ runCount t := by
        rcases lt_or_ge t (2 ^ b * q) with hL | hR
        · have h := hleft t ht1 hL; omega
        · exact hright t hR ht2
      omega
    · push_neg at hc1
      have hcb : c = e1 + b := by omega
      have hRjmax : runCount (2 ^ b * q + j) = e1 + b := by omega
      rw [he1] at hRjmax
      have hjeq : j = A (b - 1) := by
        have h := runCount_block_eq_max b q j hb1 hj hRjmax
        rcases h with ⟨heven, _⟩ | ⟨_, h'⟩
        · exact absurd heven (by omega)
        · exact h'
      have hjlt2 : j < 2 ^ b - 1 := by
        have h := A_lt_two_pow (b - 1)
        omega
      have htlow : d ≤ runCount t := by
        rcases lt_or_ge t (2 ^ b * q) with hL | hR
        · exact hleft t ht1 hL
        · have h := runCount_right_strict hb1 hjlt2 hq2 hR (by omega)
          omega
      omega

lemma upper_cross_bound {b q u0 j : ℕ} (hb : 2 ≤ b) (hq : 1 ≤ q)
    (hu0 : 1 ≤ u0) (hu0' : u0 < 2 ^ b) (hj : j < 2 ^ b) (hjn : j < u0)
    (hbal : runCount (2 ^ b * q + j) = runCount (2 ^ b * (q - 1) + u0)) :
    ∀ t, 2 ^ b * (q - 1) + u0 ≤ t → t ≤ 2 ^ b * q + j →
      runCount (2 ^ b * (q - 1) + u0) ≤ runCount t + (b - 1) := by
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · exact upper_cross_even hb hq h hu0 hu0' hj hjn hbal
  · exact upper_cross_odd hb hq h hu0 hu0' hj hjn hbal

/-- Upper-type window contained in a single block: `depth ≤ b - 1` at every point. -/
lemma upper_same_block {a n b j : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hsame : a / 2 ^ b = (a + n) / 2 ^ b) (hbal : bal (a + n) = bal a) (hj : j ≤ n) :
    bal a - (b - 1) ≤ bal (a + j) := by
  by_contra hcon
  push_neg at hcon
  have hlt : runCount (a + j) + b ≤ runCount a := by
    have hbk : ((b : ℤ)) = ((b - 1 : ℕ) : ℤ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b)]
      push_cast
      ring
    have h1 : (runCount (a + j) : ℤ) + (b : ℤ) ≤ (runCount a : ℤ) := by
      rw [runCount_cast_bal, runCount_cast_bal, hbk]
      omega
    exact_mod_cast h1
  have hp : 0 < 2 ^ b := Nat.pow_pos (by norm_num)
  set v := a + j with hv
  set q := a / 2 ^ b with hq
  set u0 := a % 2 ^ b with hu0
  set w := v % 2 ^ b with hw
  have ha : a = 2 ^ b * q + u0 := (Nat.div_add_mod a (2 ^ b)).symm
  have haq : v / 2 ^ b = q := by
    have h1 : a / 2 ^ b ≤ v / 2 ^ b := Nat.div_le_div_right (by omega)
    have h2 : v / 2 ^ b ≤ (a + n) / 2 ^ b := Nat.div_le_div_right (by omega)
    omega
  have hvq : v = 2 ^ b * q + w := by
    have h := Nat.div_add_mod v (2 ^ b)
    rw [haq] at h
    omega
  have hu0' : u0 < 2 ^ b := by rw [hu0]; exact Nat.mod_lt _ hp
  have hw' : w < 2 ^ b := by rw [hw]; exact Nat.mod_lt _ hp
  have hb1 : 1 ≤ b := by omega
  have hca : runCount a ≤ runCount q + b := by
    rw [ha]; exact runCount_block_le_max b q u0 hb1 hu0'
  have hcw : runCount q ≤ runCount v := by
    rw [hvq]; exact runCount_block_min_le b q w hb1 hw'
  have hcv : runCount v ≤ runCount q + b := by
    rw [hvq]; exact runCount_block_le_max b q w hb1 hw'
  have hreq : runCount a = runCount q + b := by omega
  have heq : a + n = 2 ^ b * q + ((a + n) % 2 ^ b) := by
    have h := Nat.div_add_mod (a + n) (2 ^ b)
    rw [← hsame] at h
    omega
  have hEqe : runCount (a + n) = runCount q + b := by
    have h1 : (runCount (a + n) : ℤ) = (runCount a : ℤ) := by
      rw [runCount_cast_bal, runCount_cast_bal]
      exact hbal
    have h2 : runCount (a + n) = runCount a := by exact_mod_cast h1
    omega
  have hwe : (a + n) % 2 ^ b < 2 ^ b := Nat.mod_lt _ hp
  have hreq' : runCount (2 ^ b * q + u0) = runCount q + b := by rwa [← ha]
  rw [heq] at hEqe
  rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
  · have hua : u0 = A b := by
      have h := runCount_block_eq_max b q u0 hb1 hu0' hreq'
      rcases h with ⟨_, h'⟩ | ⟨hodd, _⟩
      · exact h'
      · exact absurd hodd (by omega)
    have hea : (a + n) % 2 ^ b = A b := by
      have h := runCount_block_eq_max b q ((a + n) % 2 ^ b) hb1 hwe hEqe
      rcases h with ⟨_, h'⟩ | ⟨hodd, _⟩
      · exact h'
      · exact absurd hodd (by omega)
    have : a + n = a := by omega
    omega
  · have hua : u0 = A (b - 1) := by
      have h := runCount_block_eq_max b q u0 hb1 hu0' hreq'
      rcases h with ⟨heven, _⟩ | ⟨_, h'⟩
      · exact absurd heven (by omega)
      · exact h'
    have hea : (a + n) % 2 ^ b = A (b - 1) := by
      have h := runCount_block_eq_max b q ((a + n) % 2 ^ b) hb1 hwe hEqe
      rcases h with ⟨heven, _⟩ | ⟨_, h'⟩
      · exact absurd heven (by omega)
      · exact h'
    have : a + n = a := by omega
    omega

/-- §1.3: depth bound for a lower-type window (window contained in one block). -/
lemma lower_winMax_le {a n b : ℕ} (hb : 2 ≤ b) (hn : 2 ^ (b - 1) ≤ n) (hn2 : n < 2 ^ b)
    (hbal : bal (a + n) = bal a) (hmin : ∀ j ≤ n, bal a ≤ bal (a + j)) :
    winMax a n ≤ bal a + (b - 1) := by
  refine winMax_le a n _ fun j hj => ?_
  by_contra hcon
  push_neg at hcon
  have hlt : runCount a + b ≤ runCount (a + j) := by
    have h1 : (runCount a : ℤ) + b ≤ (runCount (a + j) : ℤ) := by
      rw [runCount_cast_bal, runCount_cast_bal]
      push_cast
      omega
    exact_mod_cast h1
  have hp : 0 < 2 ^ b := Nat.pow_pos (by norm_num)
  have hb1 : 1 ≤ b := by omega
  have hcross := lower_no_cross hb hn hn2 hbal hmin
  set q := a / 2 ^ b with hq
  set u0 := a % 2 ^ b with hu0
  set v := a + j with hv
  set w := v % 2 ^ b with hw
  have ha : a = 2 ^ b * q + u0 := (Nat.div_add_mod a (2 ^ b)).symm
  have hvq : v = 2 ^ b * q + w := by
    have h := Nat.div_add_mod v (2 ^ b)
    have hvq2 : v / 2 ^ b = q := by
      have h1 : a / 2 ^ b ≤ v / 2 ^ b := Nat.div_le_div_right (by omega)
      have h2 : v / 2 ^ b ≤ (a + n) / 2 ^ b := Nat.div_le_div_right (by omega)
      omega
    rw [hvq2] at h
    omega
  have hu0' : u0 < 2 ^ b := by rw [hu0]; exact Nat.mod_lt _ hp
  have hw' : w < 2 ^ b := by rw [hw]; exact Nat.mod_lt _ hp
  have hca : runCount a ≤ runCount q + b := by
    rw [ha]; exact runCount_block_le_max b q u0 hb1 hu0'
  have hcw : runCount q ≤ runCount v := by
    rw [hvq]; exact runCount_block_min_le b q w hb1 hw'
  have hcwa : runCount q ≤ runCount a := by
    rw [ha]; exact runCount_block_min_le b q u0 hb1 hu0'
  have hcv : runCount v ≤ runCount q + b := by
    rw [hvq]; exact runCount_block_le_max b q w hb1 hw'
  have hreq : runCount a = runCount q := by omega
  have hrveq : runCount v = runCount q + b := by omega
  set w := (a + n) % 2 ^ b with hwdef
  have hwe : w < 2 ^ b := Nat.mod_lt _ hp
  have heq : a + n = 2 ^ b * q + w := by
    have h := Nat.div_add_mod (a + n) (2 ^ b)
    rw [← hcross] at h
    exact h.symm
  have hEqe : runCount (a + n) = runCount q := by
    have h1 : (runCount (a + n) : ℤ) = (runCount a : ℤ) := by
      rw [runCount_cast_bal, runCount_cast_bal]
      exact hbal
    have h2 : runCount (a + n) = runCount a := by exact_mod_cast h1
    omega
  have hreq' : runCount (2 ^ b * q + u0) = runCount q := by rwa [← ha]
  rw [heq] at hEqe
  rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
  · have hua : u0 = 0 := by
      have h := runCount_block_eq_min b q u0 hb1 hu0' hreq'
      rcases h with ⟨_, h'⟩ | ⟨hodd, _⟩
      · exact h'
      · exact absurd hodd (by omega)
    have hea : w = 0 := by
      have h := runCount_block_eq_min b q w hb1 hwe hEqe
      rcases h with ⟨_, h'⟩ | ⟨hodd, _⟩
      · exact h'
      · exact absurd hodd (by omega)
    have : a + n = a := by omega
    have hnpos : 0 < n := by
      have hp' : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
      omega
    have hn0 : n = 0 := by omega
    omega
  · have hua : u0 = 2 ^ b - 1 := by
      have h := runCount_block_eq_min b q u0 hb1 hu0' hreq'
      rcases h with ⟨heven, _⟩ | ⟨_, h'⟩
      · exact absurd heven (by omega)
      · exact h'
    have hjv : j = 0 := by omega
    have hva : v = a := by omega
    rw [hva] at hlt
    omega

/-- §1.4: depth bound for an upper-type window (no crossing or one crossing). -/
lemma upper_winMin_ge {a n b : ℕ} (hb : 2 ≤ b) (hn : 2 ^ (b - 1) ≤ n) (hn2 : n < 2 ^ b)
    (hbal : bal (a + n) = bal a) :
    bal a - (b - 1) ≤ winMin a n := by
  refine le_winMin a n _ fun j hj => ?_
  have hp1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
  have hjle : j ≤ n := hj
  by_cases hsame : a / 2 ^ b = (a + n) / 2 ^ b
  · exact upper_same_block hb (by omega) hsame hbal hj
  · have hp : 0 < 2 ^ b := Nat.pow_pos (by norm_num)
    have hle1 : a / 2 ^ b ≤ (a + n) / 2 ^ b := Nat.div_le_div_right (by omega)
    set q := a / 2 ^ b + 1 with hqdef
    have hlt : a / 2 ^ b < (a + n) / 2 ^ b := Nat.lt_of_le_of_ne hle1 hsame
    have hqle : q ≤ (a + n) / 2 ^ b := Nat.succ_le_iff.mpr hlt
    have hblocks : q ≤ (a + n) / 2 ^ b := hqle
    have hq : 1 ≤ q := by simp [hqdef]
    have hmul : 2 ^ b * q = 2 ^ b * (q - 1) + 2 ^ b := by
      calc
        2 ^ b * q = 2 ^ b * ((q - 1) + 1) := by
          have hq1 : q - 1 + 1 = q := by omega
          exact congrArg (fun t => 2 ^ b * t) hq1.symm
        _ = 2 ^ b * (q - 1) + 2 ^ b := by rw [Nat.mul_add, Nat.mul_one]
    have hdecomp' : 2 ^ b * (q - 1) + a % 2 ^ b = a := by
      have h := Nat.div_add_mod a (2 ^ b)
      have hq1 : q - 1 = a / 2 ^ b := by omega
      rw [hq1]
      exact h
    set u0 := a % 2 ^ b with hu0def
    have hdecomp : a = 2 ^ b * (q - 1) + u0 := hdecomp'.symm
    have hu0' : u0 < 2 ^ b := by rw [hu0def]; exact Nat.mod_lt _ hp
    have hmul' : 2 ^ b * (q - 1) + 2 ^ b = 2 ^ b * q := hmul.symm
    have hlt_a : a < 2 ^ b * q := by
      have hp' : 0 < 2 ^ b := Nat.pow_pos (by norm_num)
      rw [hdecomp, hmul]
      exact Nat.add_lt_add_left hu0' _
    have hcross : 2 ^ b * q ≤ a + n := by
      have h1 : 2 ^ b * ((a + n) / 2 ^ b) ≤ a + n := by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self (a + n) (2 ^ b)
      have h2 : 2 ^ b * q ≤ 2 ^ b * ((a + n) / 2 ^ b) := Nat.mul_le_mul_left _ hqle
      exact le_trans h2 h1
    have hu0pos : 1 ≤ u0 := by
      by_contra h0
      have h0' : u0 = 0 := by omega
      have : a + n < 2 ^ b * q := by omega
      omega
    set j2 := (a + n) - 2 ^ b * q with hjdef
    have hend : a + n = 2 ^ b * q + j2 := by omega
    have hn_eq : n = 2 ^ b + j2 - u0 := by omega
    have hjn : j2 < u0 := by
      by_contra h
      have hu0j : u0 ≤ j2 := by omega
      have hn' : n = 2 ^ b + (j2 - u0) := by omega
      have : 2 ^ b ≤ n := by omega
      omega
    have hj2lt : j2 < 2 ^ b := by
      have : a + n < 2 ^ b * q + 2 ^ b := by omega
      omega
    have hbal' : runCount (2 ^ b * q + j2) = runCount (2 ^ b * (q - 1) + u0) := by
      have h1 : (runCount (a + n) : ℤ) = (runCount a : ℤ) := by
        rw [runCount_cast_bal, runCount_cast_bal]
        exact hbal
      have h2 : runCount (a + n) = runCount a := by exact_mod_cast h1
      rwa [hend, hdecomp] at h2
    have hmain := upper_cross_bound hb hq hu0pos hu0' hj2lt hjn hbal'
    have hnat : runCount a ≤ runCount (a + j) + (b - 1) := by
      have h := hmain (a + j) (by omega) (by omega)
      rw [hdecomp] at h ⊢
      exact h
    have h1 : (runCount a : ℤ) ≤ (runCount (a + j) : ℤ) + ((b - 1 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [runCount_cast_bal, runCount_cast_bal] at h1
    have hbk : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b)]
      norm_num
    rw [hbk] at h1
    linarith

/-- **Theorem 1 (upper bound, proof6.md §1.5)**: every Dyck window of length `n ≥ 2`, in
either orientation, has nesting depth at most `⌊log₂ n⌋`. -/
theorem depth_le_log (a n : ℕ) (hn : 2 ≤ n)
    (h : IsDyck (fac a n) ∨ IsDyck ((fac a n).map not)) :
    depth a n ≤ (Nat.log 2 n : ℤ) := by
  set b := Nat.size n with hbdef
  have hb : 2 ≤ b := by
    have h2 : Nat.size 2 ≤ b := by
      rw [hbdef]
      exact Nat.size_le_size hn
    have h3 : Nat.size 2 = 2 := by rfl
    omega
  have hn1 : 2 ^ (b - 1) ≤ n := by
    rw [hbdef]
    exact Nat.lt_size.mp (by have := Nat.size_pos.mpr (by omega : 0 < n); omega)
  have hn2 : n < 2 ^ b := by
    rw [hbdef]
    exact Nat.lt_size_self n
  have hlog : Nat.log 2 n = b - 1 := by
    have h2 : n < 2 ^ (b - 1 + 1) := by
      rw [show b - 1 + 1 = b by omega]
      exact hn2
    exact Nat.log_eq_of_pow_le_of_lt_pow hn1 h2
  rw [hlog]
  rcases h with hlow | hup
  · rw [isDyck_fac_iff] at hlow
    obtain ⟨hbal, hmin⟩ := hlow
    have hwm : winMax a n ≤ bal a + (b - 1) := lower_winMax_le hb hn1 hn2 hbal hmin
    have hwmin : winMin a n = bal a := by
      refine le_antisymm (winMin_le_bal a n 0 (Nat.zero_le n)) ?_
      exact le_winMin a n (bal a) fun j hj => hmin j hj
    unfold depth
    rw [hwmin]
    have hbk : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b)]
      norm_num
    rw [hbk]
    linarith
  · rw [isDyck_fac_iff_not] at hup
    obtain ⟨hbal, hmax⟩ := hup
    have hwmin : bal a - (b - 1) ≤ winMin a n := upper_winMin_ge hb hn1 hn2 hbal
    have hwmax : winMax a n = bal a := by
      refine le_antisymm ?_ (bal_le_winMax a n 0 (Nat.zero_le n))
      exact winMax_le a n (bal a) fun j hj => hmax j hj
    unfold depth
    rw [hwmax]
    have hbk : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b)]
      norm_num
    rw [hbk]
    linarith

/-! ### §2.1: lower-type attainability for `n = 2^k - 2^i` -/

lemma A_mono_le {m n : ℕ} (h : m ≤ n) : A m ≤ A n := by
  induction h with
  | refl => exact le_rfl
  | step h ih =>
    exact le_trans ih (Nat.le_of_lt (A_mono _))

lemma two_pow_le_A_succ (i : ℕ) : 2 ^ i ≤ A (i + 1) := by
  unfold A
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
  have h2 : (2:ℕ) ^ (i + 1 + 1) = 4 * 2 ^ i := by
    rw [show i + 1 + 1 = i + 2 by ring]
    exact two_pow_add_two i
  rw [h2]
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by norm_num)
  omega

/-- §2.1: for `n = 2^k - 2^i` (`1 ≤ i < k`) the window starting at `a = 2^i - 1` is a
lower-type Dyck factor of depth `k - 1 = ⌊log₂ n⌋`. -/
lemma lower_witness (k i : ℕ) (hi : 1 ≤ i) (hik : i < k) :
    IsDyck (fac (2 ^ i - 1) (2 ^ k - 2 ^ i)) ∧
      depth (2 ^ i - 1) (2 ^ k - 2 ^ i) = ((k - 1 : ℕ) : ℤ) := by
  have hk2 : 2 ≤ k := by omega
  have hki : i + 1 ≤ k := by omega
  have hpik : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hik
  have hpi1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have ha_pos : 1 ≤ 2 ^ i - 1 := by
    have hi2 : 2 ≤ 2 ^ i := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi
      simpa using this
    omega
  have hsum : 2 ^ i - 1 + (2 ^ k - 2 ^ i) = 2 ^ k - 1 := by omega
  have hbala : bal (2 ^ i - 1) = 1 := by
    have h := bal_mersenne (i - 1)
    rwa [show i - 1 + 1 = i by omega] at h
  have hbaln : bal (2 ^ k - 1) = 1 := by
    have h := bal_mersenne (k - 1)
    rwa [show k - 1 + 1 = k by omega] at h
  have hbale : bal (2 ^ i - 1 + (2 ^ k - 2 ^ i)) = bal (2 ^ i - 1) := by
    rw [hsum, hbaln, hbala]
  have hmin : ∀ j ≤ 2 ^ k - 2 ^ i, bal (2 ^ i - 1) ≤ bal (2 ^ i - 1 + j) := by
    intro j hj
    rw [hbala]
    exact bal_pos _ (by omega)
  have hDyck : IsDyck (fac (2 ^ i - 1) (2 ^ k - 2 ^ i)) := by
    rw [isDyck_fac_iff]
    exact ⟨hbale, hmin⟩
  refine ⟨hDyck, ?_⟩
  have hwinMax_le : winMax (2 ^ i - 1) (2 ^ k - 2 ^ i) ≤ (k : ℤ) := by
    refine winMax_le _ _ _ fun j hj => ?_
    have hlt : 2 ^ i - 1 + j < 2 ^ k := by omega
    have h1 : runCount (2 ^ i - 1 + j) ≤ k := runCount_lt_two_pow_le k _ hlt
    have h3 : (runCount (2 ^ i - 1 + j) : ℤ) ≤ (k : ℤ) := by exact_mod_cast h1
    have h2 := runCount_cast_bal (2 ^ i - 1 + j)
    linarith
  have hAk : bal (A k) = (k : ℤ) := by
    have h := runCount_A k
    have h3 : (runCount (A k) : ℤ) = (k : ℤ) := by exact_mod_cast h
    have h2 := runCount_cast_bal (A k)
    linarith
  have hAin : 2 ^ i - 1 ≤ A k ∧ A k ≤ 2 ^ i - 1 + (2 ^ k - 2 ^ i) := by
    constructor
    · have h1 : 2 ^ i ≤ A (i + 1) := two_pow_le_A_succ i
      have h2 : A (i + 1) ≤ A k := A_mono_le hki
      omega
    · have h1 : A k < 2 ^ k := A_lt_two_pow k
      omega
  obtain ⟨hA1, hA2⟩ := hAin
  have hwinMax_ge : (k : ℤ) ≤ winMax (2 ^ i - 1) (2 ^ k - 2 ^ i) := by
    have hj : A k - (2 ^ i - 1) ≤ 2 ^ k - 2 ^ i := by omega
    have h := bal_le_winMax (2 ^ i - 1) (2 ^ k - 2 ^ i) (A k - (2 ^ i - 1)) hj
    have h2 : 2 ^ i - 1 + (A k - (2 ^ i - 1)) = A k := by omega
    rw [h2, hAk] at h
    linarith
  have hwinMin : winMin (2 ^ i - 1) (2 ^ k - 2 ^ i) = 1 := by
    refine le_antisymm ?_ ?_
    · have h := winMin_le_bal (2 ^ i - 1) (2 ^ k - 2 ^ i) 0 (Nat.zero_le _)
      rw [Nat.add_zero, hbala] at h
      exact h
    · refine le_winMin _ _ 1 fun j hj => ?_
      exact bal_pos _ (by omega)
  have hweq : winMax (2 ^ i - 1) (2 ^ k - 2 ^ i) = (k : ℤ) :=
    le_antisymm hwinMax_le hwinMax_ge
  unfold depth
  rw [hwinMin, hweq]
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  rw [hk1]

/-! ### The nesting-depth spectrum -/

/-- `Nest n d`: every Dyck factor of length `n` (lower or upper orientation) has depth at
most `d`, and some Dyck factor of length `n` attains depth `d`. -/
def Nest (n : ℕ) (d : ℤ) : Prop :=
  (∀ a, (IsDyck (fac a n) ∨ IsDyck ((fac a n).map not)) → depth a n ≤ d) ∧
  ∃ a, (IsDyck (fac a n) ∨ IsDyck ((fac a n).map not)) ∧ depth a n = d

/-- **Master theorem, A014707 spectrum**: for every `n = 2^k - 2^i` (`1 ≤ i < k`) the nesting
depth of Dyck factors of length `n` is exactly `⌊log₂ n⌋ = k - 1`. -/
theorem nest_lower (k i : ℕ) (hi : 1 ≤ i) (hik : i < k) :
    Nest (2 ^ k - 2 ^ i) (Nat.log 2 (2 ^ k - 2 ^ i)) := by
  have h2i : 2 ≤ 2 ^ i := by
    have h := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi
    simpa using h
  have hk : i + 1 ≤ k := by omega
  have hpk : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2ip : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have hn : 2 ≤ 2 ^ k - 2 ^ i := by omega
  have hlog : Nat.log 2 (2 ^ k - 2 ^ i) = k - 1 := by
    refine Nat.log_eq_of_pow_le_of_lt_pow (b := (2:ℕ)) (m := k - 1) (n := 2 ^ k - 2 ^ i) ?_ ?_
    · have h1 : 2 ^ i ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (k - 1) * 2 = 2 ^ k := by
        rw [← pow_succ]
        congr 1
        omega
      omega
    · rw [show k - 1 + 1 = k by omega]
      have h := Nat.pow_lt_pow_right (by norm_num : 1 < (2:ℕ)) hik
      omega
  refine ⟨fun a h => depth_le_log a _ hn h, ?_⟩
  refine ⟨2 ^ i - 1, Or.inl (lower_witness k i hi hik).1, ?_⟩
  rw [(lower_witness k i hi hik).2, hlog]

end PFDyck

#print axioms PFDyck.depth_le_log
#print axioms PFDyck.nest_lower

