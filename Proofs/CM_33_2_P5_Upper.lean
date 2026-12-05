import Proofs.CM_33_2_P5_Depth

/-!
# Nesting depth of Dyck factors: the A014577 (complementary) side and the main theorem

For every length `n` of an upper-type Dyck factor (equivalently, by `complement_length_iff`,
every `n = 2^β ((2^α - 1) 4^j + (4^j - 1)/3)` with `α, β ≥ 1`) we exhibit a Dyck factor of
depth `⌊log₂ n⌋`. Together with `depth_le_log` (Theorem 1) and `nest_lower` (A014707 side)
this gives `nest(n) = ⌊log₂ n⌋` for every reachable length of either orientation.

The witness is the record-pair window of `dyck_of_pair` (`a = 2^(b+1) - 1 - u`), not the
explicit formula of proof6.md §2.3 Theorem W; the depth equals `R(u)`, and the record bounds
`u < P_{R(u)+1}`, `v < P_{R(v)+1}` force `n < 2^(R(u)+1)`, so `R(u) = ⌊log₂ n⌋`.

`depth_eq_max_abs` checks that `depth` (defined as `max R - min R` on the window) equals the
paper's `max_j |R(a+j) - R(a)|` on every Dyck window; `upper_witness` is the single-orientation
(A014577) attainment statement.
-/

namespace PFDyck

/-- A record lies strictly below the next alternating number `A (R(u)+1)`. -/
lemma rec_lt_A {u : ℕ} (hu : Rec u) : u < A (runCount u + 1) := by
  by_contra h
  push_neg at h
  have := hu _ h
  rw [runCount_A] at this
  omega

/-- The record-pair window of `dyck_of_pair`, with its start made explicit and its depth
computed: depth `= R(u)`. -/
lemma upper_of_pair {u v : ℕ} (hu : Rec u) (hv : Rec v) (hr : runCount u = runCount v + 1) :
    ∃ a, IsDyck ((fac a (u + v + 1)).map not) ∧ depth a (u + v + 1) = (runCount u : ℤ) := by
  obtain ⟨b, hb⟩ : ∃ b, 1 ≤ b ∧ u < 2 ^ b ∧ v < 2 ^ b := by
    refine ⟨Nat.size u + Nat.size v + 1, by omega, ?_, ?_⟩
    · have h1 : u < 2 ^ Nat.size u := Nat.lt_size_self u
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    · have h1 : v < 2 ^ Nat.size v := Nat.lt_size_self v
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  set a := 2 ^ (b + 1) - 1 - u with ha
  have ha1 : 2 ^ b ≤ a := by
    have := Nat.one_le_two_pow (n := b)
    simp only [ha]; omega
  have ha2 : a < 2 ^ (b + 1) := by simp only [ha]; omega
  have h7 : bal a = 1 + bal u := by
    have h8 := bal_reflect b a ha1 ha2
    rw [show 2 ^ (b + 1) - 1 - a = u by simp only [ha]; omega] at h8
    exact h8
  have hd : IsDyck ((fac a (u + v + 1)).map not) := by
    -- same two reflections as in `dyck_of_pair`, for the explicit start `a`
    rw [isDyck_fac_iff_not]
    have key : ∀ k, k ≤ u + v + 1 → bal (a + k) ≤ bal a := by
      intro k hk
      rcases lt_or_ge k (u + 1) with hku | hku
      · -- `k ≤ u`: reflect inside the block of `a`
        have hk' : k ≤ u := by omega
        have hz : a + k = 2 ^ (b + 1) - 1 - (u - k) := by simp only [ha]; omega
        have hz1 : 2 ^ b ≤ 2 ^ (b + 1) - 1 - (u - k) := by
          have := Nat.one_le_two_pow (n := b); omega
        have hz2 : 2 ^ (b + 1) - 1 - (u - k) < 2 ^ (b + 1) := by omega
        have h1 := bal_reflect b (2 ^ (b + 1) - 1 - (u - k)) hz1 hz2
        have h2 : bal (a + k) = 1 + bal (u - k) := by
          rw [hz]
          rw [show 2 ^ (b + 1) - 1 - (2 ^ (b + 1) - 1 - (u - k)) = u - k by omega] at h1
          exact h1
        have h3 : bal (u - k) ≤ bal u := by
          have h4 := hu (u - k) (by omega)
          have h5 := runCount_cast_bal (u - k)
          have h6 := runCount_cast_bal u
          omega
        have h7 : bal a = 1 + bal u := by
          have h8 := bal_reflect b a ha1 ha2
          rw [show 2 ^ (b + 1) - 1 - a = u by simp only [ha]; omega] at h8
          exact h8
        rw [h7, h2]; linarith
      · -- `k ≥ u + 1`: reflect inside the block above `2^(b+1)`, then inside the block of `v`
        have hk2 : k ≤ u + v + 1 := hk
        set s := k - u - 1 with hs
        have hs1 : s ≤ v := by omega
        have hz : a + k = 2 ^ (b + 1) + s := by simp only [ha]; omega
        have hz1 : 2 ^ (b + 1) ≤ 2 ^ (b + 1) + s := by omega
        have hz2 : 2 ^ (b + 1) + s < 2 ^ (b + 1 + 1) := by
          have := Nat.one_le_two_pow (n := b); omega
        have h1 := bal_reflect (b + 1) (2 ^ (b + 1) + s) hz1 hz2
        have h2 : bal (a + k) = 1 + bal (2 ^ (b + 1) - 1 - s) := by
          rw [hz]
          have h3 : 2 ^ (b + 1 + 1) - 1 - (2 ^ (b + 1) + s) = 2 ^ (b + 1) - 1 - s := by
            have := Nat.one_le_two_pow (n := b); omega
          rw [h3] at h1; exact h1
        have h5 : bal (2 ^ (b + 1) - 1 - s) = 1 + bal s := by
          have hz1' : 2 ^ b ≤ 2 ^ (b + 1) - 1 - s := by
            have := Nat.one_le_two_pow (n := b); omega
          have hz2' : 2 ^ (b + 1) - 1 - s < 2 ^ (b + 1) := by omega
          have h := bal_reflect b (2 ^ (b + 1) - 1 - s) hz1' hz2'
          rwa [show 2 ^ (b + 1) - 1 - (2 ^ (b + 1) - 1 - s) = s by omega] at h
        have h6 : bal s ≤ bal v := by
          have h7 := hv s (by omega)
          have h8 := runCount_cast_bal s
          have h9 := runCount_cast_bal v
          omega
        have h7 : bal a = 1 + bal u := by
          have h8 := bal_reflect b a ha1 ha2
          rw [show 2 ^ (b + 1) - 1 - a = u by simp only [ha]; omega] at h8
          exact h8
        have hbv : bal v = bal u - 1 := by
          have h8 := runCount_cast_bal u
          have h9 := runCount_cast_bal v
          omega
        rw [h7, h2, h5]; linarith
    refine ⟨?_, key⟩
    -- the two ends balance: `bal (2^(b+1) + v) = 2 + bal v = 1 + bal u`
    have hend : a + (u + v + 1) = 2 ^ (b + 1) + v := by simp only [ha]; omega
    have hz1 : 2 ^ (b + 1) ≤ 2 ^ (b + 1) + v := by omega
    have hz2 : 2 ^ (b + 1) + v < 2 ^ (b + 1 + 1) := by
      have := Nat.one_le_two_pow (n := b); omega
    have h1 := bal_reflect (b + 1) (2 ^ (b + 1) + v) hz1 hz2
    have h2 : bal (2 ^ (b + 1) + v) = 1 + bal (2 ^ (b + 1) - 1 - v) := by
      have h3 : 2 ^ (b + 1 + 1) - 1 - (2 ^ (b + 1) + v) = 2 ^ (b + 1) - 1 - v := by
        have := Nat.one_le_two_pow (n := b); omega
      rw [h3] at h1; exact h1
    have h3 : bal (2 ^ (b + 1) - 1 - v) = 1 + bal v := by
      have hz1' : 2 ^ b ≤ 2 ^ (b + 1) - 1 - v := by
        have := Nat.one_le_two_pow (n := b); omega
      have hz2' : 2 ^ (b + 1) - 1 - v < 2 ^ (b + 1) := by omega
      have h := bal_reflect b (2 ^ (b + 1) - 1 - v) hz1' hz2'
      rwa [show 2 ^ (b + 1) - 1 - (2 ^ (b + 1) - 1 - v) = v by omega] at h
    have h4 : bal a = 1 + bal u := by
      have h8 := bal_reflect b a ha1 ha2
      rw [show 2 ^ (b + 1) - 1 - a = u by simp only [ha]; omega] at h8
      exact h8
    have hbal : bal u = bal v + 1 := by
      have h5 := runCount_cast_bal u
      have h6 := runCount_cast_bal v
      omega
    rw [hend, h2, h3, h4]; linarith
  refine ⟨a, hd, ?_⟩
  have hd' := (isDyck_fac_iff_not a (u + v + 1)).mp hd
  have hmax : winMax a (u + v + 1) = bal a := by
    apply le_antisymm (winMax_le a _ _ hd'.2)
    have := bal_le_winMax a (u + v + 1) 0 (Nat.zero_le _)
    simpa using this
  have hmin : winMin a (u + v + 1) = 1 := by
    apply le_antisymm
    · have h1 := winMin_le_bal a (u + v + 1) u (by omega)
      have hq : a + u = 2 ^ (b + 1) - 1 := by simp only [ha]; omega
      rw [hq, bal_mersenne b] at h1
      exact h1
    · apply le_winMin
      intro j _
      have := Nat.one_le_two_pow (n := b)
      exact bal_pos (a + j) (by omega)
  have h11 := runCount_cast_bal u
  unfold depth
  rw [hmax, hmin, h7]
  omega

/-! ### `depth` is the paper's `max_j |R(a+j) - R(a)|` on Dyck windows -/

lemma winMax_attained (a n : ℕ) : ∃ j ≤ n, winMax a n = bal (a + j) := by
  induction n with
  | zero => exact ⟨0, le_refl 0, by rw [winMax.eq_1]; simp⟩
  | succ n ih =>
    obtain ⟨j, hj, hjeq⟩ := ih
    rw [winMax.eq_2]
    rcases le_total (winMax a n) (bal (a + n + 1)) with h | h
    · exact ⟨n + 1, le_refl _, max_eq_right h⟩
    · exact ⟨j, by omega, by rw [max_eq_left h, hjeq]⟩

lemma winMin_attained (a n : ℕ) : ∃ j ≤ n, winMin a n = bal (a + j) := by
  induction n with
  | zero => exact ⟨0, le_refl 0, by rw [winMin.eq_1]; simp⟩
  | succ n ih =>
    obtain ⟨j, hj, hjeq⟩ := ih
    rw [winMin.eq_2]
    rcases le_total (winMin a n) (bal (a + n + 1)) with h | h
    · exact ⟨j, by omega, by rw [min_eq_left h, hjeq]⟩
    · exact ⟨n + 1, le_refl _, min_eq_right h⟩

/-- On a Dyck window of either orientation, `depth a n` is exactly
`max_{0 ≤ j ≤ n} |R(a+j) - R(a)|` (proof6.md §0), with `R = runCount`. -/
theorem depth_eq_max_abs (a n : ℕ) (h : IsDyck (fac a n) ∨ IsDyck ((fac a n).map not)) :
    (∀ j ≤ n, |(runCount (a + j) : ℤ) - runCount a| ≤ depth a n) ∧
      ∃ j ≤ n, |(runCount (a + j) : ℤ) - runCount a| = depth a n := by
  simp only [runCount_cast_bal]
  rcases h with h | h
  · have hm := ((isDyck_fac_iff a n).mp h).2
    have hmin : winMin a n = bal a :=
      le_antisymm (by simpa using winMin_le_bal a n 0 (Nat.zero_le n)) (le_winMin a n _ hm)
    refine ⟨fun j hj => ?_, ?_⟩
    · have h1 := hm j hj
      have h2 := bal_le_winMax a n j hj
      unfold depth; rw [hmin, abs_of_nonneg (show (0:ℤ) ≤ bal (a + j) - bal a by linarith)]; linarith
    · obtain ⟨j, hj, hjeq⟩ := winMax_attained a n
      have h1 := hm j hj
      refine ⟨j, hj, ?_⟩
      unfold depth; rw [hmin, hjeq, abs_of_nonneg (show (0:ℤ) ≤ bal (a + j) - bal a by linarith)]
  · have hm := ((isDyck_fac_iff_not a n).mp h).2
    have hmax : winMax a n = bal a :=
      le_antisymm (winMax_le a n _ hm) (by simpa using bal_le_winMax a n 0 (Nat.zero_le n))
    refine ⟨fun j hj => ?_, ?_⟩
    · have h1 := hm j hj
      have h2 := winMin_le_bal a n j hj
      unfold depth; rw [hmax, abs_of_nonpos (show bal (a + j) - bal a ≤ (0:ℤ) by linarith)]; linarith
    · obtain ⟨j, hj, hjeq⟩ := winMin_attained a n
      have h1 := hm j hj
      refine ⟨j, hj, ?_⟩
      unfold depth; rw [hmax, hjeq, abs_of_nonpos (show bal (a + j) - bal a ≤ (0:ℤ) by linarith)]; ring

/-- **Theorem W (existence form).** Every length `n > 0` of an upper-type (A014577) Dyck
factor has an upper-type Dyck factor of depth exactly `⌊log₂ n⌋`. -/
theorem upper_witness (n : ℕ) (hn : 0 < n) (h : ∃ i, IsDyck ((fac i n).map not)) :
    ∃ a, IsDyck ((fac a n).map not) ∧ depth a n = (Nat.log 2 n : ℤ) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨u, v, hu, hv, hr, hn'⟩ := pair_of_dyck hn hi
  obtain ⟨a, hd, hdep⟩ := upper_of_pair hu hv hr
  rw [hn'] at hd hdep
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, runCount.eq_1] at hr; omega
    · exact h0
  have hn2 : 2 ≤ n := by omega
  have hle : runCount u ≤ Nat.log 2 n := by
    have := depth_le_log a n hn2 (Or.inr hd)
    rw [hdep] at this
    exact_mod_cast this
  have hlt : n < 2 ^ (runCount u + 1) := by
    have h1 := rec_lt_A hu
    have h2 := rec_lt_A hv
    have h3 := A_pair' (runCount v + 1)
    rw [hr] at h1 ⊢
    omega
  have hlog : Nat.log 2 n = runCount u := by
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hlt
    omega
  exact ⟨a, hd, by rw [hdep, hlog]⟩

/-- Upper-type Dyck factors have length at least 2. -/
lemma upper_two_le {n : ℕ} (hn : 0 < n) (h : ∃ i, IsDyck ((fac i n).map not)) : 2 ≤ n := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨u, v, _, _, hr, hn'⟩ := pair_of_dyck hn hi
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · rw [h0, runCount.eq_1] at hr; omega
  · omega

/-- **A014577 side.** Every length `n > 0` of an upper-type Dyck factor has nesting depth
exactly `⌊log₂ n⌋`. -/
theorem nest_upper (n : ℕ) (hn : 0 < n) (h : ∃ i, IsDyck ((fac i n).map not)) :
    Nest n (Nat.log 2 n) := by
  obtain ⟨a, hd, hdep⟩ := upper_witness n hn h
  exact ⟨fun a' h' => depth_le_log a' n (upper_two_le hn h) h', a, Or.inr hd, hdep⟩

/-- A014577 side in the explicit shape parametrization of `complement_length_iff`. -/
theorem nest_upper_shape (α β j : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    Nest (2 ^ β * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3))
      (Nat.log 2 (2 ^ β * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3))) := by
  have h1 : 1 ≤ 2 ^ α - 1 := by have := two_le_two_pow hα; omega
  have h4 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hin : 0 < (2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3 :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (Nat.le_add_right _ _)
  have hpos : 0 < 2 ^ β * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3) :=
    Nat.mul_pos (by positivity) hin
  exact nest_upper _ hpos ((complement_length_iff _ hpos).mpr ⟨α, β, j, hα, hβ, rfl⟩)

/-- **Main theorem.** For every length `n > 0` of a Dyck factor of the regular paperfolding
sequence in either orientation (A014707: `fac i n`, A014577: `(fac i n).map not`), the
maximal nesting depth over all Dyck factors of length `n` (both orientations) is exactly
`⌊log₂ n⌋`. -/
theorem nest_main (n : ℕ) (hn : 0 < n)
    (h : (∃ i, IsDyck (fac i n)) ∨ ∃ i, IsDyck ((fac i n).map not)) :
    Nest n (Nat.log 2 n) := by
  rcases h with h | h
  · obtain ⟨k, i, hi, hik, rfl⟩ := (dyck_length_iff n hn).mp h
    exact nest_lower k i hi hik
  · exact nest_upper n hn h

end PFDyck

#print axioms PFDyck.depth_eq_max_abs
#print axioms PFDyck.upper_witness
#print axioms PFDyck.nest_upper
#print axioms PFDyck.nest_upper_shape
#print axioms PFDyck.nest_main
