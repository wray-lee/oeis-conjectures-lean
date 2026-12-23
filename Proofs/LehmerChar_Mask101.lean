import Proofs.LehmerChar_BulkPoly
import Proofs.LehmerChar_LowK

/-!
The mask `1 ⋯ 1 0 1` for `k ≥ 20`, and the resulting statement for all masks:
no single vincular pattern of length `k ≥ 20` is homomesic under Lehmer code
rotation, for any `n ≥ k`.
-/

namespace LehmerHomomesy

open Finset

section

variable {k m : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
  (hb : ∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) (hx : adj ⟨k - 3, by omega⟩ = false)
  (hy : adj ⟨k - 2, by omega⟩ = true)
  (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin (k + m)) => (occGen pat adj σ : ℤ)))

include hb hx hy hhom

theorem bound4 (hm : 1 ≤ m) :
    ((m : ℤ) - 1) * |tot 0 k (pat ⟨k - 2, by omega⟩).1 (pat ⟨k - 1, by omega⟩).1| ≤
      3 * ((k + 1) * (k + 2)) := by
  have h := slope_bound (n := k + m) (D := 4) (M := m - 1) (by decide) le_rfl hk (by omega)
    pat adj hb hx hy hhom
  have e : ((k + 4 - 2).factorial : ℤ) = (k + 1) * (k + 2) * k.factorial := by
    rw [show k + 4 - 2 = k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have h0 : (0 : ℤ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [e, Nat.cast_sub hm] at h
  unfold tot
  refine le_of_mul_le_mul_right (a := (k.factorial : ℤ)) ?_ h0
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · push_cast; rfl
  · push_cast; ring

theorem bound6 (hm : 3 ≤ m) :
    ((m : ℤ) - 3) * |tot 2 k (pat ⟨k - 2, by omega⟩).1 (pat ⟨k - 1, by omega⟩).1| ≤
      7 * ((k + 1) * (k + 2) * (k + 3) * (k + 4)) := by
  have h := slope_bound (n := k + m) (D := 6) (M := m - 3) (by decide) (by norm_num) hk (by omega)
    pat adj hb hx hy hhom
  have e : ((k + 6 - 2).factorial : ℤ) = (k + 1) * (k + 2) * (k + 3) * (k + 4) * k.factorial := by
    rw [show k + 6 - 2 = k + 4 by omega]
    simp only [Nat.factorial_succ]; push_cast; ring
  have h0 : (0 : ℤ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [e, Nat.cast_sub hm] at h
  unfold tot
  refine le_of_mul_le_mul_right (a := (k.factorial : ℤ)) ?_ h0
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · push_cast; rfl
  · push_cast; ring

theorem bound8 (hm : 5 ≤ m) :
    ((m : ℤ) - 5) * |tot 4 k (pat ⟨k - 2, by omega⟩).1 (pat ⟨k - 1, by omega⟩).1| ≤
      11 * ((k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6)) := by
  have h := slope_bound (n := k + m) (D := 8) (M := m - 5) (by decide) (by norm_num) hk (by omega)
    pat adj hb hx hy hhom
  have e : ((k + 8 - 2).factorial : ℤ) =
      (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6) * k.factorial := by
    rw [show k + 8 - 2 = k + 6 by omega]
    simp only [Nat.factorial_succ]; push_cast; ring
  have h0 : (0 : ℤ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [e, Nat.cast_sub hm] at h
  unfold tot
  refine le_of_mul_le_mul_right (a := (k.factorial : ℤ)) ?_ h0
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · push_cast; rfl
  · push_cast; ring

end

/-- Upper bound for `n - k`. -/
def capM (k : ℕ) : ℕ := if k < 40 then 3 * (k + 2) ^ 2 + 1 else 4 * (k + 2) ^ 3

theorem le_capM (k : ℕ) : 3 * (k + 2) ^ 2 + 1 ≤ capM k := by
  unfold capM
  split_ifs with h
  · exact le_rfl
  · nlinarith [Nat.zero_le ((k + 2) ^ 2), sq_nonneg (k + 2)]

/-- Numerator of the window 6 sum in the critical case. -/
def T6 (k c : ℤ) : ℤ := 8 * c * (k + 1 - 2 * c) * (k + 2 - 2 * c) * (5 * c - 3 - k)

/-- Numerator of the window 8 sum in the critical case. -/
def T8 (c : ℤ) : ℤ := 64 * c ^ 2 * (c - 1) * (2 * c - 1) * (3 * c - 2) * (3 * c - 1)

theorem finite6 : ∀ k : ℕ, k < 40 → ∀ c : ℕ, c < 20 →
    (k < 20 ∨ k < 2 * (c + 1) ∨ 5 * (c + 1) = k + 3 ∨
      21 * (((k : ℤ) + 1) * (k + 2) * (k + 3) * (k + 4)) <
        (3 * ((k : ℤ) + 2) ^ 2 - 1) * |T6 k ((c + 1 : ℕ) : ℤ)|) := by
  decide +kernel

theorem finite8 : ∀ c : ℕ, c < 9 → 5 ≤ c →
    55 * ((5 * (c : ℤ) - 2) * (5 * c - 1) * (5 * c) * (5 * c + 1) * (5 * c + 2) * (5 * c + 3)) <
      (3 * (5 * (c : ℤ) - 1) ^ 2 - 3) * |T8 c| := by
  decide +kernel

theorem ineq6 {k c : ℕ} (hk : 20 ≤ k) (hc : 1 ≤ c) (hck : 2 * c ≤ k) (h5 : 5 * c ≠ k + 3) :
    21 * (((k : ℤ) + 1) * (k + 2) * (k + 3) * (k + 4)) < ((capM k : ℤ) - 2) * |T6 k c| := by
  by_cases h : k < 40
  · have hf := finite6 k h (c - 1) (by omega)
    rw [Nat.sub_add_cancel hc] at hf
    rcases hf with hf | hf | hf | hf
    · omega
    · omega
    · exact absurd hf h5
    unfold capM
    rw [if_pos h]
    push_cast
    convert hf using 2
    ring
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hck
    have h1 : 8 * ((40 + t : ℕ) : ℤ) ≤ |T6 (40 + t : ℕ) c| := by
      have e : T6 (40 + t : ℕ) c = 8 * (c * (a + 1) * (a + 2)) * (5 * c - 3 - (40 + t : ℕ)) := by
        rw [ha]; unfold T6; push_cast; ring
      have h2 : (1 : ℤ) ≤ |5 * (c : ℤ) - 3 - (40 + t : ℕ)| :=
        Int.one_le_abs (by omega)
      have h3 : ((40 + t : ℕ) : ℤ) ≤ c * (a + 1) * (a + 2) := by
        rw [ha]
        have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
        have ha' : (0 : ℤ) ≤ a := by positivity
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.2 hc') ha', mul_nonneg (mul_nonneg (sub_nonneg.2 hc') ha') ha']
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      have h4 : (0 : ℤ) ≤ 8 * (c * (a + 1) * (a + 2)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h4]
    unfold capM
    rw [if_neg h]
    have h5 : (0 : ℤ) ≤ ((4 * (40 + t + 2) ^ 3 : ℕ) : ℤ) - 2 := by
      push_cast
      nlinarith [sq_nonneg (t : ℤ), pow_nonneg (Int.natCast_nonneg t) 3, Int.natCast_nonneg t]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h1 h5)
    rw [← sub_pos]
    push_cast
    have e : (4 * (40 + (t : ℤ) + 2) ^ 3 - 2) * (8 * (40 + t)) -
        21 * ((40 + t + 1) * (40 + t + 2) * (40 + t + 3) * (40 + t + 4)) = 
        11*(t : ℤ)^4 + 1742*(t : ℤ)^3 + 103089*(t : ℤ)^2 + 2700710*(t : ℤ) + 26413496 := by ring
    rw [e]
    positivity

theorem ineq8 {k c : ℕ} (hk : 20 ≤ k) (h5 : 5 * c = k + 3) :
    55 * (((k : ℤ) + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6)) <
      ((capM k : ℤ) - 4) * |T8 c| := by
  have ek : (k : ℤ) = 5 * c - 3 := by omega
  by_cases h : k < 40
  · have hf := finite8 c (by omega) (by omega)
    unfold capM
    rw [if_pos h]
    push_cast
    rw [ek]
    convert hf using 1 <;> ring
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ c by omega)
    unfold capM
    rw [if_neg h]
    push_cast at ek ⊢
    rw [ek]
    have e1 : T8 (9 + t) = 64 * (9 + t) ^ 2 * (8 + t) * (17 + 2 * t) * (25 + 3 * t) * (26 + 3 * t) := by
      unfold T8; ring
    rw [e1, abs_of_nonneg (by positivity), ← sub_pos]
    have e : (4 * (5 * (9 + (t : ℤ)) - 3 + 2) ^ 3 - 4) *
        (64 * (9 + t) ^ 2 * (8 + t) * (17 + 2 * t) * (25 + 3 * t) * (26 + 3 * t)) -
        55 * ((5 * (9 + (t : ℤ)) - 3 + 1) * (5 * (9 + t) - 3 + 2) * (5 * (9 + t) - 3 + 3) *
          (5 * (9 + t) - 3 + 4) * (5 * (9 + t) - 3 + 5) * (5 * (9 + t) - 3 + 6)) = 
        576000*(t : ℤ)^9 + 44870400*(t : ℤ)^8 + 1553265920*(t : ℤ)^7 + 31359332369*(t : ℤ)^6 +
        406916704621*(t : ℤ)^5 + 3519154499805*(t : ℤ)^4 + 20283562402875*(t : ℤ)^3 +
        75128443354306*(t : ℤ)^2 + 162252944699304*(t : ℤ) + 155659802544000 := by ring
    rw [e]
    positivity

/-- Homomesy for the mask `1 ⋯ 1 0 1` bounds `n - k`. -/
theorem le_capM_of_homomesic {k m : ℕ} (hk : 20 ≤ k) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) (hb : ∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true)
    (hx : adj ⟨k - 3, by omega⟩ = false) (hy : adj ⟨k - 2, by omega⟩ = true)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin (k + m)) => (occGen pat adj σ : ℤ))) :
    m ≤ capM k := by
  by_contra hlt
  rw [not_le] at hlt
  have hcap := le_capM k
  have hm5 : 5 ≤ m := by nlinarith [Nat.zero_le (k * k)]
  have b4 := bound4 (by omega) pat adj hb hx hy hhom (by omega)
  have b6 := bound6 (by omega) pat adj hb hx hy hhom (by omega)
  have b8 := bound8 (by omega) pat adj hb hx hy hhom hm5
  have hne : (pat ⟨k - 2, by omega⟩).1 ≠ (pat ⟨k - 1, by omega⟩).1 := by
    intro h
    have := congrArg Fin.val (pat.injective (Fin.ext h))
    simp only at this
    omega
  generalize hv3 : (pat ⟨k - 2, by omega⟩).1 = v3 at b4 b6 b8 hne
  generalize hv4 : (pat ⟨k - 1, by omega⟩).1 = v4 at b4 b6 b8 hne
  have hv3k : v3 < k := by rw [← hv3]; exact (pat _).2
  have hv4k : v4 < k := by rw [← hv4]; exact (pat _).2
  have hmZ : (capM k : ℤ) + 1 ≤ m := by exact_mod_cast hlt
  have hcapZ : 3 * ((k : ℤ) + 2) ^ 2 + 1 ≤ capM k := by exact_mod_cast hcap
  -- the window 4 sum vanishes
  have h0 : tot 0 k v3 v4 = 0 := by
    by_contra h
    have h1 : 1 ≤ |tot 0 k v3 v4| := Int.one_le_abs h
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ m - 1 by nlinarith [sq_nonneg ((k : ℤ) + 2)])]
  -- the critical shape
  obtain ⟨c, hc1, hck, h6, h8⟩ : ∃ c : ℕ, 1 ≤ c ∧ 2 * c ≤ k ∧ 3 * tot 2 k v3 v4 = T6 k c ∧
      (k + 3 = 5 * c → 5 * tot 4 k v3 v4 = T8 c) := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [tot4_less h hv4k] at h0
      have h1 : 2 * (v3 : ℤ) - v4 + 1 = 0 := by
        rcases mul_eq_zero.1 h0 with h2 | h2 <;> omega
      refine ⟨v3 + 1, by omega, by omega, tot6_less (by omega) rfl (by omega) hv4k, fun hkc => ?_⟩
      have := tot8_less (v3 := v3) (v4 := v4) (c := v3 + 1) (by omega) rfl (by omega) hv4k hkc
      unfold T8
      linarith
    · rw [tot4_greater h hv3k] at h0
      have h1 : (k : ℤ) - 2 * v3 + v4 = 0 := by
        rcases mul_eq_zero.1 h0 with h2 | h2 <;> omega
      refine ⟨k - v3, by omega, by omega, tot6_greater (by omega) (by omega) (by omega), fun hkc => ?_⟩
      have := tot8_greater (v3 := v3) (v4 := v4) (c := k - v3) (by omega) (by omega) (by omega) hkc
      unfold T8
      linarith
  by_cases h5 : 5 * c = k + 3
  · have hi := ineq8 hk h5
    rw [← h8 h5.symm, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 5)] at hi
    nlinarith [mul_le_mul_of_nonneg_right (show (capM k : ℤ) - 4 ≤ m - 5 by linarith)
      (abs_nonneg (tot 4 k v3 v4))]
  · have hi := ineq6 hk hc1 hck h5
    rw [← h6, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)] at hi
    nlinarith [mul_le_mul_of_nonneg_right (show (capM k : ℤ) - 2 ≤ m - 3 by linarith)
      (abs_nonneg (tot 2 k v3 v4))]

/-- For lengths below 40, integrality excludes every `m` up to the bound. -/
def ok101 (k : ℕ) : Bool := allLt (3 * (k + 2) ^ 2 + 2) fun m => killed k m 2

lemma ok101_20 : ok101 20 = true := by decide +kernel
lemma ok101_21 : ok101 21 = true := by decide +kernel
lemma ok101_22 : ok101 22 = true := by decide +kernel
lemma ok101_23 : ok101 23 = true := by decide +kernel
lemma ok101_24 : ok101 24 = true := by decide +kernel
lemma ok101_25 : ok101 25 = true := by decide +kernel
lemma ok101_26 : ok101 26 = true := by decide +kernel
lemma ok101_27 : ok101 27 = true := by decide +kernel
lemma ok101_28 : ok101 28 = true := by decide +kernel
lemma ok101_29 : ok101 29 = true := by decide +kernel
lemma ok101_30 : ok101 30 = true := by decide +kernel
lemma ok101_31 : ok101 31 = true := by decide +kernel
lemma ok101_32 : ok101 32 = true := by decide +kernel
lemma ok101_33 : ok101 33 = true := by decide +kernel
lemma ok101_34 : ok101 34 = true := by decide +kernel
lemma ok101_35 : ok101 35 = true := by decide +kernel
lemma ok101_36 : ok101 36 = true := by decide +kernel
lemma ok101_37 : ok101 37 = true := by decide +kernel
lemma ok101_38 : ok101 38 = true := by decide +kernel
lemma ok101_39 : ok101 39 = true := by decide +kernel

theorem blocks_mask101 {k : ℕ} (hk : 5 ≤ k) (adj : Fin (k - 1) → Bool)
    (hb : ∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true)
    (hx : adj ⟨k - 3, by omega⟩ = false) (hy : adj ⟨k - 2, by omega⟩ = true) :
    blocksBefore (maskOf adj) k = 2 := by
  have h1 : blocksBefore (maskOf adj) (k - 3) = 1 :=
    blocksBefore_eq_one_of_forall_true' (by omega) fun i hi => by
      rw [maskOf_apply adj (by omega)]; exact hb _ (by simp only; omega)
  have h2 := blocksBefore_succ (maskOf adj) (j := k - 3) (by omega)
  have h3 := blocksBefore_add_step (maskOf adj) (j := k - 2) (by omega)
  rw [maskOf_apply adj (show k - 3 - 1 < k - 1 by omega), hb _ (by simp only; omega), h1,
    show k - 3 + 1 = k - 2 by omega] at h2
  rw [show k - 2 - 1 = k - 3 by omega, maskOf_apply adj (show k - 3 < k - 1 by omega),
    maskOf_apply adj (show k - 2 < k - 1 by omega), hx, hy, h2,
    show k - 2 + 2 = k by omega] at h3
  simpa using h3

/-- The mask `1 ⋯ 1 0 1`: not homomesic for `k ≥ 20`. -/
theorem vincular101_not_homomesic {k n : ℕ} (hk : 20 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hb : ∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true)
    (hx : adj ⟨k - 3, by omega⟩ = false) (hy : adj ⟨k - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  intro hhom
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hcap := le_capM_of_homomesic hk pat adj hb hx hy hhom
  have hB := blocks_mask101 (by omega) adj hb hx hy
  unfold capM at hcap
  split_ifs at hcap with h40
  · have hkill := killed_false (by omega) hn pat adj hhom
    rw [hB, Nat.add_sub_cancel_left] at hkill
    have hok : ok101 k = true := by
      clear hkill hcap hB hhom hx hy hb adj pat hn
      interval_cases k
      · exact ok101_20
      · exact ok101_21
      · exact ok101_22
      · exact ok101_23
      · exact ok101_24
      · exact ok101_25
      · exact ok101_26
      · exact ok101_27
      · exact ok101_28
      · exact ok101_29
      · exact ok101_30
      · exact ok101_31
      · exact ok101_32
      · exact ok101_33
      · exact ok101_34
      · exact ok101_35
      · exact ok101_36
      · exact ok101_37
      · exact ok101_38
      · exact ok101_39
    have := allLt_apply hok m (by omega)
    rw [hkill] at this
    exact Bool.false_ne_true this
  · have hle := factorization_factorial_le_of_homomesic (by omega) hn pat adj hhom
    rw [hB, Nat.add_sub_cancel_left] at hle
    have hlog : Nat.log 2 (m + 2) ≤ Nat.log 2 (k + m) := Nat.log_mono_right (by omega)
    have hp : 2 ^ ((k.factorial).factorization 2) ≤ (k + m) ^ 2 :=
      calc 2 ^ ((k.factorial).factorization 2) ≤ 2 ^ (Nat.log 2 (k + m) * 2) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ Nat.log 2 (k + m)) ^ 2 := pow_mul _ _ _
        _ ≤ (k + m) ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2
    have hnum := two_pow_factorization_gt (not_lt.1 h40)
    have hsq : (k + m) ^ 2 ≤ (k + 4 * (k + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega

/-- No single vincular pattern of length `k ≥ 20`, with any adjacency mask, is
homomesic under Lehmer code rotation, for any `n ≥ k`. -/
theorem vincular_single_not_homomesic_all {k n : ℕ} (hk : 20 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  by_cases h : (∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧
      adj ⟨k - 3, by omega⟩ = false ∧ adj ⟨k - 2, by omega⟩ = true
  · exact vincular101_not_homomesic hk hn pat adj h.1 h.2.1 h.2.2
  · exact vincular_single_not_homomesic_of_twenty_le hk hn pat adj h

end LehmerHomomesy
