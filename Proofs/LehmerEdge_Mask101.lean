import Proofs.LehmerEdge_Length
import Proofs.LehmerChar_Mask101

/-!
The mask `1 ⋯ 1 0 1` for short lengths.

For given last two letters the slope bounds limit `n - k`; the remaining values
are excluded by integrality or by the window search.
-/

namespace LehmerHomomesy

open Finset

/-- The search with prescribed last two letters. -/
def pairOK (k m u : ℕ) (e : ℤ) : Bool :=
  allB ((k + m) % 2) [] fun bs => allV k ((k + m) % 2 + 1) [] fun vs =>
    stageOK k m 1 true e u 3 ((k + m) % 2) bs vs

/-- Window 4 sum in closed form. -/
def B4 (k v3 v4 : ℕ) : ℤ :=
  if v3 < v4 then 2 * ((k : ℤ) - v4) * (2 * v3 - v4 + 1) else 2 * ((v4 : ℤ) + 1) * (k - 2 * v3 + v4)

/-- Critical parameter. -/
def cc (k v3 v4 : ℕ) : ℕ := if v3 < v4 then v3 + 1 else k - v3

/-- Upper bound for `n - k` from the last two letters. -/
def capP (k v3 v4 : ℕ) : ℕ :=
  if B4 k v3 v4 ≠ 0 then 1 + 3 * ((k + 1) * (k + 2)) / (B4 k v3 v4).natAbs
  else if T6 k (cc k v3 v4) ≠ 0 then
    3 + 21 * ((k + 1) * (k + 2) * (k + 3) * (k + 4)) / (T6 k (cc k v3 v4)).natAbs
  else 5 + 55 * ((k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6)) /
    (T8 (cc k v3 v4)).natAbs

theorem le_of_mul_natAbs {m c P : ℕ} {T : ℤ} (hT : T ≠ 0) (hm : c ≤ m)
    (h : ((m : ℤ) - c) * |T| ≤ P) : m ≤ c + P / T.natAbs := by
  have h1 : (m - c) * T.natAbs ≤ P := by
    zify [hm]
    exact h
  have := (Nat.le_div_iff_mul_le (Int.natAbs_pos.2 hT)).2 h1
  omega

section

variable {K m : ℕ} (hK : 2 ≤ K) (pat : Equiv.Perm (Fin (K + 2)))
  (adj : Fin (K + 2 - 1) → Bool)
  (hb : ∀ i : Fin (K + 2 - 1), i.1 + 3 < K + 2 → adj i = true)
  (hx : adj ⟨K + 2 - 3, by omega⟩ = false) (hy : adj ⟨K + 2 - 2, by omega⟩ = true)
  (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin (K + 2 + m)) => (occGen pat adj σ : ℤ)))

include hK hb hx hy hhom

theorem le_capP (hT8 : (K + 2 + 3) % 5 = 0 → T8 (((K + 2 + 3) / 5 : ℕ) : ℤ) ≠ 0) :
    m ≤ capP (K + 2) (letter pat K) (letter pat (K + 1)) := by
  have e3 : (pat ⟨K + 2 - 2, by omega⟩).1 = letter pat K := (letter_eq pat (by omega)).symm
  have e4 : (pat ⟨K + 2 - 1, by omega⟩).1 = letter pat (K + 1) := (letter_eq pat (by omega)).symm
  have hne : letter pat K ≠ letter pat (K + 1) := by
    rw [← e3, ← e4]
    intro h
    have := congrArg Fin.val (pat.injective (Fin.ext h))
    simp only at this
    omega
  have b4 := bound4 (by omega) pat adj hb hx hy hhom
  have b6 := bound6 (by omega) pat adj hb hx hy hhom
  have b8 := bound8 (by omega) pat adj hb hx hy hhom
  rw [e3, e4] at b4 b6 b8
  have hv3 : letter pat K < K + 2 := by rw [← e3]; exact (pat _).2
  have hv4 : letter pat (K + 1) < K + 2 := by rw [← e4]; exact (pat _).2
  generalize letter pat K = v3 at *
  generalize letter pat (K + 1) = v4 at *
  have h4 : tot 0 (K + 2) v3 v4 = B4 (K + 2) v3 v4 := by
    unfold B4
    split_ifs with h
    · exact tot4_less h hv4
    · exact tot4_greater (by omega) hv3
  unfold capP
  split_ifs with h h'
  · rcases Nat.lt_or_ge m 1 with hm | hm
    · exact (by omega : m ≤ 1).trans (Nat.le_add_right _ _)
    · have := b4 hm
      rw [h4] at this
      exact le_of_mul_natAbs h hm (by push_cast at this ⊢; linarith)
  all_goals
    have h0 : B4 (K + 2) v3 v4 = 0 := not_not.1 h
    have hc : 1 ≤ cc (K + 2) v3 v4 ∧ 2 * cc (K + 2) v3 v4 ≤ K + 2 ∧
        3 * tot 2 (K + 2) v3 v4 = T6 (K + 2 : ℕ) (cc (K + 2) v3 v4) ∧
        (K + 2 + 3 = 5 * cc (K + 2) v3 v4 → 5 * tot 4 (K + 2) v3 v4 = T8 (cc (K + 2) v3 v4)) := by
      unfold B4 at h0
      unfold cc
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · rw [if_pos hl] at h0 ⊢
        have h1 : 2 * (v3 : ℤ) - v4 + 1 = 0 := by
          rcases mul_eq_zero.1 h0 with h2 | h2 <;> omega
        refine ⟨by omega, by omega, tot6_less (by omega) rfl (by omega) hv4, fun hkc => ?_⟩
        have := tot8_less (v3 := v3) (v4 := v4) (c := v3 + 1) (by omega) rfl (by omega) hv4 hkc
        unfold T8
        linarith
      · rw [if_neg (by omega)] at h0 ⊢
        have h1 : ((K + 2 : ℕ) : ℤ) - 2 * v3 + v4 = 0 := by
          rcases mul_eq_zero.1 h0 with h2 | h2 <;> omega
        refine ⟨by omega, by omega, tot6_greater (by omega) (by omega) (by omega), fun hkc => ?_⟩
        have := tot8_greater (v3 := v3) (v4 := v4) (c := K + 2 - v3) (by omega) (by omega)
          (by omega) hkc
        unfold T8
        linarith
    obtain ⟨hc1, hc2, h6, h8⟩ := hc
  · rcases Nat.lt_or_ge m 3 with hm | hm
    · exact (by omega : m ≤ 3).trans (Nat.le_add_right _ _)
    · have := b6 hm
      refine le_of_mul_natAbs h' hm ?_
      rw [← h6, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)]
      push_cast at this ⊢
      linarith
  · have h60 : T6 (K + 2 : ℕ) (cc (K + 2) v3 v4) = 0 := not_not.1 h'
    have h5 : K + 2 + 3 = 5 * cc (K + 2) v3 v4 := by
      unfold T6 at h60
      rcases mul_eq_zero.1 h60 with h1 | h1
      · exfalso
        rcases mul_eq_zero.1 h1 with h2 | h2
        · rcases mul_eq_zero.1 h2 with h3 | h3 <;> omega
        · omega
      · omega
    rcases Nat.lt_or_ge m 5 with hm | hm
    · exact (by omega : m ≤ 5).trans (Nat.le_add_right _ _)
    · have := b8 hm
      refine le_of_mul_natAbs ?_ hm ?_
      · have h9 := hT8 (by omega)
        rwa [h5, Nat.mul_div_cancel_left _ (by norm_num)] at h9
      · rw [← h8 h5, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 5)]
        push_cast at this ⊢
        linarith

theorem mask101_bits : maskOf adj K = true ∧ maskOf adj (K - 1) = false ∧ zc (maskOf adj) K = 1 := by
  have h1 : maskOf adj K = true := by
    rw [maskOf_apply adj (show K < K + 2 - 1 by omega), ← hy]; rfl
  have h2 : maskOf adj (K - 1) = false := by
    rw [maskOf_apply adj (show K - 1 < K + 2 - 1 by omega), ← hx]
    exact congrArg adj (Fin.ext (by simp only; omega))
  refine ⟨h1, h2, ?_⟩
  unfold zc
  rw [sum_eq_single (K - 1)]
  · rw [h2]; rfl
  · intro i hi hne
    rw [mem_range] at hi
    rw [maskOf_apply adj (show i < K + 2 - 1 by omega), hb _ (by simp only; omega)]
    rfl
  · intro h
    exact absurd (mem_range.2 (by omega)) h

theorem pairOK_false (hm : 1 ≤ m) : pairOK (K + 2) m (letter pat (K + 1))
    (if letter pat (K + 1) < letter pat K then -1 else 1) = false := by
  obtain ⟨hlt, hinj⟩ := letter_facts hK pat
  obtain ⟨hy1, hx1, hz1⟩ := mask101_bits hK pat adj hb hx hy hhom
  by_contra hne
  rw [Bool.not_eq_false, pairOK] at hne
  obtain ⟨bs, h1, h2, h3⟩ := allB_apply (m := maskOf adj) _ [] hne (by simp)
  obtain ⟨vs, h5, h6, h7⟩ := allV_apply hlt hinj _ [] (by simp only [List.length_nil]; omega)
    h1 (by simp)
  rw [List.length_nil, zero_add] at h2 h6
  have hs := stageOK_false (e := if letter pat (K + 1) < letter pat K then -1 else 1)
    (u := letter pat (K + 1)) hK hm pat adj (fun h => by rw [hx1] at h; exact absurd h.2 (by decide))
    hhom (fun _ => rfl) (by
      intro p D bs vs h
      by_cases hl : letter pat (K + 1) < letter pat K
      · simpa only [sg_pos hl, if_pos hl] using h
      · simpa only [sg_neg hl, if_neg hl] using h) 3 _ bs vs (by omega) h2 h3 h6 h7
  rw [hy1, hz1, h5] at hs
  exact Bool.false_ne_true hs.symm

end

theorem allLt_glue {a b c : ℕ} (f : ℕ → Bool) (h : a + b = c) (h1 : allLt a f = true)
    (h2 : allLt b (fun i => f (a + i)) = true) : allLt c f = true := by
  refine allLt_of_forall fun i hi => ?_
  rcases Nat.lt_or_ge i a with hl | hl
  · exact allLt_apply h1 i hl
  · have := allLt_apply h2 (i - a) (by omega)
    rwa [show a + (i - a) = i by omega] at this

/-- `C` bounds `n - k` for all choices of the last two letters. -/
def capOK (k C : ℕ) : Bool :=
  allLt k fun v3 => allLt k fun v4 => v3 == v4 || Nat.ble (capP k v3 v4) C

/-- The finite test for the mask `1 ⋯ 1 0 1` and one value of `n - k`. -/
def test101 (k m : ℕ) : Bool :=
  killed k m 2 || allLt k fun v4 =>
    ((allLt k fun v3 => Nat.ble v4 v3 || Nat.blt (capP k v3 v4) m) || pairOK k m v4 1) &&
      ((allLt k fun v3 => Nat.ble v3 v4 || Nat.blt (capP k v3 v4) m) || pairOK k m v4 (-1))

theorem not_homomesic_of_tests101 {K m C : ℕ} (hK : 3 ≤ K)
    (hT8 : (K + 2 + 3) % 5 = 0 → T8 (((K + 2 + 3) / 5 : ℕ) : ℤ) ≠ 0)
    (hC : capOK (K + 2) C = true) (h0 : killed (K + 2) 0 2 = true)
    (hOK : m ≤ C → test101 (K + 2) m = true) (pat : Equiv.Perm (Fin (K + 2)))
    (adj : Fin (K + 2 - 1) → Bool)
    (hb : ∀ i : Fin (K + 2 - 1), i.1 + 3 < K + 2 → adj i = true)
    (hx : adj ⟨K + 2 - 3, by omega⟩ = false) (hy : adj ⟨K + 2 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (K + 2 + m)) => (occGen pat adj σ : ℤ)) := by
  intro hhom
  have hkill := killed_false (by omega) (by omega) pat adj hhom
  rw [Nat.add_sub_cancel_left, blocks_mask101 (by omega) adj hb hx hy] at hkill
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hkill] at h0
    exact Bool.false_ne_true h0
  · obtain ⟨hlt, hinj⟩ := letter_facts (by omega : 2 ≤ K) pat
    have hcap := le_capP (by omega) pat adj hb hx hy hhom hT8
    have hp := pairOK_false (by omega) pat adj hb hx hy hhom hm
    have h3 := hlt K (by omega)
    have h4 := hlt (K + 1) (by omega)
    have hne : letter pat K ≠ letter pat (K + 1) := fun h => by
      have := hinj _ (by omega) _ (by omega) h
      omega
    have h1 := allLt_apply (allLt_apply (show allLt _ _ = true from hC) _ h3) _ h4
    rw [Bool.or_eq_true, beq_iff_eq] at h1
    have h2 := Nat.le_of_ble_eq_true (h1.resolve_left hne)
    have h5 := hOK (hcap.trans h2)
    unfold test101 at h5
    rw [hkill, Bool.false_or] at h5
    have h6 := allLt_apply h5 _ h4
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h6
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · rw [if_neg (by omega)] at hp
      have h7 := allLt_apply (h6.1.resolve_right (by rw [hp]; decide)) _ h3
      rw [Bool.or_eq_true] at h7
      rcases h7 with h7 | h7
      · have := Nat.le_of_ble_eq_true h7; omega
      · have := Nat.le_of_ble_eq_true h7; omega
    · rw [if_pos hl] at hp
      have h7 := allLt_apply (h6.2.resolve_right (by rw [hp]; decide)) _ h3
      rw [Bool.or_eq_true] at h7
      rcases h7 with h7 | h7
      · have := Nat.le_of_ble_eq_true h7; omega
      · have := Nat.le_of_ble_eq_true h7; omega

end LehmerHomomesy
