import Proofs.LehmerEdge_Check
import Proofs.LehmerEdge_Root
import Proofs.LehmerChar_BulkPoly

/-!
The complete finite test for one pattern length.

For masks other than `1 ⋯ 1 0 1` the root equation leaves finitely many pairs
(block count, `n - k`); each of them is excluded by integrality or by the
window search. For the mask `1 ⋯ 1 0 1` the slope bounds limit `n - k` in terms
of the last two letters, and the same search excludes the remaining values.
-/

namespace LehmerHomomesy

open Finset

/-! ### Masks other than `1 ⋯ 1 0 1` -/

/-- Membership of `(m, b, y)` in a list of cases. -/
def inL (L : List (ℕ × ℕ × Bool)) (m : ℕ) (y : Bool) (b : ℕ) : Bool :=
  L.any fun x => Nat.beq x.1 m && (Nat.beq x.2.1 b && (x.2.2 == y))

theorem inL_false {L : List (ℕ × ℕ × Bool)} {m b : ℕ} {y : Bool}
    (hL : ∀ x ∈ L, x.1 = m → x.2.1 = b → x.2.2 = y → False) : inL L m y b = false := by
  by_contra hne
  rw [Bool.not_eq_false, inL, List.any_eq_true] at hne
  obtain ⟨x, hx, h1⟩ := hne
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact hL x hx (Nat.eq_of_beq_eq_true h1.1) (Nat.eq_of_beq_eq_true h1.2.1) h1.2.2

/-- One value of `m` with cofactor `d`. The cases that are left to the window
search are listed in `L`. -/
def divOK3 (L : List (ℕ × ℕ × Bool)) (k b m d : ℕ) : Bool :=
  (killed k m (b + 2) || (parT k b 0 m d || inL L m false b)) &&
    (killed k m (b + 1) || (parT k b 1 m d || inL L m true b))

def quadOK3 (L : List (ℕ × ℕ × Bool)) (k b : ℕ) : Bool :=
  allLt 1001 fun d =>
    if d * (b * (b - 1) * ((k + 1) * (k + 2)) / d) == b * (b - 1) * ((k + 1) * (k + 2)) then
      divOK3 L k b d (b * (b - 1) * ((k + 1) * (k + 2)) / d) &&
        divOK3 L k b (b * (b - 1) * ((k + 1) * (k + 2)) / d) d
    else true

def linOK3 (L : List (ℕ × ℕ × Bool)) (k b : ℕ) : Bool :=
  allLt (b * (k + 1) + 1) fun m =>
    if b * (k + 1) % m == 0 then m == 0 || ((killed k m (b + 2) || inL L m false b) &&
      (killed k m (b + 1) || inL L m true b)) else true

def threeOK (L : List (ℕ × ℕ × Bool)) (k : ℕ) : Bool :=
  allLt (2 * ((k + 1) * (k + 2)) + 2) fun m => m == 0 || (killed k m 3 || inL L m false 1)

theorem divOK3_apply {L : List (ℕ × ℕ × Bool)} {k b y m d : ℕ} (hy : y ≤ 1) (h : divOK3 L k b m d = true)
    (hk : killed k m (b + 2 - y) = false) (hp : parT k b y m d = false)
    (he : inL L m (decide (y = 1)) b = false) : False := by
  unfold divOK3 at h
  rw [Bool.and_eq_true] at h
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl
  · have h1 := h.1
    rw [show b + 2 = b + 2 - 0 by omega, hk, hp] at h1
    have h2 : inL L m false b = true := by simpa using h1
    have h3 : inL L m false b = false := by simpa using he
    rw [h3] at h2
    exact Bool.false_ne_true h2
  · have h1 := h.2
    rw [show b + 1 = b + 2 - 1 by omega, hk, hp] at h1
    have h2 : inL L m true b = true := by simpa using h1
    have h3 : inL L m true b = false := by simpa using he
    rw [h3] at h2
    exact Bool.false_ne_true h2

theorem quad_false3 {L : List (ℕ × ℕ × Bool)} {k b y m : ℕ} (hm : 1 ≤ m) (hb : 2 ≤ b) (hy : y ≤ 1)
    (hkill : killed k m (b + 2 - y) = false) (hOK : quadOK3 L k b = true)
    (hX : b * (b - 1) * ((k + 1) * (k + 2)) < 1001 * 1001) {s t q : ℤ} (hs : s = 1 ∨ s = -1)
    (ht : |t| ≤ (2 + (y : ℤ)) * ((k : ℤ) + 1)) (hq : Even q)
    (h : (b : ℤ) * ((b : ℤ) - 1) * (s * (((k : ℤ) + 1) * ((k : ℤ) + 2))) +
      (b : ℤ) * (((k : ℤ) + 2) * t) * (m : ℤ) + q * ((m : ℤ) * ((m : ℤ) - 1)) = 0)
    (he : inL L m (decide (y = 1)) b = false) : False := by
  have hXz : ((b * (b - 1) * ((k + 1) * (k + 2)) : ℕ) : ℤ) =
      (b : ℤ) * ((b : ℤ) - 1) * (((k : ℤ) + 1) * ((k : ℤ) + 2)) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ b)]
    ring
  have hdvd : m ∣ b * (b - 1) * ((k + 1) * (k + 2)) := by
    have : (m : ℤ) ∣ ((b * (b - 1) * ((k + 1) * (k + 2)) : ℕ) : ℤ) := by
      rw [hXz]
      rcases hs with rfl | rfl
      · exact ⟨-((b : ℤ) * (((k : ℤ) + 2) * t) + q * ((m : ℤ) - 1)), by linear_combination h⟩
      · exact ⟨(b : ℤ) * (((k : ℤ) + 2) * t) + q * ((m : ℤ) - 1), by linear_combination -h⟩
    exact_mod_cast this
  obtain ⟨d, hd⟩ := hdvd
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have hred : s * (d : ℤ) + (b : ℤ) * ((k : ℤ) + 2) * t + q * ((m : ℤ) - 1) = 0 := by
    have hdz : (b : ℤ) * ((b : ℤ) - 1) * (((k : ℤ) + 1) * ((k : ℤ) + 2)) = (m : ℤ) * d := by
      rw [← hXz, hd]
      push_cast
      ring
    have h2 : (m : ℤ) * (s * (d : ℤ) + (b : ℤ) * ((k : ℤ) + 2) * t + q * ((m : ℤ) - 1)) = 0 := by
      linear_combination h - s * hdz
    exact (mul_eq_zero.mp h2).resolve_left hm0
  have hT := parT_false hm hs ht hq hred
  have hpos : 0 < b * (b - 1) * ((k + 1) * (k + 2)) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [mul_zero] at hd; omega
    · exact hd0
  unfold quadOK3 at hOK
  rcases Nat.lt_or_ge m 1001 with hlt | hge
  · have h1 := allLt_apply hOK m hlt
    rw [hd, Nat.mul_div_cancel_left d (by omega)] at h1
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at h1
    exact divOK3_apply hy h1.1 hkill hT he
  · have hdlt : d < 1001 := by
      by_contra hcon
      have := Nat.mul_le_mul hge (not_lt.mp hcon)
      omega
    have h1 := allLt_apply hOK d hdlt
    rw [hd, Nat.mul_div_cancel _ hd0, mul_comm d m] at h1
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at h1
    exact divOK3_apply hy h1.2 hkill hT he

/-- If the last four letters are adjacent the pattern is not homomesic. -/
theorem not_xw {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) (hx : adj ⟨k - 3, by omega⟩ = true)
    (hw : adj ⟨k - 4, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  intro hhom
  by_cases hy : adj ⟨k - 2, by omega⟩ = true
  · refine endBlock4_single_not_homomesic hk hn pat adj ?_ hhom
    intro i hi
    have hi1 : i.1 = k - 4 ∨ i.1 = k - 3 ∨ i.1 = k - 2 := by omega
    rcases hi1 with h | h | h
    · rw [show i = ⟨k - 4, by omega⟩ from Fin.ext h]; exact hw
    · rw [show i = ⟨k - 3, by omega⟩ from Fin.ext h]; exact hx
    · rw [show i = ⟨k - 2, by omega⟩ from Fin.ext h]; exact hy
  · have hz := sum_tailCoeff_eq_zero_of_homomesic (by omega : 4 ≤ n) pat adj hhom
    rw [sum_eq_xw_true (by omega) hk hn pat adj hx hw, if_neg hy, add_zero] at hz
    refine mul_ne_zero ?_ (patCoeff_full_ne_zero hk pat) hz
    have := blocksBefore_pos (m := maskOf adj) (j := k - 3) (by omega)
    exact_mod_cast (Nat.choose_pos (by omega)).ne'

theorem blocks_eq_zc (m : ℕ → Bool) (K : ℕ) :
    blocksBefore m (K + 2) = 1 + zc m K + if m K then 0 else 1 := by
  unfold blocksBefore zc
  rw [if_neg (by omega), show K + 2 - 1 = K + 1 by omega, card_filter, sum_range_succ, add_assoc]
  congr 2
  · exact sum_congr rfl fun i _ => by cases m i <;> simp
  · cases m K <;> simp

/-- All masks but `1 ⋯ 1 0 1`, when the cases listed in `L` are excluded. -/
theorem not_homomesic_of_cases {K m : ℕ} (L : List (ℕ × ℕ × Bool)) (hK : 2 ≤ K) (hK2 : K ≤ 30)
    (h0 : ∀ B < K + 2, killed (K + 2) 0 (B + 1) = true)
    (hQ : ∀ b, 2 ≤ b → b ≤ K → quadOK3 L (K + 2) b = true)
    (hL : ∀ b, 1 ≤ b → b < K → linOK3 L (K + 2) b = true) (hT : threeOK L (K + 2) = true)
    (pat : Equiv.Perm (Fin (K + 2))) (adj : Fin (K + 2 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (K + 2 - 1), i.1 + 3 < K + 2 → adj i = true) ∧
      adj ⟨K + 2 - 3, by omega⟩ = false ∧ adj ⟨K + 2 - 2, by omega⟩ = true))
    (hedge : 1 ≤ m → ¬ (maskOf adj (K - 2) = true ∧ maskOf adj (K - 1) = true) →
      ∀ x ∈ L, x.1 = m → x.2.1 = zc (maskOf adj) K → x.2.2 = maskOf adj K →
        ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (K + 2 + m)) => (occGen pat adj σ : ℤ))) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (K + 2 + m)) => (occGen pat adj σ : ℤ)) := by
  intro hhom
  have hkill := killed_false (by omega) (by omega) pat adj hhom
  rw [Nat.add_sub_cancel_left] at hkill
  have hBk : blocksBefore (maskOf adj) (K + 2) ≤ K + 2 := blocksBefore_le (by omega)
  have hBp : 1 ≤ blocksBefore (maskOf adj) (K + 2) := blocksBefore_pos (by omega)
  have hB := blocks_eq_zc (maskOf adj) K
  have hyK : maskOf adj K = adj ⟨K + 2 - 2, by omega⟩ := by
    rw [maskOf_apply adj (show K < K + 2 - 1 by omega)]; rfl
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 := h0 (blocksBefore (maskOf adj) (K + 2) - 1) (by omega)
    rw [Nat.sub_add_cancel hBp, hkill] at h1
    exact Bool.false_ne_true h1
  · have h4 : ¬ (maskOf adj (K - 2) = true ∧ maskOf adj (K - 1) = true) := by
      rintro ⟨h1, h2⟩
      refine not_xw (by omega) (by omega) pat adj ?_ ?_ hhom
      · rw [← h2, maskOf_apply adj (show K - 1 < K + 2 - 1 by omega)]
        exact congrArg adj (Fin.ext (by simp only; omega))
      · rw [← h1, maskOf_apply adj (show K - 2 < K + 2 - 1 by omega)]
        exact congrArg adj (Fin.ext (by simp only; omega))
    replace hedge := inL_false fun x hx h1 h2 h3 => hedge hm h4 x hx h1 h2 h3 hhom
    rcases root_equation_y (by omega) (by omega) pat adj hadj hhom with
      ⟨b, y, s, t, q, hb, hbk, hy, hyi, hBy, hs, ht, hq, he⟩ |
      ⟨b, y, s, t, hb, hbk, hy, hyi, hBy, hs, he⟩ | ⟨hB3, hy, hle⟩
    · rw [Nat.add_sub_cancel_left] at he
      rw [← hyK] at hyi
      have hzb : zc (maskOf adj) K = b := by
        split_ifs at hB with hh
        · have := hyi.2 hh; omega
        · have : y ≠ 1 := fun h => hh (hyi.1 h)
          omega
      have hyd : maskOf adj K = decide (y = 1) := by
        by_cases hh : y = 1
        · rw [hyi.1 hh, hh]; rfl
        · rw [decide_eq_false hh]; exact Bool.eq_false_of_not_eq_true fun h => hh (hyi.2 h)
      rw [hzb, hyd] at hedge
      refine quad_false3 hm hb hy ?_ (hQ b hb (by omega)) ?_ hs ht hq he hedge
      · rw [← hBy, Nat.add_sub_cancel]; exact hkill
      · have e1 : b * (b - 1) ≤ 30 * 29 := Nat.mul_le_mul (by omega) (by omega)
        have e2 : (K + 2 + 1) * (K + 2 + 2) ≤ 33 * 34 := Nat.mul_le_mul (by omega) (by omega)
        have e3 := Nat.mul_le_mul e1 e2
        omega
    · rw [Nat.add_sub_cancel_left] at he
      rw [← hyK] at hyi
      have hdvd : m ∣ b * (K + 2 + 1) := by
        have : (m : ℤ) ∣ ((b * (K + 2 + 1) : ℕ) : ℤ) := by
          push_cast at he ⊢
          rcases hs with rfl | rfl
          · exact ⟨-t, by linear_combination he⟩
          · exact ⟨t, by linear_combination -he⟩
        exact_mod_cast this
      have hle := Nat.le_of_dvd (Nat.mul_pos hb (Nat.succ_pos _)) hdvd
      have h1 := allLt_apply (hL b hb (by omega)) m (Nat.lt_succ_of_le hle)
      rw [Nat.mod_eq_zero_of_dvd hdvd] at h1
      simp only [beq_self_eq_true, ite_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · omega
      · split_ifs at hB with hh
        · have hy1 := hyi.2 hh
          have hz : zc (maskOf adj) K = b := by omega
          rw [show blocksBefore (maskOf adj) (K + 2) = b + 1 by omega] at hkill
          rw [hh, hz] at hedge
          rw [hkill, hedge] at h1
          exact absurd h1.2 (by decide)
        · have hy0 : y ≠ 1 := fun h => hh (hyi.1 h)
          have hz : zc (maskOf adj) K = b := by omega
          rw [show blocksBefore (maskOf adj) (K + 2) = b + 2 by omega] at hkill
          rw [Bool.eq_false_of_not_eq_true hh, hz] at hedge
          rw [hkill, hedge] at h1
          exact absurd h1.1 (by decide)
    · rw [Nat.add_sub_cancel_left] at hle
      have h1 := allLt_apply (show allLt _ _ = true from hT) m (by omega)
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rw [← hyK] at hy
      rw [hy, if_neg (by simp)] at hB
      rw [hy, show zc (maskOf adj) K = 1 by omega] at hedge
      rw [hB3] at hkill
      rw [hkill, hedge] at h1
      rcases h1 with h1 | h1 | h1
      · omega
      · exact Bool.false_ne_true h1
      · exact Bool.false_ne_true h1

/-- The finite test for all masks but `1 ⋯ 1 0 1`. -/
theorem not_homomesic_of_tests {K m : ℕ} (L : List (ℕ × ℕ × Bool)) (hK : 2 ≤ K) (hK2 : K ≤ 30)
    (h0 : ∀ B < K + 2, killed (K + 2) 0 (B + 1) = true)
    (hQ : ∀ b, 2 ≤ b → b ≤ K → quadOK3 L (K + 2) b = true)
    (hL : ∀ b, 1 ≤ b → b < K → linOK3 L (K + 2) b = true) (hT : threeOK L (K + 2) = true)
    (hedge : ∀ x ∈ L, edgeOK (K + 2) x.1 x.2.2 x.2.1 = true)
    (pat : Equiv.Perm (Fin (K + 2))) (adj : Fin (K + 2 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (K + 2 - 1), i.1 + 3 < K + 2 → adj i = true) ∧
      adj ⟨K + 2 - 3, by omega⟩ = false ∧ adj ⟨K + 2 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (K + 2 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_cases L hK hK2 h0 hQ hL hT pat adj hadj ?_
  rintro hm h4 ⟨m', b, y⟩ hx rfl rfl rfl hhom
  have h1 := hedge _ hx
  rw [edgeOK_false hK hm pat adj h4 hhom] at h1
  exact Bool.false_ne_true h1

end LehmerHomomesy
