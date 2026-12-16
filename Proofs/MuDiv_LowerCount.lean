import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Lower bound for `muDiv a (a+1)`: block sums and the pure-B gap count

Pure arithmetic. `θ L v = (-1)^(v/L)` is the `L`-block chessboard. The block
sum lemma (Lemma 2 of the paper proof) and the pure-`B` block count `C_B` are
proved here; the splice certificate count is in `MuDiv_LowerCert`, and the
arithmetic certificate lemma plus the main theorems are in `MuDiv_Lower`.
-/

namespace Leaper

/-- Block chessboard sign: `θ L v = (-1)^(v / L)`. -/
def thSign (L v : ℕ) : ℤ := if (v / L) % 2 = 0 then 1 else -1

theorem thSign_cases (L v : ℕ) : thSign L v = 1 ∨ thSign L v = -1 := by
  unfold thSign
  split_ifs <;> tauto

theorem div_block (L j u : ℕ) (hu : u < L) : (L * j + u) / L = j := by
  have hL : 0 < L := by omega
  rw [add_comm (L * j) u, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hu, zero_add]

theorem mod_block (L j u : ℕ) (hu : u < L) : (L * j + u) % L = u := by
  rw [add_comm (L * j) u, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hu

theorem thSign_block (L j u : ℕ) (hu : u < L) :
    thSign L (L * j + u) = thSign L (L * j) := by
  unfold thSign
  rw [div_block L j u hu]
  have hL : 0 < L := by omega
  rw [Nat.mul_div_cancel_left _ hL]

theorem thSign_Lj (L j : ℕ) (hL : 0 < L) :
    thSign L (L * j) = (if j % 2 = 0 then (1 : ℤ) else -1) := by
  unfold thSign
  rw [Nat.mul_div_cancel_left _ hL]

theorem thSign_add_L (hL : 0 < L) (v : ℕ) : thSign L (v + L) = - thSign L v := by
  have h1 : (v + L) / L = v / L + 1 := by
    have h2 : v + L = v + L * 1 := by ring
    rw [h2, Nat.add_mul_div_left _ _ hL, add_comm]
  unfold thSign
  rw [h1]
  by_cases h : (v / L) % 2 = 0
  · have h2 : ¬ ((v / L + 1) % 2 = 0) := by omega
    simp [h, h2]
  · have h2 : (v / L + 1) % 2 = 0 := by omega
    simp [h, h2]

/-- Sum of `θ L` over `[0, N)`: full blocks cancel in pairs. -/
theorem sum_thSign_range (L N : ℕ) (hL : 0 < L) :
    (∑ v ∈ Finset.range N, thSign L v) =
      (L : ℤ) * (if (N / L) % 2 = 1 then 1 else 0) +
        (N % L : ℤ) * thSign L (L * (N / L)) := by
  have hdecomp : N = L * (N / L) + N % L := (Nat.div_add_mod ..).symm
  have hfull : ∀ Q : ℕ,
      (∑ v ∈ Finset.range (L * (2 * Q)), thSign L v) = 0 := by
    intro Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      have h2 : L * (2 * (Q + 1)) = L * (2 * Q) + L + L := by ring
      rw [h2, Finset.sum_range_add, Finset.sum_range_add, ih, zero_add]
      have hfirst : (∑ v ∈ Finset.range L, thSign L (L * (2 * Q) + v)) = (L : ℤ) := by
        have hconst : ∀ u ∈ Finset.range L,
            thSign L (L * (2 * Q) + u) = 1 := by
          intro u hu
          rw [Finset.mem_range] at hu
          rw [thSign_block L (2 * Q) u hu, thSign_Lj _ _ hL]
          simp
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
      rw [hfirst]
      have hsecond : (∑ v ∈ Finset.range L, thSign L (L * (2 * Q) + L + v)) =
          -(L : ℤ) := by
        have hconst2 : ∀ u ∈ Finset.range L,
            thSign L (L * (2 * Q) + L + u) = -1 := by
          intro u hu
          rw [Finset.mem_range] at hu
          have hdiv : (L * (2 * Q) + L + u) / L = 2 * Q + 1 := by
            have hExp : L * (2 * Q) + L + u = L * (2 * Q + 1) + u := by ring
            rw [hExp, div_block _ _ _ hu]
          unfold thSign
          rw [hdiv]
          simp
        rw [Finset.sum_congr rfl hconst2, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_neg, mul_one]
      rw [hsecond, add_neg_cancel]
  conv_lhs => rw [hdecomp]
  rw [Finset.sum_range_add]
  have htail : ∀ u ∈ Finset.range (N % L),
      thSign L (L * (N / L) + u) = thSign L (L * (N / L)) := by
    intro u hu
    rw [Finset.mem_range] at hu
    exact thSign_block L (N / L) u (by
      have h1 : N % L < L := Nat.mod_lt N hL
      omega)
  rw [Finset.sum_congr rfl htail, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases Nat.even_or_odd (N / L) with hev | hod
  · obtain ⟨Q, hQ⟩ := hev
    have hodd : ¬ ((N / L) % 2 = 1) := by omega
    rw [ite_eq_right hodd, mul_zero, zero_add]
    have hML : L * (N / L) = L * (2 * Q) := by rw [hQ]; ring
    rw [hML, hfull Q, zero_add]
    simp
  · obtain ⟨Q, hQ⟩ := hod
    have hodd : (N / L) % 2 = 1 := by omega
    rw [ite_eq_left hodd, mul_one]
    have hML : L * (N / L) = L * (2 * Q) + L := by rw [hQ]; ring
    rw [hML, Finset.sum_range_add, hfull Q, zero_add]
    have hconst1 : ∀ u ∈ Finset.range L,
        thSign L (L * (2 * Q) + u) = 1 := by
      intro u hu
      rw [Finset.mem_range] at hu
      rw [thSign_block L (2 * Q) u hu, thSign_Lj _ _ hL]
      simp
    rw [Finset.sum_congr rfl hconst1, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have hlast : thSign L (L * (2 * Q) + L) = -1 := by
      have hExp : L * (2 * Q) + L = L * (2 * Q + 1) := by ring
      rw [hExp, thSign_Lj _ _ hL]
      simp
    rw [hlast]
    simp

/-! ## Counting even indices -/

/-- Number of even `j` with `j < N` is `(N+1)/2`. -/
theorem card_even_lt (N : ℕ) :
    ((Finset.range N).filter (fun j => j % 2 = 0)).card = (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : N % 2 = 0
    · rw [if_pos h, Finset.card_insert_of_notMem (by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega), ih]
      obtain ⟨k, hk⟩ : ∃ k, N = 2 * k ∨ N = 2 * k + 1 := ⟨N / 2, by omega⟩
      rcases hk with hk | hk <;> omega
    · rw [if_neg h, ih]
      obtain ⟨k, hk⟩ : ∃ k, N = 2 * k ∨ N = 2 * k + 1 := ⟨N / 2, by omega⟩
      rcases hk with hk | hk <;> omega

/-- `(N+1)/2 = ⌈N/2⌉` in the form used below (`Q=0` gives `0` correctly). -/
theorem ceilHalf_eq (Q : ℕ) : (Q + 1) / 2 = Q - Q / 2 := by
  rcases Nat.even_or_odd Q with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega

/-! ## The pure-B block count `C_B` -/

/-- `#{j even : (a+1)*j + a < n} = ⌈Q/2⌉` where `Q = n / (a+1)`, counted over
starts `v = (a+1)*j` with even block index `j = v / (a+1)`. -/
theorem cardB (a n : ℕ) (ha : 1 ≤ a) :
    ((Finset.range n).filter (fun v => v % (a + 1) = 0 ∧
      (v / (a + 1)) % 2 = 0 ∧ v + a < n)).card =
    n / (a + 1) - (n / (a + 1)) / 2 := by
  have hL : (0 : ℕ) < a + 1 := by omega
  set Q := n / (a + 1) with hQdef
  set R := n % (a + 1) with hRdef
  have hn : n = (a + 1) * Q + R := (Nat.div_add_mod ..).symm
  have hRlt : R < a + 1 := Nat.mod_lt _ hL
  have hfilter : (Finset.range n).filter (fun v => v % (a + 1) = 0 ∧
        (v / (a + 1)) % 2 = 0 ∧ v + a < n) =
      ((Finset.range Q).filter (fun j => j % 2 = 0)).image
        (fun j => (a + 1) * j) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro ⟨hv_n, hv0, hve, hva⟩
      have hvval : v = (a + 1) * (v / (a + 1)) := by
        have h1 := Nat.div_add_mod v (a + 1)
        rw [hv0, add_zero] at h1
        exact h1.symm
      refine ⟨v / (a + 1), ⟨?_, hve⟩, hvval.symm⟩
      have h1 : (a + 1) * (v / (a + 1)) + a < (a + 1) * Q + R := by
        rw [← hvval, ← hn]; exact hva
      rcases Nat.lt_trichotomy (v / (a + 1)) Q with h | h | h
      · exact h
      · exfalso
        rw [h] at h1
        omega
      · exfalso
        have h3 : (a + 1) * Q ≤ (a + 1) * (v / (a + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
    · intro ⟨j, ⟨hjQ, hje⟩, hvj⟩
      subst hvj
      have hjlt : (a + 1) * j < n := by
        have h1 : (a + 1) * j ≤ (a + 1) * Q := Nat.mul_le_mul_left _ (by omega)
        have hR : R < a + 1 := hRlt
        rcases Nat.eq_zero_or_pos Q with hQz | hQp
        · omega
        · have hlt : (a + 1) * j < (a + 1) * Q ∨ (a + 1) * j = (a + 1) * Q := by omega
          rcases hlt with hlt | heq
          · omega
          · have hjQ' : j = Q := Nat.mul_left_cancel hL heq
            omega
      refine ⟨hjlt, by simp, ?_, ?_⟩
      · have hdivj : ((a + 1) * j) / (a + 1) = j := Nat.mul_div_cancel_left _ hL
        rw [hdivj]
        exact hje
      · have hj2 : j + 1 ≤ Q := by omega
        have h2 : (a + 1) * (j + 1) ≤ (a + 1) * Q := Nat.mul_le_mul_left _ hj2
        have h4 : (a + 1) * (j + 1) = (a + 1) * j + (a + 1) := by ring
        omega
  rw [hfilter, Finset.card_image_of_injOn, card_even_lt, ceilHalf_eq]
  intro x _ y _ hxy
  exact Nat.mul_left_cancel hL hxy

end Leaper
