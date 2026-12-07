import Proofs.FibClosedC_Frame
import Mathlib.Tactic.IntervalCases

/-!
# The three kinds of boundaries for k ≥ 3 (main-proof.md section 5)

Layer M = n + 1 (paper m = k - 1, n ≥ 1): x = x M, y = y M, X = Xlen M, Y = Ylen M,
and the layer below: z = x n, v = y n, Z = Xlen n, V = Ylen n, with X = 2Z + V and
Y = Z + V.  The block starts b_i = blockStart M i and b'_j = blockStart n j satisfy
b_0 = b'_3, b_0 + Y = b'_5, b_2 = b'_8, b_2 + Y = b'_10, b_3 = b'_11.

* stepA_even : section 5.1, overlap allowed, at p_k = b_0 + Y with factor x x (2X).
* stepA_odd  : section 5.2, overlap allowed, at |U_{2k}| = b_3 with factor x y (X + Y).
* stepB_even : section 5.1, no overlap, at p_k with factor C_k (X + Y).
* stepB_odd  : section 5.3, no overlap, at p'_k = b_2 + Y with factor D_k (2X).
-/

namespace MBonacciCC

/-! ## Arithmetic of the block starts -/

theorem blockStart_mono (m : Nat) {a b : Nat} (h : a ≤ b) : blockStart m a ≤ blockStart m b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (blockStart_le_succ m _)

theorem bs_chain (m : Nat) :
    blockStart m 1 = blockStart m 0 + Xlen m ∧ blockStart m 2 = blockStart m 1 + Ylen m ∧
    blockStart m 3 = blockStart m 2 + Xlen m ∧ blockStart m 4 = blockStart m 3 + Xlen m ∧
    blockStart m 5 = blockStart m 4 + Ylen m ∧ blockStart m 6 = blockStart m 5 + Xlen m ∧
    blockStart m 7 = blockStart m 6 + Ylen m ∧ blockStart m 8 = blockStart m 7 + Xlen m ∧
    blockStart m 9 = blockStart m 8 + Xlen m ∧ blockStart m 10 = blockStart m 9 + Ylen m ∧
    blockStart m 11 = blockStart m 10 + Xlen m ∧ blockStart m 12 = blockStart m 11 + Xlen m ∧
    blockStart m 13 = blockStart m 12 + Ylen m ∧ blockStart m 14 = blockStart m 13 + Xlen m ∧
    blockStart m 15 = blockStart m 14 + Ylen m ∧ blockStart m 16 = blockStart m 15 + Xlen m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [blockStart_succ] <;> split_ifs with h <;> first | rfl | exact absurd h (by decide)

theorem X_succ (n : Nat) : Xlen (n + 1) = 2 * Xlen n + Ylen n := by
  unfold Xlen Ylen
  have h1 : Nat.fib (2 * n + 4) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := Nat.fib_add_two
  have h2 : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := Nat.fib_add_two
  rw [show 2 * (n + 1) + 2 = 2 * n + 4 by omega]
  omega

theorem Y_succ (n : Nat) : Ylen (n + 1) = Xlen n + Ylen n := by
  unfold Xlen Ylen
  have h2 : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := Nat.fib_add_two
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  omega

theorem bs_layer (n : Nat) : blockStart (n + 1) 0 = blockStart n 0 + 2 * Xlen n + Ylen n := by
  show (U 2 (2 * (n + 1))).length = (U 2 (2 * n)).length + 2 * Xlen n + Ylen n
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, U2_decomp, List.length_append, List.length_append,
    r_length, r_length]
  unfold Xlen Ylen
  have h2 : Nat.fib (2 * n + 1 + 2) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := Nat.fib_add_two
  omega

theorem Xlen_pos (m : Nat) : 0 < Xlen m := Nat.fib_pos.mpr (by omega)
theorem Ylen_pos (m : Nat) : 0 < Ylen m := Nat.fib_pos.mpr (by omega)

/-! ## Letters and block contents -/

theorem take_one_of_head {l : List Nat} {c : Nat} (h : l.head? = some c) : l.take 1 = [c] := by
  cases l with
  | nil => simp at h
  | cons d t => simp at h; simp [h]

/-- The first letter of block i is f[i] (x starts with 0, y with 1). -/
theorem hw_blockStart (m : Nat) (hm : 1 ≤ m) (i : Nat) : hw 2 (blockStart m i) = hw 2 i := by
  have hf := fac_blocks m hm i 1
  rw [blkLetters_one] at hf
  have hpos : 1 ≤ (psiPow m [hw 2 i]).length := by
    rw [psiPow_letter_length m hm _ (hw2_lt i)]
    split_ifs
    · exact Xlen_pos m
    · exact Ylen_pos m
  have h1 := congrArg (List.take 1) hf
  rw [fac_take hpos] at h1
  have h2 : fac 2 (blockStart m i) 1 = [hw 2 (blockStart m i)] := by simp [fac]
  rw [h2] at h1
  rcases (by have := hw2_lt i; omega : hw 2 i = 0 ∨ hw 2 i = 1) with h | h
  · have hx : (r (2 * m)).head? = some 0 := x_head m
    rw [h, psiPow_zero, take_one_of_head hx] at h1
    rw [h]; simpa using h1
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hy : (r (2 * (k + 1) - 1)).head? = some 1 := y_head (k + 1) hm
    rw [h, psiPow_one, take_one_of_head hy] at h1
    rw [h]; simpa using h1

theorem hw_of_fac_eq {j p L t : Nat} (h : fac 2 j L = fac 2 p L) (ht : t < L) :
    hw 2 (j + t) = hw 2 (p + t) := by
  have := congrArg (fun l => l[t]?) h
  simpa [fac, ht] using this

theorem occX {m j : Nat} (h : OccAt 2 j (x m)) : fac 2 j (Xlen m) = x m := by
  unfold OccAt at h; rwa [x_length] at h

theorem occ_of_facX {m j : Nat} (h : fac 2 j (Xlen m) = x m) : OccAt 2 j (x m) := by
  unfold OccAt; rwa [x_length]

theorem fac_yblock (m : Nat) (hm : 1 ≤ m) (i : Nat) (h1 : hw 2 i = 1) :
    fac 2 (blockStart m i) (Ylen m) = y m := by
  have hf := fac_blocks m hm i 1
  rw [blkLetters_one, h1] at hf
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [psiPow_one] at hf
  have hl : (r (2 * (k + 1) - 1)).length = Ylen (k + 1) := y_length (k + 1) hm
  rw [hl] at hf
  exact hf

/-- A prefix of length l ≤ X read at an occurrence of x. -/
theorem fac_occ_take {m j l : Nat} (h : OccAt 2 j (x m)) (hl : l ≤ Xlen m) :
    fac 2 j l = (x m).take l := by
  rw [← occX h, fac_take hl]

/-- Prefix equality transported to a shorter length. -/
theorem fac_eq_take {j p L l : Nat} (h : fac 2 j L = fac 2 p L) (hl : l ≤ L) :
    fac 2 j l = fac 2 p l := by
  rw [← fac_take hl, h, fac_take hl]

/-- Splitting an equality of factors at a point a. -/
theorem fac_eq_drop {j p a b : Nat} (h : fac 2 j (a + b) = fac 2 p (a + b)) :
    fac 2 (j + a) b = fac 2 (p + a) b := by
  rw [fac_append, fac_append] at h
  exact (List.append_inj h (by simp [fac_length])).2

/-! ## Occurrence windows (Theorem 3.1 on small block ranges) -/

theorem occ_below_b3 (M : Nat) (hM : 1 ≤ M) {j : Nat} (hj : OccAt 2 j (x M))
    (hlt : j < blockStart M 3) :
    j = pi M ∨ j = blockStart M 0 ∨ j = blockStart M 0 + Ylen M ∨ j = blockStart M 2 := by
  obtain ⟨c1, c2, c3, -⟩ := bs_chain M
  have hYX := Ylen_le_Xlen M
  rcases occ_complete M hM j hj with h | ⟨i, hi, rfl⟩ | ⟨i, h0, h1, rfl⟩
  · exact Or.inl h
  · have : i < 3 := by
      by_contra hge; have := blockStart_mono M (show 3 ≤ i by omega); omega
    interval_cases i
    · exact Or.inr (Or.inl rfl)
    · exact absurd hi (by decide)
    · exact Or.inr (Or.inr (Or.inr rfl))
  · have : i < 3 := by
      by_contra hge; have := blockStart_mono M (show 3 ≤ i by omega); omega
    interval_cases i
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)

theorem occ_b3_b5 (M : Nat) (hM : 1 ≤ M) {j : Nat} (hj : OccAt 2 j (x M))
    (h3 : blockStart M 3 < j) (h5 : j < blockStart M 5) : j = blockStart M 3 + Ylen M := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := bs_chain M
  have hYX := Ylen_le_Xlen M
  have hpi := pi_add_X M hM
  rcases occ_complete M hM j hj with h | ⟨i, hi, rfl⟩ | ⟨i, h0, h1, rfl⟩
  · omega
  · have : 3 < i := by
      by_contra hle; have := blockStart_mono M (show i ≤ 3 by omega); omega
    have : i < 5 := by
      by_contra hge; have := blockStart_mono M (show 5 ≤ i by omega); omega
    interval_cases i
    exact absurd hi (by decide)
  · have : 3 ≤ i := by
      by_contra hlt; have := blockStart_mono M (show i ≤ 2 by omega); omega
    have : i < 5 := by
      by_contra hge; have := blockStart_mono M (show 5 ≤ i by omega); omega
    interval_cases i
    · rfl
    · exact absurd h0 (by decide)

theorem occ_b5_b8 (M : Nat) (hM : 1 ≤ M) {j : Nat} (hj : OccAt 2 j (x M))
    (h5 : blockStart M 5 < j) (h8 : j < blockStart M 8) :
    j = blockStart M 5 + Ylen M ∨ j = blockStart M 7 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -⟩ := bs_chain M
  have hYX := Ylen_le_Xlen M
  have hpi := pi_add_X M hM
  rcases occ_complete M hM j hj with h | ⟨i, hi, rfl⟩ | ⟨i, h0, h1, rfl⟩
  · omega
  · have : 5 < i := by
      by_contra hle; have := blockStart_mono M (show i ≤ 5 by omega); omega
    have : i < 8 := by
      by_contra hge; have := blockStart_mono M (show 8 ≤ i by omega); omega
    interval_cases i
    · exact absurd hi (by decide)
    · exact Or.inr rfl
  · have : 5 ≤ i := by
      by_contra hlt; have := blockStart_mono M (show i ≤ 4 by omega); omega
    have : i < 8 := by
      by_contra hge; have := blockStart_mono M (show 8 ≤ i by omega); omega
    interval_cases i
    · exact Or.inl rfl
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)


/-! ## Section 5.1, overlap allowed: c-step x x at p_k = b_0 + Y -/

theorem stepA_even (n : Nat) (hn : 1 ≤ n) :
    ClosedCStep 2 (blockStart (n + 1) 0 + Ylen (n + 1)) (2 * Xlen (n + 1)) := by
  have hM : 1 ≤ n + 1 := by omega
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := bs_chain (n + 1)
  have hYX := Ylen_le_Xlen (n + 1)
  have hY0 := Ylen_pos (n + 1)
  have hX0 := Xlen_pos (n + 1)
  have hXY := Xlen_lt_two_Ylen (n + 1) hM
  have hpi := pi_add_X (n + 1) hM
  have oPi := occ_exists_pi (n + 1) hM
  have o0 := occ_block (n + 1) hM 0 (by decide)
  have oP := occ_offset (n + 1) hM 0 (by decide) (by decide)
  have o2 := occ_block (n + 1) hM 2 (by decide)
  have hs : fac 2 (blockStart (n + 1) 0 + Ylen (n + 1)) (2 * Xlen (n + 1)) =
      x (n + 1) ++ x (n + 1) := by
    rw [two_mul, fac_append, occX oP,
      show blockStart (n + 1) 0 + Ylen (n + 1) + Xlen (n + 1) = blockStart (n + 1) 2 by omega,
      occX o2]
  have hpre : fac 2 (pi (n + 1)) (2 * Xlen (n + 1)) = x (n + 1) ++ x (n + 1) := by
    rw [two_mul, fac_append, occX oPi, hpi, occX o0]
  apply closedStep_of (M := 2 * Xlen (n + 1)) (by omega) le_rfl
    ⟨pi (n + 1), by omega, by rw [hpre, hs]⟩
  · apply closed_of_return (l := Xlen (n + 1)) hX0 (by omega)
    · rw [show blockStart (n + 1) 0 + Ylen (n + 1) + (2 * Xlen (n + 1) - Xlen (n + 1)) =
        blockStart (n + 1) 2 by omega, occX o2, occX oP]
    · intro i hi0 hi heq
      rw [occX oP] at heq
      exact occ_no_between (n + 1) hM oP o2 (occ_of_facX heq) (by omega) (by omega) (by omega) hXY
  · rintro ⟨j, hj, he⟩
    have hjo : OccAt 2 j (x (n + 1)) :=
      occ_of_facX (by rw [fac_eq_take (l := Xlen (n + 1)) he (by omega), occX oP])
    rcases occ_below_b3 (n + 1) hM hjo (by omega) with rfl | rfl | rfl | rfl
    · have := hw_of_fac_eq he (show 2 * Xlen (n + 1) < 2 * Xlen (n + 1) + 1 by omega)
      rw [show pi (n + 1) + 2 * Xlen (n + 1) = blockStart (n + 1) 1 by omega,
        show blockStart (n + 1) 0 + Ylen (n + 1) + 2 * Xlen (n + 1) = blockStart (n + 1) 3 by omega,
        hw_blockStart _ hM, hw_blockStart _ hM] at this
      exact absurd this (by decide)
    · have := hw_of_fac_eq he (show Xlen (n + 1) < 2 * Xlen (n + 1) + 1 by omega)
      rw [← c1,
        show blockStart (n + 1) 0 + Ylen (n + 1) + Xlen (n + 1) = blockStart (n + 1) 2 by omega,
        hw_blockStart _ hM, hw_blockStart _ hM] at this
      exact absurd this (by decide)
    · omega
    · omega
  · intro L' h1 h2
    exact absurd h2 (by omega)

/-! ## Section 5.2, overlap allowed: c-step x y at |U_{2k}| = b_3 -/

theorem stepA_odd (n : Nat) (hn : 1 ≤ n) :
    ClosedCStep 2 (blockStart (n + 1) 3) (Xlen (n + 1) + Ylen (n + 1)) := by
  have hM : 1 ≤ n + 1 := by omega
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := bs_chain (n + 1)
  have hYX := Ylen_le_Xlen (n + 1)
  have hY0 := Ylen_pos (n + 1)
  have hX0 := Xlen_pos (n + 1)
  have hXY := Xlen_lt_two_Ylen (n + 1) hM
  have hpi := pi_add_X (n + 1) hM
  have o0 := occ_block (n + 1) hM 0 (by decide)
  have o3 := occ_block (n + 1) hM 3 (by decide)
  have o3Y := occ_offset (n + 1) hM 3 (by decide) (by decide)
  have y1 := fac_yblock (n + 1) hM 1 (by decide)
  have y4 := fac_yblock (n + 1) hM 4 (by decide)
  have hb0 : fac 2 (blockStart (n + 1) 0) (Xlen (n + 1) + Ylen (n + 1)) =
      x (n + 1) ++ y (n + 1) := by
    rw [fac_append, occX o0, ← c1, y1]
  have hb3 : fac 2 (blockStart (n + 1) 3) (Xlen (n + 1) + Ylen (n + 1)) =
      x (n + 1) ++ y (n + 1) := by
    rw [fac_append, occX o3, ← c4, y4]
  apply closedStep_of (M := 2 * Xlen (n + 1) + Ylen (n + 1)) (by omega) (by omega)
    ⟨blockStart (n + 1) 0, by omega, by rw [hb0, hb3]⟩
  · apply closed_of_return (l := Xlen (n + 1)) hX0 (by omega)
    · rw [show blockStart (n + 1) 3 + (Xlen (n + 1) + Ylen (n + 1) - Xlen (n + 1)) =
        blockStart (n + 1) 3 + Ylen (n + 1) by omega, occX o3Y, occX o3]
    · intro i hi0 hi heq
      rw [occX o3] at heq
      exact occ_no_between (n + 1) hM o3 o3Y (occ_of_facX heq) (by omega) (by omega) (by omega) hXY
  · rintro ⟨j, hj, he⟩
    have hjo : OccAt 2 j (x (n + 1)) :=
      occ_of_facX (by rw [fac_eq_take (l := Xlen (n + 1)) he (by omega), occX o3])
    rcases occ_below_b3 (n + 1) hM hjo hj with rfl | rfl | rfl | rfl
    · have := hw_of_fac_eq he
        (show Xlen (n + 1) < 2 * Xlen (n + 1) + Ylen (n + 1) + 1 by omega)
      rw [hpi, show blockStart (n + 1) 3 + Xlen (n + 1) = blockStart (n + 1) 4 by omega,
        hw_blockStart _ hM, hw_blockStart _ hM] at this
      exact absurd this (by decide)
    · have := hw_of_fac_eq he (show 2 * Xlen (n + 1) + Ylen (n + 1) <
        2 * Xlen (n + 1) + Ylen (n + 1) + 1 by omega)
      rw [show blockStart (n + 1) 0 + (2 * Xlen (n + 1) + Ylen (n + 1)) = blockStart (n + 1) 3 by
          omega,
        show blockStart (n + 1) 3 + (2 * Xlen (n + 1) + Ylen (n + 1)) = blockStart (n + 1) 6 by
          omega,
        hw_blockStart _ hM, hw_blockStart _ hM] at this
      exact absurd this (by decide)
    · have := hw_of_fac_eq he
        (show Xlen (n + 1) < 2 * Xlen (n + 1) + Ylen (n + 1) + 1 by omega)
      rw [show blockStart (n + 1) 0 + Ylen (n + 1) + Xlen (n + 1) = blockStart (n + 1) 2 by omega,
        show blockStart (n + 1) 3 + Xlen (n + 1) = blockStart (n + 1) 4 by omega,
        hw_blockStart _ hM, hw_blockStart _ hM] at this
      exact absurd this (by decide)
    · have := hw_of_fac_eq he
        (show Xlen (n + 1) < 2 * Xlen (n + 1) + Ylen (n + 1) + 1 by omega)
      rw [← c3, show blockStart (n + 1) 3 + Xlen (n + 1) = blockStart (n + 1) 4 by omega,
        hw_blockStart _ hM, hw_blockStart _ hM] at this
      exact absurd this (by decide)
  · intro L' h1 h2 hc
    obtain ⟨l, hl0, hlL, hret, hfirst⟩ := closed_return hc (by omega)
    by_cases hlX : l ≤ Xlen (n + 1)
    · have hretY : fac 2 (blockStart (n + 1) 3 + Ylen (n + 1)) l =
          fac 2 (blockStart (n + 1) 3) l := by
        rw [fac_occ_take o3Y hlX, fac_occ_take o3 hlX]
      by_cases hd : Ylen (n + 1) < L' - l
      · exact hfirst _ hY0 hd hretY
      · omega
    · have hocc : OccAt 2 (blockStart (n + 1) 3 + (L' - l)) (x (n + 1)) :=
        occ_of_facX (by rw [fac_eq_take (l := Xlen (n + 1)) hret (by omega), occX o3])
      have hdY := occ_b3_b5 (n + 1) hM hocc (by omega) (by omega)
      have := hw_of_fac_eq hret (show Xlen (n + 1) < l by omega)
      rw [show blockStart (n + 1) 3 + (L' - l) + Xlen (n + 1) = blockStart (n + 1) 5 by omega,
        show blockStart (n + 1) 3 + Xlen (n + 1) = blockStart (n + 1) 4 by omega,
        hw_blockStart _ hM, hw_blockStart _ hM] at this
      exact absurd this (by decide)


/-! ## Layer n blocks z v z inside one x-block of layer n + 1 -/

theorem fac_blocks_zvz (n : Nat) (hn : 1 ≤ n) (i : Nat) (h0 : hw 2 i = 0)
    (h1 : hw 2 (i + 1) = 1) (h2 : hw 2 (i + 2) = 0) :
    fac 2 (blockStart n i) (Xlen (n + 1)) = psiPow n [0, 1, 0] := by
  have hf := fac_blocks n hn i 3
  have hl : blkLetters i 3 = [0, 1, 0] := by
    simp [blkLetters, List.range_succ, h0, h1, h2]
  rw [hl] at hf
  have hlen : (psiPow n [0, 1, 0]).length = Xlen (n + 1) := by
    rw [show ([0, 1, 0] : List Nat) = [0] ++ [1] ++ [0] from rfl, psiPow_append, psiPow_append,
      List.length_append, List.length_append, psiPow_letter_length n hn 0 (by omega),
      psiPow_letter_length n hn 1 (by omega), X_succ]
    simp only [if_true, show (1 : Nat) ≠ 0 by omega, if_false]
    omega
  rw [hlen] at hf
  exact hf

/-! ## Section 5.1, no overlap: c-step C_k at p_k = b_0 + Y -/

theorem stepB_even (n : Nat) (hn : 1 ≤ n) :
    ClosedCStepNO 2 (blockStart (n + 1) 0 + Ylen (n + 1)) (Xlen (n + 1) + Ylen (n + 1)) := by
  have hM : 1 ≤ n + 1 := by omega
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := bs_chain (n + 1)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, -⟩ := bs_chain n
  have hL := bs_layer n
  have hXs := X_succ n
  have hYs := Y_succ n
  have hZ0 := Xlen_pos n
  have hV0 := Ylen_pos n
  have hYX := Ylen_le_Xlen (n + 1)
  have hY0 := Ylen_pos (n + 1)
  have hX0 := Xlen_pos (n + 1)
  have hpi := pi_add_X (n + 1) hM
  have oPi := occ_exists_pi (n + 1) hM
  have o0 := occ_block (n + 1) hM 0 (by decide)
  have oP := occ_offset (n + 1) hM 0 (by decide) (by decide)
  have o2 := occ_block (n + 1) hM 2 (by decide)
  have hpre : fac 2 (pi (n + 1)) (Xlen (n + 1) + Ylen (n + 1)) =
      x (n + 1) ++ (x (n + 1)).take (Ylen (n + 1)) := by
    rw [fac_append, occX oPi, hpi, fac_occ_take o0 hYX]
  have hs : fac 2 (blockStart (n + 1) 0 + Ylen (n + 1)) (Xlen (n + 1) + Ylen (n + 1)) =
      x (n + 1) ++ (x (n + 1)).take (Ylen (n + 1)) := by
    rw [fac_append, occX oP,
      show blockStart (n + 1) 0 + Ylen (n + 1) + Xlen (n + 1) = blockStart (n + 1) 2 by omega,
      fac_occ_take o2 hYX]
  apply closedStepNO_of (M := Xlen (n + 1) + Ylen (n + 1)) (by omega) le_rfl
    ⟨pi (n + 1), by omega, by rw [hpre, hs]⟩
  · apply closed_of_return (l := Ylen (n + 1)) hY0 (by omega)
    · rw [show blockStart (n + 1) 0 + Ylen (n + 1) + (Xlen (n + 1) + Ylen (n + 1) - Ylen (n + 1)) =
        blockStart (n + 1) 2 by omega, fac_occ_take o2 hYX, fac_occ_take oP hYX]
    · intro i hi0 hi heq
      have hp5 : blockStart (n + 1) 0 + Ylen (n + 1) = blockStart n 5 := by omega
      have oz5 := occ_block n hn 5 (by decide)
      have hzP : fac 2 (blockStart (n + 1) 0 + Ylen (n + 1)) (Xlen n) = x n := by
        rw [hp5]; exact occX oz5
      have hocc : OccAt 2 (blockStart (n + 1) 0 + Ylen (n + 1) + i) (x n) :=
        occ_of_facX (by rw [fac_eq_take (l := Xlen n) heq (by omega), hzP])
      have hlet := hw_of_fac_eq heq (show Xlen n < Ylen (n + 1) by omega)
      have h6 : hw 2 (blockStart (n + 1) 0 + Ylen (n + 1) + Xlen n) = 1 := by
        rw [show blockStart (n + 1) 0 + Ylen (n + 1) + Xlen n = blockStart n 6 by omega,
          hw_blockStart n hn]
        decide
      rw [h6] at hlet
      rcases occ_b5_b8 n hn hocc (by omega) (by omega) with h | h
      · rw [show blockStart (n + 1) 0 + Ylen (n + 1) + i + Xlen n = blockStart n 7 by omega,
          hw_blockStart n hn] at hlet
        exact absurd hlet (by decide)
      · rw [show blockStart (n + 1) 0 + Ylen (n + 1) + i + Xlen n = blockStart n 8 by omega,
          hw_blockStart n hn] at hlet
        exact absurd hlet (by decide)
  · rintro ⟨j, hj, he⟩
    have hjo : OccAt 2 j (x (n + 1)) :=
      occ_of_facX (by rw [fac_eq_take (l := Xlen (n + 1)) he (by omega), occX oP])
    rcases occ_below_b3 (n + 1) hM hjo (by omega) with rfl | rfl | rfl | rfl <;> omega
  · intro L' h1 h2
    exact absurd h2 (by omega)

/-! ## Section 5.3, no overlap: c-step D_k at p'_k = b_2 + Y -/

/-! ## Section 5.3, no overlap: c-step D_k at p'_k = b_2 + Y -/

set_option maxHeartbeats 1000000 in
theorem stepB_odd (n : Nat) (hn : 1 ≤ n) :
    ClosedCStepNO 2 (blockStart (n + 1) 2 + Ylen (n + 1)) (2 * Xlen (n + 1)) := by
  have hM : 1 ≤ n + 1 := by omega
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := bs_chain (n + 1)
  have hXs := X_succ n
  have hYs := Y_succ n
  have hZ0 := Xlen_pos n
  have hV0 := Ylen_pos n
  have hYX := Ylen_le_Xlen (n + 1)
  have hY0 := Ylen_pos (n + 1)
  have hX0 := Xlen_pos (n + 1)
  have hXY := Xlen_lt_two_Ylen (n + 1) hM
  have hpi := pi_add_X (n + 1) hM
  -- Layer n facts, transported once to layer-(n+1) positions (the large block indices of
  -- layer n are kept out of every later rewrite).
  obtain ⟨j0, hj0, zj0, zP, zPY, wP, wPY⟩ : ∃ j0, j0 + Xlen n = blockStart (n + 1) 0 ∧
      fac 2 j0 (Xlen n) = x n ∧
      fac 2 (blockStart (n + 1) 2 + Ylen (n + 1)) (Xlen n) = x n ∧
      fac 2 (blockStart (n + 1) 2 + Ylen (n + 1) + Ylen (n + 1)) (Xlen n) = x n ∧
      fac 2 (blockStart (n + 1) 2 + Ylen (n + 1) + Xlen n) (Xlen (n + 1)) = psiPow n [0, 1, 0] ∧
      fac 2 (blockStart (n + 1) 2 + Ylen (n + 1) + Ylen (n + 1) + Xlen n) (Xlen (n + 1)) =
        psiPow n [0, 1, 0] := by
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, -⟩ := bs_chain n
    have hL := bs_layer n
    have z2 := occX (occ_block n hn 2 (by decide))
    have z10 := occX (occ_block n hn 10 (by decide))
    have z11V := occX (occ_offset n hn 11 (by decide) (by decide))
    have zvz11 := fac_blocks_zvz n hn 11 (by decide) (by decide) (by decide)
    have zvz13 := fac_blocks_zvz n hn 13 (by decide) (by decide) (by decide)
    refine ⟨blockStart n 2, by omega, z2, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (fun q => fac 2 q (Xlen n))
        (show blockStart (n + 1) 2 + Ylen (n + 1) = blockStart n 10 by omega)).trans z10
    · exact (congrArg (fun q => fac 2 q (Xlen n))
        (show blockStart (n + 1) 2 + Ylen (n + 1) + Ylen (n + 1) = blockStart n 11 + Ylen n by
          omega)).trans z11V
    · exact (congrArg (fun q => fac 2 q (Xlen (n + 1)))
        (show blockStart (n + 1) 2 + Ylen (n + 1) + Xlen n = blockStart n 11 by omega)).trans zvz11
    · exact (congrArg (fun q => fac 2 q (Xlen (n + 1)))
        (show blockStart (n + 1) 2 + Ylen (n + 1) + Ylen (n + 1) + Xlen n = blockStart n 13 by
          omega)).trans zvz13
  have hb3 : blockStart (n + 1) 2 + Ylen (n + 1) + Xlen n = blockStart (n + 1) 3 := by omega
  have o0 := occ_block (n + 1) hM 0 (by decide)
  have o3 := occ_block (n + 1) hM 3 (by decide)
  have o3Y := occ_offset (n + 1) hM 3 (by decide) (by decide)
  have y1 := fac_yblock (n + 1) hM 1 (by decide)
  have y4 := fac_yblock (n + 1) hM 4 (by decide)
  have hxy0 : fac 2 (blockStart (n + 1) 0) (Xlen (n + 1) + Ylen (n + 1)) =
      x (n + 1) ++ y (n + 1) := by
    rw [fac_append, occX o0, ← c1, y1]
  have hxy3 : fac 2 (blockStart (n + 1) 3) (Xlen (n + 1) + Ylen (n + 1)) =
      x (n + 1) ++ y (n + 1) := by
    rw [fac_append, occX o3, ← c4, y4]
  -- x at p'_k + Z = b_3
  have xP : fac 2 (blockStart (n + 1) 2 + Ylen (n + 1) + Xlen n) (Xlen (n + 1)) = x (n + 1) :=
    (congrArg (fun q => fac 2 q (Xlen (n + 1))) hb3).trans (occX o3)
  have hD : fac 2 (blockStart (n + 1) 2 + Ylen (n + 1)) (Xlen n + (Xlen (n + 1) + Ylen (n + 1))) =
      x n ++ (x (n + 1) ++ y (n + 1)) := by
    rw [fac_append 2 (blockStart (n + 1) 2 + Ylen (n + 1)) (Xlen n) (Xlen (n + 1) + Ylen (n + 1)),
      zP, hb3, hxy3]
  have hE : fac 2 j0 (Xlen n + (Xlen (n + 1) + Ylen (n + 1))) =
      x n ++ (x (n + 1) ++ y (n + 1)) := by
    rw [fac_append 2 j0 (Xlen n) (Xlen (n + 1) + Ylen (n + 1)), zj0, hj0, hxy0]
  have h2X : 2 * Xlen (n + 1) = Xlen n + (Xlen (n + 1) + Ylen (n + 1)) := by omega
  -- the border zx of D_k returns at Y
  have hzx : fac 2 (blockStart (n + 1) 2 + Ylen (n + 1) + Ylen (n + 1)) (Xlen n + Xlen (n + 1)) =
      fac 2 (blockStart (n + 1) 2 + Ylen (n + 1)) (Xlen n + Xlen (n + 1)) := by
    rw [fac_append 2 (blockStart (n + 1) 2 + Ylen (n + 1) + Ylen (n + 1)) (Xlen n) (Xlen (n + 1)),
      fac_append 2 (blockStart (n + 1) 2 + Ylen (n + 1)) (Xlen n) (Xlen (n + 1)), zPY, wPY, zP, wP]
  have hEq : fac 2 j0 (2 * Xlen (n + 1)) = fac 2 (blockStart (n + 1) 2 + Ylen (n + 1))
      (2 * Xlen (n + 1)) := by
    rw [h2X, hE, hD]
  apply closedStepNO_of (M := 2 * Xlen (n + 1) + Ylen (n + 1)) (by omega) (by omega)
    ⟨j0, by omega, hEq⟩
  · apply closed_of_return (l := Xlen n + Xlen (n + 1)) (by omega) (by omega)
    · exact (congrArg (fun q => fac 2 q (Xlen n + Xlen (n + 1)))
        (show blockStart (n + 1) 2 + Ylen (n + 1) + (2 * Xlen (n + 1) - (Xlen n + Xlen (n + 1))) =
          blockStart (n + 1) 2 + Ylen (n + 1) + Ylen (n + 1) by omega)).trans hzx
    · intro i hi0 hi heq
      have h1 := (fac_eq_drop heq).trans xP
      exact occ_no_between (n + 1) hM o3 o3Y
        (occ_of_facX ((congrArg (fun q => fac 2 q (Xlen (n + 1)))
          (show blockStart (n + 1) 3 + i = blockStart (n + 1) 2 + Ylen (n + 1) + i + Xlen n by
            omega)).trans h1))
        (by omega) (by omega) (by omega) hXY
  · rintro ⟨j, hj, he⟩
    have he' := fac_eq_take (l := Xlen n + Xlen (n + 1)) he (by omega)
    have h1 := (fac_eq_drop he').trans xP
    have hlet2 := hw_of_fac_eq he (show Xlen n + Xlen (n + 1) <
      2 * Xlen (n + 1) + Ylen (n + 1) + 1 by omega)
    have h4 : hw 2 (blockStart (n + 1) 2 + Ylen (n + 1) + (Xlen n + Xlen (n + 1))) = 1 := by
      rw [show blockStart (n + 1) 2 + Ylen (n + 1) + (Xlen n + Xlen (n + 1)) =
        blockStart (n + 1) 4 by omega, hw_blockStart _ hM]
      decide
    have hl2 := hlet2.trans h4
    rcases occ_below_b3 (n + 1) hM (occ_of_facX h1) (by omega) with h | h | h | h
    · rw [show j + (Xlen n + Xlen (n + 1)) = blockStart (n + 1) 0 by omega,
        hw_blockStart _ hM] at hl2
      exact absurd hl2 (by decide)
    · omega
    · rw [show j + (Xlen n + Xlen (n + 1)) = blockStart (n + 1) 2 by omega,
        hw_blockStart _ hM] at hl2
      exact absurd hl2 (by decide)
    · rw [show j + (Xlen n + Xlen (n + 1)) = blockStart (n + 1) 3 by omega,
        hw_blockStart _ hM] at hl2
      exact absurd hl2 (by decide)
  · intro L' h1 h2 hc
    obtain ⟨l, hl0, hlL, hret, hfirst⟩ := closed_return hc (by omega)
    by_cases hlZX : l ≤ Xlen n + Xlen (n + 1)
    · have hretY := fac_eq_take (l := l) hzx hlZX
      by_cases hd : Ylen (n + 1) < L' - l
      · exact hfirst _ hY0 hd hretY
      · omega
    · have hr' := fac_eq_take (l := Xlen n + Xlen (n + 1)) hret (by omega)
      have hr2 := (fac_eq_drop hr').trans xP
      have hocc : OccAt 2 (blockStart (n + 1) 3 + (L' - l)) (x (n + 1)) :=
        occ_of_facX ((congrArg (fun q => fac 2 q (Xlen (n + 1)))
          (show blockStart (n + 1) 3 + (L' - l) =
            blockStart (n + 1) 2 + Ylen (n + 1) + (L' - l) + Xlen n by omega)).trans hr2)
      have hdY := occ_b3_b5 (n + 1) hM hocc (by omega) (by omega)
      have := hw_of_fac_eq hret (show Xlen n + Xlen (n + 1) < l by omega)
      rw [show blockStart (n + 1) 2 + Ylen (n + 1) + (L' - l) + (Xlen n + Xlen (n + 1)) =
          blockStart (n + 1) 5 by omega,
        show blockStart (n + 1) 2 + Ylen (n + 1) + (Xlen n + Xlen (n + 1)) =
          blockStart (n + 1) 4 by omega,
        hw_blockStart _ hM, hw_blockStart _ hM] at this
      exact absurd this (by decide)

end MBonacciCC
