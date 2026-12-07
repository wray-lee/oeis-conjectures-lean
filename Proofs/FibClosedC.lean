import Proofs.FibClosedC_Defs
import Proofs.MBonacciClosedC_Basic
import Proofs.FibClosedC_Steps

/-!
# Main theorems for the Fibonacci-word (m = 2) closed c-factorization

Theorem A (overlap allowed) and Theorem B (no overlap) from
`main-proof.md` (adversarially verified SOUND at r2a/r2b). Proved from the
modules FibClosedC_Words … FibClosedC_Steps. The two sequences PA/PB below are
the closed forms of the stated recursions (first seven terms 0,1,2,3,6,11,16;
P(2k)=F_{2k+1}+F_{2k-1}-2, P(2k+1) differs as stated).
-/

namespace MBonacciCC

/-- The explicit boundary sequence of Theorem A (overlap allowed). -/
def PA (i : ℕ) : ℕ :=
  if i < 7 then [0, 1, 2, 3, 6, 11, 16].getD i 0
  else if i % 2 = 0 then Nat.fib (i + 1) + Nat.fib (i - 1) - 2
  else Nat.fib (i + 1) + Nat.fib i - 2

/-- The explicit boundary sequence of Theorem B (no overlap). -/
def PB (i : ℕ) : ℕ :=
  if i < 7 then [0, 1, 2, 3, 6, 11, 16].getD i 0
  else if i % 2 = 0 then Nat.fib (i + 1) + Nat.fib (i - 1) - 2
  else 2 * Nat.fib (i - 1) + 3 * Nat.fib (i - 2) - 2

/-! ## Small prefixes: decidable forms -/

theorem fac_small {j L : ℕ} (hjL : j + L ≤ 34) : fac 2 j L = ((h 2 7).drop j).take L :=
  facU_h 7 j L (by rw [h2_length]; exact le_trans hjL (by decide))

theorem earlier_small {p L : ℕ} (hpL : p + L ≤ 34) :
    Earlier 2 p L ↔ ∃ j < p, ((h 2 7).drop j).take L = ((h 2 7).drop p).take L := by
  unfold Earlier
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨j, hj, by rw [← fac_small (by omega), ← fac_small hpL]; exact he⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨j, hj, by rw [fac_small (by omega), fac_small hpL]; exact he⟩

theorem earlierNO_small {p L : ℕ} (hpL : p + L ≤ 34) :
    EarlierNO 2 p L ↔ ∃ j < p + 1, j + L ≤ p ∧ ((h 2 7).drop j).take L = ((h 2 7).drop p).take L := by
  unfold EarlierNO
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨j, by omega, hj, by rw [← fac_small (by omega), ← fac_small hpL]; exact he⟩
  · rintro ⟨j, -, hj, he⟩
    exact ⟨j, hj, by rw [fac_small (by omega), fac_small hpL]; exact he⟩

theorem isClosed_iff (w : List ℕ) : IsClosed w ↔ w.length = 1 ∨
    ∃ k < w.length + 1, 0 < k ∧ w.take k = w.drop (w.length - k) ∧ occ (w.take k) w = 2 := by
  constructor
  · rintro (h1 | ⟨x, hx, hp, hs, ho⟩)
    · exact Or.inl h1
    · right
      have hk := hp.length_le
      refine ⟨x.length, by omega, List.length_pos_of_ne_nil hx, ?_, ?_⟩
      · rw [← List.prefix_iff_eq_take.1 hp]; exact List.suffix_iff_eq_drop.1 hs
      · rw [← List.prefix_iff_eq_take.1 hp]; exact ho
  · rintro (h1 | ⟨k, hk, hk0, he, ho⟩)
    · exact Or.inl h1
    · right
      refine ⟨w.take k, ?_, List.take_prefix _ _, ?_, ho⟩
      · intro h0
        have h1 := List.length_take_of_le (l := w) (show k ≤ w.length by omega)
        rw [h0] at h1
        simp at h1
        omega
      · rw [he]; exact List.drop_suffix _ _

theorem not_earlier_zero (L : ℕ) : ¬ Earlier 2 0 L := by
  rintro ⟨j, hj, _⟩; omega

theorem not_earlierNO_zero (L : ℕ) (hL : 0 < L) : ¬ EarlierNO 2 0 L := by
  rintro ⟨j, hj, _⟩; omega

/-! ## The first six steps (positions 0, 1, 2, 3, 6, 11) -/

theorem not_earlier_1_1 : ¬ Earlier 2 1 1 := by rw [earlier_small (by norm_num)]; decide

theorem baseA0 : ClosedCStep 2 0 1 :=
  ⟨by omega, Or.inr ⟨rfl, fun L' _ h => not_earlier_zero L' h.1⟩, fun L' _ h => not_earlier_zero L' h.1⟩

theorem baseA1 : ClosedCStep 2 1 1 :=
  ⟨by omega, Or.inr ⟨rfl, fun L' hL' h => not_earlier_1_1 (Earlier_mono (by omega) h.1)⟩,
    fun L' hL' h => not_earlier_1_1 (Earlier_mono (by omega) h.1)⟩

theorem baseA2 : ClosedCStep 2 2 1 :=
  closedStep_of (M := 1) (by omega) le_rfl (by rw [earlier_small (by norm_num)]; decide)
    (Or.inl (fac_length _ _ _)) (by rw [earlier_small (by norm_num)]; decide)
    (fun L' h1 h2 => absurd h2 (by omega))

theorem baseA3 : ClosedCStep 2 3 3 :=
  closedStep_of (M := 3) (by omega) le_rfl (by rw [earlier_small (by norm_num)]; decide)
    (by rw [fac_small (by norm_num), isClosed_iff]; decide)
    (by rw [earlier_small (by norm_num)]; decide) (fun L' h1 h2 => absurd h2 (by omega))

theorem baseA6 : ClosedCStep 2 6 5 :=
  closedStep_of (M := 5) (by omega) le_rfl (by rw [earlier_small (by norm_num)]; decide)
    (by rw [fac_small (by norm_num), isClosed_iff]; decide)
    (by rw [earlier_small (by norm_num)]; decide) (fun L' h1 h2 => absurd h2 (by omega))

theorem notClosed_11 (L' : ℕ) (h1 : 5 < L') (h2 : L' ≤ 8) : ¬ IsClosed (fac 2 11 L') := by
  interval_cases L' <;> (rw [fac_small (by norm_num), isClosed_iff]; decide)

theorem baseA11 : ClosedCStep 2 11 5 :=
  closedStep_of (M := 8) (by omega) (by omega) (by rw [earlier_small (by norm_num)]; decide)
    (by rw [fac_small (by norm_num), isClosed_iff]; decide)
    (by rw [earlier_small (by norm_num)]; decide) notClosed_11

theorem not_earlierNO_of {p L : ℕ} (hL : 0 < L) (h : ¬ Earlier 2 p L) : ¬ EarlierNO 2 p L :=
  fun hE => h (earlierNO_imp_earlier hL hE)

theorem baseB0 : ClosedCStepNO 2 0 1 :=
  ⟨by omega, Or.inr ⟨rfl, fun L' hL' h => not_earlierNO_zero L' hL' h.1⟩,
    fun L' hL' h => not_earlierNO_zero L' (by omega) h.1⟩

theorem baseB1 : ClosedCStepNO 2 1 1 :=
  ⟨by omega, Or.inr ⟨rfl, fun L' hL' h =>
      not_earlier_1_1 (Earlier_mono (by omega) (earlierNO_imp_earlier hL' h.1))⟩,
    fun L' hL' h => not_earlier_1_1 (Earlier_mono (by omega) (earlierNO_imp_earlier (by omega) h.1))⟩

theorem baseB2 : ClosedCStepNO 2 2 1 :=
  closedStepNO_of (M := 1) (by omega) le_rfl (by rw [earlierNO_small (by norm_num)]; decide)
    (Or.inl (fac_length _ _ _))
    (not_earlierNO_of (by omega) (by rw [earlier_small (by norm_num)]; decide))
    (fun L' h1 h2 => absurd h2 (by omega))

theorem baseB3 : ClosedCStepNO 2 3 3 :=
  closedStepNO_of (M := 3) (by omega) le_rfl (by rw [earlierNO_small (by norm_num)]; decide)
    (by rw [fac_small (by norm_num), isClosed_iff]; decide)
    (not_earlierNO_of (by omega) (by rw [earlier_small (by norm_num)]; decide))
    (fun L' h1 h2 => absurd h2 (by omega))

theorem baseB6 : ClosedCStepNO 2 6 5 :=
  closedStepNO_of (M := 5) (by omega) le_rfl (by rw [earlierNO_small (by norm_num)]; decide)
    (by rw [fac_small (by norm_num), isClosed_iff]; decide)
    (not_earlierNO_of (by omega) (by rw [earlier_small (by norm_num)]; decide))
    (fun L' h1 h2 => absurd h2 (by omega))

theorem baseB11 : ClosedCStepNO 2 11 5 :=
  closedStepNO_of (M := 8) (by omega) (by omega) (by rw [earlierNO_small (by norm_num)]; decide)
    (by rw [fac_small (by norm_num), isClosed_iff]; decide)
    (not_earlierNO_of (by omega) (by rw [earlier_small (by norm_num)]; decide)) notClosed_11

/-! ## The explicit sequences at layer n + 1 (k = n + 2 ≥ 3) -/

theorem bs0_fib (n : ℕ) : blockStart (n + 1) 0 = Nat.fib (2 * n + 5) - 2 := by
  show (U 2 (2 * (n + 1))).length = _
  rw [U2_length, show 2 * (n + 1) + 3 = 2 * n + 5 by omega]

theorem fib_ge_two (n : ℕ) : 2 ≤ Nat.fib (2 * n + 5) := by
  have := Nat.fib_mono (show 3 ≤ 2 * n + 5 by omega)
  have h3 : Nat.fib 3 = 2 := rfl
  omega

theorem XY_fib (n : ℕ) : Xlen (n + 1) = Nat.fib (2 * n + 4) ∧ Ylen (n + 1) = Nat.fib (2 * n + 3) := by
  unfold Xlen Ylen
  rw [show 2 * (n + 1) + 2 = 2 * n + 4 by omega, show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  exact ⟨rfl, rfl⟩

theorem PA_even (n : ℕ) (hn : 1 ≤ n) : PA (2 * n + 4) = blockStart (n + 1) 0 + Ylen (n + 1) := by
  rw [bs0_fib, (XY_fib n).2]
  have hf := fib_ge_two n
  unfold PA
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · decide
  · rw [if_neg (by omega), if_pos (by omega), show 2 * n + 4 + 1 = 2 * n + 5 by omega,
      show 2 * n + 4 - 1 = 2 * n + 3 by omega]
    omega

theorem PB_even (n : ℕ) (hn : 1 ≤ n) : PB (2 * n + 4) = blockStart (n + 1) 0 + Ylen (n + 1) := by
  rw [bs0_fib, (XY_fib n).2]
  have hf := fib_ge_two n
  unfold PB
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · decide
  · rw [if_neg (by omega), if_pos (by omega), show 2 * n + 4 + 1 = 2 * n + 5 by omega,
      show 2 * n + 4 - 1 = 2 * n + 3 by omega]
    omega

theorem PA_odd (n : ℕ) (hn : 1 ≤ n) : PA (2 * n + 5) = blockStart (n + 1) 3 := by
  obtain ⟨c1, c2, c3, -⟩ := bs_chain (n + 1)
  have hb := bs0_fib n
  obtain ⟨eX, eY⟩ := XY_fib n
  have hf := fib_ge_two n
  have f1 : Nat.fib (2 * n + 5) = Nat.fib (2 * n + 3) + Nat.fib (2 * n + 4) := Nat.fib_add_two
  have f2 : Nat.fib (2 * n + 6) = Nat.fib (2 * n + 4) + Nat.fib (2 * n + 5) := Nat.fib_add_two
  unfold PA
  rw [if_neg (by omega), if_neg (by omega), show 2 * n + 5 + 1 = 2 * n + 6 by omega]
  omega

theorem PB_odd (n : ℕ) (hn : 1 ≤ n) : PB (2 * n + 5) = blockStart (n + 1) 2 + Ylen (n + 1) := by
  obtain ⟨c1, c2, -⟩ := bs_chain (n + 1)
  have hb := bs0_fib n
  obtain ⟨eX, eY⟩ := XY_fib n
  have hf := fib_ge_two n
  have f1 : Nat.fib (2 * n + 5) = Nat.fib (2 * n + 3) + Nat.fib (2 * n + 4) := Nat.fib_add_two
  unfold PB
  rw [if_neg (by omega), if_neg (by omega), show 2 * n + 5 - 1 = 2 * n + 4 by omega,
    show 2 * n + 5 - 2 = 2 * n + 3 by omega]
  omega

theorem PA_step (i : ℕ) : PA i < PA (i + 1) ∧ ClosedCStep 2 (PA i) (PA (i + 1) - PA i) := by
  rcases (by omega : i < 6 ∨ 6 ≤ i) with hi | hi
  · interval_cases i
    · exact ⟨by decide, by rw [show PA 0 = 0 by decide, show PA (0 + 1) = 1 by decide]; exact baseA0⟩
    · exact ⟨by decide, by rw [show PA 1 = 1 by decide, show PA (1 + 1) = 2 by decide]; exact baseA1⟩
    · exact ⟨by decide, by rw [show PA 2 = 2 by decide, show PA (2 + 1) = 3 by decide]; exact baseA2⟩
    · exact ⟨by decide, by rw [show PA 3 = 3 by decide, show PA (3 + 1) = 6 by decide]; exact baseA3⟩
    · exact ⟨by decide, by rw [show PA 4 = 6 by decide, show PA (4 + 1) = 11 by decide]; exact baseA6⟩
    · exact ⟨by decide, by rw [show PA 5 = 11 by decide, show PA (5 + 1) = 16 by decide]; exact baseA11⟩
  · obtain ⟨n, hn, rfl | rfl⟩ : ∃ n, 1 ≤ n ∧ (i = 2 * n + 4 ∨ i = 2 * n + 5) :=
      ⟨(i - 4) / 2, by omega, by omega⟩
    · obtain ⟨c1, c2, c3, -⟩ := bs_chain (n + 1)
      have hY0 := Ylen_pos (n + 1)
      have hX0 := Xlen_pos (n + 1)
      rw [show 2 * n + 4 + 1 = 2 * n + 5 by omega, PA_even n hn, PA_odd n hn,
        show blockStart (n + 1) 3 - (blockStart (n + 1) 0 + Ylen (n + 1)) = 2 * Xlen (n + 1) by
          omega]
      exact ⟨by omega, stepA_even n hn⟩
    · obtain ⟨c1, c2, c3, -⟩ := bs_chain (n + 1)
      have hl := bs_layer (n + 1)
      have hYs := Y_succ (n + 1)
      have hY0 := Ylen_pos (n + 1)
      have hX0 := Xlen_pos (n + 1)
      rw [show 2 * n + 5 + 1 = 2 * (n + 1) + 4 by omega, PA_even (n + 1) (by omega), PA_odd n hn,
        show blockStart (n + 1 + 1) 0 + Ylen (n + 1 + 1) - blockStart (n + 1) 3 =
          Xlen (n + 1) + Ylen (n + 1) by omega]
      exact ⟨by omega, stepA_odd n hn⟩

theorem PB_step (i : ℕ) : PB i < PB (i + 1) ∧ ClosedCStepNO 2 (PB i) (PB (i + 1) - PB i) := by
  rcases (by omega : i < 6 ∨ 6 ≤ i) with hi | hi
  · interval_cases i
    · exact ⟨by decide, by rw [show PB 0 = 0 by decide, show PB (0 + 1) = 1 by decide]; exact baseB0⟩
    · exact ⟨by decide, by rw [show PB 1 = 1 by decide, show PB (1 + 1) = 2 by decide]; exact baseB1⟩
    · exact ⟨by decide, by rw [show PB 2 = 2 by decide, show PB (2 + 1) = 3 by decide]; exact baseB2⟩
    · exact ⟨by decide, by rw [show PB 3 = 3 by decide, show PB (3 + 1) = 6 by decide]; exact baseB3⟩
    · exact ⟨by decide, by rw [show PB 4 = 6 by decide, show PB (4 + 1) = 11 by decide]; exact baseB6⟩
    · exact ⟨by decide, by rw [show PB 5 = 11 by decide, show PB (5 + 1) = 16 by decide]; exact baseB11⟩
  · obtain ⟨n, hn, rfl | rfl⟩ : ∃ n, 1 ≤ n ∧ (i = 2 * n + 4 ∨ i = 2 * n + 5) :=
      ⟨(i - 4) / 2, by omega, by omega⟩
    · obtain ⟨c1, c2, c3, -⟩ := bs_chain (n + 1)
      have hY0 := Ylen_pos (n + 1)
      have hX0 := Xlen_pos (n + 1)
      rw [show 2 * n + 4 + 1 = 2 * n + 5 by omega, PB_even n hn, PB_odd n hn,
        show blockStart (n + 1) 2 + Ylen (n + 1) - (blockStart (n + 1) 0 + Ylen (n + 1)) =
          Xlen (n + 1) + Ylen (n + 1) by omega]
      exact ⟨by omega, stepB_even n hn⟩
    · obtain ⟨c1, c2, c3, -⟩ := bs_chain (n + 1)
      have hl := bs_layer (n + 1)
      have hYs := Y_succ (n + 1)
      have hY0 := Ylen_pos (n + 1)
      have hX0 := Xlen_pos (n + 1)
      rw [show 2 * n + 5 + 1 = 2 * (n + 1) + 4 by omega, PB_even (n + 1) (by omega), PB_odd n hn,
        show blockStart (n + 1 + 1) 0 + Ylen (n + 1 + 1) - (blockStart (n + 1) 2 + Ylen (n + 1)) =
          2 * Xlen (n + 1) by omega]
      exact ⟨by omega, stepB_odd n hn⟩

theorem eq_PA {P : ℕ → ℕ} (hP : IsClosedCFact 2 P) : ∀ i, P i = PA i
  | 0 => by rw [hP.1]; decide
  | i + 1 => by
      have ih := eq_PA hP i
      have h1 := (hP.2 i).2
      have hlt := (hP.2 i).1
      rw [ih] at h1 hlt
      have := ClosedCStep_unique h1 (PA_step i).2
      have := (PA_step i).1
      omega

theorem eq_PB {P : ℕ → ℕ} (hP : IsClosedCFactNO 2 P) : ∀ i, P i = PB i
  | 0 => by rw [hP.1]; decide
  | i + 1 => by
      have ih := eq_PB hP i
      have h1 := (hP.2 i).2
      have hlt := (hP.2 i).1
      rw [ih] at h1 hlt
      have := ClosedCStepNO_unique h1 (PB_step i).2
      have := (PB_step i).1
      omega

/-- Theorem A: the closed c-factorization with overlap allowed is unique and
equals PA. -/
theorem thmA (P : ℕ → ℕ) : IsClosedCFact 2 P ↔ P = PA := by
  constructor
  · intro hP
    exact funext (eq_PA hP)
  · rintro rfl
    exact ⟨by decide, fun i => PA_step i⟩

/-- Theorem B: the closed c-factorization under the no-overlap reading is
unique and equals PB. -/
theorem thmB (P : ℕ → ℕ) : IsClosedCFactNO 2 P ↔ P = PB := by
  constructor
  · intro hP
    exact funext (eq_PB hP)
  · rintro rfl
    exact ⟨by decide, fun i => PB_step i⟩

end MBonacciCC
