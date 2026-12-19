import Proofs.INT_20_A78

/-!
# Conj2 second sentence, complete classification (`3 ∣ k ↔` congruences)

Strategy (r125 proof.txt): the differences `P_{9j+6} - P_{9j+9}` are the only
obstruction. Modulo `(2, Φ₉)`, `ev (P (9j))` is periodic in `j` with period
`28` (from `Mod2.st_period`, period `252` at index level), and the finite check
`ev (P (9(j+1))) ≠ ev (P (9j))` for `1 ≤ j ≤ 29` (plus `j = 0` directly)
propagates to all `j`. The shifts `P_{9j+3} ≡ P_{9j} ≡ P_{9j+6} (mod Φ₉)` are
`corrected_period`.
-/

open Polynomial

set_option maxHeartbeats 1600000

namespace INT20A78

lemma ev_eq_st_fst (n : ℕ) : Mod2.ev (P (n + 2)) = (Mod2.st n).1 := by
  rw [Mod2.st_eq n]

lemma ev_adj_st (j : ℕ) (hj : 1 ≤ j) :
    Mod2.ev (P (9 * (j + 1))) ≠ Mod2.ev (P (9 * j)) ↔
      (Mod2.st (9 * j + 7)).1 ≠ (Mod2.st (9 * j - 2)).1 := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show 9 * (1 + 1) = 16 + 2 by norm_num, show 9 * 1 = 7 + 2 by norm_num,
      ev_eq_st_fst, ev_eq_st_fst]
  | succ j hj ih =>
    have e1 : 9 * (j + 1 + 1) = (9 * j + 7 + 9) + 2 := by omega
    have e2 : 9 * (j + 1) = (9 * j + 7) + 2 := by omega
    have e3 : 9 * (j + 1) - 2 = (9 * j + 7) := by omega
    have e4 : 9 * (j + 1) + 7 = (9 * j + 7) + 9 := by omega
    rw [e4, e3, e1, e2, ev_eq_st_fst, ev_eq_st_fst]

lemma evP9_1 : Mod2.ev (P (9 * 1)) = ![1, 1, 1, 0, 0, 1] := by
  rw [show 9 * 1 = 7 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 0 7, show Mod2.st 0 = Mod2.st0 from rfl]; decide +kernel

lemma evP9_2 : Mod2.ev (P (9 * 2)) = ![0, 0, 0, 0, 1, 1] := by
  rw [show 9 * 2 = 16 + 2 by norm_num, ev_eq_st_fst, Mod2.st_16]

lemma evP9_3 : Mod2.ev (P (9 * 3)) = ![1, 0, 0, 0, 1, 1] := by
  rw [show 9 * 3 = 25 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 24 1, Mod2.st_24]; decide +kernel

lemma evP9_4 : Mod2.ev (P (9 * 4)) = ![1, 1, 1, 0, 1, 0] := by
  rw [show 9 * 4 = 34 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 32 2, Mod2.st_32]; decide +kernel

lemma evP9_5 : Mod2.ev (P (9 * 5)) = ![1, 0, 0, 0, 0, 0] := by
  rw [show 9 * 5 = 43 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 40 3, Mod2.st_40]; decide +kernel

lemma evP9_6 : Mod2.ev (P (9 * 6)) = ![0, 1, 1, 0, 0, 1] := by
  rw [show 9 * 6 = 52 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 48 4, Mod2.st_48]; decide +kernel

lemma evP9_7 : Mod2.ev (P (9 * 7)) = ![0, 1, 1, 0, 1, 0] := by
  rw [show 9 * 7 = 61 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 56 5, Mod2.st_56]; decide +kernel

lemma evP9_8 : Mod2.ev (P (9 * 8)) = ![1, 1, 1, 0, 0, 1] := by
  rw [show 9 * 8 = 70 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 64 6, Mod2.st_64]; decide +kernel

lemma evP9_9 : Mod2.ev (P (9 * 9)) = ![0, 0, 0, 0, 1, 1] := by
  rw [show 9 * 9 = 79 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 72 7, Mod2.st_72]; decide +kernel

lemma evP9_10 : Mod2.ev (P (9 * 10)) = ![1, 0, 0, 0, 1, 1] := by
  rw [show 9 * 10 = 88 + 2 by norm_num, ev_eq_st_fst, Mod2.st_88]

lemma evP9_11 : Mod2.ev (P (9 * 11)) = ![1, 1, 1, 0, 1, 0] := by
  rw [show 9 * 11 = 97 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 96 1, Mod2.st_96]; decide +kernel

lemma evP9_12 : Mod2.ev (P (9 * 12)) = ![1, 0, 0, 0, 0, 0] := by
  rw [show 9 * 12 = 106 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 104 2, Mod2.st_104]; decide +kernel

lemma evP9_13 : Mod2.ev (P (9 * 13)) = ![0, 1, 1, 0, 0, 1] := by
  rw [show 9 * 13 = 115 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 112 3, Mod2.st_112]; decide +kernel

lemma evP9_14 : Mod2.ev (P (9 * 14)) = ![0, 1, 1, 0, 1, 0] := by
  rw [show 9 * 14 = 124 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 120 4, Mod2.st_120]; decide +kernel

lemma evP9_15 : Mod2.ev (P (9 * 15)) = ![1, 1, 1, 0, 0, 1] := by
  rw [show 9 * 15 = 133 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 128 5, Mod2.st_128]; decide +kernel

lemma evP9_16 : Mod2.ev (P (9 * 16)) = ![0, 0, 0, 0, 1, 1] := by
  rw [show 9 * 16 = 142 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 136 6, Mod2.st_136]; decide +kernel

lemma evP9_17 : Mod2.ev (P (9 * 17)) = ![1, 0, 0, 0, 1, 1] := by
  rw [show 9 * 17 = 151 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 144 7, Mod2.st_144]; decide +kernel

lemma evP9_18 : Mod2.ev (P (9 * 18)) = ![1, 1, 1, 0, 1, 0] := by
  rw [show 9 * 18 = 160 + 2 by norm_num, ev_eq_st_fst, Mod2.st_160]

lemma evP9_19 : Mod2.ev (P (9 * 19)) = ![1, 0, 0, 0, 0, 0] := by
  rw [show 9 * 19 = 169 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 168 1, Mod2.st_168]; decide +kernel

lemma evP9_20 : Mod2.ev (P (9 * 20)) = ![0, 1, 1, 0, 0, 1] := by
  rw [show 9 * 20 = 178 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 176 2, Mod2.st_176]; decide +kernel

lemma evP9_21 : Mod2.ev (P (9 * 21)) = ![0, 1, 1, 0, 1, 0] := by
  rw [show 9 * 21 = 187 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 184 3, Mod2.st_184]; decide +kernel

lemma evP9_22 : Mod2.ev (P (9 * 22)) = ![1, 1, 1, 0, 0, 1] := by
  rw [show 9 * 22 = 196 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 192 4, Mod2.st_192]; decide +kernel

lemma evP9_23 : Mod2.ev (P (9 * 23)) = ![0, 0, 0, 0, 1, 1] := by
  rw [show 9 * 23 = 205 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 200 5, Mod2.st_200]; decide +kernel

lemma evP9_24 : Mod2.ev (P (9 * 24)) = ![1, 0, 0, 0, 1, 1] := by
  rw [show 9 * 24 = 214 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 208 6, Mod2.st_208]; decide +kernel

lemma evP9_25 : Mod2.ev (P (9 * 25)) = ![1, 1, 1, 0, 1, 0] := by
  rw [show 9 * 25 = 223 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 216 7, Mod2.st_216]; decide +kernel

lemma evP9_26 : Mod2.ev (P (9 * 26)) = ![1, 0, 0, 0, 0, 0] := by
  rw [show 9 * 26 = 232 + 2 by norm_num, ev_eq_st_fst, Mod2.st_232]

lemma evP9_27 : Mod2.ev (P (9 * 27)) = ![0, 1, 1, 0, 0, 1] := by
  rw [show 9 * 27 = 241 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 240 1, Mod2.st_240]; decide +kernel

lemma evP9_28 : Mod2.ev (P (9 * 28)) = ![0, 1, 1, 0, 1, 0] := by
  rw [show 9 * 28 = 250 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 248 2, Mod2.st_248]; decide +kernel

lemma evP9_29 : Mod2.ev (P (9 * 29)) = ![1, 1, 1, 0, 0, 1] := by
  rw [show 9 * 29 = 259 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 256 3, Mod2.st_256]; decide +kernel

lemma evP9_30 : Mod2.ev (P (9 * 30)) = ![0, 0, 0, 0, 1, 1] := by
  rw [show 9 * 30 = 268 + 2 by norm_num, ev_eq_st_fst, Mod2.st_add 264 4, Mod2.st_264]; decide +kernel

lemma ev_adj_1 : Mod2.ev (P 18) ≠ Mod2.ev (P 9) := by
  have h1 : Mod2.ev (P 18) = ![0, 0, 0, 0, 1, 1] := evP9_2
  have h2 : Mod2.ev (P 9) = ![1, 1, 1, 0, 0, 1] := evP9_1
  rw [h1, h2]; decide +kernel

lemma ev_adj_2 : Mod2.ev (P 27) ≠ Mod2.ev (P 18) := by
  have h1 : Mod2.ev (P 27) = ![1, 0, 0, 0, 1, 1] := evP9_3
  have h2 : Mod2.ev (P 18) = ![0, 0, 0, 0, 1, 1] := evP9_2
  rw [h1, h2]; decide +kernel

lemma ev_adj_3 : Mod2.ev (P 36) ≠ Mod2.ev (P 27) := by
  have h1 : Mod2.ev (P 36) = ![1, 1, 1, 0, 1, 0] := evP9_4
  have h2 : Mod2.ev (P 27) = ![1, 0, 0, 0, 1, 1] := evP9_3
  rw [h1, h2]; decide +kernel

lemma ev_adj_4 : Mod2.ev (P 45) ≠ Mod2.ev (P 36) := by
  have h1 : Mod2.ev (P 45) = ![1, 0, 0, 0, 0, 0] := evP9_5
  have h2 : Mod2.ev (P 36) = ![1, 1, 1, 0, 1, 0] := evP9_4
  rw [h1, h2]; decide +kernel

lemma ev_adj_5 : Mod2.ev (P 54) ≠ Mod2.ev (P 45) := by
  have h1 : Mod2.ev (P 54) = ![0, 1, 1, 0, 0, 1] := evP9_6
  have h2 : Mod2.ev (P 45) = ![1, 0, 0, 0, 0, 0] := evP9_5
  rw [h1, h2]; decide +kernel

lemma ev_adj_6 : Mod2.ev (P 63) ≠ Mod2.ev (P 54) := by
  have h1 : Mod2.ev (P 63) = ![0, 1, 1, 0, 1, 0] := evP9_7
  have h2 : Mod2.ev (P 54) = ![0, 1, 1, 0, 0, 1] := evP9_6
  rw [h1, h2]; decide +kernel

lemma ev_adj_7 : Mod2.ev (P 72) ≠ Mod2.ev (P 63) := by
  have h1 : Mod2.ev (P 72) = ![1, 1, 1, 0, 0, 1] := evP9_8
  have h2 : Mod2.ev (P 63) = ![0, 1, 1, 0, 1, 0] := evP9_7
  rw [h1, h2]; decide +kernel

lemma ev_adj_8 : Mod2.ev (P 81) ≠ Mod2.ev (P 72) := by
  have h1 : Mod2.ev (P 81) = ![0, 0, 0, 0, 1, 1] := evP9_9
  have h2 : Mod2.ev (P 72) = ![1, 1, 1, 0, 0, 1] := evP9_8
  rw [h1, h2]; decide +kernel

lemma ev_adj_9 : Mod2.ev (P 90) ≠ Mod2.ev (P 81) := by
  have h1 : Mod2.ev (P 90) = ![1, 0, 0, 0, 1, 1] := evP9_10
  have h2 : Mod2.ev (P 81) = ![0, 0, 0, 0, 1, 1] := evP9_9
  rw [h1, h2]; decide +kernel

lemma ev_adj_10 : Mod2.ev (P 99) ≠ Mod2.ev (P 90) := by
  have h1 : Mod2.ev (P 99) = ![1, 1, 1, 0, 1, 0] := evP9_11
  have h2 : Mod2.ev (P 90) = ![1, 0, 0, 0, 1, 1] := evP9_10
  rw [h1, h2]; decide +kernel

lemma ev_adj_11 : Mod2.ev (P 108) ≠ Mod2.ev (P 99) := by
  have h1 : Mod2.ev (P 108) = ![1, 0, 0, 0, 0, 0] := evP9_12
  have h2 : Mod2.ev (P 99) = ![1, 1, 1, 0, 1, 0] := evP9_11
  rw [h1, h2]; decide +kernel

lemma ev_adj_12 : Mod2.ev (P 117) ≠ Mod2.ev (P 108) := by
  have h1 : Mod2.ev (P 117) = ![0, 1, 1, 0, 0, 1] := evP9_13
  have h2 : Mod2.ev (P 108) = ![1, 0, 0, 0, 0, 0] := evP9_12
  rw [h1, h2]; decide +kernel

lemma ev_adj_13 : Mod2.ev (P 126) ≠ Mod2.ev (P 117) := by
  have h1 : Mod2.ev (P 126) = ![0, 1, 1, 0, 1, 0] := evP9_14
  have h2 : Mod2.ev (P 117) = ![0, 1, 1, 0, 0, 1] := evP9_13
  rw [h1, h2]; decide +kernel

lemma ev_adj_14 : Mod2.ev (P 135) ≠ Mod2.ev (P 126) := by
  have h1 : Mod2.ev (P 135) = ![1, 1, 1, 0, 0, 1] := evP9_15
  have h2 : Mod2.ev (P 126) = ![0, 1, 1, 0, 1, 0] := evP9_14
  rw [h1, h2]; decide +kernel

lemma ev_adj_15 : Mod2.ev (P 144) ≠ Mod2.ev (P 135) := by
  have h1 : Mod2.ev (P 144) = ![0, 0, 0, 0, 1, 1] := evP9_16
  have h2 : Mod2.ev (P 135) = ![1, 1, 1, 0, 0, 1] := evP9_15
  rw [h1, h2]; decide +kernel

lemma ev_adj_16 : Mod2.ev (P 153) ≠ Mod2.ev (P 144) := by
  have h1 : Mod2.ev (P 153) = ![1, 0, 0, 0, 1, 1] := evP9_17
  have h2 : Mod2.ev (P 144) = ![0, 0, 0, 0, 1, 1] := evP9_16
  rw [h1, h2]; decide +kernel

lemma ev_adj_17 : Mod2.ev (P 162) ≠ Mod2.ev (P 153) := by
  have h1 : Mod2.ev (P 162) = ![1, 1, 1, 0, 1, 0] := evP9_18
  have h2 : Mod2.ev (P 153) = ![1, 0, 0, 0, 1, 1] := evP9_17
  rw [h1, h2]; decide +kernel

lemma ev_adj_18 : Mod2.ev (P 171) ≠ Mod2.ev (P 162) := by
  have h1 : Mod2.ev (P 171) = ![1, 0, 0, 0, 0, 0] := evP9_19
  have h2 : Mod2.ev (P 162) = ![1, 1, 1, 0, 1, 0] := evP9_18
  rw [h1, h2]; decide +kernel

lemma ev_adj_19 : Mod2.ev (P 180) ≠ Mod2.ev (P 171) := by
  have h1 : Mod2.ev (P 180) = ![0, 1, 1, 0, 0, 1] := evP9_20
  have h2 : Mod2.ev (P 171) = ![1, 0, 0, 0, 0, 0] := evP9_19
  rw [h1, h2]; decide +kernel

lemma ev_adj_20 : Mod2.ev (P 189) ≠ Mod2.ev (P 180) := by
  have h1 : Mod2.ev (P 189) = ![0, 1, 1, 0, 1, 0] := evP9_21
  have h2 : Mod2.ev (P 180) = ![0, 1, 1, 0, 0, 1] := evP9_20
  rw [h1, h2]; decide +kernel

lemma ev_adj_21 : Mod2.ev (P 198) ≠ Mod2.ev (P 189) := by
  have h1 : Mod2.ev (P 198) = ![1, 1, 1, 0, 0, 1] := evP9_22
  have h2 : Mod2.ev (P 189) = ![0, 1, 1, 0, 1, 0] := evP9_21
  rw [h1, h2]; decide +kernel

lemma ev_adj_22 : Mod2.ev (P 207) ≠ Mod2.ev (P 198) := by
  have h1 : Mod2.ev (P 207) = ![0, 0, 0, 0, 1, 1] := evP9_23
  have h2 : Mod2.ev (P 198) = ![1, 1, 1, 0, 0, 1] := evP9_22
  rw [h1, h2]; decide +kernel

lemma ev_adj_23 : Mod2.ev (P 216) ≠ Mod2.ev (P 207) := by
  have h1 : Mod2.ev (P 216) = ![1, 0, 0, 0, 1, 1] := evP9_24
  have h2 : Mod2.ev (P 207) = ![0, 0, 0, 0, 1, 1] := evP9_23
  rw [h1, h2]; decide +kernel

lemma ev_adj_24 : Mod2.ev (P 225) ≠ Mod2.ev (P 216) := by
  have h1 : Mod2.ev (P 225) = ![1, 1, 1, 0, 1, 0] := evP9_25
  have h2 : Mod2.ev (P 216) = ![1, 0, 0, 0, 1, 1] := evP9_24
  rw [h1, h2]; decide +kernel

lemma ev_adj_25 : Mod2.ev (P 234) ≠ Mod2.ev (P 225) := by
  have h1 : Mod2.ev (P 234) = ![1, 0, 0, 0, 0, 0] := evP9_26
  have h2 : Mod2.ev (P 225) = ![1, 1, 1, 0, 1, 0] := evP9_25
  rw [h1, h2]; decide +kernel

lemma ev_adj_26 : Mod2.ev (P 243) ≠ Mod2.ev (P 234) := by
  have h1 : Mod2.ev (P 243) = ![0, 1, 1, 0, 0, 1] := evP9_27
  have h2 : Mod2.ev (P 234) = ![1, 0, 0, 0, 0, 0] := evP9_26
  rw [h1, h2]; decide +kernel

lemma ev_adj_27 : Mod2.ev (P 252) ≠ Mod2.ev (P 243) := by
  have h1 : Mod2.ev (P 252) = ![0, 1, 1, 0, 1, 0] := evP9_28
  have h2 : Mod2.ev (P 243) = ![0, 1, 1, 0, 0, 1] := evP9_27
  rw [h1, h2]; decide +kernel

lemma ev_adj_28 : Mod2.ev (P 261) ≠ Mod2.ev (P 252) := by
  have h1 : Mod2.ev (P 261) = ![1, 1, 1, 0, 0, 1] := evP9_29
  have h2 : Mod2.ev (P 252) = ![0, 1, 1, 0, 1, 0] := evP9_28
  rw [h1, h2]; decide +kernel

lemma ev_adj_29 : Mod2.ev (P 270) ≠ Mod2.ev (P 261) := by
  have h1 : Mod2.ev (P 270) = ![0, 0, 0, 0, 1, 1] := evP9_30
  have h2 : Mod2.ev (P 261) = ![1, 1, 1, 0, 0, 1] := evP9_29
  rw [h1, h2]; decide +kernel

lemma ev_adj_finite_1 : Mod2.ev (P (9 * (1 + 1))) ≠ Mod2.ev (P (9 * 1)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_1

lemma ev_adj_finite_2 : Mod2.ev (P (9 * (2 + 1))) ≠ Mod2.ev (P (9 * 2)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_2

lemma ev_adj_finite_3 : Mod2.ev (P (9 * (3 + 1))) ≠ Mod2.ev (P (9 * 3)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_3

lemma ev_adj_finite_4 : Mod2.ev (P (9 * (4 + 1))) ≠ Mod2.ev (P (9 * 4)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_4

lemma ev_adj_finite_5 : Mod2.ev (P (9 * (5 + 1))) ≠ Mod2.ev (P (9 * 5)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_5

lemma ev_adj_finite_6 : Mod2.ev (P (9 * (6 + 1))) ≠ Mod2.ev (P (9 * 6)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_6

lemma ev_adj_finite_7 : Mod2.ev (P (9 * (7 + 1))) ≠ Mod2.ev (P (9 * 7)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_7

lemma ev_adj_finite_8 : Mod2.ev (P (9 * (8 + 1))) ≠ Mod2.ev (P (9 * 8)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_8

lemma ev_adj_finite_9 : Mod2.ev (P (9 * (9 + 1))) ≠ Mod2.ev (P (9 * 9)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_9

lemma ev_adj_finite_10 : Mod2.ev (P (9 * (10 + 1))) ≠ Mod2.ev (P (9 * 10)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_10

lemma ev_adj_finite_11 : Mod2.ev (P (9 * (11 + 1))) ≠ Mod2.ev (P (9 * 11)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_11

lemma ev_adj_finite_12 : Mod2.ev (P (9 * (12 + 1))) ≠ Mod2.ev (P (9 * 12)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_12

lemma ev_adj_finite_13 : Mod2.ev (P (9 * (13 + 1))) ≠ Mod2.ev (P (9 * 13)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_13

lemma ev_adj_finite_14 : Mod2.ev (P (9 * (14 + 1))) ≠ Mod2.ev (P (9 * 14)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_14

lemma ev_adj_finite_15 : Mod2.ev (P (9 * (15 + 1))) ≠ Mod2.ev (P (9 * 15)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_15

lemma ev_adj_finite_16 : Mod2.ev (P (9 * (16 + 1))) ≠ Mod2.ev (P (9 * 16)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_16

lemma ev_adj_finite_17 : Mod2.ev (P (9 * (17 + 1))) ≠ Mod2.ev (P (9 * 17)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_17

lemma ev_adj_finite_18 : Mod2.ev (P (9 * (18 + 1))) ≠ Mod2.ev (P (9 * 18)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_18

lemma ev_adj_finite_19 : Mod2.ev (P (9 * (19 + 1))) ≠ Mod2.ev (P (9 * 19)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_19

lemma ev_adj_finite_20 : Mod2.ev (P (9 * (20 + 1))) ≠ Mod2.ev (P (9 * 20)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_20

lemma ev_adj_finite_21 : Mod2.ev (P (9 * (21 + 1))) ≠ Mod2.ev (P (9 * 21)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_21

lemma ev_adj_finite_22 : Mod2.ev (P (9 * (22 + 1))) ≠ Mod2.ev (P (9 * 22)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_22

lemma ev_adj_finite_23 : Mod2.ev (P (9 * (23 + 1))) ≠ Mod2.ev (P (9 * 23)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_23

lemma ev_adj_finite_24 : Mod2.ev (P (9 * (24 + 1))) ≠ Mod2.ev (P (9 * 24)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_24

lemma ev_adj_finite_25 : Mod2.ev (P (9 * (25 + 1))) ≠ Mod2.ev (P (9 * 25)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_25

lemma ev_adj_finite_26 : Mod2.ev (P (9 * (26 + 1))) ≠ Mod2.ev (P (9 * 26)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_26

lemma ev_adj_finite_27 : Mod2.ev (P (9 * (27 + 1))) ≠ Mod2.ev (P (9 * 27)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_27

lemma ev_adj_finite_28 : Mod2.ev (P (9 * (28 + 1))) ≠ Mod2.ev (P (9 * 28)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_28

lemma ev_adj_finite_29 : Mod2.ev (P (9 * (29 + 1))) ≠ Mod2.ev (P (9 * 29)) := by
  norm_num only [Nat.reduceAdd]
  exact ev_adj_29

lemma ev_adj_finite (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 29) :
    Mod2.ev (P (9 * (j + 1))) ≠ Mod2.ev (P (9 * j)) := by
  interval_cases j
  · exact ev_adj_finite_1
  · exact ev_adj_finite_2
  · exact ev_adj_finite_3
  · exact ev_adj_finite_4
  · exact ev_adj_finite_5
  · exact ev_adj_finite_6
  · exact ev_adj_finite_7
  · exact ev_adj_finite_8
  · exact ev_adj_finite_9
  · exact ev_adj_finite_10
  · exact ev_adj_finite_11
  · exact ev_adj_finite_12
  · exact ev_adj_finite_13
  · exact ev_adj_finite_14
  · exact ev_adj_finite_15
  · exact ev_adj_finite_16
  · exact ev_adj_finite_17
  · exact ev_adj_finite_18
  · exact ev_adj_finite_19
  · exact ev_adj_finite_20
  · exact ev_adj_finite_21
  · exact ev_adj_finite_22
  · exact ev_adj_finite_23
  · exact ev_adj_finite_24
  · exact ev_adj_finite_25
  · exact ev_adj_finite_26
  · exact ev_adj_finite_27
  · exact ev_adj_finite_28
  · exact ev_adj_finite_29

lemma st_period_iter (t n : ℕ) (hn : 16 ≤ n) : Mod2.st (n + 252 * t) = Mod2.st n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n + 252 * (t + 1) = (n + 252 * t) + 252 by ring,
      Mod2.st_period _ (by omega), ih]

lemma ev_adj (j : ℕ) : Mod2.ev (P (9 * (j + 1))) ≠ Mod2.ev (P (9 * j)) := by
  rcases j with _ | _ | j
  · have h1 : Mod2.ev (P 9) = ![1, 1, 1, 0, 0, 1] := evP9_1
    rw [show 9 * (0 + 1) = 9 by norm_num, h1, Mod2.ev_P_zero]
    decide +kernel
  · exact ev_adj_finite 1 le_rfl (by norm_num)
  · obtain ⟨j0, t, hj0l, hj0u, hj⟩ :
        ∃ j0 t, 2 ≤ j0 ∧ j0 ≤ 29 ∧ j + 2 = j0 + 28 * t :=
      ⟨2 + j % 28, j / 28, by omega, by omega, by omega⟩
    rw [ev_adj_st _ (by omega : 1 ≤ j + 2)]
    have e1 : Mod2.st (9 * (j + 2) + 7) = Mod2.st (9 * j0 + 7) := by
      rw [show 9 * (j + 2) + 7 = (9 * j0 + 7) + 252 * t by omega,
        st_period_iter _ _ (by omega)]
    have e2 : Mod2.st (9 * (j + 2) - 2) = Mod2.st (9 * j0 - 2) := by
      rw [show 9 * (j + 2) - 2 = (9 * j0 - 2) + 252 * t by omega,
        st_period_iter _ _ (by omega)]
    rw [e1, e2]
    exact (ev_adj_st j0 (by omega)).mp (ev_adj_finite j0 (by omega) hj0u)

lemma ev_eq_of_dvd_sub {a b : ℤ[X]} (h : Φ9 ∣ a - b) : Mod2.ev a = Mod2.ev b := by
  have h0 := Mod2.ev_eq_zero_of_dvd h
  rw [Mod2.ev_sub] at h0
  exact sub_eq_zero.mp h0

lemma evP_shift3 (j : ℕ) : Mod2.ev (P (9 * j + 3)) = Mod2.ev (P (9 * j)) :=
  ev_eq_of_dvd_sub (corrected_period j).1

lemma evP_shift6 (j : ℕ) : Mod2.ev (P (9 * j + 6)) = Mod2.ev (P (9 * j + 3)) :=
  ev_eq_of_dvd_sub (corrected_period j).2

/-- Conj2, second sentence, complete classification. -/
theorem keith_conjecture2_second_iff (k : ℕ) :
    ((1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (3 * k) - gf (3 * k + 3) ∧
      (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (3 * k + 3) - gf (3 * k + 6)) ↔ 3 ∣ k := by
  constructor
  · intro h
    by_contra hk
    have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with hm | hm
    · obtain ⟨j, hj⟩ : ∃ j, k = 3 * j + 1 := ⟨k / 3, by omega⟩
      have hdvd : (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ P (3 * k + 3) - P (3 * k + 6) := by
        have h2 := h.2
        rwa [gf_eq_P, gf_eq_P] at h2
      have hev := Mod2.ev_eq_zero_of_dvd hdvd
      rw [Mod2.ev_sub] at hev
      rw [hj] at hev
      have hEq : Mod2.ev (P (9 * j + 6)) = Mod2.ev (P (9 * j + 9)) := by
        have h1 : (3 * (3 * j + 1) + 3 : ℕ) = 9 * j + 6 := by ring
        have h2 : (3 * (3 * j + 1) + 6 : ℕ) = 9 * j + 9 := by ring
        rw [h1, h2] at hev
        exact sub_eq_zero.mp hev
      rw [show 9 * j + 9 = 9 * (j + 1) by ring] at hEq
      have hEq2 : Mod2.ev (P (9 * j + 6)) = Mod2.ev (P (9 * j)) := by
        rw [evP_shift6, evP_shift3]
      exact ev_adj j (hEq.symm.trans hEq2)
    · obtain ⟨j, hj⟩ : ∃ j, k = 3 * j + 2 := ⟨k / 3, by omega⟩
      have hdvd : (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ P (3 * k) - P (3 * k + 3) := by
        have h1 := h.1
        rwa [gf_eq_P, gf_eq_P] at h1
      have hev := Mod2.ev_eq_zero_of_dvd hdvd
      rw [Mod2.ev_sub] at hev
      rw [hj] at hev
      have hEq : Mod2.ev (P (9 * j + 6)) = Mod2.ev (P (9 * j + 9)) := by
        have h2 : (3 * (3 * j + 2) + 3 : ℕ) = 9 * j + 9 := by ring
        have h1 : (3 * (3 * j + 2) : ℕ) = 9 * j + 6 := by ring
        rw [h2, h1] at hev
        exact sub_eq_zero.mp hev
      rw [show 9 * j + 9 = 9 * (j + 1) by ring] at hEq
      have hEq2 : Mod2.ev (P (9 * j + 6)) = Mod2.ev (P (9 * j)) := by
        rw [evP_shift6, evP_shift3]
      exact ev_adj j (hEq.symm.trans hEq2)
  · intro hk
    obtain ⟨j, rfl⟩ := hk
    have h := keith_conjecture2_corrected j
    rw [gf_eq_P, gf_eq_P, gf_eq_P] at h ⊢
    have e1 : 3 * (3 * j) = 9 * j := by ring
    rw [e1]
    exact h

end INT20A78
