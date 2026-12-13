import Proofs.RS_Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# r36 RS：`occ11` 的递推、B 族与 X 自动机状态（paper Lemma 1、Lemma 3 可达部分）

`occ11_two_mul_add` 为 LSD 形式；MSD 形式 `occ11_mul_two_add` 同式（`n*2+d`）。
`xsOf` 为 q 的 X 自动机状态 `(started, kmp=末位, cnt=occ%M)`；`feedDigit`
为喂一位数后的状态转移。reachability 见 `exists_q_state`。
本模块无 sorry。
-/

namespace RS

open EJC28P12
open Finset

lemma div_two_pow_succ (n k : ℕ) : (2 * n) / 2 ^ (k + 1) = n / 2 ^ k := by
  rw [pow_succ, Nat.mul_comm (2:ℕ) n, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
  simp [Nat.mul_div_right]

lemma testBit_two_mul_add_zero (n d : ℕ) (hd : d < 2) :
    Nat.testBit (2 * n + d) 0 = (d == 1) := by
  simp [Nat.testBit, Nat.shiftRight_zero]
  omega

lemma testBit_two_mul_add_succ (n d k : ℕ) (hd : d < 2) :
    Nat.testBit (2 * n + d) (k + 1) = Nat.testBit n k := by
  have h : (2 * n + d) / 2 ^ (k + 1) = n / 2 ^ k := by
    rw [pow_succ]
    have h1 : (2 * n + d) / 2 = n := by omega
    have h2 : (2 * n + d) / (2 ^ k * 2) = ((2 * n + d) / 2) / 2 ^ k := by
      rw [Nat.div_div_eq_div_mul]
      congr 1
      ring
    rw [h2, h1]
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h]

/-- `land (2n+d) n` 的位级展开。 -/
lemma land_two_mul_add (n d : ℕ) (hd : d < 2) :
    Nat.land (2 * n + d) ((2 * n + d) / 2) =
      2 * Nat.land n (n / 2) + (if d = 1 ∧ Nat.testBit n 0 = true then 1 else 0) := by
  have hdiv : (2 * n + d) / 2 = n := by omega
  rw [hdiv]
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero =>
    have e1 : Nat.testBit (Nat.land (2 * n + d) n) 0 =
        (Nat.testBit (2 * n + d) 0 && Nat.testBit n 0) := Nat.testBit_land _ _ _
    rw [e1, testBit_two_mul_add_zero n d hd]
    by_cases h : d = 1 ∧ Nat.testBit n 0 = true
    · obtain ⟨rfl, hb⟩ := h
      simp [hb]
    · rw [if_neg h]
      have hbit : Nat.testBit (2 * Nat.land n (n / 2) + 0) 0 = false := by
        simp [Nat.testBit, Nat.shiftRight_zero]
      rw [hbit]
      by_cases hd1 : d = 1
      · subst hd1
        simp only [beq_self_eq_true, Bool.true_and]
        by_cases hb : Nat.testBit n 0 = true
        · exfalso; exact h ⟨rfl, hb⟩
        · simp [hb]
      · simp [hd1]
  | succ k =>
    have e1 : Nat.testBit (Nat.land (2 * n + d) n) (k + 1) =
        (Nat.testBit (2 * n + d) (k + 1) && Nat.testBit n (k + 1)) := Nat.testBit_land _ _ _
    rw [e1, testBit_two_mul_add_succ n d k hd]
    have e2 : Nat.testBit (2 * Nat.land n (n / 2) + (if d = 1 ∧ Nat.testBit n 0 = true then 1 else 0)) (k + 1)
        = Nat.testBit (Nat.land n (n / 2)) k := by
      exact testBit_two_mul_add_succ _ _ k (by split <;> omega)
    rw [e2]
    have e3 : Nat.testBit n (k + 1) = Nat.testBit (n / 2) k := by
      have hh : n / 2 ^ (k + 1) = (n / 2) / 2 ^ k := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
        congr 1
        exact Nat.mul_comm (2 ^ k) 2
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hh]
    rw [e3]
    exact (Nat.testBit_land n (n / 2) k).symm

lemma digits_two_mul_add_zero (x e : ℕ) (hx : 0 < x) (he : e < 2) :
    Nat.digits 2 (2 * x + e) = e :: Nat.digits 2 x := by
  have hpos : 0 < 2 * x + e := by omega
  rw [Nat.digits_def' (by norm_num) hpos]
  have hdiv : (2 * x + e) / 2 = x := by omega
  have hmod : (2 * x + e) % 2 = e := by omega
  rw [hdiv, hmod]

/-- LSD 递推：`occ11 (2n+d)`。 -/
lemma occ11_two_mul_add (n d : ℕ) (hd : d < 2) :
    occ11 (2 * n + d) = occ11 n + (if d = 1 ∧ n % 2 = 1 then 1 else 0) := by
  have hland := land_two_mul_add n d hd
  have hbit : Nat.testBit n 0 = (n % 2 == 1) := by simp [Nat.testBit, Nat.shiftRight_zero]
  rw [hbit] at hland
  simp only [beq_iff_eq] at hland
  unfold occ11
  rw [hland]
  by_cases hx : Nat.land n (n / 2) = 0
  · rw [hx]
    simp
    by_cases hh : d = 1 ∧ n % 2 = 1
    · obtain ⟨rfl, hn1⟩ := hh
      simp [hn1]
    · simp [hh, hx]
  · have hpos : 0 < Nat.land n (n / 2) := Nat.pos_of_ne_zero hx
    have he : (if d = 1 ∧ n % 2 = 1 then 1 else 0) < 2 := by split <;> omega
    rw [digits_two_mul_add_zero _ _ hpos he]
    simp [List.count_cons]

/-- MSD 形式：`occ11 (n*2+d)`（末位追加一位）。 -/
lemma occ11_mul_two_add (n d : ℕ) (hd : d < 2) :
    occ11 (n * 2 + d) = occ11 n + (if d = 1 ∧ n % 2 = 1 then 1 else 0) := by
  rw [Nat.mul_comm n 2]; exact occ11_two_mul_add n d hd

lemma occ11_two_mul (y : ℕ) : occ11 (2 * y) = occ11 y := by
  have h := occ11_two_mul_add y 0 (by norm_num)
  simpa using h

lemma occ11_zero : occ11 0 = 0 := by simp [occ11]
lemma occ11_one : occ11 1 = 0 := by simp [occ11]

/-- `occ11 (A*2^s) = occ11 A`（反复 `occ11_two_mul`）。 -/
lemma occ11_mul_two_pow (A s : ℕ) : occ11 (A * 2 ^ s) = occ11 A := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ]
    have h1 : A * (2 ^ s * 2) = 2 * (A * 2 ^ s) := by ring
    rw [h1, occ11_two_mul, ih]

/-- 块拼接（paper Lemma 3）：`A≥1`、`u<2^s`、`s≥1` 时
`occ11 (A*2^s+u) = occ11 A + occ11 u + [A%2=1 ∧ bit(s-1) u]`。 -/
lemma occ11_block (A u s : ℕ) (hA : 0 < A) (hu : u < 2 ^ s) (hs : 0 < s) :
    occ11 (A * 2 ^ s + u) = occ11 A + occ11 u +
      (if A % 2 = 1 ∧ Nat.testBit u (s - 1) = true then 1 else 0) := by
  induction s generalizing u with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have hu1 : u = 0 ∨ u = 1 := by
        have : u < 2 ^ 1 := hu
        simp at this ⊢; omega
      rcases hu1 with rfl | rfl
      · have h1 : A * 2 ^ (0 + 1) + 0 = 2 * A := by ring
        rw [h1, occ11_two_mul]
        simp [occ11_zero]
      · have h := occ11_mul_two_add A 1 (by norm_num)
        have h1 : A * 2 ^ (0 + 1) + 1 = A * 2 + 1 := by ring
        rw [h1, h]
        simp [occ11_one, Nat.testBit]
    · set u0 := u / 2 with hu0def
      set d0 := u % 2 with hd0def
      have hd0 : d0 < 2 := Nat.mod_lt _ (by norm_num)
      have hu_eq : u = 2 * u0 + d0 := by rw [hu0def, hd0def]; omega
      have hu0 : u0 < 2 ^ s := by
        have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
        rw [hu0def, Nat.div_lt_iff_lt_mul (by norm_num : (0:ℕ) < 2)]
        omega
      have hdecomp : A * 2 ^ (s + 1) + u = 2 * (A * 2 ^ s + u0) + d0 := by
        rw [hu_eq, pow_succ]; ring
      have hodd : (A * 2 ^ s + u0) % 2 = u0 % 2 := by
        rcases s with _ | s'
        · omega
        · have h2s : (A * 2 ^ (s' + 1)) % 2 = 0 := by
            have hh : A * 2 ^ (s' + 1) = 2 * (A * 2 ^ s') := by rw [pow_succ]; ring
            rw [hh, Nat.mul_mod_right]
          have h3 : (A * 2 ^ (s' + 1) + u0) % 2 = u0 % 2 := by
            rw [Nat.add_mod, h2s]; simp
          exact h3
      rw [hdecomp, occ11_two_mul_add _ d0 hd0, ih u0 hu0 hs0]
      have hou : occ11 u = occ11 u0 + (if d0 = 1 ∧ u0 % 2 = 1 then 1 else 0) := by
        conv_lhs => rw [hu_eq]
        exact occ11_two_mul_add u0 d0 hd0
      have hgoal : occ11 A + occ11 u0 +
          (if A % 2 = 1 ∧ Nat.testBit u0 (s - 1) = true then 1 else 0) +
          (if d0 = 1 ∧ (A * 2 ^ s + u0) % 2 = 1 then 1 else 0) =
          occ11 A + occ11 u + (if A % 2 = 1 ∧ Nat.testBit u (s + 1 - 1) = true then 1 else 0) := by
        have hbit : Nat.testBit u (s + 1 - 1) = Nat.testBit u0 (s - 1) := by
          have h1 : s + 1 - 1 = s := by omega
          rw [h1]
          have h2 : u / 2 ^ s = u0 / 2 ^ (s - 1) := by
            rcases s with _ | s'
            · omega
            · have hh : u / 2 ^ (s' + 1) = (u / 2) / 2 ^ s' := by
                rw [pow_succ, Nat.div_div_eq_div_mul]
                congr 1
                exact Nat.mul_comm (2 ^ s') 2
              rw [hh]
              have hdiv2 : u / 2 = u0 := rfl
              rw [hdiv2]
              have hsub : s' + 1 - 1 = s' := by omega
              rw [hsub]
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h2]
        rw [hbit, hodd, hou]
        by_cases hbd : A % 2 = 1 ∧ Nat.testBit u0 (s - 1) = true
        · rw [if_pos hbd]
          by_cases hdodd : d0 = 1 ∧ u0 % 2 = 1
          · rw [if_pos hdodd]; omega
          · rw [if_neg hdodd]; omega
        · rw [if_neg hbd]
          by_cases hdodd : d0 = 1 ∧ u0 % 2 = 1
          · rw [if_pos hdodd]; omega
          · rw [if_neg hdodd]; omega
      rw [hgoal]

/-- `Bfam c = ∑_{j=1}^c 3·16^j`（paper Lemma 3）。 -/
def Bfam (c : ℕ) : ℕ := ∑ j ∈ Finset.range c, 3 * 16 ^ (j + 1)

lemma Bfam_succ (c : ℕ) : Bfam (c + 1) = Bfam c + 3 * 16 ^ (c + 1) := by
  simp [Bfam, Finset.sum_range_succ]

lemma Bfam_lt (c : ℕ) : Bfam c < 2 ^ (4 * c + 2) := by
  induction c with
  | zero => simp [Bfam]
  | succ c ih =>
    rw [Bfam_succ]
    have h1 : 3 * 16 ^ (c + 1) = 3 * 2 ^ (4 * c + 4) := by
      have h16 : (16:ℕ) ^ (c + 1) = 2 ^ (4 * c + 4) := by
        rw [show (16:ℕ) = 2 ^ 4 from by norm_num, ← pow_mul, pow_succ, show 4 * (c + 1) = 4 * c + 4 from by ring]
        rw [pow_succ]
      rw [h16]
    have h2 : (2:ℕ) ^ (4 * c + 2) ≤ 2 ^ (4 * c + 4) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h1]
    have h3 : (2:ℕ) ^ (4 * (c + 1) + 2) = 4 * 2 ^ (4 * c + 4) := by
      rw [show 4 * (c + 1) + 2 = (4 * c + 4) + 2 from by ring, pow_add]; ring
    rw [h3]
    omega

/-- `occ11 (Bfam c) = c`。 -/
lemma occ11_Bfam (c : ℕ) : occ11 (Bfam c) = c := by
  induction c with
  | zero => simp [Bfam, occ11_zero]
  | succ c ih =>
    rw [Bfam_succ]
    have hdecomp : Bfam c + 3 * 16 ^ (c + 1) = 3 * 2 ^ (4 * c + 4) + Bfam c := by
      have h1 : (16:ℕ) ^ (c + 1) = 2 ^ (4 * c + 4) := by
        rw [pow_succ]
        have h2 : (2:ℕ) ^ (4 * c + 4) = 16 * 2 ^ (4 * c) := by
          rw [show 4 * c + 4 = 4 + 4 * c from by ring, pow_add]; norm_num
        rw [h2]
        have h3 : (16:ℕ) ^ c = 2 ^ (4 * c) := by
          rw [show (16:ℕ) = 2 ^ 4 from by norm_num, ← pow_mul, show 4 * c = 4 * c from rfl]
        rw [h3, Nat.mul_comm]
      rw [h1]; ring
    rw [hdecomp]
    have hlt : Bfam c < 2 ^ (4 * c + 4) := lt_of_lt_of_le (Bfam_lt c)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [occ11_block 3 (Bfam c) (4 * c + 4) (by norm_num) hlt (by omega), ih]
    have hbit : Nat.testBit (Bfam c) (4 * c + 4 - 1) = false := by
      have h1 : Bfam c / 2 ^ (4 * c + 3) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le (Bfam_lt c) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h2 : 4 * c + 4 - 1 = 4 * c + 3 := by omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h2, h1]
    rw [hbit]
    simp
    have hocc3 : occ11 3 = 1 := by decide +kernel
    rw [hocc3]
    omega

lemma Bfam_even (c : ℕ) : Bfam c % 2 = 0 := by
  induction c with
  | zero => simp [Bfam]
  | succ c ih =>
    rw [Bfam_succ]
    have h16 : (3 * 16 ^ (c + 1)) % 2 = 0 := by
      have : 16 ^ (c + 1) = 16 * 16 ^ c := by rw [pow_succ]; ring
      rw [this]; omega
    rw [Nat.add_mod, ih, h16]

lemma Bfam_mod_four (c : ℕ) : Bfam c % 4 = 0 := by
  induction c with
  | zero => simp [Bfam]
  | succ c ih =>
    rw [Bfam_succ, Nat.add_mod, ih]
    have h16 : (3 * 16 ^ (c + 1)) % 4 = 0 := by
      have h1 : (16:ℕ) ^ (c + 1) = 16 * 16 ^ c := by rw [pow_succ]; ring
      rw [h1]; omega
    simp [h16]

lemma occ11_Bfam_add_one (c : ℕ) : occ11 (Bfam c + 1) = c := by
  have heven : Bfam c % 2 = 0 := Bfam_even c
  have hmod4 := Bfam_mod_four c
  have hhalf : (Bfam c / 2) % 2 = 0 := by omega
  have hdecomp : Bfam c + 1 = 2 * (Bfam c / 2) + 1 := by omega
  rw [hdecomp, occ11_two_mul_add _ 1 (by norm_num)]
  have hodd : ¬((1:ℕ) = 1 ∧ (Bfam c / 2) % 2 = 1) := by simp [hhalf]
  rw [if_neg hodd]
  have h2 : 2 * (Bfam c / 2) = Bfam c := by omega
  have h3 : occ11 (Bfam c / 2) = occ11 (Bfam c) := by
    conv_rhs => rw [← h2]
    rw [occ11_two_mul]
  rw [h3, occ11_Bfam]
  simp

/-- X 自动机状态：`(started, kmp, cnt)`，`started=0` iff q=0。 -/
def xsOf (M q : ℕ) : ℕ × ℕ × ℕ :=
  if q = 0 then (0, 0, 0) else (1, q % 2, occ11 q % M)

/-- 喂一位数 d（MSD 追加）后的状态。 -/
def feedDigit (M : ℕ) (xs : ℕ × ℕ × ℕ) (d : ℕ) : ℕ × ℕ × ℕ :=
  if xs.1 = 0 then (if d = 0 then (0, 0, 0) else (1, 1, 0))
  else (1, d, (xs.2.2 + (if d = 1 then xs.2.1 else 0)) % M)

lemma xsOf_zero (M : ℕ) : xsOf M 0 = (0, 0, 0) := rfl

lemma feedDigit_xsOf (M q d : ℕ) (hd : d < 2) :
    feedDigit M (xsOf M q) d = xsOf M (q * 2 + d) := by
  by_cases hq : q = 0
  · subst hq
    simp [xsOf, feedDigit]
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp [occ11_zero, occ11_one]
  · have hpos : 0 < q * 2 + d ∨ q * 2 + d = 0 := by omega
    simp only [xsOf, feedDigit, if_neg hq, if_neg (show ¬(1 : ℕ) = 0 by norm_num)]
    have hne : q * 2 + d ≠ 0 := by omega
    rw [if_neg hne]
    have hmod : (q * 2 + d) % 2 = d := by omega
    rw [hmod]
    congr 1
    rw [occ11_mul_two_add q d hd]
    by_cases hd1 : d = 1
    · subst hd1
      by_cases hq1 : q % 2 = 1
      · simp [hq1, Nat.add_mod]
      · have hq0 : q % 2 = 0 := by omega
        simp [hq1, hq0, Nat.add_mod]
    · have hd0 : d = 0 := by omega
      subst hd0
      simp

/-- 可达性（paper Lemma 3）：每个 `(started=1, kmp, cnt<M)` 由某个 q≥1 到达。 -/
theorem exists_q_state (M : ℕ) (hM : 0 < M) (ℓ cnt : ℕ) (hℓ : ℓ < 2) (hcnt : cnt < M) :
    ∃ q, 0 < q ∧ xsOf M q = (1, ℓ, cnt) := by
  set c' := if cnt = 0 then M else cnt with hc'def
  have hc'pos : 0 < c' := by
    by_cases h0 : cnt = 0
    · simp [hc'def, h0, hM]
    · have : 0 < cnt := Nat.pos_of_ne_zero h0
      simp [hc'def, h0, this]
  have hc'mod : c' % M = cnt := by
    by_cases h0 : cnt = 0
    · simp [hc'def, h0]
    · simp [hc'def, h0, Nat.mod_eq_of_lt hcnt]
  have hBpos : 0 < Bfam c' := by
    obtain ⟨c0, hc0⟩ : ∃ c0, c' = c0 + 1 := ⟨c' - 1, by omega⟩
    rw [hc0, Bfam_succ]
    have h2 : 0 < 3 * 16 ^ (c0 + 1) := by positivity
    omega
  rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
  · refine ⟨Bfam c', hBpos, ?_⟩
    have hne : Bfam c' ≠ 0 := Nat.ne_of_gt hBpos
    simp [xsOf, hne, Bfam_even, occ11_Bfam, hc'mod]
  · refine ⟨Bfam c' + 1, by omega, ?_⟩
    have hne : Bfam c' + 1 ≠ 0 := by omega
    have hodd : (Bfam c' + 1) % 2 = 1 := by
      have := Bfam_even c'; omega
    simp [xsOf, hne, hodd, occ11_Bfam_add_one, hc'mod]

end RS
