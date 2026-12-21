import Proofs.GTMAP

/-! Binary digit-sum witnesses for three-term progressions. -/

namespace SobolewskiConj3
open GTMAP

local notation "S" => digitSum 2

private theorem wzero : S 0 = 0 := by rw [digitSum]; simp

private theorem wbit (x r : ℕ) (hr : r < 2) : S (x * 2 + r) = S x + r := by
  rw [digitSum, dite_eq_left (by decide : 2 ≤ 2)]
  split
  · have : x = 0 := by omega
    have : r = 0 := by omega
    subst x r; simp [wzero]
  · rw [show (x * 2 + r) % 2 = r by omega, show (x * 2 + r) / 2 = x by omega, add_comm]

private theorem block (x v y : ℕ) (hy : y < 2 ^ v) :
    S (x * 2 ^ v + y) = S x + S y := by
  induction v generalizing y with
  | zero => simp [show y = 0 by simpa using hy, wzero]
  | succ v ih =>
    rw [pow_succ] at hy ⊢
    rw [show x * (2 ^ v * 2) + y = (x * 2 ^ v + y / 2) * 2 + y % 2 by
          rw [add_mul, mul_assoc]; omega, wbit _ _ (by omega), ih _ (by omega), add_assoc]
    exact congrArg (S x + ·) ((wbit (y / 2) (y % 2) (by omega)).symm.trans
      (congrArg (digitSum 2) (by omega)))

private theorem sh (x v : ℕ) : S (x * 2^v) = S x := by
  simpa [wzero] using block x v 0 (Nat.two_pow_pos _)

private theorem dbl (x : ℕ) : S (x * 2) = S x := sh x 1
private theorem one : S 1 = 1 := by simpa [wzero] using wbit 0 1 (by decide)
private theorem two : S 2 = 1 := (dbl 1).trans one
private theorem three : S 3 = 2 := (wbit 1 1 (by decide)).trans (by rw [one])
private theorem four : S 4 = 1 := (dbl 2).trans two
private theorem five : S 5 = 2 := (wbit 2 1 (by decide)).trans (by rw [two])

private theorem inc {x : ℕ} (h : x % 2 = 0) : S (x+1) = S x + 1 := by
  rw [show x = x/2*2 by omega, wbit _ _ (by decide), dbl]

private theorem ones (v : ℕ) : S (2^v-1) = v := by
  induction v with
  | zero => exact wzero
  | succ v ih =>
    have := Nat.two_pow_pos v
    rw [pow_succ, show 2^v*2-1 = (2^v-1)*2+1 by omega, wbit _ _ (by decide), ih]

private theorem factor (x : ℕ) (hx : 0 < x) : ∃ n z : ℕ, n % 2 = 1 ∧ x = n * 2^z := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : x % 2 = 1
    · exact ⟨x, 0, h, by simp⟩
    obtain ⟨n,z,hn,e⟩ := ih (x/2) (by omega) (by omega)
    exact ⟨n,z+1,hn,by rw [pow_succ, ← mul_assoc, ← e]; omega⟩

private def HasW (a : ℕ) := ∃ r < a, S r % 2 = S (r+a) % 2 ∧ S (r+a) % 2 = S (r+2*a) % 2

private theorem shortRun {a n t : ℕ} (ht : 2 ≤ t) (hn : n % 2 = 1)
    (e : a = n * 2 ^ t + 1) (hs : S n % 2 = 0) : HasW a := by
  have hp : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hn3 : 3 ≤ n := by
    by_contra h
    rw [show n = 1 by omega, one] at hs; omega
  have lower := Nat.mul_le_mul_right (2^t) hn3
  have c := inc (x := n+1) (by omega)
  by_cases h : S (n+1) % 2 = 1
  · refine ⟨2 * 2^t + 2, by omega, ?_⟩
    rw [show 2 * 2^t + 2 + a = (n+1+1) * 2^t + 3 by rw [e]; ring,
        show 2 * 2^t + 2 + 2*a = ((n+1)*2) * 2^t + 4 by rw [e]; ring,
        show (n+1)*2 * 2^t + 4 = (n+1) * 2^(t+1) + 4 by rw [pow_succ]; ring,
        block 2 t 2 (by omega), block _ t 3 (by omega), block _ (t+1) 4 (by rw [pow_succ]; omega),
        two, three, four, c]
    omega
  by_cases he : t % 2 = 0
  · refine ⟨2^t-1, by omega, ?_⟩
    rw [show 2^t-1+a = (n+1)*2^t by rw [add_mul, one_mul]; omega,
        show 2^t-1+2*a = (n*2+1)*2^t+1 by rw [add_mul, one_mul, mul_right_comm n]; omega,
        sh, block _ t 1 (by omega), wbit _ _ (by decide), one, ones]
    omega
  have hp' : 8 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ t by omega)
  refine ⟨1*2^t+2, by rw [one_mul]; omega, ?_⟩
  rw [show 1*2^t+2+a = (n+1)*2^t+3 by rw [e]; ring,
      show 1*2^t+2+2*a = (n*2+1)*2^t+4 by rw [e]; ring,
      block 1 t 2 (by omega), block _ t 3 (by omega), block _ t 4 (by omega),
      wbit _ _ (by decide), one, two, three, four]
  omega

private theorem exceptional {a v : ℕ} (hv : 2 ≤ v) (e : a + 1 = 3 * 2 ^ v)
    (hne : a ≠ 11) : HasW a := by
  have h : 3 ≤ v := by
    by_contra h
    rw [show v = 2 by omega] at e; omega
  have hp : 8 ≤ 2^v := Nat.pow_le_pow_right (by decide : 0 < 2) h
  refine ⟨2*2^v+4, by omega, ?_⟩
  rw [show 2*2^v+4+a = 5*2^v+3 by omega, show 2*2^v+4+2*a = 8*2^v+2 by omega,
      block 2 v 4 (by omega), block 5 v 3 (by omega), block 8 v 2 (by omega),
      show S 8 = 1 from (dbl 4).trans four, two, three, four, five]
  decide

private theorem evenRun {a n v : ℕ} (hv : 2 ≤ v) (he : v % 2 = 0)
    (e : a + 1 = (n * 2 + 1) * 2 ^ v) (hs : S n % 2 = 1) (hne : a ≠ 11) : HasW a := by
  have hp : 4 ≤ 2^v := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  have hn : 1 ≤ n := by
    by_contra h
    rw [show n = 0 by omega, wzero] at hs; omega
  by_cases h1 : n = 1
  · subst n; exact exceptional hv e hne
  have lower := Nat.mul_le_mul_right (2^v) (show 5 ≤ n*2+1 by omega)
  by_cases h : S (n+1) % 2 = 0
  · refine ⟨1*2^v+1, by rw [one_mul]; omega, ?_⟩
    rw [show 1*2^v+1+a = ((n+1)*2)*2^v by rw [show (n+1)*2 = n*2+1+1 by omega, add_mul]; omega,
        show 1*2^v+1+2*a = ((n*2+1)*2)*2^v+(2^v-1) by rw [mul_right_comm (n*2+1), one_mul]; omega,
        block 1 v 1 (by omega), sh, block _ v _ (by omega), dbl, dbl,
        wbit _ _ (by decide), one, ones]
    omega
  have c : S (2^v-2) + 1 = v := by
    have hh : 2^v % 2 = 0 := by
      cases v with
      | zero => omega
      | succ v => rw [pow_succ]; omega
    rw [← inc (x := 2^v-2) (by omega), show 2^v-2+1 = 2^v-1 by omega, ones]
  refine ⟨3*2^v, by omega, ?_⟩
  rw [show 3*2^v+a = ((n+1)*2+1)*2^v+(2^v-1) by
        rw [show (n+1)*2+1 = n*2+1+2 by omega, add_mul]; omega,
      show 3*2^v+2*a = ((n+1)*2*2)*2^v+(2^v-2) by
        rw [show (n+1)*2*2 = (n*2+1)*2+2 by omega, add_mul, mul_right_comm (n*2+1)]; omega,
      sh, block _ v _ (by omega), block _ v _ (by omega),
      wbit _ _ (by decide), dbl, dbl, three, ones]
  omega

theorem witness (a : ℕ) (ha : 3 ≤ a) (ho : a % 2 = 1) (hne : a ≠ 11) :
    ∃ r < a, GTMAP.digitSum 2 r % 2 = GTMAP.digitSum 2 (r + a) % 2 ∧
             GTMAP.digitSum 2 (r + a) % 2 = GTMAP.digitSum 2 (r + 2 * a) % 2 := by
  by_cases h : S a % 2 = 0
  · exact ⟨0, by omega, by simp [wzero, mul_comm 2 a, dbl, h]⟩
  obtain ⟨b,v,hb,e⟩ := factor (a+1) (by omega)
  have hv : 1 ≤ v := by
    by_contra hv
    rw [show v = 0 by omega, pow_zero, mul_one] at e; omega
  obtain ⟨n,hn⟩ : ∃ n : ℕ, b = n*2+1 := ⟨b/2, by omega⟩
  subst b
  have hp := Nat.two_pow_pos v
  have s : S a = S n + v := by
    rw [show a = n*2*2^v+(2^v-1) by rw [add_mul, one_mul] at e; omega,
        block _ v _ (by omega), dbl, ones]
  by_cases h1 : v = 1
  · rw [h1, pow_one, add_mul, one_mul] at e
    obtain ⟨m,z,hm,ez⟩ := factor n (by omega)
    rw [ez, sh] at s
    apply shortRun (n := m) (t := z+2) (by omega) hm _ (by omega)
    rw [pow_add, ← mul_assoc, ← ez]; omega
  by_cases he : v % 2 = 0
  · exact evenRun (by omega) he e (by omega) hne
  have hp' : 8 ≤ 2^v := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ v by omega)
  have lower := Nat.mul_le_mul_right (2^v) (show 1 ≤ n*2+1 by omega)
  refine ⟨3, by omega, ?_⟩
  rw [show 3+a = (n*2+1)*2^v+2 by omega,
      show 3+2*a = ((n*2+1)*2)*2^v+1 by rw [mul_right_comm (n*2+1)]; omega,
      block _ v 2 (by omega), block _ v 1 (by omega), dbl, wbit _ _ (by decide), one, two, three]
  omega

end SobolewskiConj3
