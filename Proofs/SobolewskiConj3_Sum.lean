import Proofs.GTMAP
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Binary digit-sum convolution bounds for the forbidden residues. -/
namespace SobolewskiConj3
open Finset GTMAP

def forbidden (q k : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun r => (GTMAP.digitSum 2 r + GTMAP.digitSum 2 (q - 1 - r)) % 2 ≠ k % 2)

private lemma de (n : ℕ) : digitSum 2 (2*n) = digitSum 2 n := by
  by_cases h : n = 0
  · simp [h]
  rw [digitSum, dite_eq_left (by decide), ite_eq_right (by omega), show 2*n%2 = 0 by omega,
    show 2*n/2 = n by omega, zero_add]

private lemma do₁ (n : ℕ) : digitSum 2 (2*n+1) = digitSum 2 n + 1 := by
  rw [digitSum, dite_eq_left (by decide), ite_eq_right (by omega), show (2*n+1)%2 = 1 by omega,
    show (2*n+1)/2 = n by omega, add_comm]

private def T (m r : ℕ) : ℤ :=
  if (digitSum 2 r + digitSum 2 (m-r)) % 2 = 0 then 1 else -1

private def D (m : ℕ) : ℤ := ∑ r ∈ range (m+1), T m r

private lemma pairs (f : ℕ → ℤ) (n : ℕ) :
    ∑ r ∈ range (2*n), f r = ∑ r ∈ range n, f (2*r) + ∑ r ∈ range n, f (2*r+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*n.succ = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ _ n, sum_range_succ (fun r => f (2*r+1)) n]
    omega

private lemma dz : D 0 = 1 := by
  have z : digitSum 2 0 = 0 := by rw [digitSum]; simp
  simp [D, T, z]

private lemma oddD (n : ℕ) : D (2*n+1) = -2 * D n := by
  unfold D
  rw [show 2*n+1+1 = 2*(n+1) by omega, pairs, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  simp only [mem_range] at hr
  unfold T
  rw [show 2*n+1-2*r = 2*(n-r)+1 by omega, show 2*n+1-(2*r+1) = 2*(n-r) by omega,
    de, do₁, do₁, de]
  split_ifs <;> omega

private lemma evenD (n : ℕ) : D (2*n+2) = D (n+1) + D n := by
  unfold D
  rw [show 2*n+2 = 2*(n+1) by omega, sum_range_succ, pairs, add_right_comm,
    ← sum_range_succ]
  congr 1
  · refine sum_congr rfl fun r _ => ?_
    unfold T
    rw [show 2*(n+1)-2*r = 2*(n+1-r) by omega, de, de]
  · refine sum_congr rfl fun r hr => ?_
    simp only [mem_range] at hr
    unfold T
    rw [show 2*(n+1)-(2*r+1) = 2*(n-r)+1 by omega, do₁, do₁]
    split_ifs <;> omega

private lemma doubleD (j : ℕ) (h : 1 ≤ j) : D (2*j) = D j + D (j-1) := by
  simpa only [show 2*(j-1)+2 = 2*j by omega, Nat.sub_add_cancel h] using evenD (j-1)

private lemma four (j : ℕ) (h : 1 ≤ j) : D (4*j) = D j - D (j-1) := by
  rw [show 4*j = 2*(2*j) by omega, doubleD _ (by omega), doubleD j h,
    show 2*j-1 = 2*(j-1)+1 by omega, oddD]
  omega

private lemma flipD (j : ℕ) (h : 1 ≤ j) : D (4*j+2) = -D (4*j) := by
  rw [four j h, show 4*j = 2*(2*j) by omega, evenD, oddD, doubleD j h]
  omega

private lemma eight (j : ℕ) (h : 1 ≤ j) : D (8*j) = D (2*j) + 2*D (j-1) := by
  rw [show 8*j = 4*(2*j) by omega, four _ (by omega), show 2*j-1 = 2*(j-1)+1 by omega, oddD]
  omega

private lemma a4 (i : ℕ) : D (16*i+4) = -2*D (2*i) - D (4*i) := by
  rw [show 16*i+4 = 4*(4*i+1) by omega, four _ (by omega), Nat.add_sub_cancel,
    show 4*i+1 = 2*(2*i)+1 by omega, oddD]

private lemma a12 (i : ℕ) (h : 1 ≤ i) : D (16*i+12) = 4*D i + D (4*i) := by
  rw [show 16*i+12 = 4*(4*i+3) by omega, four _ (by omega), show 4*i+3-1 = 4*i+2 by omega,
    flipD i h, show 4*i+3 = 2*(2*i+1)+1 by omega, oddD, oddD]
  omega

private lemma extremes (n : ℕ) :
    -((n : ℤ)+1) ≤ D n ∧ D n ≤ n+1 ∧
    (D n = n+1 → ∃ r : ℕ, n+1 = 4^r) ∧
    (D n = -((n : ℤ)+1) → ∃ r : ℕ, n+1 = 2*4^r) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; rw [dz]; exact ⟨by omega, by omega, fun _ => ⟨0,rfl⟩, by omega⟩
    rcases show (∃ k, n = 2*k+1) ∨ (∃ k, n = 2*k+2) by
      by_cases hp : n%2 = 1
      · exact .inl ⟨n/2, by omega⟩
      · exact .inr ⟨n/2-1, by omega⟩ with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · obtain ⟨l,u,p,m⟩ := ih k (by omega)
      rw [oddD]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro e; obtain ⟨r,hr⟩ := m (by omega)
        exact ⟨r+1, by rw [pow_succ]; omega⟩
      · intro e; obtain ⟨r,hr⟩ := p (by omega)
        exact ⟨r, by omega⟩
    · obtain ⟨l,u,p,m⟩ := ih k (by omega)
      obtain ⟨l',u',p',m'⟩ := ih (k+1) (by omega)
      rw [evenD]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro e; obtain ⟨r,hr⟩ := p (by omega); obtain ⟨s,hs⟩ := p' (by omega)
        cases s with
        | zero => simp at hs
        | succ s => rw [pow_succ] at hs; cases r <;> simp only [pow_zero, pow_succ] at hr <;> omega
      · intro e; obtain ⟨r,hr⟩ := m (by omega); obtain ⟨s,hs⟩ := m' (by omega)
        omega

private def Sharp (n : ℕ) : Prop :=
  -((n : ℤ)+5) ≤ 3*D n ∧ 3*D n ≤ n+3 ∧
  (3*D n = -((n : ℤ)+5) → (∃ r : ℕ, 1 ≤ r ∧ n = 4^r) ∨ (∃ r : ℕ, 1 ≤ r ∧ n = 2*4^r-4))

private lemma sharp (m : ℕ) (hm : 1 ≤ m) : Sharp (2*m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have d2 : D 2 = -1 := by
      have a := evenD 0
      rw [oddD 0, dz] at a
      exact a
    have d4 : D 4 = -3 := by
      have a := a4 0
      change D 4 = -2*D 0 - D 0 at a
      rw [dz] at a
      exact a
    by_cases h : m = 1
    · subst m; unfold Sharp; rw [show 2*1 = 2 by rfl, d2]; omega
    by_cases h' : m = 2
    · subst m; unfold Sharp; rw [show 2*2 = 4 by rfl, d4]
      exact ⟨by omega, by omega, fun _ => .inl ⟨1, by omega, rfl⟩⟩
    by_cases h6 : m = 6
    · have d12 : D 12 = 5 := by
        have a := four 3 (by omega)
        rw [oddD 1, oddD 0, dz, d2] at a
        exact a
      subst m; unfold Sharp; rw [show 2*6 = 12 by rfl, d12]; omega
    by_cases ho : m%2 = 1
    · let j := m/2
      have hj : 1 ≤ j := by unfold j; omega
      obtain ⟨l,u,-⟩ := ih (2*j) (by unfold j; omega) (by omega)
      rw [show 2*(2*j) = 4*j by omega] at l u
      rw [show 2*m = 4*j+2 by unfold j; omega]
      unfold Sharp; rw [flipD j hj]; omega
    by_cases he : m%4 = 0
    · let j := m/4
      have hj : 1 ≤ j := by unfold j; omega
      obtain ⟨l,u,-⟩ := ih j (by unfold j; omega) hj
      obtain ⟨a,b,-,neg⟩ := extremes (j-1)
      rw [show 2*m = 8*j by unfold j; omega]
      unfold Sharp; rw [eight j hj]
      refine ⟨by omega, by omega, fun e => ?_⟩
      obtain ⟨r,hr⟩ := neg (by omega)
      exact .inl ⟨r+2, by omega, by rw [pow_succ, pow_succ]; omega⟩
    let i := m/8
    have hi : 1 ≤ i := by unfold i; omega
    obtain ⟨l,u,-⟩ := ih (2*i) (by unfold i; omega) (by omega)
    rw [show 2*(2*i) = 4*i by omega] at l u
    by_cases hr : m%8 = 2
    · obtain ⟨a,b,-⟩ := ih i (by unfold i; omega) hi
      rw [show 2*m = 16*i+4 by unfold i; omega]
      unfold Sharp; rw [a4]; omega
    rw [show 2*m = 16*i+12 by unfold i; omega]
    obtain ⟨a,b,-,neg⟩ := extremes i
    unfold Sharp; rw [a12 i hi]
    refine ⟨by omega, by omega, fun e => ?_⟩
    obtain ⟨r,er⟩ := neg (by omega)
    exact .inr ⟨r+2, by omega, by rw [pow_succ, pow_succ]; omega⟩

private lemma countF (q k : ℕ) (hq : 1 ≤ q) :
    2 * ((forbidden q k).card : ℤ) = (q : ℤ) - (if k%2 = 0 then 1 else -1) * D (q-1) := by
  let P := fun r => (digitSum 2 r + digitSum 2 (q-1-r))%2 ≠ k%2
  have c : ((forbidden q k).card : ℤ) = ∑ r ∈ range q, if P r then (1 : ℤ) else 0 := by
    rw [← sum_filter]; simp [forbidden, P]
  have z : (q : ℤ) = ∑ _r ∈ range q, (1 : ℤ) := by simp
  unfold D
  rw [Nat.sub_add_cancel hq, c, mul_sum, z, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold P T
  split_ifs <;> omega

theorem forbidden_bound (q k : ℕ) (hq : 3 ≤ q) (ho : q % 2 = 1) (hQ : 3 * q ≤ 2 ^ k) :
    q - 1 ≤ 3 * (forbidden q k).card ∨
    (4 * q ≤ 2 ^ k ∧ q - 2 ≤ 3 * (forbidden q k).card) := by
  have c := countF q k (by omega)
  have b := sharp (q/2) (by omega)
  rw [show 2*(q/2) = q-1 by omega] at b
  obtain ⟨l,u,eq⟩ := b
  split at c
  · clear eq; omega
  rename_i hk
  by_cases e : 3*D (q-1) = -(((q-1 : ℕ) : ℤ)+5)
  · right; refine ⟨?_, by omega⟩
    let s := k/2
    have p : 2^k = 2*4^s := by
      rw [show k = 2*s+1 by unfold s; omega, pow_succ, pow_mul, Nat.mul_comm]; rfl
    have step : ∀ r : ℕ, 4^r < 4^s → 4^r*4 ≤ 4^s := by
      intro r hr
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge fun h =>
        (not_le.mpr hr) (Nat.pow_le_pow_right (by decide) h))
    rcases eq e with ⟨r,_,hr⟩ | ⟨r,_,hr⟩ <;> have := step r (by omega) <;> omega
  · clear eq; omega

end SobolewskiConj3
