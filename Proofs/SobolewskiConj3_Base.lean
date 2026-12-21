import Proofs.GTMAP
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace SobolewskiConj3
open GTMAP

abbrev ds := digitSum 2

theorem bit (x r : ℕ) (hr : r < 2) : ds (x * 2 + r) = ds x + r := by
  unfold ds
  rw [digitSum, dif_pos (by decide : 2 ≤ 2)]
  split
  · have : x = 0 := by omega
    have : r = 0 := by omega
    subst x r; rw [digitSum]; simp
  · rw [show (x * 2 + r) % 2 = r by omega, show (x * 2 + r) / 2 = x by omega, add_comm]

theorem blk {n y : ℕ} (x : ℕ) (hy : y < 2 ^ n) :
    ds (x * 2 ^ n + y) = ds x + ds y := by
  induction n generalizing y with
  | zero =>
    have : y = 0 := by simpa using hy
    have hz : ds 0 = 0 := by unfold ds; rw [digitSum]; simp
    simp [this, hz]
  | succ n ih =>
    rw [pow_succ] at hy ⊢
    rw [show x * (2 ^ n * 2) + y = (x * 2 ^ n + y / 2) * 2 + y % 2 by
          rw [add_mul, mul_assoc]; omega, bit _ _ (by omega), ih (by omega), add_assoc]
    exact congrArg (ds x + ·) ((bit (y / 2) (y % 2) (by omega)).symm.trans (congrArg ds (by omega)))

theorem complement {x y n : ℕ} (he : x + y + 1 = 2 ^ n) : ds x + ds y = n := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero] at he
    have hz : ds 0 = 0 := by unfold ds; rw [digitSum]; simp
    simp [show x = 0 by omega, show y = 0 by omega, hz]
  | succ n ih =>
    rw [pow_succ] at he
    have i := ih (x := x / 2) (y := y / 2) (by omega)
    have b (u : ℕ) : ds u = ds (u / 2) + u % 2 := by
      simpa only [Nat.div_add_mod'] using bit (u / 2) (u % 2) (by omega)
    rw [b x, b y]; omega

theorem oddPair {x : ℕ} (h : ds x % 2 = ds (x+1) % 2) : x % 2 = 1 := by
  by_contra hn
  have e := bit (x/2) 0 (by decide)
  have f := bit (x/2) 1 (by decide)
  rw [show x/2*2+0 = x by omega] at e
  rw [show x/2*2+1 = x+1 by omega] at f
  omega

theorem hit (c d k r : ℕ) (ho : d % 2 = 1) (hr : r < 2^k) :
    ∃ j < 2^k, ∃ y, c + j*d = y*2^k + r := by
  induction k generalizing r with
  | zero => rw [pow_zero] at hr; exact ⟨0, by decide, c, by simp [show r = 0 by omega]⟩
  | succ k ih =>
    rw [pow_succ] at hr ⊢
    have hp : 0 < 2^k := Nat.two_pow_pos _
    obtain ⟨j,hj,y,hy⟩ := ih (r % 2^k) (Nat.mod_lt _ hp)
    have eq := Nat.div_add_mod' r (2^k)
    have hl : r / 2^k < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    suffices ∃ b ≤ 1, ∃ t, y + b*d = t*2 + r / 2^k by
      obtain ⟨b,hb,t,ht⟩ := this
      refine ⟨j+b*2^k, ?_, t, ?_⟩
      · have := Nat.mul_le_mul_right (2^k) hb; omega
      rw [add_mul, ← add_assoc, hy]
      have e := congrArg (· * 2^k) ht
      simp only [add_mul] at e
      rw [mul_right_comm b, show t*(2^k*2) = t*2*2^k by ring]; omega
    have hn : 0 ≤ r / 2^k := Nat.zero_le _
    by_cases h : y % 2 = r / 2^k
    · exact ⟨0,by decide,y/2,by simp; omega⟩
    · exact ⟨1,by decide,(y+d)/2,by rw [one_mul]; omega⟩

def Flat (c d L : ℕ) := ∀ j < L, ds (c+j*d) % 2 = ds c % 2

theorem high {c d L k : ℕ} (h : Flat c d L) {j y r : ℕ} (hj : j < L)
    (e : c+j*d = y*2^k+r) (hr : r < 2^k) : (ds y + ds r) % 2 = ds c % 2 := by
  rw [← blk y hr, ← e]; exact h j hj

theorem triple {c d L k j y r s t : ℕ} (h : Flat c d L) (hj : j+2 < L)
    (e : c+j*d = y*2^k+r) (hr : r < 2^k) (hs : s < 2^k) (ht : t < 2^k)
    (es : r+d = 2^k+s) (et : s+d = 2^k+t)
    (p : ds r % 2 = ds s % 2) (q : ds s % 2 = ds t % 2) : False := by
  have a := high h (by omega : j < L) e hr
  have b := high h (by omega : j+1 < L) (y := y+1) (r := s) (k := k)
    (by simp only [add_mul, one_mul]; omega) hs
  have f := high h hj (y := y+2) (r := t) (k := k) (by rw [add_mul, add_mul y]; omega) ht
  have h₁ := oddPair (x := y) (Nat.ModEq.add_right_cancel p (a.trans b.symm))
  have h₂ := oddPair (x := y+1) (Nat.ModEq.add_right_cancel q (b.trans f.symm))
  omega

end SobolewskiConj3
