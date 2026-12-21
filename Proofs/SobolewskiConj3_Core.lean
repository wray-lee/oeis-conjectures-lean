import Proofs.SobolewskiConj3_Pack

/-! Reduction to the two residue bounds for odd differences. -/
namespace SobolewskiConj3
open GTMAP

private theorem plusOne {c d k L : ℕ} (h : Flat c d L) (hd : d=2^k+1)
    (ho : d%2=1) (hp : 4 ≤ 2^k) (hl : d+5 ≤ L) : False := by
  obtain ⟨j,hj,y,e⟩ := hit c d k (2^k-3) ho (by omega)
  have a := high h (by omega : j<L) e (by omega)
  have b := high h (by omega : j+1<L) (k := k) (y := y+1) (r := 2^k-2)
    (by simp only [add_mul, one_mul]; omega) (by omega)
  have f := high h (by omega : j+4<L) (k := k) (y := y+5) (r := 1)
    (by rw [add_mul,add_mul y]; omega) (by omega)
  have g := high h (by omega : j+5<L) (k := k) (y := y+6) (r := 2)
    (by rw [add_mul,add_mul y]; omega) (by omega)
  have p : ds 1 = ds 2 := by simp [ds,digitSum]
  have u := complement (n := k) (x := 2^k-3) (y := 2) (by omega)
  have v := complement (n := k) (x := 2^k-2) (y := 1) (by omega)
  rw [show ds (2^k-3) = ds (2^k-2) by omega] at a
  rw [p] at f
  have h₁ := oddPair (x := y) (Nat.ModEq.add_right_cancel' _ (a.trans b.symm))
  have h₂ := oddPair (x := y+5) (Nat.ModEq.add_right_cancel' _ (f.trans g.symm))
  omega

def WitnessLaw := ∀ a : ℕ, 3 ≤ a → a%2=1 → a ≠ 11 →
  ∃ r < a, ds r % 2 = ds (r+a) % 2 ∧ ds (r+a) % 2 = ds (r+2*a) % 2

def CountLaw := ∀ q k : ℕ, 3 ≤ q → q%2=1 → 3*q ≤ 2^k →
  ∃ F : Finset ℕ, (∀ r ∈ F, r<q ∧ (ds r + ds (q-1-r))%2 ≠ k%2) ∧
    (q-1 ≤ 3*F.card ∨ (4*q ≤ 2^k ∧ q-2 ≤ 3*F.card))

private theorem plus (wit : WitnessLaw) {c d k L a : ℕ} (h : Flat c d L) (hd : d=2^k+a)
    (ho : d%2=1) (ha : a%2=1) (hp : 4 ≤ 2^k) (hu : 3*a < 2^k) (hl : d+5 ≤ L) : False := by
  by_cases he : a=1
  · exact plusOne h (by omega : d=2^k+1) ho hp hl
  suffices ∃ r, r+2*a < 2^k ∧ ds r % 2 = ds (r+a) % 2 ∧ ds (r+a) % 2 = ds (r+2*a) % 2 by
    obtain ⟨r,hr,u,v⟩ := this
    obtain ⟨j,hj,y,e⟩ := hit c d k r ho (by omega)
    exact triple h (by omega) e (by omega) (s := r+a) (t := r+2*a)
      (by omega) hr (by omega) (by omega) u v
  by_cases h11 : a=11
  · subst a
    have hk : 6 ≤ k := by
      by_contra hn
      have := Nat.pow_le_pow_right (by decide : 0<2) (show k ≤ 5 by omega)
      omega
    have := Nat.pow_le_pow_right (by decide : 0<2) hk
    exact ⟨12,by omega,by simp [ds,digitSum],by simp [ds,digitSum]⟩
  obtain ⟨r,hr,u,v⟩ := wit a (by omega) ha h11
  exact ⟨r,by omega,u,v⟩

private theorem minus (cnt : CountLaw) {c d k L q : ℕ} (h : Flat c d L) (hd : d+q=2^k)
    (ho : d%2=1) (hq : q%2=1) (hp : 3 ≤ q) (hu : 3*q ≤ 2^k) (hl : d+5 ≤ L) : False := by
  obtain ⟨F,hf,b⟩ := cnt q k hp hq hu
  obtain ⟨x,y⟩ := pack h hd ho hl hu hu (by decide) F hf
  rcases b with b|⟨w,b⟩
  · omega
  have z := (pack h hd ho hl hu w (by decide) F hf).1
  exact y (by omega) (by omega)

private theorem bounds (d : ℕ) (hd : 1 ≤ d) : ∃ k : ℕ, 2^k ≤ d ∧ d < 2^(k+1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d=0
    · exact ⟨0,by omega,by omega⟩
    obtain ⟨k,hk,u⟩ := ih (by omega)
    by_cases w : d+1 < 2^(k+1)
    · exact ⟨k,by omega,w⟩
    exact ⟨k+1,by omega,by rw [pow_succ 2 (k+1)]; omega⟩

private theorem evenPow {k : ℕ} (h : 1 ≤ k) : 2^k%2=0 := by
  cases k with
  | zero => omega
  | succ k => rw [pow_succ]; omega

def Result (d L : ℕ) := L ≤ d+4 ∨ (L ≤ d+5 ∧ ∃ m : ℕ, 1 ≤ m ∧ d = 2^(2*m)-1)

private theorem oddCase (cnt : CountLaw) (wit : WitnessLaw) {c d L : ℕ}
    (ho : d%2=1) (h : Flat c d L) : Result d L := by
  by_cases hl : L ≤ d+4
  · exact Or.inl hl
  by_cases e : d=1
  · subst d
    have a := h 1 (by omega)
    have b := h 2 (by omega)
    simp only [mul_one] at a b
    have u := oddPair a.symm
    have v := oddPair (x := c+1) (a.trans b.symm)
    omega
  obtain ⟨k,hk,u⟩ := bounds d (by omega)
  by_cases he : d=2^(k+1)-1
  · have hw := gtmFixed_isFixedPoint 2 0 (by decide)
    have hm : MonoAP (gtmFixed 2 0) c (2^(k+1)-1) L := by
      rw [← he]; simpa [MonoAP,gtmFixed,Flat,ds] using h
    have b := (gtm_ap_exact 2 (k+1) 0 (by decide) (by omega) _ hw).2 c L hm
    unfold maxAPLen at b
    split at b
    · rename_i z; obtain ⟨m,hm⟩ := z
      exact Or.inr ⟨by omega,m,by omega,by rw [← hm]; exact he⟩
    · omega
  have h2 : 2 ≤ k := by
    by_contra hn
    have := Nat.pow_le_pow_right (by decide : 0<2) (show k+1 ≤ 2 by omega)
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0<2) h2
  have v := evenPow (k := k) (by omega)
  rw [pow_succ] at u he
  exfalso
  by_cases w : 3*(2^k*2-d) ≤ 2^k*2
  · apply minus cnt h (k := k+1) (q := 2^k*2-d) _ ho (by omega) (by omega) _ (by omega)
    all_goals rw [pow_succ]; omega
  · exact plus wit h (k := k) (a := d-2^k) (by omega) ho (by omega) hp (by omega) (by omega)

theorem core (cnt : CountLaw) (wit : WitnessLaw) (d : ℕ) (hd : 1 ≤ d) (c L : ℕ)
    (h : Flat c d L) : Result d L := by
  induction d using Nat.strong_induction_on generalizing c with
  | ind d ih =>
    by_cases ho : d%2=1
    · exact oddCase cnt wit ho h
    have f : Flat (c/2) (d/2) L := by
      intro j hj
      have w := h j hj
      have e := bit (c/2+j*(d/2)) (c%2) (by omega)
      rw [add_mul, mul_assoc j, show d/2*2=d by omega,
        show c/2*2+j*d+c%2=c+j*d by omega] at e
      have g := bit (c/2) (c%2) (by omega)
      rw [Nat.div_add_mod'] at g
      rw [e,g] at w
      exact Nat.ModEq.add_right_cancel' _ w
    have u := ih (d/2) (by omega) (by omega) _ f
    unfold Result at u
    left; omega

end SobolewskiConj3
