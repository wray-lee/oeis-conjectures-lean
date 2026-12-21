import Proofs.SobolewskiConj3_Base

/-! Packing the forced residues into the unused tail of the progression. -/
namespace SobolewskiConj3
open Finset

private theorem gap {c d Q q i j x y r s t : ℕ} (hd : d+q=Q) (ht : t*q ≤ Q)
    (hi : c+i*d=x*Q+r) (hj : c+j*d=y*Q+s) (hr : r<q) (hs : s<q)
    (h : i < j) : i+t ≤ j := by
  by_contra hn
  let b := j-i
  have hb : 1 ≤ b := by unfold b; omega
  have he : j = i+b := by unfold b; omega
  rw [he, add_mul, ← add_assoc, hi] at hj
  have e := congrArg (b * ·) hd
  rw [mul_add] at e
  have lo := Nat.mul_le_mul_right q hb
  have up := Nat.mul_le_mul_right q (show b+1 ≤ t by omega)
  rw [add_mul, one_mul] at up
  rcases le_or_gt (x+b) y with u|u
  · have v := Nat.mul_le_mul_right Q u; rw [add_mul] at v; omega
  · have v := Nat.mul_le_mul_right Q (show y+1 ≤ x+b by omega)
    rw [add_mul, add_mul, one_mul] at v; omega

theorem pack {c d k q L t : ℕ} (h : Flat c d L) (hd : d+q=2^k) (ho : d%2=1)
    (hl : d+5 ≤ L) (hQ : 3*q ≤ 2^k) (ht : t*q ≤ 2^k) (hp : 0 < t) (F : Finset ℕ)
    (hf : ∀ r ∈ F, r<q ∧ (ds r + ds (q-1-r))%2 ≠ k%2) :
    F.card ≤ (q-4+t-1)/t ∧ (q=5 → 0 < F.card → False) := by
  have aux : ∀ r ∈ F, ∃ j < 2^k, ∃ y, c+j*d=y*2^k+r ∧ d+4 ≤ j := by
    intro r hr
    obtain ⟨u,v⟩ := hf r hr
    obtain ⟨j,hj,y,e⟩ := hit c d k r ho (by omega)
    refine ⟨j,hj,y,e,?_⟩
    by_contra hn
    have a := high h (by omega : j<L) e (by omega)
    have b := high h (by omega : j+1<L) (y := y) (r := r+d) (k := k)
      (by rw [add_mul, one_mul]; omega) (by omega)
    have w : ds r % 2 = ds (r+d) % 2 := Nat.ModEq.add_left_cancel' (ds y) (a.trans b.symm)
    have z := complement (x := r+d) (y := q-1-r) (n := k) (by omega)
    apply v
    rw [Nat.add_mod, w, ← Nat.add_mod, z]
  choose! j hj y hy using aux
  constructor
  · apply le_trans _ (card_range ((q-4+t-1)/t)).le
    apply card_le_card_of_injOn (fun r => (j r-(d+4))/t)
    · intro r hr
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hp]
      have w := Nat.div_add_mod' (q-4+t-1) t
      have z := Nat.mod_lt (q-4+t-1) hp
      have := hj r hr; have := (hy r hr).2; omega
    · intro r hr s hs eq
      change (j r-(d+4))/t = (j s-(d+4))/t at eq
      obtain ⟨a,b⟩ := hy r hr
      obtain ⟨u,v⟩ := hy s hs
      have m := (hf r hr).1
      have n := (hf s hs).1
      have e := Nat.div_add_mod' (j r-(d+4)) t
      rw [eq] at e
      have f := Nat.div_add_mod' (j s-(d+4)) t
      have g := Nat.mod_lt (j r-(d+4)) hp
      have l := Nat.mod_lt (j s-(d+4)) hp
      rcases lt_trichotomy (j r) (j s) with w|w|w
      · have := gap hd ht a u m n w; omega
      · rw [w] at a
        have z := congrArg (· % 2^k) (a.symm.trans u)
        rw [add_comm, Nat.add_mul_mod_self_right, add_comm (y s * _), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (show r < 2^k by omega), Nat.mod_eq_of_lt (show s < 2^k by omega)] at z
        exact z
      · have := gap hd ht u a n m w; omega
  · intro hq hpos
    obtain ⟨r,hr⟩ := card_pos.mp hpos
    obtain ⟨a,b⟩ := hy r hr
    have jr := hj r hr
    have m := (hf r hr).1
    obtain ⟨i,hi,x,e⟩ := hit c d k 10 ho (by omega)
    have lt : i+2<L := by
      by_contra hn
      have ne : ∀ z R, c+j r*d=z*2^k+R → R < 2^k → r=R := by
        intro z R u v
        have w := congrArg (· % 2^k) (a.symm.trans u)
        rw [add_comm, Nat.add_mul_mod_self_right, add_comm (z * _), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (show r < 2^k by omega), Nat.mod_eq_of_lt v] at w
        exact w
      rcases (show j r=i ∨ j r=i+1 by omega) with w|w
      · have := ne x 10 (by rw [w]; exact e) (by omega); omega
      · have := ne (x+1) 5 (by rw [w, add_mul, add_mul x, one_mul, one_mul]; omega) (by omega); omega
    apply triple h lt e (by omega) (s := 5) (t := 0) (by omega) (by omega) (by omega) (by omega)
    all_goals simp [ds, GTMAP.digitSum]

end SobolewskiConj3
