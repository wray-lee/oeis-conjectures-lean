import Proofs.AdCut

/-!
# Affine type D: how one transposition changes the contribution of a cut
-/

namespace Bargain
open Finset

variable {n : ℕ} {u v w : Equiv.Perm ℤ} {q : ℤ}

/-- Representatives of a class in given regions. -/
theorem lift (h : InC n w) (r m : ℤ) (hm : (2 : ℤ) ∣ m - rg n q r) :
    (∃ s, Cl n s r ∧ rg n q s = m ∧ rg n q (w s) = m + dc n w q r) ∧
    ∃ t, Cl n t r ∧ rg n q t = m ∧ rg n q (w t) = m - dc n w q r := by
  obtain ⟨k, hk⟩ := hm
  have a1 := rg_shift (n := n) q r k
  have a2 := rg_shift (n := n) q (w r) k
  have a3 := rg_shift (n := n) q (-r) (k + rg n q r)
  have a4 := rg_shift (n := n) q (-w r) (k + rg n q r)
  rw [← h.shiftk] at a2
  rw [rg_neg] at a3 a4
  rw [← h.odd, ← h.shiftk] at a4
  have c1 := cl_shift (n := n) r k
  have c2 := (cl_shift (n := n) (-r) (k + rg n q r)).trans (cl_neg r)
  have e := dcE (n := n) (w := w) (q := q) r
  rcases le_total (rg n q r) (rg n q (w r)) with hl | hl
  · exact ⟨⟨_, c1, by omega, by omega⟩, ⟨_, c2, by omega, by omega⟩⟩
  · exact ⟨⟨_, c2, by omega, by omega⟩, ⟨_, c1, by omega, by omega⟩⟩

theorem bc_nonneg : 0 ≤ bc n w q := by unfold bc; split_ifs <;> omega

/-- A cut that is not between `x` and `y`. -/
theorem cut0 {x y : ℤ} (h : Sw n w v x y) (e : rg n q x = rg n q y) :
    phic n v q + (rg n q y - rg n q x) ≤ phic n w q := by
  have := low_cut (q := q) h.symm
  omega

/-- The main case: a cut between `x` and `y`, where the values move in the right direction. -/
theorem cutK {x y : ℤ} (h : Sw n w v x y) (xy : x < y) (h1 : y ≤ w x) (h2 : w y ≤ x)
    (G1 : ∀ s, ¬ Cl n s x → ¬ Cl n s y → s < y → w s ≤ w x)
    (G2 : ∀ s t, ¬ Cl n s x → ¬ Cl n s y → Cl n s t → s < w y → x < w s → x < t →
      w t < w y → False)
    (G3 : ∀ r, ¬ Cl n r x → ¬ Cl n r y → rg n q x < rg n q y →
      rg n q x - rg n q (w y) + (rg n q (w x) - rg n q y) + 2 ≤ dc n w q r → dc n w q r ≤ 2) :
    phic n v q + (rg n q y - rg n q x) ≤ phic n w q := by
  have m1 := rg_mono (n := n) q xy.le
  have m2 := rg_mono (n := n) q h1
  have m3 := rg_mono (n := n) q h2
  rcases m1.eq_or_lt with e0 | e0
  · exact cut0 h e0
  have a2 := h.fv (q := q)
  have a3 : fc n w q = dc n w q x + dc n w q y + rs n w q x y := by unfold rs; ring
  have a4 := h.dx (q := q)
  have a5 := h.dy (q := q)
  have a6 := dcE (n := n) (w := w) (q := q) y
  have a7 := dcE (n := n) (w := w) (q := q) x
  have b1 := le_phic1 (q := q) h.hu
  have b2 := le_phic2 (q := q) h.hu
  have b3 := bc_nonneg (n := n) (w := w) (q := q)
  have e1 := fc_even (q := q) h.hu
  have e2 := fc_even (q := q) h.hv
  -- a lift of a third class that ends above `w x` starts above `y`
  have up : ∀ r m, ¬ Cl n r x → ¬ Cl n r y → (2 : ℤ) ∣ m - rg n q r → m < rg n q y →
      m + dc n w q r ≤ rg n q (w x) := by
    intro r m c1 c2 hm hy
    obtain ⟨⟨s, s1, s2, s3⟩, _⟩ := lift (q := q) h.hu r m hm
    have := G1 s (fun c => c1 (s1.symm.trans c)) (fun c => c2 (s1.symm.trans c))
      (rg_lt_imp (n := n) (q := q) (z := s) (u := y) (by omega))
    have := rg_mono (n := n) q this
    omega
  -- no third class covers the region of `x` in both directions
  have ov : ∀ r, ¬ Cl n r x → ¬ Cl n r y → (2 : ℤ) ∣ rg n q x - 1 - rg n q r →
      2 ≤ dc n w q r → rg n q (w y) = rg n q x → False := by
    intro r c1 c2 hm hd he
    obtain ⟨⟨s, s1, s2, s3⟩, _⟩ := lift (q := q) h.hu r (rg n q x - 1) hm
    obtain ⟨_, t, t1, t2, t3⟩ := lift (q := q) h.hu r (rg n q x + 1) (by omega)
    exact G2 s t (fun c => c1 (s1.symm.trans c)) (fun c => c2 (s1.symm.trans c))
      (s1.trans t1.symm) (rg_lt_imp (n := n) (q := q) (z := s) (u := w y) (by omega))
      (rg_lt_imp (n := n) (q := q) (z := x) (u := w s) (by omega))
      (rg_lt_imp (n := n) (q := q) (z := x) (u := t) (by omega))
      (rg_lt_imp (n := n) (q := q) (z := w t) (u := w y) (by omega))
  suffices phic n v q ≤ phic n w q - (rg n q y - rg n q x) by omega
  refine phic_le h.hv ?_ (h.all ?_ ?_ ?_)
  · rcases bc_cases (n := n) (w := v) (q := q) with ⟨c1, ⟨p, hp⟩, c3⟩ | c1
    swap
    · omega
    rw [c1]
    by_cases k1 : (2 : ℤ) ∣ rg n q x - p
    · have k2 := hp x k1
      by_cases hS : rs n w q x y = 0
      · have := b2 x; omega
      obtain ⟨r, r1, r2, r3⟩ := h.rs3 hS
      exfalso
      have r4 := hp.par h.hv r
      have r5 := dcE (n := n) (w := v) (q := q) r
      have r6 := h.dv (q := q) r1 r2
      have r7 : ¬ (2 : ℤ) ∣ rg n q r - p := fun hd => r3 (by rw [← r6]; exact hp r hd)
      exact ov r r1 r2 (by omega) (by omega) (by omega)
    by_cases k2 : (2 : ℤ) ∣ rg n q y - p
    · have k3 := hp y k2
      by_cases hS : rs n w q x y = 0
      · have := b2 y; omega
      obtain ⟨r, r1, r2, r3⟩ := h.rs3 hS
      exfalso
      have r4 := hp.par h.hv r
      have r5 := dcE (n := n) (w := v) (q := q) r
      have r6 := h.dv (q := q) r1 r2
      have r7 : ¬ (2 : ℤ) ∣ rg n q r - p := fun hd => r3 (by rw [← r6]; exact hp r hd)
      have := up r (rg n q y - 1) r1 r2 (by omega) (by omega)
      omega
    have : bc n w q = 1 := by
      refine bc_one (p := p) (fun i hi => ?_) (by omega)
      have i1 : ¬ Cl n i x := fun c => by have := par_cf (q := q) c; omega
      have i2 : ¬ Cl n i y := fun c => by have := par_cf (q := q) c; omega
      rw [← h.dv i1 i2]; exact hp i hi
    omega
  · have := b2 y; omega
  · have := b2 x; omega
  · intro r r1 r2
    have r3 := h.rs1 (q := q) r1 r2
    by_contra hne
    have r4 : dc n w q r ≤ rg n q (w x) - rg n q y + 2 := by
      by_cases k : (2 : ℤ) ∣ rg n q y - 1 - rg n q r
      · have := up r _ r1 r2 k (by omega); omega
      · have := up r (rg n q y - 2) r1 r2 (by omega) (by omega); omega
    have r5 : dc n w q r < 3 := by
      by_contra hd
      have := G3 r r1 r2 e0 (by omega)
      omega
    have k : ¬ (2 : ℤ) ∣ rg n q y - 1 - rg n q r := fun k => by
      have := up r _ r1 r2 k (by omega); omega
    by_cases k2 : (2 : ℤ) ∣ rg n q y - rg n q x
    · have : bc n w q = 1 := by
        refine bc_one (p := rg n q x + 1) (fun i hi => ?_) (by omega)
        have i1 : ¬ Cl n i x := fun c => by have := par_cf (q := q) c; omega
        have i2 : ¬ Cl n i y := fun c => by have := par_cf (q := q) c; omega
        have i3 : ¬ Cl n r i := fun c => by have := par_cf (q := q) c; omega
        have := h.rs2 (q := q) r1 r2 i1 i2 i3
        have := dc_nonneg (n := n) (w := w) (q := q) i
        omega
      omega
    · exact ov r r1 r2 (by omega) (by omega) (by omega)

/-- A class with more than half of the crossings makes a step over one image of the cut. -/
theorem cutE {x y : ℤ} (h : Sw n w v x y) (e : rg n q y = rg n q x + 1) (h2 : w y ≤ x)
    (hs : fc n w q < 2 * dc n w q y) : phic n v q + (rg n q y - rg n q x) ≤ phic n w q := by
  have m3 := rg_mono (n := n) q h2
  have a2 := h.fv (q := q)
  have a3 : fc n w q = dc n w q x + dc n w q y + rs n w q x y := by unfold rs; ring
  have a4 := h.dx (q := q)
  have a5 := h.dy (q := q)
  have a6 := dcE (n := n) (w := w) (q := q) y
  have a7 := dcE (n := n) (w := w) (q := q) x
  have a8 := h.rs0 (q := q)
  have b2 := le_phic2 (q := q) h.hu y
  have e1 := fc_even (q := q) h.hu
  have e2 := fc_even (q := q) h.hv
  suffices phic n v q ≤ dc n w q y - 1 by omega
  refine phic_le h.hv ?_ (h.all (by omega) (by omega) fun r r1 r2 => ?_)
  · rcases bc_cases (n := n) (w := v) (q := q) with ⟨c1, ⟨p, hp⟩, c3⟩ | c1
    swap
    · omega
    rw [c1]
    by_cases k1 : (2 : ℤ) ∣ rg n q x - p
    · have k2 := hp x k1; omega
    · have k2 := hp y (by omega); omega
  · have := h.rs1 (q := q) r1 r2; omega

/-- The same over a fixed point, where the numbers of crossings are divisible by 4. -/
theorem cutC {x y : ℤ} (h : Sw n w v x y) (e : rg n q y = rg n q x + 2) (h2 : w y ≤ x)
    (hs : fc n w q < 2 * dc n w q y) (h4 : (4 : ℤ) ∣ fc n w q) (h4' : (4 : ℤ) ∣ fc n v q)
    (hd : (2 : ℤ) ∣ dc n w q y) : phic n v q + (rg n q y - rg n q x) ≤ phic n w q := by
  have m3 := rg_mono (n := n) q h2
  have a2 := h.fv (q := q)
  have a3 : fc n w q = dc n w q x + dc n w q y + rs n w q x y := by unfold rs; ring
  have a4 := h.dx (q := q)
  have a5 := h.dy (q := q)
  have a6 := dcE (n := n) (w := w) (q := q) y
  have a7 := dcE (n := n) (w := w) (q := q) x
  have a8 := h.rs0 (q := q)
  have b2 := le_phic2 (q := q) h.hu y
  suffices phic n v q ≤ dc n w q y - 2 by omega
  refine phic_le h.hv ?_ (h.all (by omega) (by omega) fun r r1 r2 => ?_)
  · rcases bc_cases (n := n) (w := v) (q := q) with ⟨_, _, c3⟩ | c1
    · exact absurd h4' c3
    · omega
  · have := h.rs1 (q := q) r1 r2; omega

end Bargain
