import Proofs.AdMain

/-!
# Heights in affine types B, C, D: sign changes and lower bounds

`Fs n u v x y k` says that `v` arises from `u` by exchanging the values at `x` and `y`, where `y` is the
mirror image of `x` at the fixed point `(n + 1) * k`.
-/

namespace Bargain
open Finset

variable {n : ℕ} {u v w t : Equiv.Perm ℤ} {q : ℤ}

/-- `v` arises from `u` by exchanging the values at `x` and at its mirror image `y`. -/
structure Fs (n : ℕ) (u v : Equiv.Perm ℤ) (x y k : ℤ) : Prop where
  hu : InC n u
  hv : InC n v
  hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x
  hk : x + y = (2 * n + 2) * k
  ex : v x = u y
  eo : ∀ i, ¬ Cl n i x → v i = u i

theorem mir (h : InC n w) {x y k : ℤ} (hk : x + y = (2 * n + 2) * k) :
    w y = (2 * n + 2) * k - w x := by
  rw [show y = -x + (2 * n + 2) * k by linarith, h.shiftk, h.odd]; ring

theorem rg_mir {x y k : ℤ} (hk : x + y = (2 * n + 2) * k) : rg n q y = 2 * k - rg n q x := by
  rw [show y = -x + (2 * n + 2) * k by linarith, rg_shift, rg_neg]; ring

theorem Fs.symm {x y k : ℤ} (h : Fs n u v x y k) : Fs n v u x y k where
  hu := h.hv
  hv := h.hu
  hx := h.hx
  hk := h.hk
  ex := by rw [mir h.hv h.hk, h.ex, mir h.hu h.hk]; ring
  eo := fun i a => (h.eo i a).symm

theorem Fs.dx {x y k : ℤ} (h : Fs n u v x y k) :
    dc n v q x = ((2 * k - rg n q (u x) - rg n q x).natAbs : ℤ) := by
  unfold dc
  rw [h.ex, rg_mir (x := u x) (y := u y) (k := k) (by rw [mir h.hu h.hk]; ring)]

theorem Fs.dv {x y k : ℤ} (h : Fs n u v x y k) {r : ℤ} (h1 : ¬ Cl n r x) :
    dc n v q r = dc n u q r := by unfold dc; rw [h.eo r h1]

theorem Fs.fv {x y k : ℤ} (h : Fs n u v x y k) :
    fc n v q = fc n u q - dc n u q x + dc n v q x := by
  obtain ⟨a, ha, hax⟩ := rep_cl h.hx
  have := sum_one (F := dc n v q) (G := dc n u q) ha fun i hi hne =>
    h.dv fun c => hne (cl_unique hi ha (c.trans hax.symm))
  unfold fc
  rw [this, dc_cf h.hu _ _ hax, dc_cf h.hv _ _ hax]; ring

theorem Fs.same {x y k : ℤ} (h : Fs n u v x y k) (e : rg n q x = k) : dc n v q = dc n u q := by
  funext i
  by_cases c : Cl n i x
  · rw [dc_cf h.hv i x c, dc_cf h.hu i x c, h.dx, dcE]; omega
  · exact h.dv c

theorem fc_dc (h : dc n v q = dc n u q) : fc n v q = fc n u q := by unfold fc; rw [h]

theorem bc_dc (h : dc n v q = dc n u q) : bc n v q = bc n u q := by
  unfold bc Pre; rw [fc_dc h, h]

theorem phic_dc (h : dc n v q = dc n u q) : phic n v q = phic n u q := by
  unfold phic; rw [fc_dc h, bc_dc h, h]

theorem bc_le_one : bc n w q ≤ 1 := by unfold bc; split_ifs <;> omega

/-- Lower bound for sign changes, if no end is short. -/
theorem low_flip {x y k : ℤ} (h : Fs n u v x y k) :
    phic n u q ≤ phic n v q + ((rg n q y - rg n q x).natAbs : ℤ) := by
  have a1 := rg_mir (q := q) h.hk
  by_cases e : rg n q x = k
  · rw [phic_dc (h.same e)]; omega
  have a2 := h.fv (q := q)
  have a3 := h.dx (q := q)
  have a4 := dcE (n := n) (w := u) (q := q) x
  have b1 := le_phic1 (q := q) h.hv
  have b2 := le_phic2 (q := q) h.hv
  have b3 := bc_nonneg (n := n) (w := v) (q := q)
  have b4 := bc_le_one (n := n) (w := u) (q := q)
  refine phic_le h.hu (by omega) fun i => ?_
  by_cases c : Cl n i x
  · rw [dc_cf h.hu i x c]; have := b2 x; omega
  · rw [← h.dv c]; have := b2 i; omega

/-! ### One short end -/

open Classical in
/-- The correction term, where only the regions with a number `≡ p` modulo 2 count. -/
noncomputable def bp (n : ℕ) (p : ℤ) (w : Equiv.Perm ℤ) (q : ℤ) : ℤ :=
  if Pre n w q p ∧ ¬ (4 : ℤ) ∣ fc n w q then 1 else 0

/-- Twice the contribution of a cut if the fixed points in the regions `≡ p + 1` are short. -/
noncomputable def ps (n : ℕ) (p : ℤ) (w : Equiv.Perm ℤ) (q : ℤ) : ℤ := fc n w q + 2 * bp n p w q

variable {p : ℤ}

theorem bp_cases : (bp n p w q = 1 ∧ Pre n w q p ∧ ¬ (4 : ℤ) ∣ fc n w q) ∨
    (bp n p w q = 0 ∧ ¬ (Pre n w q p ∧ ¬ (4 : ℤ) ∣ fc n w q)) := by
  unfold bp; split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h⟩

theorem bp_one (h : Pre n w q p) (h' : ¬ (4 : ℤ) ∣ fc n w q) : bp n p w q = 1 := by
  unfold bp; rw [if_pos ⟨h, h'⟩]

theorem ps_dc (h : dc n v q = dc n u q) : ps n p v q = ps n p u q := by
  unfold ps bp Pre; rw [fc_dc h, h]

theorem ps_congr {q' : ℤ} (h : ∀ z, rg n q z = rg n q' z) : ps n p w q = ps n p w q' := by
  have h' : rg n q = rg n q' := funext h
  unfold ps bp Pre fc dc; rw [h']

theorem ps_low {x y : ℤ} (h : Sw n u v x y) :
    ps n p u q ≤ ps n p v q + 2 * ((rg n q y - rg n q x).natAbs : ℤ) := by
  have a2 := h.fv (q := q)
  have a3 : fc n u q = dc n u q x + dc n u q y + rs n u q x y := by unfold rs; ring
  have a4 := h.dx (q := q)
  have a5 := h.dy (q := q)
  have a6 := dcE (n := n) (w := u) (q := q) y
  have a7 := dcE (n := n) (w := u) (q := q) x
  have e1 := fc_even (q := q) h.hu
  have e2 := fc_even (q := q) h.hv
  have c0 : 0 ≤ bp n p v q := by unfold bp; split_ifs <;> omega
  unfold ps
  rcases bp_cases (n := n) (w := u) (q := q) (p := p) with ⟨c1, hp, c3⟩ | ⟨c1, _⟩
  swap
  · omega
  by_cases he : fc n u q = fc n v q + 2 * ((rg n q y - rg n q x).natAbs : ℤ)
  swap
  · omega
  have : bp n p v q = 1 := by
    have pz : ∀ z, (2 : ℤ) ∣ rg n q z - p → dc n u q z = 0 := hp
    by_cases hx : (2 : ℤ) ∣ rg n q x - p
    · have b1 := pz x hx
      have e0 : rg n q y = rg n q x := by omega
      have b2 := pz y (by rw [e0]; exact hx)
      refine bp_one (fun i hi => ?_) (by rw [show fc n v q = fc n u q by omega]; exact c3)
      by_cases c1 : Cl n i x
      · rw [dc_cf h.hv i x c1]; omega
      by_cases c2 : Cl n i y
      · rw [dc_cf h.hv i y c2]; omega
      rw [h.dv c1 c2]; exact hp i hi
    by_cases hy : (2 : ℤ) ∣ rg n q y - p
    · have := pz y hy; omega
    refine bp_one (fun i hi => ?_) (by omega)
    have i1 : ¬ Cl n i x := fun c => by have := par_cf (q := q) c; omega
    have i2 : ¬ Cl n i y := fun c => by have := par_cf (q := q) c; omega
    rw [h.dv i1 i2]; exact hp i hi
  omega

/-- Sign change at a short fixed point. -/
theorem ps_flip {x y k : ℤ} (h : Fs n u v x y k) (hk : (2 : ℤ) ∣ k - p - 1) :
    ps n p u q ≤ ps n p v q + ((rg n q y - rg n q x).natAbs : ℤ) := by
  have a1 := rg_mir (q := q) h.hk
  by_cases e : rg n q x = k
  · rw [ps_dc (h.same e)]; omega
  have a2 := h.fv (q := q)
  have a3 := h.dx (q := q)
  have a4 := dcE (n := n) (w := u) (q := q) x
  have e1 := fc_even (q := q) h.hu
  have e2 := fc_even (q := q) h.hv
  have c0 : 0 ≤ bp n p v q := by unfold bp; split_ifs <;> omega
  unfold ps
  rcases bp_cases (n := n) (w := u) (q := q) (p := p) with ⟨c1, hp, c3⟩ | ⟨c1, _⟩
  swap
  · omega
  by_cases hx : (2 : ℤ) ∣ rg n q x - p
  · have := hp x hx; omega
  by_cases he : fc n u q = fc n v q + ((rg n q y - rg n q x).natAbs : ℤ)
  swap
  · omega
  have : bp n p v q = 1 := by
    refine bp_one (fun i hi => ?_) (by omega)
    rw [h.dv fun c => by have := par_cf (q := q) c; omega]; exact hp i hi
  omega

/-- Sign change at a fixed point that is not short. -/
theorem ps_long {x y k : ℤ} (h : Fs n u v x y k) :
    ps n p u q ≤ ps n p v q + 2 * ((rg n q y - rg n q x).natAbs : ℤ) := by
  have a1 := rg_mir (q := q) h.hk
  by_cases e : rg n q x = k
  · rw [ps_dc (h.same e)]; omega
  have a2 := h.fv (q := q)
  have a3 := h.dx (q := q)
  have a4 := dcE (n := n) (w := u) (q := q) x
  have c0 : 0 ≤ bp n p v q := by unfold bp; split_ifs <;> omega
  have c1 : bp n p u q ≤ 1 := by unfold bp; split_ifs <;> omega
  unfold ps; omega

end Bargain
