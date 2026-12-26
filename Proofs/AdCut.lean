import Proofs.AdBase

/-!
# Affine type D: the contribution of one cut

For a cut `q`, `dc n w q i` is the number of images of `q` between `i` and `w i`, and `phic n w q`
is the contribution of `q` to the cost of `w`.
-/

namespace Bargain
open Finset

variable {n : ℕ} {u v w : Equiv.Perm ℤ} {q : ℤ}

/-- The number of images of the cut `q` between `i` and `w i`. -/
def dc (n : ℕ) (w : Equiv.Perm ℤ) (q i : ℤ) : ℤ := ((rg n q (w i) - rg n q i).natAbs : ℤ)

/-- The total number of crossings of the cut `q`. -/
def fc (n : ℕ) (w : Equiv.Perm ℤ) (q : ℤ) : ℤ := ∑ i ∈ Icc (1 : ℤ) n, dc n w q i

/-- `w` preserves the regions with a number that is congruent to `p` modulo 2. -/
def Pre (n : ℕ) (w : Equiv.Perm ℤ) (q p : ℤ) : Prop := ∀ i, (2 : ℤ) ∣ rg n q i - p → dc n w q i = 0

open Classical in
/-- The correction term of the cut `q`. -/
noncomputable def bc (n : ℕ) (w : Equiv.Perm ℤ) (q : ℤ) : ℤ :=
  if (∃ p, Pre n w q p) ∧ ¬ (4 : ℤ) ∣ fc n w q then 1 else 0

/-- The contribution of the cut `q`. -/
noncomputable def phic (n : ℕ) (w : Equiv.Perm ℤ) (q : ℤ) : ℤ :=
  max (fc n w q / 2 + bc n w q) (((Icc (1 : ℤ) n).sup fun i => (dc n w q i).toNat : ℕ) : ℤ)

theorem dc_nonneg (i : ℤ) : 0 ≤ dc n w q i := Int.natCast_nonneg _

theorem dc_cf (h : InC n w) : CF n (dc n w q) := by
  refine CF.of (fun i m => ?_) (fun i => ?_)
  · unfold dc; rw [h.shiftk, rg_shift, rg_shift]; congr 2; ring
  · unfold dc; rw [h.odd, rg_neg, rg_neg]; omega

theorem dc_central (h : InC n w) {i : ℤ} (hi : (2 * n + 2 : ℤ) ∣ 2 * i) : dc n w q i = 0 := by
  have : w i = i := by_contra fun hc => h.nonfix hc hi
  unfold dc; rw [this]; simp

theorem bc_cases : (bc n w q = 1 ∧ (∃ p, Pre n w q p) ∧ ¬ (4 : ℤ) ∣ fc n w q) ∨ bc n w q = 0 := by
  unfold bc; split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr rfl

theorem bc_one {p : ℤ} (h : Pre n w q p) (h' : ¬ (4 : ℤ) ∣ fc n w q) : bc n w q = 1 := by
  unfold bc; rw [if_pos ⟨⟨p, h⟩, h'⟩]

/-! ### Parity -/

/-- The kind of the region of `z`; it takes two consecutive values. -/
def ta (n : ℕ) (q z : ℤ) : ℤ := sg n q z + sg n q (-z)

theorem ta_cf : CF n (ta n q) := by
  refine CF.of (fun i m => ?_) (fun i => ?_)
  · unfold ta; rw [sg_shift, sg_shift']; ring
  · unfold ta; rw [neg_neg]; ring

theorem ta_rg (z : ℤ) : (2 : ℤ) ∣ rg n q z - ta n q z := ⟨-sg n q (-z), by unfold rg ta; ring⟩

theorem ta_le' (z u : ℤ) : ta n q z ≤ ta n q u + 1 := ta_le q z u

theorem par_cf {i k : ℤ} (h : Cl n i k) : (2 : ℤ) ∣ rg n q i - rg n q k := by
  have a := ta_rg (n := n) (q := q) i
  have b := ta_rg (n := n) (q := q) k
  rw [ta_cf i k h] at a
  omega

theorem sum_ta (h : InC n w) : ∑ i ∈ Icc (1 : ℤ) n, (ta n q (w i) - ta n q i) = 0 := by
  rw [sum_sub_distrib, sum_map h ta_cf, sub_self]

theorem fc_even (h : InC n w) : (2 : ℤ) ∣ fc n w q := by
  have h1 : (2 : ℤ) ∣ ∑ i ∈ Icc (1 : ℤ) n, (dc n w q i - (ta n q (w i) - ta n q i)) := by
    refine dvd_sum fun i _ => ?_
    have a := ta_rg (n := n) (q := q) i
    have b := ta_rg (n := n) (q := q) (w i)
    unfold dc; omega
  rw [sum_sub_distrib, sum_ta h, sub_zero] at h1
  exact h1

/-- If the regions of one kind are preserved, then every class stays in its kind of regions. -/
theorem Pre.par (h : InC n w) {p : ℤ} (hp : Pre n w q p) (i : ℤ) :
    (2 : ℤ) ∣ rg n q (w i) - rg n q i := by
  by_cases hi : (2 * n + 2 : ℤ) ∣ 2 * i
  · have := dc_central (q := q) h hi; unfold dc at this; omega
  obtain ⟨r, hr, hc⟩ := rep_cl hi
  have h1 := par_cf (q := q) hc
  have h2 := par_cf (q := q) (hc.map h)
  suffices (2 : ℤ) ∣ rg n q (w r) - rg n q r by omega
  by_contra hne
  have t : ∀ k, (2 : ℤ) ∣ rg n q k - ta n q k := ta_rg
  have tl : ∀ k l, ta n q k ≤ ta n q l + 1 := ta_le'
  have key : ∀ k, 0 ≤ (ta n q (w r) - ta n q r) * (ta n q (w k) - ta n q k) := by
    intro k
    by_cases hk : (2 : ℤ) ∣ rg n q k - p
    · have a := hp k hk
      unfold dc at a
      have b := t k
      have c := t (w k)
      have d := tl k (w k)
      have e := tl (w k) k
      have : ta n q (w k) - ta n q k = 0 := by omega
      rw [this, mul_zero]
    · have hr' : ¬ (2 : ℤ) ∣ rg n q r - p := by
        intro hd; have := hp r hd; unfold dc at this; omega
      have a := t k
      have b := t r
      have c := t (w r)
      have d := tl k r
      have e := tl r k
      have f := tl r (w r)
      have g := tl (w r) r
      have i1 := tl (w k) (w r)
      have i2 := tl (w r) (w k)
      have i3 := tl (w k) k
      have i4 := tl k (w k)
      rcases (by omega : ta n q (w r) - ta n q r = 1 ∨ ta n q (w r) - ta n q r = -1) with j | j
      · rw [j]; omega
      · rw [j]; omega
  have hs : ∑ k ∈ Icc (1 : ℤ) n, (ta n q (w r) - ta n q r) * (ta n q (w k) - ta n q k) = 0 := by
    rw [← mul_sum, sum_ta h, mul_zero]
  have := (sum_eq_zero_iff_of_nonneg fun k _ => key k).1 hs r hr
  have b := t r
  have c := t (w r)
  have := mul_self_eq_zero.1 this
  omega

theorem phic_le (h : InC n w) {k : ℤ} (h1 : fc n w q + 2 * bc n w q ≤ 2 * k)
    (h2 : ∀ i, dc n w q i ≤ k) : phic n w q ≤ k := by
  have h0 : 0 ≤ k := (dc_nonneg 0).trans (h2 0)
  have h3 := fc_even (q := q) h
  refine max_le (by omega) ?_
  have : ((Icc (1 : ℤ) n).sup fun i => (dc n w q i).toNat) ≤ k.toNat :=
    Finset.sup_le fun i _ => Int.toNat_le_toNat (h2 i)
  omega

theorem le_phic1 (h : InC n w) : fc n w q + 2 * bc n w q ≤ 2 * phic n w q := by
  have h3 := fc_even (q := q) h
  have : fc n w q / 2 + bc n w q ≤ phic n w q := le_max_left _ _
  omega

theorem le_phic2 (h : InC n w) (i : ℤ) : dc n w q i ≤ phic n w q := by
  have h0 : (((Icc (1 : ℤ) n).sup fun i => (dc n w q i).toNat : ℕ) : ℤ) ≤ phic n w q :=
    le_max_right _ _
  by_cases hi : (2 * n + 2 : ℤ) ∣ 2 * i
  · rw [dc_central h hi]; omega
  obtain ⟨r, hr, hc⟩ := rep_cl hi
  rw [← dc_cf h r i hc]
  have := Finset.le_sup (f := fun i => (dc n w q i).toNat) hr
  have h1 := dc_nonneg (n := n) (w := w) (q := q) r
  omega

/-! ### Elements that differ by a transposition -/

/-- `v` arises from `u` by exchanging the values at `x` and `y`. -/
structure Sw (n : ℕ) (u v : Equiv.Perm ℤ) (x y : ℤ) : Prop where
  hu : InC n u
  hv : InC n v
  hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x
  hy : ¬ (2 * n + 2 : ℤ) ∣ 2 * y
  hc : ¬ Cl n x y
  ex : v x = u y
  ey : v y = u x
  eo : ∀ i, ¬ Cl n i x → ¬ Cl n i y → v i = u i

theorem Sw.swap {x y : ℤ} (h : Sw n u v x y) : Sw n u v y x :=
  ⟨h.hu, h.hv, h.hy, h.hx, fun c => h.hc c.symm, h.ey, h.ex, fun i a b => h.eo i b a⟩

/-- The crossings of all classes except those of `x` and `y`. -/
def rs (n : ℕ) (u : Equiv.Perm ℤ) (q x y : ℤ) : ℤ := fc n u q - dc n u q x - dc n u q y

theorem Sw.fv {x y : ℤ} (h : Sw n u v x y) :
    fc n v q = dc n v q x + dc n v q y + rs n u q x y := by
  have := sum_cf2 (dc_cf (q := q) h.hv) (dc_cf (q := q) h.hu) h.hx h.hy h.hc fun i a b => by
    unfold dc; rw [h.eo i a b]
  unfold rs fc; rw [this]; ring

theorem Sw.rs1 {x y : ℤ} (h : Sw n u v x y) {r : ℤ} (h1 : ¬ Cl n r x) (h2 : ¬ Cl n r y) :
    dc n u q r ≤ rs n u q x y := by
  by_cases hr : (2 * n + 2 : ℤ) ∣ 2 * r
  · rw [dc_central h.hu hr]
    have := cf_le2 (dc_cf (q := q) h.hu) dc_nonneg h.hx h.hy h.hc
    unfold rs fc; linarith
  · have := cf_le3 (dc_cf (q := q) h.hu) dc_nonneg h.hx h.hy hr h.hc (fun c => h1 c.symm)
      (fun c => h2 c.symm)
    unfold rs fc; linarith

theorem Sw.rs0 {x y : ℤ} (h : Sw n u v x y) : 0 ≤ rs n u q x y := by
  have := cf_le2 (dc_cf (q := q) h.hu) dc_nonneg h.hx h.hy h.hc
  unfold rs fc; linarith

theorem Sw.rs2 {x y : ℤ} (h : Sw n u v x y) {r s : ℤ} (h1 : ¬ Cl n r x) (h2 : ¬ Cl n r y)
    (h3 : ¬ Cl n s x) (h4 : ¬ Cl n s y) (h5 : ¬ Cl n r s) :
    dc n u q r + dc n u q s ≤ rs n u q x y := by
  by_cases hr : (2 * n + 2 : ℤ) ∣ 2 * r
  · rw [dc_central h.hu hr, zero_add]; exact h.rs1 h3 h4
  by_cases hs : (2 * n + 2 : ℤ) ∣ 2 * s
  · rw [dc_central h.hu hs, add_zero]; exact h.rs1 h1 h2
  have := cf_le4 (dc_cf (q := q) h.hu) dc_nonneg h.hx h.hy hr hs h.hc (fun c => h1 c.symm)
      (fun c => h3 c.symm) (fun c => h2 c.symm) (fun c => h4 c.symm) h5
  unfold rs fc; linarith

theorem Sw.rs3 {x y : ℤ} (h : Sw n u v x y) (h0 : rs n u q x y ≠ 0) :
    ∃ r, ¬ Cl n r x ∧ ¬ Cl n r y ∧ dc n u q r ≠ 0 := by
  by_contra hne
  push_neg at hne
  have := sum_cf2 (G := fun _ => 0) (dc_cf (q := q) h.hu) (fun _ _ _ => rfl) h.hx h.hy h.hc hne
  rw [sum_const_zero] at this
  apply h0
  unfold rs fc; rw [this]; ring

theorem Sw.dv {x y : ℤ} (h : Sw n u v x y) {r : ℤ} (h1 : ¬ Cl n r x) (h2 : ¬ Cl n r y) :
    dc n v q r = dc n u q r := by unfold dc; rw [h.eo r h1 h2]

theorem Sw.dx {x y : ℤ} (h : Sw n u v x y) :
    dc n v q x = ((rg n q (u y) - rg n q x).natAbs : ℤ) := by unfold dc; rw [h.ex]

theorem Sw.dy {x y : ℤ} (h : Sw n u v x y) :
    dc n v q y = ((rg n q (u x) - rg n q y).natAbs : ℤ) := by unfold dc; rw [h.ey]

theorem dcE (i : ℤ) : dc n w q i = ((rg n q (w i) - rg n q i).natAbs : ℤ) := rfl

/-- A property of all classes. -/
theorem Sw.all {x y : ℤ} (h : Sw n u v x y) {k : ℤ} (h1 : dc n v q x ≤ k) (h2 : dc n v q y ≤ k)
    (h3 : ∀ r, ¬ Cl n r x → ¬ Cl n r y → dc n u q r ≤ k) (i : ℤ) : dc n v q i ≤ k := by
  by_cases c1 : Cl n i x
  · rwa [dc_cf h.hv i x c1]
  by_cases c2 : Cl n i y
  · rwa [dc_cf h.hv i y c2]
  rw [h.dv c1 c2]; exact h3 i c1 c2

theorem Sw.symm {x y : ℤ} (h : Sw n u v x y) : Sw n v u x y :=
  ⟨h.hv, h.hu, h.hx, h.hy, h.hc, h.ey.symm, h.ex.symm, fun i a b => (h.eo i a b).symm⟩

/-! ### The lower bound -/

theorem low_aux {x y p : ℤ} (h : Sw n u v x y) (hp : Pre n u q p) (h4 : ¬ (4 : ℤ) ∣ fc n u q)
    (he : fc n u q = fc n v q + 2 * ((rg n q y - rg n q x).natAbs : ℤ))
    (hx : (2 : ℤ) ∣ rg n q x - p) : bc n v q = 1 := by
  have a1 := hp x hx
  have a2 := h.fv (q := q)
  have a3 : fc n u q = dc n u q x + dc n u q y + rs n u q x y := by unfold rs; ring
  have a4 := h.dx (q := q)
  have a5 := h.dy (q := q)
  rw [dcE] at a1
  have a6 := dcE (n := n) (w := u) (q := q) y
  rw [dcE x] at a3
  have e0 : rg n q y = rg n q x := by omega
  have a7 := hp y (by rw [e0]; exact hx)
  have h1 : dc n v q x = 0 := by omega
  have h2 : dc n v q y = 0 := by omega
  refine bc_one (p := p) (fun i hi => ?_) (by rw [show fc n v q = fc n u q by omega]; exact h4)
  by_cases c1 : Cl n i x
  · rw [dc_cf h.hv i x c1, h1]
  by_cases c2 : Cl n i y
  · rw [dc_cf h.hv i y c2, h2]
  rw [h.dv c1 c2]; exact hp i hi

theorem low_cut {x y : ℤ} (h : Sw n u v x y) :
    phic n u q ≤ phic n v q + ((rg n q y - rg n q x).natAbs : ℤ) := by
  have a2 := h.fv (q := q)
  have a3 : fc n u q = dc n u q x + dc n u q y + rs n u q x y := by unfold rs; ring
  have a4 := h.dx (q := q)
  have a5 := h.dy (q := q)
  have a6 := dcE (n := n) (w := u) (q := q) y
  have a7 := dcE (n := n) (w := u) (q := q) x
  have b1 := le_phic1 (q := q) h.hv
  have b2 := le_phic2 (q := q) h.hv
  refine phic_le h.hu ?_ ?_
  · have e1 := fc_even (q := q) h.hu
    have e2 := fc_even (q := q) h.hv
    rcases bc_cases (n := n) (w := u) (q := q) with ⟨c1, ⟨p, hp⟩, c3⟩ | c1
    · have c0 : 0 ≤ bc n v q := by unfold bc; split_ifs <;> omega
      by_cases he : fc n u q = fc n v q + 2 * ((rg n q y - rg n q x).natAbs : ℤ)
      · have : bc n v q = 1 := by
          by_cases hx : (2 : ℤ) ∣ rg n q x - p
          · exact low_aux h hp c3 he hx
          by_cases hy : (2 : ℤ) ∣ rg n q y - p
          · exact low_aux h.swap hp c3 (by omega) hy
          refine bc_one (p := p) (fun i hi => ?_) (by omega)
          have i1 : ¬ Cl n i x := fun c => by have := par_cf (q := q) c; omega
          have i2 : ¬ Cl n i y := fun c => by have := par_cf (q := q) c; omega
          rw [h.dv i1 i2]; exact hp i hi
        omega
      · omega
    · have c0 : 0 ≤ bc n v q := by unfold bc; split_ifs <;> omega
      omega
  · intro i
    refine h.symm.all ?_ ?_ (fun r h1 h2 => ?_) i
    · have := b2 y; omega
    · have := b2 x; omega
    · have := b2 r; omega

end Bargain
