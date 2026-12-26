import Proofs.AdStep
import Mathlib.Data.Int.LeastGreatest

/-!
# Affine type D: the choice of the transposition
-/

namespace Bargain
open Finset

variable {n : ℕ} {u v w : Equiv.Perm ℤ} {q : ℤ}

/-- Twice the number of images of `q` that the class of `i` crosses upwards. -/
def uc (n : ℕ) (w : Equiv.Perm ℤ) (q i : ℤ) : ℤ := dc n w q i + (ta n q (w i) - ta n q i)

theorem uc_cf (h : InC n w) : CF n (uc n w q) := fun i k c => by
  unfold uc; rw [dc_cf h i k c, ta_cf _ _ (c.map h), ta_cf _ _ c]

theorem uc_nonneg (i : ℤ) : 0 ≤ uc n w q i := by
  have a := ta_rg (n := n) (q := q) i
  have b := ta_rg (n := n) (q := q) (w i)
  have c := ta_le' (n := n) (q := q) i (w i)
  unfold uc dc; omega

theorem uc_sum (h : InC n w) : ∑ i ∈ Icc (1 : ℤ) n, uc n w q i = fc n w q := by
  unfold uc fc; rw [sum_add_distrib, sum_ta h, add_zero]

theorem uc_up {i : ℤ} (h : i ≤ w i) : uc n w q i = 2 * (sg n q (w i) - sg n q i) := by
  have := rg_mono (n := n) q h
  unfold uc dc ta; unfold rg at *; omega

theorem uc_dn {i : ℤ} (h : w i ≤ i) :
    2 * dc n w q i - uc n w q i = 2 * (sg n q i - sg n q (w i)) := by
  have := rg_mono (n := n) q h
  unfold uc dc ta; unfold rg at *; omega

theorem dc_up {i : ℤ} (h : i ≤ w i) :
    dc n w q i = sg n q (w i) - sg n q i + (sg n q (-i) - sg n q (-w i)) := by
  have := rg_mono (n := n) q h
  unfold dc; unfold rg at *; omega

theorem sum_cf1 {F : ℤ → ℤ} (hF : CF n F) {x : ℤ} (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x)
    (h : ∀ i, ¬ (2 * n + 2 : ℤ) ∣ 2 * i → ¬ Cl n i x → F i = 0) :
    ∑ i ∈ Icc (1 : ℤ) n, F i = F x := by
  obtain ⟨a, ha, hax⟩ := rep_cl hx
  rw [sum_one (G := fun _ => 0) ha, hF _ _ hax]
  · simp
  · intro i hi h1
    exact h i (nd_win hi) (fun c => h1 (cl_unique hi ha (c.trans hax.symm)))

/-- A class with more than half of the crossings, against one other class. -/
theorem strict1 (h : InC n w) {y s : ℤ} (hs : fc n w q < 2 * dc n w q y) (hy : w y < y)
    (h1 : s < w s) (c : ¬ Cl n s y) : sg n q (w s) - sg n q s < sg n q y - sg n q (w y) := by
  have a := cf_le2 (uc_cf (q := q) h) uc_nonneg (h.nonfix h1.ne') (h.nonfix hy.ne) c
  rw [uc_sum h, uc_up h1.le] at a
  have b := uc_dn (n := n) (q := q) hy.le
  omega

theorem strict2 (h : InC n w) {x y s : ℤ} (hs : fc n w q < 2 * dc n w q y) (hy : w y < y)
    (h1 : s < w s) (hx : x < w x) (c : ¬ Cl n s y) (c1 : ¬ Cl n s x) (c2 : ¬ Cl n x y) :
    sg n q (w s) - sg n q s + (sg n q (w x) - sg n q x) < sg n q y - sg n q (w y) := by
  have a := cf_le3 (uc_cf (q := q) h) uc_nonneg (h.nonfix h1.ne') (h.nonfix hx.ne')
    (h.nonfix hy.ne) c1 c c2
  rw [uc_sum h, uc_up h1.le, uc_up hx.le] at a
  have b := uc_dn (n := n) (q := q) hy.le
  omega

theorem up_lift (h : InC n w) (r : ℤ) : ∃ s, Cl n s r ∧ s ≤ w s := by
  rcases le_total r (w r) with c | c
  · exact ⟨r, cl_rfl r, c⟩
  · exact ⟨-r, cl_neg r, by rw [h.odd]; omega⟩

/-- If the class of `t` has at most half of the crossings of the cut below `t`, then another
class crosses this cut upwards. -/
theorem other (h : InC n w) {t : ℤ} (ht : w t < t) (hs : 2 * dc n w t t ≤ fc n w t) :
    ∃ u, ¬ Cl n u t ∧ u < t ∧ t ≤ w u := by
  by_contra hne
  push_neg at hne
  have h1 : fc n w t = uc n w t t := by
    rw [← uc_sum h]
    refine sum_cf1 (uc_cf h) (h.nonfix ht.ne) fun i _ hi => ?_
    obtain ⟨s, s1, s2⟩ := up_lift h i
    rw [← uc_cf h _ _ s1, uc_up s2]
    have a1 := sg_shift (n := n) t s (-1 - sg n t s)
    have a2 := sg_shift (n := n) t (w s) (-1 - sg n t s)
    rw [← h.shiftk] at a2
    have a3 := sg_self (n := n) t
    have a4 := hne (s + (2 * n + 2) * (-1 - sg n t s))
      (fun c => hi (s1.symm.trans ((cl_shift _ _).symm.trans c)))
      (sg_lt_imp (n := n) (q := t) (by omega))
    have a5 := sg_mono (n := n) t (show w (s + (2 * n + 2) * (-1 - sg n t s)) ≤ t - 1 by omega)
    have a6 := sg_pred (n := n) t
    have a7 := sg_mono (n := n) t s2
    omega
  have b := uc_dn (n := n) (q := t) ht.le
  have a3 := sg_self (n := n) t
  have a5 := sg_mono (n := n) t (show w t ≤ t - 1 by omega)
  have a6 := sg_pred (n := n) t
  omega

/-- The conditions on a pair `x < y` that make it a good step. -/
structure GP (n : ℕ) (w : Equiv.Perm ℤ) (x y : ℤ) : Prop where
  xy : x < y
  hc : ¬ Cl n x y
  h1 : y ≤ w x
  h2 : w y ≤ x
  G1 : ∀ s, ¬ Cl n s x → ¬ Cl n s y → s < y → w s ≤ w x
  G2 : ∀ s t, ¬ Cl n s x → ¬ Cl n s y → Cl n s t → s < w y → x < w s → x < t → w t < w y → False
  G3 : ∀ q r, ¬ Cl n r x → ¬ Cl n r y → rg n q x < rg n q y →
      rg n q x - rg n q (w y) + (rg n q (w x) - rg n q y) + 2 ≤ dc n w q r → dc n w q r ≤ 2

/-- A bound that follows from `G1`. -/
theorem g1p (h : InC n w) {x y s : ℤ}
    (G1 : ∀ s, ¬ Cl n s x → ¬ Cl n s y → s < y → w s ≤ w x) (c1 : ¬ Cl n s x) (c2 : ¬ Cl n s y) :
    sg n q (w s) - sg n q s ≤ sg n q (w x) - sg n q y + 1 := by
  have a1 := sg_shift (n := n) q s (sg n q y - 1 - sg n q s)
  have a2 := sg_shift (n := n) q (w s) (sg n q y - 1 - sg n q s)
  rw [← h.shiftk] at a2
  have := G1 _ (fun c => c1 ((cl_shift s (sg n q y - 1 - sg n q s)).symm.trans c))
    (fun c => c2 ((cl_shift s (sg n q y - 1 - sg n q s)).symm.trans c))
    (sg_lt_imp (n := n) (q := q) (by omega))
  have := sg_mono (n := n) q this
  omega

theorem g1m (h : InC n w) {x y s : ℤ}
    (G1 : ∀ s, ¬ Cl n s x → ¬ Cl n s y → s < y → w s ≤ w x) (c1 : ¬ Cl n s x) (c2 : ¬ Cl n s y) :
    sg n q (-s) - sg n q (-w s) ≤ sg n q (-y) - sg n q (-w x) + 1 := by
  have a1 := sg_shift' (n := n) q s (sg n q (-s) - sg n q (-y) - 1)
  have a2 := sg_shift' (n := n) q (w s) (sg n q (-s) - sg n q (-y) - 1)
  rw [← h.shiftk] at a2
  have h3 : -y < -(s + (2 * n + 2) * (sg n q (-s) - sg n q (-y) - 1)) :=
    sg_lt_imp (n := n) (q := q) (by omega)
  have := G1 _ (fun c => c1 ((cl_shift s (sg n q (-s) - sg n q (-y) - 1)).symm.trans c))
    (fun c => c2 ((cl_shift s (sg n q (-s) - sg n q (-y) - 1)).symm.trans c)) (by omega)
  have := sg_mono (n := n) q (neg_le_neg this)
  omega

/-- A longest pair, if no class has more than half of the crossings of a cut. -/
theorem pairN (h : InC n w) (hs : ∀ q i, 2 * dc n w q i ≤ fc n w q) (hne : ∃ i, w i ≠ i) :
    ∃ x y, GP n w x y := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨r, hr, _⟩ := rep_cl (h.nonfix hi)
  obtain ⟨i0, _, hm⟩ := exists_max_image (Icc (1 : ℤ) n) (fun i => |w i - i|) ⟨r, hr⟩
  have hL : ∀ s, |w s - s| ≤ |w i0 - i0| := by
    intro s
    by_cases c : w s = s
    · rw [c, sub_self, abs_zero]; exact abs_nonneg _
    · obtain ⟨r, hr, hc⟩ := rep_cl (h.nonfix c)
      rw [← abs_class h hc]; exact hm r hr
  obtain ⟨t, t1, t2⟩ : ∃ t, w t < t ∧ |w i0 - i0| = t - w t := by
    have a := hL i
    have b : 0 < |w i - i| := abs_pos.2 (sub_ne_zero.2 hi)
    rcases abs_cases (w i0 - i0) with ⟨c, d⟩ | ⟨c, d⟩
    · exact ⟨-i0, by rw [h.odd]; omega, by rw [h.odd]; omega⟩
    · exact ⟨i0, by omega, by omega⟩
  have hL' : ∀ s, w s - s ≤ t - w t ∧ s - w s ≤ t - w t := fun s => by
    have := hL s; rw [t2, abs_le] at this; omega
  obtain ⟨u, u1, u2, u3⟩ := other h t1 (hs t t)
  let D := fun x y => x < y ∧ ¬ Cl n x y ∧ y ≤ w x ∧ w y ≤ x
  have hu : D u t := ⟨u2, u1, u3, by by_contra hc; have := hL' u; omega⟩
  obtain ⟨K, ⟨x, y, ⟨d1, d2, d3, d4⟩, e⟩, hK⟩ := Int.exists_greatest_of_bdd
    (P := fun K => ∃ x y, D x y ∧ w x - w y = K)
    ⟨2 * (t - w t), by
      rintro z ⟨x, y, ⟨a, _, b, c⟩, rfl⟩
      have := hL' x; have := hL' y; omega⟩ ⟨_, u, t, hu, rfl⟩
  have hK' : ∀ x' y', D x' y' → w x' - w y' ≤ w x - w y := fun x' y' hd => by
    rw [e]; exact hK _ ⟨x', y', hd, rfl⟩
  have k0 := hK' u t hu
  have G1 : ∀ s, ¬ Cl n s x → ¬ Cl n s y → s < y → w s ≤ w x := by
    intro s c1 c2 h1
    by_contra hc
    by_cases h2 : w y ≤ s
    · have := hK' s y ⟨h1, c2, by omega, h2⟩; omega
    · have := hL' s; omega
  have G1' : ∀ s, ¬ Cl n s x → ¬ Cl n s y → x < s → w y ≤ w s := by
    intro s c1 c2 h1
    by_contra hc
    by_cases h2 : s ≤ w x
    · have := hK' x s ⟨h1, fun c => c1 c.symm, h2, by omega⟩; omega
    · have := hL' s; omega
  refine ⟨x, y, d1, d2, d3, d4, G1, ?_, ?_⟩
  · intro s t' c1 c2 c3 _ _ h1 h2
    have := G1' t' (fun c => c1 (c3.trans c)) (fun c => c2 (c3.trans c)) h1; omega
  · intro q r c1 c2 h1 h2
    obtain ⟨s, s1, s2⟩ := up_lift h r
    have c1 : ¬ Cl n s x := fun c => c1 (s1.symm.trans c)
    have c2 : ¬ Cl n s y := fun c => c2 (s1.symm.trans c)
    rw [← dc_cf h _ _ s1, dc_up s2] at h2 ⊢
    have b1 := g1p (q := q) h G1 c1 c2
    have b2 := g1m (q := q) h G1 c1 c2
    have b3 : sg n q x < sg n q y → sg n q (-s) - sg n q (-w s) ≤ sg n q x - sg n q (w y) + 1 := by
      intro _
      have a1 := sg_shift (n := n) q (-s) (sg n q x + 1 - sg n q (-s))
      have a2 := sg_shift (n := n) q (-w s) (sg n q x + 1 - sg n q (-s))
      rw [← h.odd, ← h.shiftk] at a2
      have c3 := (cl_shift (n := n) (-s) (sg n q x + 1 - sg n q (-s))).trans (cl_neg s)
      have := G1' _ (fun c => c1 (c3.symm.trans c)) (fun c => c2 (c3.symm.trans c))
        (sg_lt_imp (n := n) (q := q) (by omega))
      have := sg_mono (n := n) q this
      rw [← h.odd s]; omega
    have b4 : sg n q (-y) < sg n q (-x) → sg n q (w s) - sg n q s ≤
        sg n q (-w y) - sg n q (-x) + 1 := by
      intro _
      have a1 := sg_shift' (n := n) q (-s) (sg n q s - sg n q (-x) + 1)
      have a2 := sg_shift' (n := n) q (-w s) (sg n q s - sg n q (-x) + 1)
      rw [← h.odd, ← h.shiftk] at a2
      rw [neg_neg] at a1
      rw [h.odd, neg_neg] at a2
      have c3 := (cl_shift (n := n) (-s) (sg n q s - sg n q (-x) + 1)).trans (cl_neg s)
      have h3 : -(-s + (2 * n + 2) * (sg n q s - sg n q (-x) + 1)) < -x :=
        sg_lt_imp (n := n) (q := q) (by omega)
      have := G1' _ (fun c => c1 (c3.symm.trans c)) (fun c => c2 (c3.symm.trans c)) (by omega)
      have := sg_mono (n := n) q (neg_le_neg this)
      omega
    have e1 := sg_mono (n := n) q d1.le
    have e2 := sg_mono (n := n) q d3
    have e3 := sg_mono (n := n) q d4
    have e4 := sg_mono (n := n) q (neg_le_neg d1.le)
    have e5 := sg_mono (n := n) q (neg_le_neg d3)
    have e6 := sg_mono (n := n) q (neg_le_neg d4)
    have e7 := ta_le (n := n) q (w x) (w y)
    have e8 := ta_le (n := n) q (w y) (w x)
    unfold rg at h1 h2
    by_cases p1 : sg n q x < sg n q y <;> by_cases p2 : sg n q (-y) < sg n q (-x)
    · have := b3 p1; have := b4 p2; omega
    · have := b3 p1; omega
    · have := b4 p2; omega
    · omega

/-- Lengths, measured with two different cuts. -/
theorem len_ge {q' a b m : ℤ} (h : sg n q' a + m < sg n q' b) :
    sg n q a + m ≤ sg n q b ∧ sg n q (-b) + m ≤ sg n q (-a) := by
  rw [← sg_shift] at h
  have h1 := (sg_lt_imp h).le
  have a1 := sg_mono (n := n) q h1
  have a2 := sg_mono (n := n) q (neg_le_neg h1)
  rw [sg_shift] at a1
  rw [sg_shift'] at a2
  omega

theorem len_le {q' a b m : ℤ} (h : sg n q' b < sg n q' a + m) :
    sg n q b ≤ sg n q a + m ∧ sg n q (-a) ≤ sg n q (-b) + m := by
  rw [← sg_shift] at h
  have h1 := (sg_lt_imp h).le
  have a1 := sg_mono (n := n) q h1
  have a2 := sg_mono (n := n) q (neg_le_neg h1)
  rw [sg_shift] at a1
  rw [sg_shift'] at a2
  omega

/-- The pair for a class that has more than half of the crossings of some cut `p`, but not of the
cut below its place `y`. -/
theorem pairS (h : InC n w) {p y : ℤ} (hy : w y < y) (hp : fc n w p < 2 * dc n w p y)
    (hs : 2 * dc n w y y ≤ fc n w y) : ∃ x, GP n w x y := by
  classical
  obtain ⟨u, u1, u2, u3⟩ := other h hy hs
  have u4 : w y ≤ u := by
    by_contra hc
    have a := strict1 h hp hy (by omega : u < w u) u1
    have b := sg_mono (n := n) p u3
    have c := sg_mono (n := n) p (show u ≤ w y by omega)
    omega
  obtain ⟨x, hx, hm⟩ := exists_max_image {x ∈ Ico (w y) y | ¬ Cl n x y ∧ y ≤ w x} w
    ⟨u, mem_filter.2 ⟨mem_Ico.2 ⟨u4, u2⟩, u1, u3⟩⟩
  obtain ⟨x0, x3, x4⟩ := mem_filter.1 hx
  obtain ⟨x1, x2⟩ := mem_Ico.1 x0
  -- no other class covers the interval from `w y` to `x` upwards
  have cov : ∀ s, ¬ Cl n s x → ¬ Cl n s y → s < w y → x < w s → False := by
    intro s c1 c2 h1 h2
    have a := strict2 h hp hy (by omega : s < w s) (by omega : x < w x) c2 c1 x3
    have b := sg_mono (n := n) p x4
    have c := sg_mono (n := n) p h1.le
    have d := sg_mono (n := n) p h2.le
    omega
  have G1 : ∀ s, ¬ Cl n s x → ¬ Cl n s y → s < y → w s ≤ w x := by
    intro s c1 c2 h1
    by_contra hc
    by_cases h2 : w y ≤ s
    · exact hc (hm s (mem_filter.2 ⟨mem_Ico.2 ⟨h2, h1⟩, c2, by omega⟩))
    · exact cov s c1 c2 (by omega) (by omega)
  refine ⟨x, x2, x3, x4, x1, G1, fun s t c1 c2 _ h1 h2 _ _ => cov s c1 c2 h1 h2, ?_⟩
  intro q r c1 c2 h1 h2
  obtain ⟨s, s1, s2⟩ := up_lift h r
  have c1 : ¬ Cl n s x := fun c => c1 (s1.symm.trans c)
  have c2 : ¬ Cl n s y := fun c => c2 (s1.symm.trans c)
  rw [← dc_cf h _ _ s1, dc_up s2] at h2 ⊢
  have e1 := sg_mono (n := n) q x2.le
  have e2 := sg_mono (n := n) q x4
  have e3 := sg_mono (n := n) q x1
  have e4 := sg_mono (n := n) q (neg_le_neg x2.le)
  have e5 := sg_mono (n := n) q (neg_le_neg x4)
  have e6 := sg_mono (n := n) q (neg_le_neg x1)
  unfold rg at h1 h2
  rcases s2.eq_or_lt with s3 | s3
  · rw [← s3] at h2; omega
  have b1 := g1p (q := q) h G1 c1 c2
  have b2 := g1m (q := q) h G1 c1 c2
  have a := strict2 h hp hy s3 (by omega : x < w x) c2 c1 x3
  have b := sg_mono (n := n) p x4
  have f1 := len_ge (n := n) (q := q) (q' := p) (a := w y) (b := x)
    (m := sg n p (w s) - sg n p s) (by omega)
  have f2 := len_le (n := n) (q := q) (q' := p) (a := s) (b := w s)
    (m := sg n p (w s) - sg n p s + 1) (by omega)
  omega

end Bargain
