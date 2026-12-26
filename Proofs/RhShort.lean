import Proofs.RhLow

/-!
# Heights in affine types B, C, D: upper bound if one end is short

The fixed point `(n + 1) * k` is short if `k ≡ p + 1` modulo 2.
-/

namespace Bargain
open Finset

variable {n : ℕ} {u v w t : Equiv.Perm ℤ} {q p : ℤ}

/-- A class with upward crossings of the cut below `t` has a representative that crosses it. -/
theorem up_at (h : InC n w) {i t : ℤ} (hu : uc n w t i ≠ 0) :
    ∃ u, Cl n u i ∧ u < t ∧ t ≤ w u := by
  obtain ⟨s, s1, s2⟩ := up_lift h i
  rw [← uc_cf h _ _ s1, uc_up s2] at hu
  have a0 := sg_mono (n := n) t s2
  have a1 := sg_shift (n := n) t s (-1 - sg n t s)
  have a2 := sg_shift (n := n) t (w s) (-1 - sg n t s)
  rw [← h.shiftk] at a2
  have a3 := sg_self (n := n) t
  refine ⟨_, (cl_shift s (-1 - sg n t s)).trans s1,
    sg_lt_imp (n := n) (q := t) (by omega), ?_⟩
  by_contra hc
  have a5 := sg_mono (n := n) t (show w (s + (2 * n + 2) * (-1 - sg n t s)) ≤ t - 1 by omega)
  have a6 := sg_pred (n := n) t
  omega

/-- The pairs that may be exchanged for half of the displacement. -/
def Al (n : ℕ) (p x y : ℤ) : Prop :=
  ¬ Cl n x y ∨ ∃ k, x + y = (2 * n + 2) * k ∧ (2 : ℤ) ∣ k - p - 1

/-- Pairs that move in the right direction. -/
def DP (n : ℕ) (p : ℤ) (w : Equiv.Perm ℤ) (x y : ℤ) : Prop :=
  x < y ∧ Al n p x y ∧ y ≤ w x ∧ w y ≤ x

/-- For a longest pair, neither of the two places is in a kind of regions that becomes a source of
a correction term. -/
theorem no_new (h : InC n w) (hv : InC n v) {x y : ℤ} (hd : DP n p w x y)
    (hK : ∀ x' y', DP n p w x' y' → w x' - w y' ≤ w x - w y)
    (G1 : ∀ s, ¬ Cl n s x → ¬ Cl n s y → s < y → w s ≤ w x)
    (G1' : ∀ s, ¬ Cl n s x → ¬ Cl n s y → x < s → w y ≤ w s)
    (ex : v x = w y) (ey : v y = w x) (eo : ∀ i, ¬ Cl n i x → ¬ Cl n i y → v i = w i)
    (hf : (∀ r, ¬ Cl n r x → ¬ Cl n r y → dc n v q r = 0) →
      fc n v q = dc n v q x + dc n v q y ∨ fc n v q = dc n v q x)
    (hp : Pre n v q p) (h4 : ¬ (4 : ℤ) ∣ fc n v q) :
    ¬ (2 : ℤ) ∣ rg n q x - p ∧ ¬ (2 : ℤ) ∣ rg n q y - p := by
  obtain ⟨xy, _, h1, h2⟩ := hd
  have m1 := rg_mono (n := n) q xy.le
  have m2 := rg_mono (n := n) q h1
  have m3 := rg_mono (n := n) q h2
  have dvx : dc n v q x = ((rg n q (w y) - rg n q x).natAbs : ℤ) := by unfold dc; rw [ex]
  have dvy : dc n v q y = ((rg n q (w x) - rg n q y).natAbs : ℤ) := by unfold dc; rw [ey]
  have px := hp.par hv x
  have py := hp.par hv y
  rw [ex] at px
  rw [ey] at py
  have third : ∀ r, ¬ Cl n r x → ¬ Cl n r y → dc n v q r ≠ 0 →
      dc n w q r = dc n v q r ∧ 2 ≤ dc n w q r ∧ ¬ (2 : ℤ) ∣ rg n q r - p := by
    intro r r1 r2 r3
    have a := hp.par hv r
    have b := dcE (n := n) (w := v) (q := q) r
    have c : dc n w q r = dc n v q r := by unfold dc; rw [eo r r1 r2]
    exact ⟨c, by omega, fun hd => r3 (hp r hd)⟩
  by_cases k1 : (2 : ℤ) ∣ rg n q x - p
  · exfalso
    have k2 := hp x k1
    have hz : ∀ r, ¬ Cl n r x → ¬ Cl n r y → dc n v q r = 0 := by
      intro r r1 r2
      by_contra r3
      obtain ⟨_, c2, c3⟩ := third r r1 r2 r3
      obtain ⟨_, t, t1, t2, t3⟩ := lift (q := q) h r (rg n q x + 1) (by omega)
      have := G1' t (fun c => r1 (t1.symm.trans c)) (fun c => r2 (t1.symm.trans c))
        (rg_lt_imp (n := n) (q := q) (by omega))
      have := rg_mono (n := n) q this
      omega
    rcases hf hz with e | e
    swap
    · rw [e, k2] at h4; exact h4 (dvd_zero _)
    have k3 : ¬ (2 : ℤ) ∣ rg n q y - p := fun hd => by
      rw [e, k2, hp y hd] at h4; exact h4 (dvd_zero _)
    -- the mirror image of `x` at the next short fixed point
    have b1 := rg_mir (n := n) (q := q) (x := x) (y := (2 * n + 2) * (rg n q x + 1) - x)
      (k := rg n q x + 1) (by ring)
    have b2 := mir h (x := x) (y := (2 * n + 2) * (rg n q x + 1) - x)
      (k := rg n q x + 1) (by ring)
    have b3 := rg_mir (n := n) (q := q) (x := w y) (y := (2 * n + 2) * (rg n q x + 1) - w y)
      (k := rg n q x + 1) (by ring)
    have c1 : x < (2 * n + 2) * (rg n q x + 1) - x :=
      rg_lt_imp (n := n) (q := q) (by omega)
    have c2 : (2 * n + 2) * (rg n q x + 1) - x < w x :=
      rg_lt_imp (n := n) (q := q) (by omega)
    have c3 : (2 * n + 2) * (rg n q x + 1) - w y < w x :=
      rg_lt_imp (n := n) (q := q) (by omega)
    have := hK x _ ⟨c1, Or.inr ⟨rg n q x + 1, by ring, by omega⟩, c2.le, by rw [b2]; linarith⟩
    rw [b2] at this
    linarith
  refine ⟨k1, fun k2 => ?_⟩
  have k3 := hp y k2
  have hz : ∀ r, ¬ Cl n r x → ¬ Cl n r y → dc n v q r = 0 := by
    intro r r1 r2
    by_contra r3
    obtain ⟨_, c2, c3⟩ := third r r1 r2 r3
    obtain ⟨⟨s, s1, s2, s3⟩, _⟩ := lift (q := q) h r (rg n q y - 1) (by omega)
    have := G1 s (fun c => r1 (s1.symm.trans c)) (fun c => r2 (s1.symm.trans c))
      (rg_lt_imp (n := n) (q := q) (by omega))
    have := rg_mono (n := n) q this
    omega
  have e : fc n v q = dc n v q x := by rcases hf hz with e | e <;> omega
  have b1 := rg_mir (n := n) (q := q) (x := y) (y := (2 * n + 2) * (rg n q y - 1) - y)
    (k := rg n q y - 1) (by ring)
  have b2 := mir h (x := y) (y := (2 * n + 2) * (rg n q y - 1) - y)
    (k := rg n q y - 1) (by ring)
  have b3 := rg_mir (n := n) (q := q) (x := w x) (y := (2 * n + 2) * (rg n q y - 1) - w x)
    (k := rg n q y - 1) (by ring)
  have c1 : (2 * n + 2) * (rg n q y - 1) - y < y :=
    rg_lt_imp (n := n) (q := q) (by omega)
  have c2 : w y < (2 * n + 2) * (rg n q y - 1) - y :=
    rg_lt_imp (n := n) (q := q) (by omega)
  have c3 : w y < (2 * n + 2) * (rg n q y - 1) - w x :=
    rg_lt_imp (n := n) (q := q) (by omega)
  have := hK _ y ⟨c1, Or.inr ⟨rg n q y - 1, by ring, by omega⟩, by rw [b2]; linarith, c2.le⟩
  rw [b2] at this
  linarith

/-- A good step for every element that is not the identity.  The sign changes at the fixed points
`(n + 1) * k` with `k ≡ p` are possible if `al` holds; otherwise the element satisfies the
corresponding evenness condition. -/
theorem stepS (h : InC n w) (p : ℤ) (al : Prop)
    (hal : al ∨ ∀ q k : ℤ, (2 : ℤ) ∣ k - p → q - 1 = (n + 1) * k → (4 : ℤ) ∣ fc n w q)
    (hne : ∃ i, w i ≠ i) : ∃ x y, x < y ∧ ¬ (2 * n + 2 : ℤ) ∣ 2 * x ∧ ¬ (2 * n + 2 : ℤ) ∣ 2 * y ∧
    ((¬ Cl n x y ∧ ∀ v, Sw n w v x y → ∀ q, ps n p v q + 2 * (rg n q y - rg n q x) ≤ ps n p w q) ∨
    (∃ k, x + y = (2 * n + 2) * k ∧ (2 : ℤ) ∣ k - p - 1 ∧
      ∀ v, Fs n w v x y k → ∀ q, ps n p v q + (rg n q y - rg n q x) ≤ ps n p w q) ∨
    (∃ k, x + y = (2 * n + 2) * k ∧ (2 : ℤ) ∣ k - p ∧ al ∧
      ∀ v, Fs n w v x y k → ∀ q, ps n p v q + 2 * (rg n q y - rg n q x) ≤ ps n p w q)) := by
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
  by_cases H : ∃ u, Al n p u t ∧ u < t ∧ t ≤ w u
  · obtain ⟨u, u1, u2, u3⟩ := H
    have hu : DP n p w u t := ⟨u2, u1, u3, by by_contra hc; have := hL' u; omega⟩
    obtain ⟨K, ⟨x, y, hd, e⟩, hK⟩ := Int.exists_greatest_of_bdd
      (P := fun K => ∃ x y, DP n p w x y ∧ w x - w y = K)
      ⟨2 * (t - w t), by
        rintro z ⟨x, y, ⟨a, _, b, c⟩, rfl⟩
        have := hL' x; have := hL' y; omega⟩ ⟨_, u, t, hu, rfl⟩
    have hK' : ∀ x' y', DP n p w x' y' → w x' - w y' ≤ w x - w y := fun x' y' hd => by
      rw [e]; exact hK _ ⟨x', y', hd, rfl⟩
    have k0 := hK' u t hu
    have hd' := hd
    obtain ⟨d1, d2, d3, d4⟩ := hd'
    have k1 : t ≤ w u := u3
    have G1 : ∀ s, ¬ Cl n s x → ¬ Cl n s y → s < y → w s ≤ w x := by
      intro s c1 c2 h1
      by_contra hc
      by_cases h2 : w y ≤ s
      · have := hK' s y ⟨h1, Or.inl c2, by omega, h2⟩; omega
      · have := hL' s; omega
    have G1' : ∀ s, ¬ Cl n s x → ¬ Cl n s y → x < s → w y ≤ w s := by
      intro s c1 c2 h1
      by_contra hc
      by_cases h2 : s ≤ w x
      · have := hK' x s ⟨h1, Or.inl fun c => c1 c.symm, h2, by omega⟩; omega
      · have := hL' s; omega
    refine ⟨x, y, d1, h.nonfix (by omega), h.nonfix (by omega), ?_⟩
    have fin : ∀ v q, InC n v → v x = w y → v y = w x →
        (∀ i, ¬ Cl n i x → ¬ Cl n i y → v i = w i) →
        ((∀ r, ¬ Cl n r x → ¬ Cl n r y → dc n v q r = 0) →
          fc n v q = dc n v q x + dc n v q y ∨ fc n v q = dc n v q x) →
        ∀ m : ℤ, fc n v q + m = fc n w q → ((2 : ℤ) ∣ rg n q y - rg n q x →
          ¬ (2 : ℤ) ∣ rg n q x - p → (4 : ℤ) ∣ m) → ps n p v q + m ≤ ps n p w q := by
      intro v q hv ex ey eo hf m hm1 hm2
      have c0 : 0 ≤ bp n p w q := by unfold bp; split_ifs <;> omega
      unfold ps
      rcases bp_cases (n := n) (w := v) (q := q) (p := p) with ⟨c1, hp, c3⟩ | ⟨c1, _⟩
      swap
      · omega
      obtain ⟨n1, n2⟩ := no_new h hv hd hK' G1 G1' ex ey eo hf hp c3
      have := hm2 (by omega) n1
      have : bp n p w q = 1 := by
        refine bp_one (fun i hi => ?_) (by omega)
        have i1 : ¬ Cl n i x := fun c => by have := par_cf (q := q) c; omega
        have i2 : ¬ Cl n i y := fun c => by have := par_cf (q := q) c; omega
        have := hp i hi
        unfold dc at this ⊢; rwa [← eo i i1 i2]
      omega
    rcases d2 with d2 | ⟨k, d2, d5⟩
    · refine Or.inl ⟨d2, fun v hS q => ?_⟩
      have m1 := rg_mono (n := n) q d1.le
      have m2 := rg_mono (n := n) q d3
      have m3 := rg_mono (n := n) q d4
      have a2 := hS.fv (q := q)
      have a3 : fc n w q = dc n w q x + dc n w q y + rs n w q x y := by unfold rs; ring
      have a4 := hS.dx (q := q)
      have a5 := hS.dy (q := q)
      have a6 := dcE (n := n) (w := w) (q := q) y
      have a7 := dcE (n := n) (w := w) (q := q) x
      refine fin v q hS.hv hS.ex hS.ey hS.eo (fun hz => Or.inl ?_) _ (by omega) (by omega)
      have := sum_cf2 (G := fun _ => 0) (dc_cf (q := q) hS.hv) (fun _ _ _ => rfl) hS.hx hS.hy hS.hc hz
      rw [sum_const_zero] at this
      unfold fc; rw [this]; ring
    · refine Or.inr (Or.inl ⟨k, d2, d5, fun v hS q => ?_⟩)
      have m0 := rg_mir (n := n) (q := q) d2
      have m1 := rg_mono (n := n) q d1.le
      have m3 := rg_mono (n := n) q d4
      have m4 := rg_mir (n := n) (q := q) (x := w x) (y := w y) (k := k) (by rw [mir h d2]; ring)
      have a2 := hS.fv (q := q)
      have a4 := hS.dx (q := q)
      have a7 := dcE (n := n) (w := w) (q := q) x
      have m2 := rg_mono (n := n) q d3
      have cxy : Cl n y x := Or.inr ⟨k, by linarith⟩
      refine fin v q hS.hv hS.ex (by rw [mir hS.hv d2, hS.ex, mir h d2]; ring)
        (fun i a _ => hS.eo i a) (fun hz => Or.inr ?_) _ (by omega) (by omega)
      refine sum_cf1 (dc_cf hS.hv) hS.hx fun i _ hi => hz i hi fun c => hi (c.trans cxy)
  -- only the class of `t` crosses the cut below `t`
  have H1 : ∀ u, u < t → t ≤ w u → ¬ Al n p u t := fun u a b c => H ⟨u, c, a, b⟩
  have tn := h.nonfix t1.ne
  have f1 : fc n w t = uc n w t t := by
    rw [← uc_sum h]
    refine sum_cf1 (uc_cf h) tn fun i _ hi => ?_
    by_contra hc
    obtain ⟨u, u1, u2, u3⟩ := up_at h hc
    exact H1 u u2 u3 (Or.inl fun c => hi (u1.symm.trans c))
  have b := uc_dn (n := n) (q := t) t1.le
  have a3 := sg_self (n := n) t
  have a5 := sg_mono (n := n) t (show w t ≤ t - 1 by omega)
  have a6 := sg_pred (n := n) t
  have a7 := cf_le1 (dc_cf (q := t) h) dc_nonneg tn
  have a8 : fc n w t = ∑ i ∈ Icc (1 : ℤ) n, dc n w t i := rfl
  obtain ⟨u, u1, u2, u3⟩ := up_at h (i := t) (t := t) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, u + t = (2 * n + 2) * k := by
    obtain ⟨m, e | e⟩ := cl_cases u1
    · exfalso
      rw [e, h.shiftk] at u3
      have := kge (n := n) (m := m) (k := 0) (by linarith)
      have := kmul (n := n) (show m ≤ -1 by omega)
      linarith
    · exact ⟨m, by linarith⟩
  have kp : (2 : ℤ) ∣ k - p := by
    by_contra hc
    exact H1 u u2 u3 (Or.inr ⟨k, hk, by omega⟩)
  have f2 : uc n w t t = 2 := by
    have c1 := uc_up (n := n) (q := t) (show u ≤ w u by omega)
    rw [uc_cf h _ _ u1] at c1
    have c2 := sg_mono (n := n) t (show u ≤ t - 1 by omega)
    have c3 := sg_mono (n := n) t u3
    by_contra hc
    have key : ∀ j : ℤ, ¬ (2 : ℤ) ∣ j → sg n t u + j ≤ -1 → 0 ≤ sg n t (w u) + j → False := by
      intro j j1 j2 j3
      have d1 := sg_shift (n := n) t u j
      have d2 := sg_shift (n := n) t (w u) j
      rw [← h.shiftk] at d2
      refine H1 (u + (2 * n + 2) * j) (sg_lt_imp (n := n) (q := t) (by omega)) ?_
        (Or.inr ⟨k + j, by linarith, by omega⟩)
      by_contra hc
      have := sg_mono (n := n) t (show w (u + (2 * n + 2) * j) ≤ t - 1 by omega)
      omega
    by_cases c4 : sg n t u + 1 ≤ -1
    · exact key 1 (by omega) c4 (by omega)
    · exact key (-1) (by omega) (by omega) (by omega)
  have f3 : dc n w t t = 2 := by omega
  have m0 := rg_mir (n := n) (q := t) hk
  have m1 := rg_mono (n := n) t t1.le
  have m2 := rg_mono (n := n) t (show u ≤ t - 1 by omega)
  have m3 := rg_self (n := n) t
  have m4 : w t ≤ u := by have := mir h hk; linarith
  have m5 := rg_mono (n := n) t m4
  have m6 := dcE (n := n) (w := w) (q := t) t
  have kR : rg n t t = k + 1 := by omega
  have o0 : ∀ i, ¬ Cl n i t → dc n w t i = 0 := by
    intro i hi
    by_cases hc : (2 * n + 2 : ℤ) ∣ 2 * i
    · exact dc_central h hc
    · have := cf_le2 (dc_cf (q := t) h) dc_nonneg tn hc fun c => hi c.symm
      have := dc_nonneg (n := n) (w := w) (q := t) i
      omega
  have g1 : ps n p w t = 4 := by
    have : bp n p w t = 1 := by
      refine bp_one (fun i hi => ?_) (by omega)
      exact o0 i fun c => by have := par_cf (q := t) c; omega
    unfold ps; omega
  by_cases hc : (2 * n + 2 : ℤ) ∣ 2 * (t - 1)
  · obtain ⟨k', hk'⟩ := hc
    have e1 := rg_mir (n := n) (q := t) (x := t - 1) (y := t - 1) (k := k') (by linarith)
    obtain rfl : k' = k := by omega
    have ha : al := by
      refine hal.resolve_right fun hh => ?_
      have := hh t k' kp (by linarith)
      omega
    have j1 : ∀ z, rg n (t - 1) z = rg n t z := by
      intro z
      rw [← rg_refl, show 1 - (t - 1) = t + (2 * n + 2) * (-k') by linarith, rg_per]
    have xk : t - 2 + t = (2 * n + 2) * k' := by linarith
    have e2 := rg_mir (n := n) (q := t) (x := t) (y := t - 2) (k := k') (by linarith)
    refine ⟨t - 2, t, by omega, nd_cl (Or.inr ⟨k', xk⟩) tn, tn, Or.inr (Or.inr
      ⟨k', xk, kp, ha, fun v hS q => ?_⟩)⟩
    by_cases e : rg n q (t - 2) = rg n q t
    · have := ps_long (n := n) (q := q) (p := p) hS.symm
      omega
    have j : ∀ z, rg n q z = rg n t z := by
      by_cases e' : rg n q (t - 1) = rg n q t
      · intro z
        rw [← j1]
        exact rg_jump (by rw [show t - 1 - 1 = t - 2 by ring]; omega) z
      · exact rg_jump e'
    rw [ps_congr j, ps_congr j, j, j]
    have b1 := hS.fv (q := t)
    have b2 := hS.dx (q := t)
    have b3 := rg_mir (n := n) (q := t) (x := w t) (y := w (t - 2)) (k := k')
      (by rw [mir h (show t + (t - 2) = (2 * n + 2) * k' by linarith)]; ring)
    have b4 := dc_cf (q := t) h (t - 2) t (Or.inr ⟨k', xk⟩)
    have b5 : fc n v t = 0 := by omega
    have b6 : bp n p v t = 0 := by
      rcases bp_cases (n := n) (w := v) (q := t) (p := p) with ⟨_, _, c⟩ | ⟨c, _⟩
      · rw [b5] at c; exact absurd (dvd_zero _) c
      · exact c
    unfold ps at g1 ⊢
    omega
  · have cl : ¬ Cl n (t - 1) t := by
      rintro (c | c)
      · have := small c (by omega) (by omega); omega
      · have := (Dvd.intro (n + 1 : ℤ) (by ring) : (2 : ℤ) ∣ 2 * n + 2).trans c; omega
    refine ⟨t - 1, t, by omega, hc, tn, Or.inl ⟨cl, fun v hS q => ?_⟩⟩
    by_cases e : rg n q (t - 1) = rg n q t
    · have := ps_low (n := n) (q := q) (p := p) hS.symm
      omega
    have j := rg_jump e
    rw [ps_congr j, ps_congr j, j, j]
    have b1 := hS.fv (q := t)
    have b2 : fc n w t = dc n w t (t - 1) + dc n w t t + rs n w t (t - 1) t := by unfold rs; ring
    have b3 := hS.dx (q := t)
    have b4 := hS.dy (q := t)
    have b5 := o0 (t - 1) cl
    have b6 := dcE (n := n) (w := w) (q := t) (t - 1)
    have b7 : bp n p v t = 0 := by
      rcases bp_cases (n := n) (w := v) (q := t) (p := p) with ⟨_, c, _⟩ | ⟨c, _⟩
      · have := c (t - 1) (by omega); omega
      · exact c
    unfold ps at g1 ⊢
    omega

end Bargain
