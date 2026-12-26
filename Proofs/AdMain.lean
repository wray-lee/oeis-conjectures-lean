import Proofs.AdPair
import Proofs.BdMain

/-!
# A formula for the cost of an element of affine type D

J. B. Lewis and B. E. Tenner, "Bargain hunting in a Coxeter group", Ann. Comb. 28 (2024), 961-976,
arXiv:2302.04404, Question 4.4.
-/

namespace Bargain
open Finset

variable {n : ℕ} {u v w t : Equiv.Perm ℤ} {q : ℤ}

/-! ### Cuts next to a fixed point -/

theorem dc_congr {q' : ℤ} (h : ∀ z, rg n q z = rg n q' z) : dc n w q = dc n w q' := by
  funext i; unfold dc; rw [h, h]

theorem fc_congr {q' : ℤ} (h : ∀ z, rg n q z = rg n q' z) : fc n w q = fc n w q' := by
  unfold fc; rw [dc_congr h]

theorem phic_congr {q' : ℤ} (h : ∀ z, rg n q z = rg n q' z) : phic n w q = phic n w q' := by
  have h' : rg n q = rg n q' := funext h
  unfold phic bc Pre fc dc; rw [h']

theorem rg_one {z : ℤ} (hz : ¬ (2 * n + 2 : ℤ) ∣ 2 * z) : rg n 1 z = 2 * (z / (2 * n + 2)) + 1 := by
  have N0 : (0 : ℤ) < 2 * n + 2 := by omega
  have e := Int.emod_add_mul_ediv z (2 * n + 2)
  have r0 := Int.emod_nonneg z N0.ne'
  have r1 := Int.emod_lt_of_pos z N0
  have r2 : z % (2 * n + 2) ≠ 0 := fun h => hz ⟨2 * (z / (2 * n + 2)), by linarith⟩
  set m := z / (2 * n + 2)
  have a : sg n 1 z = m := ediv_val (by omega) (by linarith)
  have b : sg n 1 (-z) = -m - 1 := ediv_val (by linarith) (by linarith)
  unfold rg; rw [a, b]; ring

theorem rg_mid {z : ℤ} (hz : ¬ (2 * n + 2 : ℤ) ∣ 2 * z) :
    rg n (n + 1) z = -2 * ((n + 1 - z) / (2 * n + 2)) := by
  have N0 : (0 : ℤ) < 2 * n + 2 := by omega
  have e := Int.emod_add_mul_ediv (n + 1 - z) (2 * n + 2)
  have r0 := Int.emod_nonneg (n + 1 - z) N0.ne'
  have r1 := Int.emod_lt_of_pos (n + 1 - z) N0
  have r2 : (n + 1 - z) % (2 * n + 2) ≠ 0 := fun h =>
    hz ⟨1 - 2 * ((n + 1 - z) / (2 * n + 2)), by linarith⟩
  set m := (n + 1 - z) / (2 * n + 2)
  have a : sg n (n + 1) z = -m - 1 := ediv_val (by linarith) (by linarith [lt_of_le_of_ne r0 r2.symm])
  have b : sg n (n + 1) (-z) = m - 1 := ediv_val (by linarith) (by linarith)
  unfold rg; rw [a, b]; ring

theorem center4 (hw : InD n w) (hq : (2 * n + 2 : ℤ) ∣ 2 * (q - 1)) :
    (4 : ℤ) ∣ fc n w q ∧ ∀ i, (2 : ℤ) ∣ dc n w q i := by
  obtain ⟨p1, p2⟩ := (inD_iff hw.1).1 hw
  have fin : ∀ q', (∃ f : ℤ → ℤ, Even (∑ r ∈ Icc (1 : ℤ) n, f r) ∧
      ∀ r ∈ Icc (1 : ℤ) n, dc n w q' r = 2 * f r) →
      (4 : ℤ) ∣ fc n w q' ∧ ∀ i, (2 : ℤ) ∣ dc n w q' i := by
    rintro q' ⟨f, ⟨m, hm⟩, hf⟩
    refine ⟨⟨m, ?_⟩, fun i => ?_⟩
    · unfold fc; rw [sum_congr rfl hf, ← mul_sum, hm]; ring
    · by_cases hi : (2 * n + 2 : ℤ) ∣ 2 * i
      · rw [dc_central hw.1 hi]; exact dvd_zero _
      · obtain ⟨r, hr, hc⟩ := rep_cl hi
        rw [← dc_cf hw.1 r i hc, hf r hr]; exact ⟨_, rfl⟩
  have f1 := fin 1 ⟨_, p1, fun r hr => by
    have hr' := mem_Icc.1 hr
    have := ediv_val (n := n) (z := r) (m := 0) (by linarith) (by linarith)
    unfold dc
    rw [rg_one (nd_win hr), rg_one (nd_map hw.1 (nd_win hr)), this]
    rcases abs_cases (w r / (2 * n + 2)) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] <;> omega⟩
  have f2 := fin (n + 1) ⟨_, p2, fun r hr => by
    have hr' := mem_Icc.1 hr
    have := ediv_val (n := n) (z := n + 1 - r) (m := 0) (by linarith) (by linarith)
    unfold dc
    rw [rg_mid (nd_win hr), rg_mid (nd_map hw.1 (nd_win hr)), this]
    rcases abs_cases ((n + 1 - w r) / (2 * n + 2)) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] <;> omega⟩
  obtain ⟨k, hk⟩ := hq
  rcases Int.even_or_odd' k with ⟨c, rfl | rfl⟩
  · have e : ∀ z, rg n q z = rg n 1 z := fun z => by
      rw [show q = 1 + (2 * n + 2) * c by linarith, rg_per]
    rw [fc_congr e, dc_congr e]; exact f1
  · have e : ∀ z, rg n q z = rg n (n + 1) z := fun z => by
      rw [show q = 1 - (n + 1) + (2 * n + 2) * (c + 1) by linarith, rg_per, rg_refl]
    rw [fc_congr e, dc_congr e]; exact f2

/-- The class of `y` keeps more than half of the crossings if the cut moves to the other side of
the class. -/
theorem shift2 (hn : 2 ≤ n) (h : InC n w) {y : ℤ} (hy : ¬ (2 * n + 2 : ℤ) ∣ 2 * y)
    (hc : (2 * n + 2 : ℤ) ∣ 2 * (y - 1)) (hs : fc n w y + 4 ≤ 2 * dc n w y y) :
    fc n w (y - 2) < 2 * dc n w (y - 2) y := by
  have e01 : ∀ z, sg n y z ≤ sg n (y - 2) z ∧ sg n (y - 2) z ≤ sg n y z + 1 := by
    intro z
    have a1 := sg_le (n := n) y z
    have a2 := sg_lt (n := n) y z
    have b1 := sg_le (n := n) (y - 2) z
    have b2 := sg_lt (n := n) (y - 2) z
    have c1 := kge (n := n) (m := sg n y z) (k := sg n (y - 2) z + 1) (by linarith)
    have c2 := kge (n := n) (m := sg n (y - 2) z) (k := sg n y z + 2) (by linarith)
    omega
  have e0 : ∀ z, ¬ (2 * n + 2 : ℤ) ∣ 2 * z → ¬ Cl n z y → sg n (y - 2) z = sg n y z := by
    intro z h1 h2
    by_contra hne
    have a2 := sg_lt (n := n) y z
    have b1 := sg_le (n := n) (y - 2) z
    rw [show sg n (y - 2) z = sg n y z + 1 by have := e01 z; omega] at b1
    have : z - y + 2 = (2 * n + 2) * (sg n y z + 1) ∨ z - y + 1 = (2 * n + 2) * (sg n y z + 1) := by
      omega
    rcases this with e | e
    · refine h2 (Or.inr ?_)
      rw [show z + y = z - y + 2 + 2 * (y - 1) by ring]
      exact dvd_add ⟨_, e⟩ hc
    · refine h1 ?_
      rw [show 2 * z = 2 * (z - y + 1) + 2 * (y - 1) by ring]
      exact dvd_add (Dvd.dvd.mul_left ⟨_, e⟩ 2) hc
  let E : ℤ → ℤ := fun z => ((rg n (y - 2) z - rg n y z).natAbs : ℤ)
  have hE : CF n E := by
    refine CF.of (fun i m => ?_) (fun i => ?_)
    · simp only [E, rg_shift]; congr 2; ring
    · simp only [E, rg_neg]; omega
  have E1 : E y ≤ 1 := by
    have := e01 y; have := e01 (-y); simp only [E]; unfold rg; omega
  have E0 : ∀ z, ¬ (2 * n + 2 : ℤ) ∣ 2 * z → ¬ Cl n z y → E z = 0 := by
    intro z h1 h2
    have a := e0 z h1 h2
    have b := e0 (-z) (nd_neg h1) (fun c => h2 ((cl_neg z).symm.trans c))
    simp only [E]; unfold rg; omega
  have sE := sum_cf1 hE hy E0
  have sE' := sum_map h hE
  have key := cf_le1 (F := fun i => dc n w y i + E (w i) + E i - dc n w (y - 2) i)
    (fun i k c => by
      simp only [dc_cf h i k c, hE i k c, hE _ _ (c.map h)])
    (fun i => by simp only [E, dc]; omega) hy
  simp only [sum_sub_distrib, sum_add_distrib] at key
  rw [sE, sE', sE] at key
  have k2 : dc n w y y ≤ dc n w (y - 2) y + 2 := by
    have := e01 y; have := e01 (-y); have := e01 (w y); have := e01 (-w y)
    unfold dc rg; omega
  have k3 : 0 ≤ E (w y) := Int.natCast_nonneg _
  have k4 : fc n w y = ∑ i ∈ Icc (1 : ℤ) n, dc n w y i := rfl
  have k5 : fc n w (y - 2) = ∑ i ∈ Icc (1 : ℤ) n, dc n w (y - 2) i := rfl
  omega

/-- A good step exists for every element that is not the identity. -/
theorem exists_step (hn : 2 ≤ n) (hw : InD n w) (hne : ∃ i, w i ≠ i) : ∃ x y, x < y ∧
    ¬ Cl n x y ∧ ¬ (2 * n + 2 : ℤ) ∣ 2 * x ∧ ¬ (2 * n + 2 : ℤ) ∣ 2 * y ∧
    ∀ v, InD n v → Sw n w v x y → ∀ q, phic n v q + (rg n q y - rg n q x) ≤ phic n w q := by
  have h := hw.1
  have gp : ∀ x y, GP n w x y → ∃ x y, x < y ∧
      ¬ Cl n x y ∧ ¬ (2 * n + 2 : ℤ) ∣ 2 * x ∧ ¬ (2 * n + 2 : ℤ) ∣ 2 * y ∧
      ∀ v, InD n v → Sw n w v x y → ∀ q, phic n v q + (rg n q y - rg n q x) ≤ phic n w q := by
    intro x y g
    have := g.xy; have := g.h1; have := g.h2
    exact ⟨x, y, g.xy, g.hc, h.nonfix (by omega), h.nonfix (by omega), fun v _ hS q =>
      cutK hS g.xy g.h1 g.h2 g.G1 g.G2 (g.G3 q)⟩
  by_cases hs : ∀ q i, 2 * dc n w q i ≤ fc n w q
  · obtain ⟨x, y, g⟩ := pairN h hs hne
    exact gp x y g
  push_neg at hs
  obtain ⟨p, i, hi⟩ := hs
  obtain ⟨y, hy, hp⟩ : ∃ y, w y < y ∧ fc n w p < 2 * dc n w p y := by
    have h0 : 0 ≤ fc n w p := sum_nonneg fun _ _ => dc_nonneg _
    have h1 : w i ≠ i := by
      intro h1; unfold dc at hi; rw [h1] at hi; simp at hi; omega
    rcases lt_or_gt_of_ne h1 with c | c
    · exact ⟨i, c, hi⟩
    · exact ⟨-i, by rw [h.odd]; omega, by rwa [dc_cf h _ _ (cl_neg i)]⟩
  by_cases hs : 2 * dc n w y y ≤ fc n w y
  · obtain ⟨x, g⟩ := pairS h hy hp hs
    exact gp x y g
  push_neg at hs
  have hyn := h.nonfix hy.ne
  by_cases hc : (2 * n + 2 : ℤ) ∣ 2 * (y - 1)
  swap
  · refine ⟨y - 1, y, by omega, ?_, hc, hyn, fun v _ hS q => ?_⟩
    · rintro (c | c)
      · have := small c (by omega) (by omega); omega
      · have := (Dvd.intro (n + 1 : ℤ) (by ring) : (2 : ℤ) ∣ 2 * n + 2).trans c; omega
    · by_cases e : rg n q (y - 1) = rg n q y
      · exact cut0 hS e
      · have j := rg_jump e
        rw [phic_congr j, phic_congr j, j, j]
        exact cutE hS (rg_self y) (by omega) hs
  -- a fixed point below `y`
  obtain ⟨c4, c2⟩ := center4 hw hc
  have j1 : ∀ z, rg n (y - 1) z = rg n y z := by
    obtain ⟨k, hk⟩ := hc
    intro z
    rw [← rg_refl, show 1 - (y - 1) = y + (2 * n + 2) * (-k) by linarith, rg_per]
  have r1 := rg_self (n := n) y
  have r2 := rg_self (n := n) (y - 1)
  rw [j1, j1, show y - 1 - 1 = y - 2 by ring] at r2
  have r3 : rg n y (y - 3) = rg n y (y - 2) := by
    have a := rg_shift (n := n) y y (-1)
    have b := rg_mono (n := n) y (show y + (2 * n + 2) * (-1) ≤ y - 3 by omega)
    have c := rg_mono (n := n) y (show y - 3 ≤ y - 2 by omega)
    omega
  have hy3 : w y ≤ y - 3 := by
    have a1 : w (y - 1) = y - 1 := by_contra fun h0 => h.nonfix h0 hc
    have a2 : w y ≠ y - 1 := fun h0 => by have := w.injective (h0.trans a1.symm); omega
    have a3 : w y ≠ y - 2 := by
      intro h0
      have b1 := cf_le1 (dc_cf (q := y) h) dc_nonneg hyn
      have b2 : dc n w y y = 2 := by unfold dc; rw [h0]; omega
      have b3 : fc n w y = ∑ i ∈ Icc (1 : ℤ) n, dc n w y i := rfl
      omega
    omega
  refine ⟨y - 3, y, by omega, ?_, ?_, hyn, fun v hv hS q => ?_⟩
  · rintro (c | c)
    · have := small c (by omega) (by omega); omega
    · have := (Dvd.intro (n + 1 : ℤ) (by ring) : (2 : ℤ) ∣ 2 * n + 2).trans c; omega
  · intro c
    have := dvd_sub hc c
    rw [show 2 * (y - 1) - 2 * (y - 3) = 4 by ring] at this
    have := small this (by omega) (by omega); omega
  · have hC : (∀ z, rg n q z = rg n y z) →
        phic n v q + (rg n q y - rg n q (y - 3)) ≤ phic n w q := by
      intro j
      rw [phic_congr j, phic_congr j, j, j]
      exact cutC hS (by omega) hy3 hs c4 (center4 hv hc).1 (c2 y)
    by_cases e1 : rg n q (y - 1) = rg n q y
    swap
    · exact hC (rg_jump e1)
    by_cases e2 : rg n q (y - 2) = rg n q (y - 1)
    swap
    · refine hC fun z => ?_
      rw [← j1]; exact rg_jump (by rwa [show y - 1 - 1 = y - 2 by ring]) z
    by_cases e3 : rg n q (y - 3) = rg n q (y - 2)
    · exact cut0 hS (by omega)
    have j := rg_jump (n := n) (q := q) (z := y - 2) (by rwa [show y - 2 - 1 = y - 3 by ring])
    have r4 := rg_self (n := n) (y - 2)
    rw [show y - 2 - 1 = y - 3 by ring, ← j, ← j] at r4
    have hs2 := shift2 hn h hyn hc (by have := c2 y; omega)
    rw [← fc_congr j, ← dc_congr j] at hs2
    exact cutE hS (by omega) hy3 hs2

/-! ### The sum over all cuts -/

/-- The sum of the contributions of all cuts. -/
noncomputable def sumc (n : ℕ) (w : Equiv.Perm ℤ) : ℤ := ∑ q ∈ Icc (1 : ℤ) (n + 1), phic n w q

theorem sumc_nonneg (h : InC n w) : 0 ≤ sumc n w :=
  sum_nonneg fun _ _ => (dc_nonneg 0).trans (le_phic2 h 0)

theorem sumc_one : sumc n 1 = 0 := by
  refine sum_eq_zero fun q _ => ?_
  have h0 : ∀ i, dc n 1 q i = 0 := fun i => by unfold dc; simp
  have h1 : fc n 1 q = 0 := sum_eq_zero fun i _ => h0 i
  refine le_antisymm (phic_le InC.one ?_ fun i => (h0 i).le) ((h0 0).ge.trans (le_phic2 InC.one 0))
  rcases bc_cases (n := n) (w := 1) (q := q) with ⟨_, _, c⟩ | c
  · exact absurd (by rw [h1]; exact dvd_zero _) c
  · rw [h1, c]; rfl

theorem Tr.sw {x y : ℤ} (hw : InC n w) (h : Tr n t x y) (hc : ¬ Cl n x y) :
    Sw n w (w * t) x y where
  hu := hw
  hv := hw.mul h.c
  hx := h.nd
  hy := h.symm.nd
  hc := hc
  ex := by rw [Equiv.Perm.mul_apply, h.tx]
  ey := by rw [Equiv.Perm.mul_apply, h.ty]
  eo := fun i a b => by rw [Equiv.Perm.mul_apply, h.fix i a b]

theorem sum_dist (x y : ℤ) :
    ∑ q ∈ Icc (1 : ℤ) (n + 1), ((rg n q y - rg n q x).natAbs : ℤ) = |y - x| := by
  have key : ∀ x y : ℤ, x ≤ y →
      ∑ q ∈ Icc (1 : ℤ) (n + 1), ((rg n q y - rg n q x).natAbs : ℤ) = |y - x| := by
    intro x y h
    rw [abs_of_nonneg (by omega), ← sum_rg (n := n) y, ← sum_rg (n := n) x, ← sum_sub_distrib,
      sum_rg, sum_rg]
    refine sum_congr rfl fun q _ => ?_
    have := rg_mono (n := n) q h
    omega
  rcases le_total x y with h | h
  · exact key x y h
  · rw [abs_sub_comm, ← key y x h]
    exact sum_congr rfl fun q _ => by omega

theorem sumc_low {x y : ℤ} (h : Sw n u v x y) : sumc n u ≤ sumc n v + |y - x| := by
  rw [← sum_dist (n := n), sumc, sumc, ← sum_add_distrib]
  exact sum_le_sum fun q _ => low_cut h

theorem sumc_list (l : List (Equiv.Perm ℤ)) : (∀ t ∈ l, IsTrD n t) → InD n l.prod ∧
    2 * sumc n l.prod ≤ (l.map (dis n)).sum := by
  induction l using List.reverseRecOn with
  | nil => intro _; simp [InD.one, sumc_one]
  | append_singleton l t ih =>
    intro hl
    obtain ⟨h1, h2⟩ := ih fun s hs => hl s (by simp [hs])
    obtain ⟨ht, x, y, a, b, c, d⟩ := hl t (by simp)
    have h : Tr n t x y := ⟨ht.1, a, b, c, d⟩
    have hc := not_cl h ht
    have e : (l ++ [t]).prod = l.prod * t := by simp
    have e' : ((l ++ [t]).map (dis n)).sum = (l.map (dis n)).sum + 2 * |y - x| := by
      simp [h.dis_diff hc]
    rw [e, e']
    have := sumc_low (h.sw h1.1 hc).symm
    exact ⟨h1.mul ht, by linarith⟩

theorem sumc_up (hn : 2 ≤ n) (d : ℕ) : ∀ w, InD n w → sumc n w = d →
    ∃ c, Cost n w c ∧ c ≤ sumc n w := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hw hd
    by_cases hne : ∃ i, w i ≠ i
    swap
    · push_neg at hne
      obtain rfl : w = 1 := by ext i; rw [hne i]; rfl
      exact ⟨0, Cost.one, by rw [sumc_one]⟩
    obtain ⟨x, y, xy, hc, hx, hy, H⟩ := exists_step hn hw hne
    obtain ⟨t, h, ht, hs⟩ := exD hc hx hy
    have hv := hw.mul ht
    have h1 : sumc n (w * t) + (y - x) ≤ sumc n w := by
      rw [← sum_rg (n := n) y, ← sum_rg (n := n) x, ← sum_sub_distrib, sumc, sumc,
        ← sum_add_distrib]
      exact sum_le_sum fun q _ => H _ hv (h.sw hw.1 hc) q
    have h2 := sumc_nonneg hv.1
    obtain ⟨c, c1, c2⟩ := ih (sumc n (w * t)).toNat (by omega) _ hv (by omega)
    have := c1.step h hc hs
    rw [abs_of_pos (by omega)] at this
    exact ⟨_, this, by omega⟩

end Bargain
