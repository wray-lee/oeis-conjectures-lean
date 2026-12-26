import Proofs.BdTerm
import Proofs.BhMain
import Mathlib.Data.Int.LeastGreatest

/-!
# The cost of an element of affine type D

J. B. Lewis and B. E. Tenner, "Bargain hunting in a Coxeter group", Ann. Comb. 28 (2024), 961-976,
arXiv:2302.04404, Conjecture 4.3.
-/

namespace Bargain
open Finset

variable {n : ℕ} {w v t : Equiv.Perm ℤ}

/-- No place of the window is moved up. -/
theorem coreA (hn : 2 ≤ n) (hw : InD n w) (nf : NF n w) (sa : SA n w)
    (IH : ∀ w', InD n w' → dis n w' < dis n w → Mn n w') {a : ℤ} (ha : a ∈ Icc (1 : ℤ) n)
    (h1 : w a < a) (h2 : ∀ i, 1 ≤ i → i < a → w i = i) (hE : ∀ i ∈ Icc (1 : ℤ) n, w i ≤ i) :
    Mn n w := by
  have ha' := mem_Icc.1 ha
  have ho : ∀ i ∈ Icc (1 : ℤ) n, i ≠ a → w i ∈ Icc (1 : ℤ) n := by
    intro i hi hia
    have hi' := mem_Icc.1 hi
    have := hE i hi
    rcases lt_or_eq_of_le this with c | c
    · have := innerA hw.1 nf sa ha h1 h2 hi hia c; exact mem_Icc.2 ⟨by omega, by omega⟩
    · rw [c]; exact hi
  by_cases hT : w a ≤ a - (2 * n + 2) * 2
  · exact tstep hn hw IH ha hT fun i hi hia => by have := mem_Icc.1 (ho i hi hia); omega
  have h4 := crossA hw.1 h1 h2
  have hp := (inD_iff hw.1).1 hw
  rw [sum_one (F := fun r => |w r / (2 * n + 2)|) (G := fun _ => 0) ha
      (fun i hi h => ed0 (ho i hi h)),
    sum_one (F := fun r => |(n + 1 - w r) / (2 * n + 2)|) (G := fun _ => 0) ha
      (fun i hi h => ed0' (ho i hi h))] at hp
  simp only [sum_const_zero, zero_add, sub_zero, even_abs] at hp
  obtain ⟨p1, p2⟩ := hp
  -- the value at `a`
  have h5 : w a < -(2 * n + 2) := by
    by_contra hc
    rw [ediv_val (m := -1) (by linarith) (by linarith)] at p1
    exact absurd p1 (by decide)
  have h6 : w a ≤ n + 1 - (2 * n + 2) * 2 := by
    by_contra hc
    rw [ediv_val (m := 1) (by linarith) (by linarith)] at p2
    exact absurd p2 (by decide)
  obtain ⟨α, hα⟩ : ∃ α, w a = α - (2 * n + 2) * 2 := ⟨w a + (2 * n + 2) * 2, by ring⟩
  have hαn : α ≠ n + 1 := by
    rintro rfl
    have h7 := hw.1.shiftk (n + 1) (-2)
    rw [hw.1.mid] at h7
    have := w.injective (hα.trans (by rw [h7]; ring : _ = w (n + 1 + (2 * n + 2) * -2)))
    linarith
  have hαa : a < α := by linarith
  have hαm : α ∈ Icc (1 : ℤ) n :=
    mem_Icc.2 ⟨by omega, by linarith [lt_of_le_of_ne (by linarith : α ≤ n + 1) hαn]⟩
  have hα' := mem_Icc.1 hαm
  have hβ := mem_Icc.1 (ho α hαm hαa.ne')
  have hβα : w α ≠ α := by
    intro h7
    have h8 := hw.1.shiftk α (-2)
    rw [h7] at h8
    have := w.injective (hα.trans (by rw [h8]; ring : _ = w (α + (2 * n + 2) * -2)))
    linarith
  obtain ⟨w1, a1, a2, a3, a4, a5⟩ := wstep hw ha hαm hαa.ne 1 (-1) (Or.inl rfl)
  obtain ⟨w2, b1, b2, b3, b4, b5⟩ := wstep a1 ha hαm hαa.ne (-1) 0 (Or.inr rfl)
  obtain ⟨w3, c1, c2, c3, c4, c5⟩ := wstep b1 ha hαm hαa.ne (-1) 1 (Or.inr rfl)
  have e1 : w3 a = w α := by rw [c2, b3, a2]; ring
  have e2 : w3 α = α := by rw [c3, b2, a3, hα]; ring
  have e3 : ∀ i ∈ Icc (1 : ℤ) n, i ≠ a → i ≠ α → w3 i = w i := fun i hi q1 q2 => by
    rw [c4 i hi q1 q2, b4 i hi q1 q2, a4 i hi q1 q2]
  have hin : ∀ i ∈ Icc (1 : ℤ) n, w3 i ∈ Icc (1 : ℤ) n := by
    intro i hi
    by_cases q1 : i = a
    · rw [q1, e1]; exact ho α hαm hαa.ne'
    by_cases q2 : i = α
    · rw [q2, e2]; exact hαm
    rw [e3 i hi q1 q2]; exact ho i hi q1
  have dn := dis_nn (n := n) (w := w3)
  obtain ⟨c, d1, d2⟩ := inner (dis n w3).toNat w3 c1 (by omega) hin
  have d3 := inner_two hin ha
  have d4 := dis2 ha hαm hαa.ne e3
  have d5 : 0 < |w α - α| := abs_pos.2 (sub_ne_zero.2 hβα)
  rw [e1] at d3
  rw [e1, e2, sub_self, abs_zero, abs_of_neg (by linarith : w a - a < 0)] at d4
  have d6 := a5 _ (b5 _ (c5 c d1))
  rw [abs_of_neg (by linarith : 1 * α + (2 * n + 2 : ℤ) * -1 - a < 0),
    abs_of_neg (by linarith : -1 * α + (2 * n + 2 : ℤ) * 0 - a < 0),
    abs_of_pos (by linarith : 0 < -1 * α + (2 * n + 2 : ℤ) * 1 - a)] at d6
  exact Mn.lt d6 (by linarith)

/-- Some place is moved up, but only by less than one translation. -/
theorem coreB (hn : 2 ≤ n) (hw : InD n w) (nf : NF n w) (sa : SA n w) (se : SA n (fl n w))
    (IH : ∀ w', InD n w' → dis n w' < dis n w → Mn n w') {a b : ℤ} (ha : a ∈ Icc (1 : ℤ) n)
    (h1 : w a < a) (h2 : ∀ i, 1 ≤ i → i < a → w i = i) (hb : b ∈ Icc (1 : ℤ) n)
    (g1 : b < w b) (g2 : ∀ i, b < i → i ≤ n → w i = i) (g3 : w b < 2 * n + 2) :
    Mn n w := by
  have ha' := mem_Icc.1 ha
  have hb' := mem_Icc.1 hb
  have hab : a < b := by
    rcases lt_trichotomy a b with c | c | c
    · exact c
    · subst c; omega
    · have := h2 b hb'.1 c; omega
  have fa : n + 1 - b ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨by omega, by omega⟩
  have f1 : fl n w (n + 1 - b) < n + 1 - b := by
    rw [fl_apply, show (n + 1 - (n + 1 - b) : ℤ) = b by ring]; omega
  have f2 : ∀ i, 1 ≤ i → i < n + 1 - b → fl n w i = i := fun i i1 i2 => by
    rw [fl_apply, g2 (n + 1 - i) (by omega) (by omega)]; ring
  have ho : ∀ i ∈ Icc (1 : ℤ) n, i ≠ a → i ≠ b → w i ∈ Icc (1 : ℤ) n := by
    intro i hi hia hib
    have hi' := mem_Icc.1 hi
    rcases lt_trichotomy (w i) i with c | c | c
    · have := innerA hw.1 nf sa ha h1 h2 hi hia c; exact mem_Icc.2 ⟨by omega, by omega⟩
    · rw [c]; exact hi
    · have := innerA hw.1.fl nf.fl se fa f1 f2 (h := n + 1 - i) (mem_Icc.2 ⟨by omega, by omega⟩)
        (by omega) (by rw [fl_apply, show (n + 1 - (n + 1 - i) : ℤ) = i by ring]; omega)
      rw [fl_apply, show (n + 1 - (n + 1 - i) : ℤ) = i by ring] at this
      exact mem_Icc.2 ⟨by omega, by omega⟩
  by_cases hT : w a ≤ a - (2 * n + 2) * 2
  · refine tstep hn hw IH ha hT fun i hi hia => ?_
    by_cases hib : i = b
    · rw [hib]; omega
    · have := mem_Icc.1 (ho i hi hia hib); omega
  have h4 := crossA hw.1 h1 h2
  have g4 := crossA hw.1.fl f1 f2
  rw [fl_apply, show (n + 1 - (n + 1 - b) : ℤ) = b by ring] at g4
  have hp := (inD_iff hw.1).1 hw
  rw [sum_two (F := fun r => |w r / (2 * n + 2)|) (G := fun _ => 0) ha hb hab.ne
      (fun i hi h h' => ed0 (ho i hi h h')),
    sum_two (F := fun r => |(n + 1 - w r) / (2 * n + 2)|) (G := fun _ => 0) ha hb hab.ne
      (fun i hi h h' => ed0' (ho i hi h h')),
    ediv_val (z := w b) (m := 0) (by linarith) (by linarith),
    ediv_val (z := n + 1 - w b) (m := -1) (by linarith) (by linarith)] at hp
  simp only [sum_const_zero, zero_add, sub_zero, abs_zero, add_zero, even_abs, abs_neg,
    abs_one] at hp
  obtain ⟨p1, p2⟩ := hp
  have h5 : w a < -(2 * n + 2) := by
    by_contra hc
    rw [ediv_val (m := -1) (by linarith) (by linarith)] at p1
    exact absurd p1 (by decide)
  have h6 : n + 1 - (2 * n + 2) * 2 < w a := by
    by_contra hc
    rw [ediv_val (m := 2) (by linarith) (by linarith)] at p2
    exact absurd p2 (by decide)
  obtain ⟨α, hα⟩ : ∃ α, w a = -α - (2 * n + 2) := ⟨-w a - (2 * n + 2), by ring⟩
  obtain ⟨β, hβ⟩ : ∃ β, w b = 2 * n + 2 - β := ⟨2 * n + 2 - w b, by ring⟩
  have hαa : a ≤ α := by
    by_contra hc
    have h7 := hw.1.shiftk (-α) (-1)
    rw [hw.1.odd, h2 α (by linarith) (by linarith)] at h7
    have := w.injective (hα.trans (by rw [h7]; ring : _ = w (-α + (2 * n + 2) * -1)))
    linarith
  obtain ⟨w1, a1, a2, a3, a4, a5⟩ := wstep hw ha hb hab.ne 1 (-1) (Or.inl rfl)
  obtain ⟨w2, b1, b2, b3, b4, b5⟩ := wstep a1 ha hb hab.ne (-1) 0 (Or.inr rfl)
  have e1 : w2 a = α := by rw [b2, a3, hα]; ring
  have e2 : w2 b = β := by rw [b3, a2, hβ]; ring
  have e3 : ∀ i ∈ Icc (1 : ℤ) n, i ≠ a → i ≠ b → w2 i = w i := fun i hi q1 q2 => by
    rw [b4 i hi q1 q2, a4 i hi q1 q2]
  have hin : ∀ i ∈ Icc (1 : ℤ) n, w2 i ∈ Icc (1 : ℤ) n := by
    intro i hi
    by_cases q1 : i = a
    · rw [q1, e1]; exact mem_Icc.2 ⟨by linarith, by linarith⟩
    by_cases q2 : i = b
    · rw [q2, e2]; exact mem_Icc.2 ⟨by linarith, by linarith⟩
    rw [e3 i hi q1 q2]; exact ho i hi q1 q2
  have dn := dis_nn (n := n) (w := w2)
  obtain ⟨c, d1, d2⟩ := inner (dis n w2).toNat w2 b1 (by omega) hin
  have d4 := dis2 ha hb hab.ne e3
  have d5 := dis_ge2 (w := w) ha hb hab.ne
  rw [e1, e2, abs_of_neg (by linarith : w a - a < 0), abs_of_pos (by linarith : 0 < w b - b),
    abs_of_nonneg (by linarith : 0 ≤ α - a), abs_of_nonpos (by linarith : β - b ≤ 0)] at d4
  rw [abs_of_neg (by linarith : w a - a < 0), abs_of_pos (by linarith : 0 < w b - b)] at d5
  have d6 := a5 _ (b5 c d1)
  rw [abs_of_neg (by linarith : 1 * b + (2 * n + 2 : ℤ) * -1 - a < 0),
    abs_of_neg (by linarith : -1 * b + (2 * n + 2 : ℤ) * 0 - a < 0)] at d6
  exact Mn.lt d6 (by linarith)

theorem main (hn : 2 ≤ n) (d : ℕ) : ∀ w, InD n w → dis n w = d → Mn n w := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hw hd
    have IH : ∀ w', InD n w' → dis n w' < dis n w → Mn n w' := fun w' h h' => by
      have := dis_nn (n := n) (w := w')
      exact ih (dis n w').toNat (by omega) w' h (by omega)
    have IH' : ∀ w', InD n w' → dis n w' < dis n (fl n w) → Mn n w' := by rwa [dis_fl]
    by_cases hf : ∀ i ∈ Icc (1 : ℤ) n, w i = i
    · obtain rfl : w = 1 := ext_win hw.1 InC.one hf
      refine ⟨0, Cost.one, by rw [dis_one], fun _ => ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩, 0, ?_, ?_⟩⟩
      · simp
      · intro j _ _; rfl
    by_cases nf : NF n w
    swap
    · unfold NF at nf
      push_neg at nf
      obtain ⟨x, y, h1, h2, h3, h4, _⟩ := nf
      obtain ⟨w', a1, a2, a3⟩ := fstep hw h1 h2 h3 h4
      obtain ⟨c, b1, b2, _⟩ := IH w' a1 (by omega)
      exact Mn.lt (a3 c b1) (by omega)
    by_cases sa : SA n w
    swap
    · unfold SA at sa
      push_neg at sa
      obtain ⟨h, h', h1, h2, h3, h4, h5, _⟩ := sa
      exact sgn hw IH h1 h2 h3 h4 h5
    by_cases se : SA n (fl n w)
    swap
    · unfold SA at se
      push_neg at se
      obtain ⟨h, h', h1, h2, h3, h4, h5, _⟩ := se
      exact (sgn hw.fl IH' h1 h2 h3 h4 h5).fl
    have se' : SA n (fl n (fl n w)) := by rwa [fl_fl]
    obtain ⟨a, ha, ha1, ha2⟩ := first_nf hf
    obtain ⟨b, hb, hb1, hb2⟩ := last_nf hf
    have ha' := mem_Icc.1 ha
    have hb' := mem_Icc.1 hb
    have fa : n + 1 - b ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨by omega, by omega⟩
    have fb : n + 1 - a ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨by omega, by omega⟩
    have fva : fl n w (n + 1 - b) = n + 1 - w b := by
      rw [fl_apply, show (n + 1 - (n + 1 - b) : ℤ) = b by ring]
    have fvb : fl n w (n + 1 - a) = n + 1 - w a := by
      rw [fl_apply, show (n + 1 - (n + 1 - a) : ℤ) = a by ring]
    have f1 : ∀ i, 1 ≤ i → i < n + 1 - b → fl n w i = i := fun i i1 i2 => by
      rw [fl_apply, hb2 (n + 1 - i) (by omega) (by omega)]; ring
    have f2 : ∀ i, n + 1 - a < i → i ≤ n → fl n w i = i := fun i i1 i2 => by
      rw [fl_apply, ha2 (n + 1 - i) (by omega) (by omega)]; ring
    rcases lt_or_gt_of_ne ha1 with hA | hA
    · by_cases hE : ∀ i ∈ Icc (1 : ℤ) n, w i ≤ i
      · exact coreA hn hw nf sa IH ha hA ha2 hE
      push_neg at hE
      obtain ⟨e, he, he1⟩ := hE
      have he' := mem_Icc.1 he
      have hB : b < w b := by
        by_contra hc
        have : e ≤ b := by
          by_contra hd'; have := hb2 e (by omega) he'.2; omega
        rcases lt_or_eq_of_le this with h | rfl
        · exact nf.ea he'.1 h hb'.2 he1 (by omega)
        · omega
      by_cases hN : w b < 2 * n + 2
      · exact coreB hn hw nf sa se IH ha hA ha2 hb hB hb2 hN
      have hab : a ≠ b := by rintro rfl; omega
      have hM : -(n + 1 : ℤ) < w a := by
        by_contra hc
        have hs := hw.1.shiftk b (-1)
        have s1 : w (b - (2 * n + 2)) = w b - (2 * n + 2) := by
          rw [show b - (2 * n + 2 : ℤ) = b + (2 * n + 2) * -1 by ring, hs]; ring
        have s2 : w (a + (2 * n + 2)) = w a + (2 * n + 2) := hw.1.shift a
        refine nf (b - (2 * n + 2)) a (by omega)
          (fun c => ncl ha hb hab (Cl.symm (Cl.trans (Or.inl ⟨1, by ring⟩) c))) ?_ ?_
        · rw [s1]
          by_contra hd'
          have : w (b - (2 * n + 2)) = b - (2 * n + 2) ∨ w b = 2 * n + 2 := by
            by_cases h0 : w b = 2 * n + 2
            · exact Or.inr h0
            · left
              exact w.injective (by
                rw [s1]; exact ha2 _ (by omega) (by omega))
          rcases this with h | h
          · omega
          · have h0 := hw.1.shift 0
            rw [hw.1.zero, zero_add] at h0
            have := w.injective (h.trans h0.symm); omega
        · by_contra hd'
          have : w (a + (2 * n + 2)) = a + (2 * n + 2) ∨ w a + (2 * n + 2) = n + 1 := by
            by_cases h0 : w a + (2 * n + 2) = n + 1
            · exact Or.inr h0
            · left
              exact w.injective (by
                rw [s2]; exact hb2 _ (by omega) (by omega))
          rcases this with h | h
          · omega
          · have h0 := hw.1.mid
            have := w.injective ((s2.trans h).trans h0.symm); omega
      exact (coreB hn hw.fl nf.fl se se' IH' fa (by omega) f1 fb (by omega) f2 (by omega)).fl
    · have hE : ∀ i ∈ Icc (1 : ℤ) n, i ≤ w i := by
        intro i hi
        have hi' := mem_Icc.1 hi
        by_contra hc
        have : a ≤ i := by
          by_contra hd'; have := ha2 i hi'.1 (by omega); omega
        rcases lt_or_eq_of_le this with h | rfl
        · exact nf.ea ha'.1 h hi'.2 hA (by omega)
        · omega
      have := hE b hb
      refine (coreA hn hw.fl nf.fl se IH' fa (by omega) f1 fun i hi => ?_).fl
      have hi' := mem_Icc.1 hi
      have := hE (n + 1 - i) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [fl_apply]; omega

theorem costZ {l : List (Equiv.Perm ℤ)} (h : ∀ t ∈ l, IsTrD n t) :
    ∃ c : ℤ, (l.map (dis n)).sum = 2 * c := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons t l ih =>
    obtain ⟨c, hc⟩ := ih fun s hs => h s (by simp [hs])
    obtain ⟨ht, x, y, a, b, c', d⟩ := h t (by simp)
    have hT : Tr n t x y := ⟨ht.1, a, b, c', d⟩
    exact ⟨|y - x| + c, by rw [List.map_cons, List.sum_cons, hc, hT.dis_diff (not_cl hT ht)]; ring⟩

/-- **Conjecture 4.3 of Lewis and Tenner.** For every element `w` of affine type D, the minimal cost
`m` of a factorization of `w` into transpositions satisfies `dis(w) / 2 ≤ m ≤ dis(w)`, and
`m = dis(w)` if and only if the window of `w` is `[1, ..., i - 1, i + 2k(2n + 2), i + 1, ..., n]`. -/
theorem affine_D_cost (hn : 2 ≤ n) (hw : InD n w) : ∃ m : ℚ,
    IsLeast {c : ℚ | ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsTrD n t) ∧ l.prod = w ∧ cost n l = c} m ∧
    (dis n w : ℚ) / 2 ≤ m ∧ m ≤ dis n w ∧
    (m = dis n w ↔ ∃ i ∈ Icc (1 : ℤ) n, ∃ k : ℤ, w i = i + 2 * k * (2 * n + 2) ∧
      ∀ j ∈ Icc (1 : ℤ) n, j ≠ i → w j = j) := by
  have dn := dis_nn (n := n) (w := w)
  obtain ⟨c, h1, h2, h3⟩ := main hn (dis n w).toNat w hw (by omega)
  obtain ⟨m, m1, m2⟩ := Int.exists_least_of_bdd (P := Cost n w)
    ⟨0, fun z hz => by have := hz.low.2.2; omega⟩ ⟨c, h1⟩
  obtain ⟨_, l1, l2⟩ := m1.low
  have mc := m2 c h1
  refine ⟨m, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨l, a1, a2, a3⟩ := m1
    exact ⟨l, a1, a2, by rw [cost_eq, a3]; push_cast; ring⟩
  · rintro _ ⟨l, a1, a2, rfl⟩
    obtain ⟨c', hc⟩ := costZ a1
    have := m2 c' ⟨l, a1, a2, hc⟩
    rw [cost_eq, hc]; push_cast
    have : (m : ℚ) ≤ c' := by exact_mod_cast this
    linarith
  · have : (dis n w : ℚ) ≤ 2 * m := by exact_mod_cast l2
    linarith
  · exact_mod_cast mc.trans h2
  · constructor
    · intro h
      have h : m = dis n w := by exact_mod_cast h
      obtain ⟨i, hi, k, a, b⟩ := h3 (by omega)
      exact ⟨i, hi, k, by rw [a]; ring, b⟩
    · rintro ⟨i, hi, k, a, b⟩
      have e : dis n w = |w i - i| := by
        have := sum_one (F := fun j => |w j - j|) (G := fun _ => 0) hi
          fun j hj h => by simp only [b j hj h, sub_self, abs_zero]
        unfold dis; rw [this]; simp
      have := l1 i
      have : m = dis n w := by omega
      rw [this]

/-- The elements in the equality case have cost `2 |k| (2 n + 2)`. -/
theorem dis_special {i k : ℤ} (hi : i ∈ Icc (1 : ℤ) n) (h : w i = i + 2 * k * (2 * n + 2))
    (h' : ∀ j ∈ Icc (1 : ℤ) n, j ≠ i → w j = j) : dis n w = 2 * |k| * (2 * n + 2) := by
  have := sum_one (F := fun j => |w j - j|) (G := fun _ => 0) hi
    fun j hj h => by simp only [h' j hj h, sub_self, abs_zero]
  unfold dis
  rw [this, h, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * n + 2)]
  simp

end Bargain
