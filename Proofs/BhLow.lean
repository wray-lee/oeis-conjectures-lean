import Proofs.BhBase

/-!
# The lower bound

`phi n w` is the total displacement plus twice the number of bad places.  Multiplication by a
transposition `t` changes `phi` by at most `dis n t`.
-/

namespace Bargain
open Finset

variable {n : ℕ} {w v t : Equiv.Perm ℤ}

/-- The number of negative values at the places `1, ..., j`. -/
def nc (w : Equiv.Perm ℤ) (j : ℤ) : ℤ := ∑ i ∈ Icc (1 : ℤ) j, if w i < 0 then 1 else 0

/-- `w` preserves the interval `[-j, j]`. -/
def Pres (w : Equiv.Perm ℤ) (j : ℤ) : Prop := ∀ i, |w i| ≤ j ↔ |i| ≤ j

/-- A bad place: `w` preserves `[-j, j]`, and has an odd number of negative values on `[1, j]`. -/
structure Bad (n : ℕ) (w : Equiv.Perm ℤ) (j : ℤ) : Prop where
  l : 1 ≤ j
  u : j ≤ n - 1
  p : Pres w j
  o : Odd (nc w j)

open Classical in
/-- The set of bad places. -/
noncomputable def badS (n : ℕ) (w : Equiv.Perm ℤ) : Finset ℤ :=
  (Icc (1 : ℤ) (n - 1)).filter (Bad n w)

theorem mem_badS {j : ℤ} : j ∈ badS n w ↔ Bad n w j := by
  classical
  simp only [badS, mem_filter, mem_Icc]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.l, h.u⟩, h⟩⟩

/-- Twice the cost. -/
noncomputable def phi (n : ℕ) (w : Equiv.Perm ℤ) : ℤ := dis n w + 2 * #(badS n w)

theorem pres_of (h : InC n w) {j : ℤ} (hj : ∀ i ∈ Icc (1 : ℤ) j, |w i| ≤ j) : Pres w j := by
  have h1 : ∀ i, |i| ≤ j → |w i| ≤ j := by
    intro i hi
    rcases lt_trichotomy i 0 with h0 | rfl | h0
    · have := hj (-i) (mem_Icc.2 ⟨by omega, by rwa [abs_of_neg h0] at hi⟩)
      rwa [h.odd, abs_neg] at this
    · rwa [h.zero]
    · exact hj i (mem_Icc.2 ⟨by omega, by rwa [abs_of_pos h0] at hi⟩)
  intro i
  refine ⟨fun hi => ?_, h1 i⟩
  have hs : (Icc (-j) j).image w ⊆ Icc (-j) j := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hk
    exact mem_Icc.2 (abs_le.1 (h1 m (abs_le.2 (mem_Icc.1 hm))))
  have he := eq_of_subset_of_card_le hs (by rw [card_image_of_injective _ w.injective])
  have : w i ∈ (Icc (-j) j).image w := by rw [he]; exact mem_Icc.2 (abs_le.1 hi)
  obtain ⟨m, hm, e⟩ := mem_image.1 this
  rw [← w.injective e]; exact abs_le.2 (mem_Icc.1 hm)

theorem exists_out (h : InC n w) {j : ℤ} (hj : ¬ Pres w j) : ∃ x ∈ Icc (1 : ℤ) j, j < |w x| := by
  by_contra hc
  push_neg at hc
  exact hj (pres_of h hc)

theorem pres_cancel {j : ℤ} (h : Pres (w * t) j) (h' : Pres t j) : Pres w j := by
  intro i
  obtain ⟨k, rfl⟩ := t.surjective i
  rw [h' k]; exact h k

theorem cl_abs {a b : ℤ} (ha : |a| ≤ n) (hb : |b| ≤ n) (h : Cl n a b) : |a| = |b| := by
  rw [abs_le] at ha hb
  rcases h with h | h
  · have := small h (by omega) (by omega)
    rw [show a = b by omega]
  · have := small h (by omega) (by omega)
    rw [show a = -b by omega, abs_neg]

theorem tri (n : ℕ) (m : ℤ) :
    m = 0 ∨ (2 * n + 2 : ℤ) * m ≤ -(2 * n + 2) ∨ (2 * n + 2 : ℤ) ≤ (2 * n + 2) * m := by
  rcases lt_trichotomy m 0 with h | h | h
  · right; left; nlinarith
  · left; exact h
  · right; right; nlinarith

/-- A sign change at one place is not in type B. -/
theorem not_flip {x : ℤ} (h : Tr n t x (-x)) (hx : x ∈ Icc (1 : ℤ) n) (ht : InB n t) : False := by
  rw [mem_Icc] at hx
  have : {i : ℤ | 0 < i ∧ t i < 0} = {x} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, h1⟩
      by_cases hc : Cl n i x
      · rcases hc with ⟨m, hm⟩ | ⟨m, hm⟩
        · have e : i = x + (2 * n + 2) * m := by linarith
          rw [e, h.c.shiftk, h.tx] at h1
          rcases tri n m with rfl | c | c
          · simpa using e
          · omega
          · omega
        · have e : i = -x + (2 * n + 2) * m := by linarith
          rw [e, h.c.shiftk, h.ty] at h1
          rcases tri n m with rfl | c | c <;> omega
      · rw [h.fix i hc (fun c => hc (c.trans (Or.inr ⟨0, by ring⟩)))] at h1; omega
    · rintro rfl; rw [h.tx]; omega
  have h2 := ht.2
  rw [this, Set.ncard_singleton] at h2
  exact absurd h2 (by decide)

theorem nc_congr {j : ℤ} (h : ∀ i ∈ Icc (1 : ℤ) j, (w i < 0 ↔ v i < 0)) : nc w j = nc v j :=
  sum_congr rfl fun i hi => by simp only [h i hi]

/-- Places that become bad. -/
theorem newbad {x y j : ℤ} (hw : InC n w) (h : Tr n t x y) (ht : InB n t) (hx : x ∈ Icc (1 : ℤ) n)
    (k : ℤ) (hk : ¬ Cl n x y → |y + (2 * n + 2) * k| ≤ n) (hb : Bad n (w * t) j) :
    Bad n w j ∨ (x ≤ j ∧ j < |y| ∧ |w y| ≤ j) ∨
      (¬ Cl n x y ∧ |y + (2 * n + 2) * k| ≤ j ∧ j < |x + (2 * n + 2) * k| ∧
        |w (x + (2 * n + 2) * k)| ≤ j) := by
  have hx' := mem_Icc.1 hx
  have hjn := hb.u
  have hj1 := hb.l
  have xa : |x| = x := abs_of_pos (by omega)
  -- if t fixes the places 1, ..., j, then nothing changes
  have fixed : (∀ i ∈ Icc (1 : ℤ) j, t i = i) → Bad n w j := by
    intro hf
    refine ⟨hb.l, hb.u, pres_cancel hb.p (pres_of h.c fun i hi => ?_), ?_⟩
    · rw [hf i hi]; have := mem_Icc.1 hi; rw [abs_of_pos (by omega)]; exact this.2
    · have := hb.o
      rwa [nc_congr (v := w)] at this
      intro i hi; rw [Equiv.Perm.mul_apply, hf i hi]
  have hyn : Cl n y (y + (2 * n + 2) * k) := Or.inl ⟨-k, by ring⟩
  have hxn : Cl n x (x + (2 * n + 2) * k) := Or.inl ⟨-k, by ring⟩
  by_cases hxj : x ≤ j
  · by_cases hyj : |y| ≤ j
    · left
      by_cases hc : Cl n x y
      · exfalso
        have e := cl_abs (by rw [xa]; exact hx'.2) (by omega) hc
        have hy : y = -x := by
          have := h.ne
          rcases abs_cases y with ⟨a, _⟩ | ⟨a, _⟩ <;> omega
        subst hy
        exact not_flip h hx ht
      · have hy0 : y ≠ 0 := by
          rintro rfl; have := h.ty; rw [h.c.zero] at this; omega
        have hya : |y| ∈ Icc (1 : ℤ) j := mem_Icc.2 ⟨by have := abs_pos.2 hy0; omega, hyj⟩
        have cya : Cl n |y| y := by
          rcases abs_cases y with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a]
          · left; simp
          · right; simp
        have hne : x ≠ |y| := by rintro e; rw [← e] at cya; exact hc cya
        have tya : |t (|y|)| = x := by
          rcases abs_cases y with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a]
          · rw [h.ty, xa]
          · rw [h.c.odd, h.ty, abs_neg, xa]
        have off : ∀ i ∈ Icc (1 : ℤ) j, i ≠ x → i ≠ |y| → t i = i := by
          intro i hi h1 h2
          have hi' := mem_Icc.1 hi
          have ia : |i| = i := abs_of_pos (by omega)
          refine h.fix i (fun c => h1 ?_) (fun c => h2 ?_)
          · have := cl_abs (by omega) (by omega) c; omega
          · have := cl_abs (by omega) (by omega) c; omega
        have tp : Pres t j := by
          refine pres_of h.c fun i hi => ?_
          by_cases h1 : i = x
          · rw [h1, h.tx]; exact hyj
          by_cases h2 : i = |y|
          · rw [h2, tya]; exact hxj
          rw [off i hi h1 h2]; have := mem_Icc.1 hi; rw [abs_of_pos (by omega)]; exact this.2
        refine ⟨hb.l, hb.u, pres_cancel hb.p tp, ?_⟩
        have hn := hb.o
        unfold nc at hn ⊢
        rw [sum_two (G := fun i => if w i < 0 then 1 else 0) (mem_Icc.2 ⟨hx'.1, hxj⟩) hya hne] at hn
        · have wx := hw.ne_zero (show x ≠ 0 by omega)
          have wy := hw.ne_zero hy0
          simp only [Equiv.Perm.mul_apply, h.tx] at hn
          rcases abs_cases y with ⟨a, _⟩ | ⟨a, _⟩
          · simp only [a, h.ty] at hn
            rw [Int.odd_iff] at hn ⊢; omega
          · simp only [a, h.c.odd, h.ty, hw.odd] at hn
            rw [Int.odd_iff] at hn ⊢
            split_ifs at hn <;> omega
        · intro i hi h1 h2
          rw [Equiv.Perm.mul_apply, off i hi h1 h2]
    · right; left
      refine ⟨hxj, by omega, ?_⟩
      have := (hb.p x).2 (by omega)
      rwa [Equiv.Perm.mul_apply, h.tx] at this
  · have nx : ∀ i ∈ Icc (1 : ℤ) j, ¬ Cl n i x := by
      intro i hi c
      have hi' := mem_Icc.1 hi
      have := cl_unique (mem_Icc.2 ⟨hi'.1, by omega⟩) hx c
      omega
    by_cases hc : Cl n x y
    · left
      exact fixed fun i hi => h.fix i (nx i hi) fun c => nx i hi (c.trans hc.symm)
    · have hk := hk hc
      by_cases hyj : |y + (2 * n + 2) * k| ≤ j
      · right; right
        refine ⟨hc, hyj, ?_, ?_⟩
        · by_contra hle
          have := cl_abs (by omega) (by omega) hxn
          omega
        · have := (hb.p _).2 hyj
          rwa [Equiv.Perm.mul_apply, (h.shift k).ty] at this
      · left
        refine fixed fun i hi => h.fix i (nx i hi) fun c => ?_
        have hi' := mem_Icc.1 hi
        have ia : |i| = i := abs_of_pos (by omega)
        have := cl_abs (by omega) hk (c.trans hyn)
        omega

theorem tri3 (p q r : ℤ) :
    2 * ((|r| - max |p| |q|).toNat : ℤ) ≤ |q - r| + |r - p| - |q - p| := by
  rcases abs_cases r with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases p with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
  rcases abs_cases q with ⟨a3, _⟩ | ⟨a3, _⟩ <;> rcases abs_cases (q - r) with ⟨a4, _⟩ | ⟨a4, _⟩ <;>
  rcases abs_cases (r - p) with ⟨a5, _⟩ | ⟨a5, _⟩ <;>
  rcases abs_cases (q - p) with ⟨a6, _⟩ | ⟨a6, _⟩ <;>
  rw [a1, a2, a3, a4, a5, a6] <;> omega

/-- A transposition can be described with its first point in the window. -/
theorem Tr.norm {x y : ℤ} (h : Tr n t x y) : ∃ a ∈ Icc (1 : ℤ) n, ∃ b, Tr n t a b := by
  obtain ⟨r, hr, k, e | e⟩ := exists_rep h.nd
  · refine ⟨r, hr, y + (2 * n + 2) * -k, ?_⟩
    have := h.shift (-k)
    rwa [show x + (2 * n + 2) * -k = r by rw [e]; ring] at this
  · refine ⟨r, hr, -(y + (2 * n + 2) * -k), ?_⟩
    have := (h.shift (-k)).neg
    rwa [show -(x + (2 * n + 2) * -k) = r by rw [e]; ring] at this

/-- The lower bound for one step. -/
theorem phi_mul (hw : InC n w) (ht : IsTransp n t) : phi n (w * t) ≤ phi n w + dis n t := by
  obtain ⟨hB, x', y', hne, h1, h2, h3⟩ := ht
  obtain ⟨x, hx, y, h⟩ := Tr.norm ⟨hB.1, hne, h1, h2, h3⟩
  have hx' := mem_Icc.1 hx
  have xa : |x| = x := abs_of_pos (by omega)
  obtain ⟨s, hs, k', e⟩ := exists_rep h.symm.nd
  have hs' := mem_Icc.1 hs
  have hk : |y + (2 * n + 2) * (-k')| ≤ n := by
    rcases e with e | e <;> rw [e, abs_le] <;> constructor <;> linarith
  generalize -k' = k at hk
  have t1 := tri3 x (w y) y
  have t2 := tri3 (y + (2 * n + 2) * k) (w (x + (2 * n + 2) * k)) (x + (2 * n + 2) * k)
  rw [hw.shiftk] at t2
  rw [show w x + (2 * n + 2) * k - (x + (2 * n + 2) * k) = w x - x by ring,
    show x + (2 * n + 2) * k - (y + (2 * n + 2) * k) = x - y by ring,
    show w x + (2 * n + 2) * k - (y + (2 * n + 2) * k) = w x - y by ring, ← hw.shiftk] at t2
  have sub := abs_sub_comm x y
  unfold phi
  by_cases hc : Cl n x y
  · have hs : badS n (w * t) ⊆ badS n w ∪ Ico (max |x| |w y|) |y| := by
      intro j hj
      rw [mem_union, mem_badS, mem_Ico]
      rcases newbad hw h hB hx k (fun a => absurd hc a) (mem_badS.1 hj) with a | a | a
      · exact Or.inl a
      · right; rw [xa]; exact ⟨max_le a.1 a.2.2, a.2.1⟩
      · exact absurd hc a.1
    have := (card_le_card hs).trans (card_union_le _ _)
    rw [Int.card_Ico] at this
    rw [dis_same hw h hc, h.dis_same hc]
    have := abs_class hw hc
    omega
  · have hs : badS n (w * t) ⊆ (badS n w ∪ Ico (max |x| |w y|) |y|) ∪
        Ico (max |y + (2 * n + 2) * k| |w (x + (2 * n + 2) * k)|) |x + (2 * n + 2) * k| := by
      intro j hj
      rw [mem_union, mem_union, mem_badS, mem_Ico, mem_Ico]
      rcases newbad hw h hB hx k (fun _ => hk) (mem_badS.1 hj) with a | a | a
      · exact Or.inl (Or.inl a)
      · left; right; rw [xa]; exact ⟨max_le a.1 a.2.2, a.2.1⟩
      · right; exact ⟨max_le a.2.1 a.2.2.2, a.2.2.1⟩
    have := (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [Int.card_Ico, Int.card_Ico] at this
    rw [dis_diff hw h hc, h.dis_diff hc]
    omega

theorem not_bad_one {j : ℤ} : ¬ Bad n 1 j := by
  intro h
  have h1 := h.o
  have : nc 1 j = 0 := sum_eq_zero fun i hi => by
    have := mem_Icc.1 hi
    simp; omega
  rw [this] at h1; exact absurd h1 (by decide)

theorem phi_one : phi n 1 = 0 := by
  have : badS n 1 = ∅ := by
    ext j; simp [mem_badS, not_bad_one]
  simp [phi, dis_one, this]

theorem InC.prod {l : List (Equiv.Perm ℤ)} (h : ∀ t ∈ l, IsTransp n t) : InC n l.prod := by
  induction l with
  | nil => exact InC.one
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).1.1.mul (ih fun t ht => h t (by simp [ht]))

/-- The lower bound for a product. -/
theorem lower (l : List (Equiv.Perm ℤ)) (h : ∀ t ∈ l, IsTransp n t) :
    phi n l.prod ≤ (l.map (dis n)).sum := by
  induction l using List.reverseRecOn with
  | nil => simp [phi_one]
  | append_singleton l a ih =>
    have h1 : ∀ t ∈ l, IsTransp n t := fun t ht => h t (by simp [ht])
    have := phi_mul (InC.prod h1) (h a (by simp))
    have := ih h1
    simp only [List.prod_append, List.prod_singleton, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_singleton]
    linarith

end Bargain
