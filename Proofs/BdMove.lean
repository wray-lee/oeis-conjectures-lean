import Proofs.BdBase

/-!
# Affine type D: factorizations and the moves for the upper bound
-/

namespace Bargain
open Finset

variable {n : ℕ} {w v t : Equiv.Perm ℤ}

/-- The transpositions of affine type D: elements that exchange two different integers `x`, `y` and
fix all integers outside the symmetry classes of `x` and `y`. -/
def IsTrD (n : ℕ) (t : Equiv.Perm ℤ) : Prop :=
  InD n t ∧ ∃ x y : ℤ, x ≠ y ∧ t x = y ∧ t y = x ∧ ∀ i, ¬ Cl n i x → ¬ Cl n i y → t i = i

theorem Tr.fl {x y : ℤ} (h : Tr n t x y) : Tr n (fl n t) (n + 1 - x) (n + 1 - y) := by
  refine ⟨h.c.fl, by have := h.ne; omega, ?_, ?_, fun i a b => ?_⟩
  · rw [fl_apply, show (n + 1 - (n + 1 - x) : ℤ) = x by ring, h.tx]
  · rw [fl_apply, show (n + 1 - (n + 1 - y) : ℤ) = y by ring, h.ty]
  · rw [fl_apply, h.fix (n + 1 - i) (fun c => a c.rv') (fun c => b c.rv')]; ring

theorem IsTrD.fl (h : IsTrD n t) : IsTrD n (fl n t) := by
  obtain ⟨h1, x, y, a, b, c, d⟩ := h
  have := (Tr.mk h1.1 a b c d).fl
  exact ⟨h1.fl, _, _, this.ne, this.tx, this.ty, this.fix⟩

/-- A transposition in terms of the window. -/
theorem Tr.win {x y : ℤ} (h : Tr n t x y) (hc : ¬ Cl n x y) : ∃ a ∈ Icc (1 : ℤ) n,
    ∃ b ∈ Icc (1 : ℤ) n, a ≠ b ∧ (∀ i ∈ Icc (1 : ℤ) n, i ≠ a → i ≠ b → t i = i) ∧
    ∃ k : ℤ, (t a = b + (2 * n + 2) * k ∧ t b = a + (2 * n + 2) * -k) ∨
      (t a = -b + (2 * n + 2) * k ∧ t b = -a + (2 * n + 2) * k) := by
  obtain ⟨a, ha, hax⟩ := rep_cl h.nd
  obtain ⟨b, hb, hby⟩ := rep_cl h.symm.nd
  refine ⟨a, ha, b, hb, by rintro rfl; exact hc (hax.symm.trans hby), fun i hi h1 h2 => ?_, ?_⟩
  · exact h.fix i (fun c => h1 (cl_unique hi ha (c.trans hax.symm)))
      (fun c => h2 (cl_unique hi hb (c.trans hby.symm)))
  · obtain ⟨m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h.val hax <;>
      obtain ⟨p, ⟨e3, e4⟩ | ⟨e3, e4⟩⟩ := h.symm.val hby
    · exact ⟨m - p, Or.inl ⟨by rw [e2]; linarith, by rw [e4]; linarith⟩⟩
    · exact ⟨m + p, Or.inr ⟨by rw [e2]; linarith, by rw [e4]; linarith⟩⟩
    · exact ⟨m + p, Or.inr ⟨by rw [e2]; linarith, by rw [e4]; linarith⟩⟩
    · exact ⟨m - p, Or.inl ⟨by rw [e2]; linarith, by rw [e4]; linarith⟩⟩

theorem ed0 {i : ℤ} (hi : i ∈ Icc (1 : ℤ) n) : |i / (2 * n + 2)| = 0 := by
  rw [mem_Icc] at hi
  rw [ediv_val (m := 0) (by linarith) (by linarith), abs_zero]

theorem ed0' {i : ℤ} (hi : i ∈ Icc (1 : ℤ) n) : |((n : ℤ) + 1 - i) / (2 * n + 2)| = 0 := by
  rw [mem_Icc] at hi
  rw [ediv_val (m := 0) (by linarith) (by linarith), abs_zero]

theorem Tr.inD {x y : ℤ} (h : Tr n t x y) (hc : ¬ Cl n x y) : InD n t := by
  obtain ⟨a, ha, b, hb, hab, hf, k, hk⟩ := h.win hc
  have ha' := mem_Icc.1 ha
  have hb' := mem_Icc.1 hb
  rw [inD_iff h.c, sum_two (F := fun r => |t r / (2 * n + 2)|) (G := fun _ => 0) ha hb hab,
    sum_two (F := fun r => |(n + 1 - t r) / (2 * n + 2)|) (G := fun _ => 0) ha hb hab]
  · rcases hk with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, ediv_val (m := k) (by linarith) (by linarith),
        ediv_val (m := -k) (by linarith) (by linarith),
        ediv_val (m := -k) (by linarith) (by linarith),
        ediv_val (m := k) (by linarith) (by linarith), abs_neg]
      simp
    · rw [e1, e2, ediv_val (m := k - 1) (by linarith) (by linarith),
        ediv_val (m := k - 1) (by linarith) (by linarith),
        ediv_val (m := -k) (by linarith) (by linarith),
        ediv_val (m := -k) (by linarith) (by linarith)]
      simp
  · intro i hi h1 h2; rw [hf i hi h1 h2, ed0' hi]
  · intro i hi h1 h2; rw [hf i hi h1 h2, ed0 hi]

/-- No transposition of affine type D exchanges two integers of the same class. -/
theorem not_cl {x y : ℤ} (h : Tr n t x y) (ht : InD n t) : ¬ Cl n x y := by
  intro hc
  obtain ⟨a, ha, hax⟩ := rep_cl h.nd
  have ha' := mem_Icc.1 ha
  have hf : ∀ i ∈ Icc (1 : ℤ) n, i ≠ a → t i = i := fun i hi h1 =>
    h.fix i (fun c => h1 (cl_unique hi ha (c.trans hax.symm)))
      (fun c => h1 (cl_unique hi ha ((c.trans hc.symm).trans hax.symm)))
  have key : ∃ k : ℤ, t a = -a + (2 * n + 2) * k := by
    rcases hc with ⟨p, hp⟩ | ⟨p, hp⟩
    · exfalso
      have e : x = y + (2 * n + 2) * p := by linarith
      have h1 := h.tx
      rw [e, h.c.shiftk, h.ty] at h1
      exact h.ne (by linarith)
    · obtain ⟨m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h.val hax
      · exact ⟨p + 2 * m, by rw [e2]; linarith⟩
      · exact ⟨2 * m - p, by rw [e2]; linarith⟩
  obtain ⟨k, hk⟩ := key
  rw [inD_iff h.c, sum_one (F := fun r => |t r / (2 * n + 2)|) (G := fun _ => 0) ha,
    sum_one (F := fun r => |(n + 1 - t r) / (2 * n + 2)|) (G := fun _ => 0) ha] at ht
  · rw [hk, ediv_val (m := k - 1) (by linarith) (by linarith),
      ediv_val (m := -k) (by linarith) (by linarith)] at ht
    simp only [sum_const_zero, zero_add, sub_zero, even_abs] at ht
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := ht
    omega
  · intro i hi h1; rw [hf i hi h1, ed0' hi]
  · intro i hi h1; rw [hf i hi h1, ed0 hi]

theorem Tr.disp {x y : ℤ} (h : Tr n t x y) (i : ℤ) : |t i - i| ≤ |y - x| := by
  by_cases c1 : Cl n i x
  · rw [abs_class h.c c1, h.tx]
  by_cases c2 : Cl n i y
  · rw [abs_class h.c c2, h.ty, abs_sub_comm]
  rw [h.fix i c1 c2, sub_self, abs_zero]; exact abs_nonneg _

/-- There is a factorization of `w` into transpositions with total cost `c`. -/
def Cost (n : ℕ) (w : Equiv.Perm ℤ) (c : ℤ) : Prop :=
  ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsTrD n t) ∧ l.prod = w ∧ (l.map (dis n)).sum = 2 * c

theorem low_list (l : List (Equiv.Perm ℤ)) : (∀ t ∈ l, IsTrD n t) → InD n l.prod ∧
    (∀ i, 2 * |l.prod i - i| ≤ (l.map (dis n)).sum) ∧ dis n l.prod ≤ (l.map (dis n)).sum := by
  induction l using List.reverseRecOn with
  | nil => intro _; simp [InD.one, dis_one]
  | append_singleton l t ih =>
    intro hl
    obtain ⟨h1, h2, h3⟩ := ih fun s hs => hl s (by simp [hs])
    obtain ⟨ht, x, y, a, b, c, d⟩ := hl t (by simp)
    have h : Tr n t x y := ⟨ht.1, a, b, c, d⟩
    have hc := not_cl h ht
    have e : (l ++ [t]).prod = l.prod * t := by simp
    have e' : ((l ++ [t]).map (dis n)).sum = (l.map (dis n)).sum + 2 * |y - x| := by
      simp [h.dis_diff hc]
    rw [e, e']
    refine ⟨h1.mul ht, fun i => ?_, ?_⟩
    · have a1 := h2 (t i)
      have a2 := h.disp i
      have a3 := abs_add_le (l.prod (t i) - t i) (t i - i)
      rw [Equiv.Perm.mul_apply]
      rw [sub_add_sub_cancel] at a3
      linarith
    · rw [dis_diff h1.1 h hc]
      have a1 := abs_add_le (l.prod y - y) (y - x)
      have a2 := abs_add_le (l.prod x - x) (x - y)
      rw [sub_add_sub_cancel] at a1 a2
      rw [abs_sub_comm x y] at a2
      linarith

theorem Cost.low {c : ℤ} (h : Cost n w c) : InD n w ∧ (∀ i, |w i - i| ≤ c) ∧ dis n w ≤ 2 * c := by
  obtain ⟨l, h1, rfl, h3⟩ := h
  obtain ⟨a, b, c⟩ := low_list l h1
  exact ⟨a, fun i => by have := b i; omega, by omega⟩

theorem Cost.one : Cost n 1 0 := ⟨[], by simp, by simp, by simp⟩

theorem Cost.step {x y c : ℤ} (h : Tr n t x y) (hc : ¬ Cl n x y) (hs : t * t = 1)
    (hC : Cost n (w * t) c) : Cost n w (c + |y - x|) := by
  obtain ⟨l, h1, h2, h3⟩ := hC
  refine ⟨l ++ [t], ?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact h1 s hs
    · rw [List.mem_singleton.1 hs]; exact ⟨h.inD hc, x, y, h.ne, h.tx, h.ty, h.fix⟩
  · rw [List.prod_append, h2, List.prod_singleton, mul_assoc, hs, mul_one]
  · simp only [List.map_append, List.sum_append, h3, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, h.dis_diff hc]; ring

theorem Cost.fl {c : ℤ} (h : Cost n (fl n w) c) : Cost n w c := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l.map (Bargain.fl n), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact (h1 t ht).fl
  · have : ∀ l : List (Equiv.Perm ℤ), (l.map (Bargain.fl n)).prod = Bargain.fl n l.prod := by
      intro l
      induction l with
      | nil => simp [fl_one]
      | cons a l ih => simp [ih, fl_mul]
    rw [this, h2, fl_fl]
  · rw [List.map_map, ← h3]; congr 1
    exact List.map_congr_left fun t _ => dis_fl

theorem exD {x y : ℤ} (hc : ¬ Cl n x y) (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x)
    (hy : ¬ (2 * n + 2 : ℤ) ∣ 2 * y) : ∃ t, Tr n t x y ∧ InD n t ∧ t * t = 1 := by
  obtain ⟨t, h, hs⟩ := exists_tr (fun h => hc (Or.inl h)) hx hy
  exact ⟨t, h, h.inD hc, hs⟩

/-- A pair of different classes that is moved in the right direction. -/
theorem fstep (hw : InD n w) {x y : ℤ} (xy : x < y) (hc : ¬ Cl n x y) (h1 : y ≤ w x)
    (h2 : w y ≤ x) : ∃ w', InD n w' ∧ dis n w' + 2 * (y - x) ≤ dis n w ∧
      ∀ c, Cost n w' c → Cost n w (c + (y - x)) := by
  obtain ⟨t, h, ht, hs⟩ := exD hc (hw.1.nonfix (by omega)) (hw.1.nonfix (by omega))
  have e : |y - x| = y - x := abs_of_pos (by omega)
  have hf := full hw.1 h xy h1 h2
  rw [h.dis_diff hc, e] at hf
  exact ⟨w * t, hw.mul ht, hf, fun c hC => by have := hC.step h hc hs; rwa [e] at this⟩

/-- A step in terms of the window. -/
theorem wstep (hw : InD n w) {a b : ℤ} (ha : a ∈ Icc (1 : ℤ) n) (hb : b ∈ Icc (1 : ℤ) n)
    (hab : a ≠ b) (s k : ℤ) (hs : s = 1 ∨ s = -1) : ∃ w', InD n w' ∧
      w' a = s * w b + (2 * n + 2) * k ∧ w' b = s * (w a - (2 * n + 2) * k) ∧
      (∀ i ∈ Icc (1 : ℤ) n, i ≠ a → i ≠ b → w' i = w i) ∧
      ∀ c, Cost n w' c → Cost n w (c + |s * b + (2 * n + 2) * k - a|) := by
  have cb : Cl n b (s * b + (2 * n + 2) * k) := by
    rcases hs with rfl | rfl
    · exact Or.inl ⟨-k, by ring⟩
    · exact Or.inr ⟨k, by ring⟩
  have hc : ¬ Cl n a (s * b + (2 * n + 2) * k) := fun c => hab (cl_unique ha hb (c.trans cb.symm))
  have hy : ¬ (2 * n + 2 : ℤ) ∣ 2 * (s * b + (2 * n + 2) * k) := by
    refine nd_add ?_ k
    rcases hs with rfl | rfl
    · rw [one_mul]; exact nd_win hb
    · rw [neg_one_mul]; exact nd_neg (nd_win hb)
  obtain ⟨t, h, ht, ht2⟩ := exD hc (nd_win ha) hy
  have tb : t b = s * (a + (2 * n + 2) * -k) := by
    have h1 := h.ty
    rcases hs with rfl | rfl
    · rw [h.c.shiftk, one_mul] at h1; linarith
    · rw [h.c.shiftk, neg_one_mul, h.c.odd] at h1; linarith
  refine ⟨w * t, hw.mul ht, ?_, ?_, fun i hi h1 h2 => ?_, fun c hC => hC.step h hc ht2⟩
  · rw [Equiv.Perm.mul_apply, h.tx, hw.1.shiftk]
    rcases hs with rfl | rfl
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, hw.1.odd]
  · rw [Equiv.Perm.mul_apply, tb]
    rcases hs with rfl | rfl
    · rw [one_mul, one_mul, hw.1.shiftk]; ring
    · rw [neg_one_mul, neg_one_mul, hw.1.odd, hw.1.shiftk]; ring
  · rw [Equiv.Perm.mul_apply, h.fix i (fun c => h1 (cl_unique hi ha c))
      (fun c => h2 (cl_unique hi hb (c.trans cb.symm)))]

end Bargain
