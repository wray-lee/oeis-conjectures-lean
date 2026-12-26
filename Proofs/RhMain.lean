import Proofs.RhShort
import Proofs.RhLong
import Proofs.AdFormula

/-!
# Heights of elements of the affine groups of types B, C, D

J. B. Lewis and B. E. Tenner, "Disarray, reduced words, and 321-avoidance in George groups",
arXiv:2404.06379, Question 4.8.
-/

namespace Bargain
open Finset

variable {n : ℕ} {u v w t : Equiv.Perm ℤ} {q : ℤ}

/-- The type of an end of the diagram: the sign changes at the corresponding fixed points
(the even multiples of `n + 1` for one end, the odd multiples for the other) belong to short roots,
belong to long roots, or are not in the group. -/
inductive End
  | short
  | long
  | even
  deriving DecidableEq

/-- The group with ends of types `a` (at `0`) and `b` (at `n + 1`): all affine signed permutations,
with an evenness condition for every end of type `even`. -/
def InG (a b : End) (n : ℕ) (w : Equiv.Perm ℤ) : Prop :=
  InC n w ∧ (a = .even → Even {i : ℤ | 0 < i ∧ w i < 0}.ncard) ∧
    (b = .even → Even {i : ℤ | i < n + 1 ∧ (n + 1 : ℤ) < w i}.ncard)

/-- The reflections: elements that exchange two different integers `x`, `y` and fix all integers
outside the symmetry classes of `x` and `y`. -/
def IsRf (a b : End) (n : ℕ) (t : Equiv.Perm ℤ) : Prop :=
  InG a b n t ∧ ∃ x y : ℤ, x ≠ y ∧ t x = y ∧ t y = x ∧ ∀ i, ¬ Cl n i x → ¬ Cl n i y → t i = i

/-- The type of the end that belongs to the fixed point `(n + 1) * k`. -/
def ed (a b : End) (k : ℤ) : End := if (2 : ℤ) ∣ k then a else b

/-- `t` is a sign change at a fixed point whose end is not short. -/
def Lng (a b : End) (n : ℕ) (t : Equiv.Perm ℤ) : Prop :=
  ∃ x k : ℤ, t x ≠ x ∧ x + t x = (2 * n + 2) * k ∧ ed a b k ≠ .short

open Classical in
/-- The coefficient of the reflection `t` at the cut between `j` and `j + 1`.  If the cut is not next to
an end, or next to a short end, then this is the coefficient of the simple root `j` in the root of `t`.
Next to a long end it is twice this coefficient.  An end of type `even` has two simple roots; the
coefficient at its cut is twice the coefficient of one of them, and the coefficient at the next cut
is the sum of both coefficients.  Hence the height of the root is the sum of `c j * coef a b n t j`,
where `c j = 1` except at long ends (`1 / 2`) and at even ends (`0`). -/
noncomputable def coef (a b : End) (n : ℕ) (t : Equiv.Perm ℤ) (j : ℕ) : ℕ :=
  if Lng a b n t then crs n t j else crs n t j / 2

/-- `w` maps the integers on one side of the cut `j` to integers on the same side, where only sides
count whose fixed points belong to an end that is not short. -/
def KeepsE (a b : End) (n : ℕ) (w : Equiv.Perm ℤ) (j : ℕ) : Prop :=
  (a ≠ .short ∧ ∀ i : ℤ, |i| ≤ j → |w i| ≤ j) ∨
    (b ≠ .short ∧ ∀ i : ℤ, |i - (n + 1)| ≤ n - j → |w i - (n + 1)| ≤ n - j)

open Classical in
/-- The formula for the contribution of the cut `j`. -/
noncomputable def htf (a b : End) (n : ℕ) (w : Equiv.Perm ℤ) (j : ℕ) : ℕ :=
  max (crs n w j / 2 + if KeepsE a b n w j ∧ Odd (crs n w j / 2) then 1 else 0)
    (if a ≠ .short ∧ b ≠ .short then (Icc (1 : ℤ) n).sup fun i => cr n j i (w i) else 0)

/-! ### The group and its reflections -/

variable {a b : End}

theorem InG.mul (h : InG a b n w) (h' : InG a b n v) : InG a b n (w * v) := by
  refine ⟨h.1.mul h'.1, fun e => even_mul h.1 h'.1 (h.2.1 e) (h'.2.1 e), fun e => ?_⟩
  rw [← ncard_fl, fl_mul]
  exact even_mul h.1.fl h'.1.fl (by rw [ncard_fl]; exact h.2.2 e) (by rw [ncard_fl]; exact h'.2.2 e)

theorem Tr.cl_mir {x y k : ℤ} (hk : x + y = (2 * n + 2) * k) : Cl n x y := Or.inr ⟨k, hk⟩

/-- The point of the mirror image does not matter up to parity. -/
theorem Tr.at {x y k i : ℤ} (h : Tr n t x y) (hk : x + y = (2 * n + 2) * k) (c : Cl n i x) :
    ∃ m, t i = -i + (2 * n + 2) * m ∧ (2 : ℤ) ∣ m - k := by
  rcases c with ⟨p, hp⟩ | ⟨p, hp⟩
  · have e : i = x + (2 * n + 2) * p := by linarith
    refine ⟨k + 2 * p, ?_, ⟨p, by ring⟩⟩
    rw [e, h.c.shiftk, h.tx]; linarith
  · have e : i = -x + (2 * n + 2) * p := by linarith
    refine ⟨2 * p - k, ?_, ⟨p - k, by ring⟩⟩
    rw [e, h.c.shiftk, h.c.odd, h.tx]; linarith

theorem Tr.inG {x y k : ℤ} (h : Tr n t x y) (hk : x + y = (2 * n + 2) * k)
    (he : ed a b k ≠ .even) : InG a b n t := by
  obtain ⟨r, hr, hrx⟩ := rep_cl h.nd
  have hr' := mem_Icc.1 hr
  have hf : ∀ i ∈ Icc (1 : ℤ) n, i ≠ r → t i = i := fun i hi h1 =>
    h.fix i (fun c => h1 (cl_unique hi hr (c.trans hrx.symm)))
      (fun c => h1 (cl_unique hi hr ((c.trans (Tr.cl_mir hk).symm).trans hrx.symm)))
  obtain ⟨m, hm, hmk⟩ := h.at hk hrx
  unfold ed at he
  refine ⟨h.c, fun e => ?_, fun e => ?_⟩
  · rw [← Int.even_natCast, ncard_S h.c,
      sum_one (F := fun r => |t r / (2 * n + 2)|) (G := fun _ => 0) hr
        fun i hi h1 => by rw [hf i hi h1, ed0 hi], hm,
      ediv_val (m := m - 1) (by linarith) (by linarith)]
    have : ¬ (2 : ℤ) ∣ k := fun c => he (by rw [if_pos c, e])
    simp only [sum_const_zero, zero_add, sub_zero, even_abs]
    exact even_iff_two_dvd.2 (by omega)
  · rw [← Int.even_natCast, ncard_Z h.c,
      sum_one (F := fun r => |(n + 1 - t r) / (2 * n + 2)|) (G := fun _ => 0) hr
        fun i hi h1 => by rw [hf i hi h1, ed0' hi], hm,
      ediv_val (m := -m) (by linarith) (by linarith)]
    have : (2 : ℤ) ∣ k := by_contra fun c => he (by rw [if_neg c, e])
    simp only [sum_const_zero, zero_add, sub_zero, even_abs]
    exact even_iff_two_dvd.2 (by omega)

theorem Tr.fs {x y k : ℤ} (hw : InC n w) (h : Tr n t x y) (hk : x + y = (2 * n + 2) * k) :
    Fs n w (w * t) x y k where
  hu := hw
  hv := hw.mul h.c
  hx := h.nd
  hk := hk
  ex := by rw [Equiv.Perm.mul_apply, h.tx]
  eo := fun i c => by
    rw [Equiv.Perm.mul_apply, h.fix i c fun c' => c (c'.trans (Tr.cl_mir hk).symm)]

/-! ### Coefficients -/

open Classical in
/-- Twice the coefficient of a reflection at a cut. -/
noncomputable def cz (a b : End) (n : ℕ) (t : Equiv.Perm ℤ) (q : ℤ) : ℤ :=
  if Lng a b n t then 2 * fc n t q else fc n t q

theorem coef_cz (h : InC n t) (j : ℕ) : 2 * (coef a b n t j : ℤ) = cz a b n t (j + 1) := by
  have := fc_even (q := j + 1) h
  rw [fc_eq] at this
  unfold coef cz
  rw [fc_eq]
  split_ifs <;> omega

theorem dc_1 (i : ℤ) : dc n 1 q i = 0 := by unfold dc; simp

theorem fc_1 : fc n 1 q = 0 := sum_eq_zero fun i _ => dc_1 i

theorem cz_diff {x y : ℤ} (h : Tr n t x y) (hc : ¬ Cl n x y) :
    cz a b n t q = 2 * ((rg n q y - rg n q x).natAbs : ℤ) := by
  have s := h.sw InC.one hc
  rw [one_mul] at s
  have e := s.fv (q := q)
  have e1 := s.dx (q := q)
  have e2 := s.dy (q := q)
  have e3 := dc_1 (n := n) (q := q) x
  have e4 := dc_1 (n := n) (q := q) y
  have e5 := fc_1 (n := n) (q := q)
  simp only [Equiv.Perm.one_apply] at e1 e2
  unfold rs at e
  have : ¬ Lng a b n t := by
    rintro ⟨i, k, h1, h2, _⟩
    have ci : Cl n i (t i) := Tr.cl_mir h2
    by_cases c1 : Cl n i x
    · have := c1.map h.c; rw [h.tx] at this
      exact hc (c1.symm.trans (ci.trans this))
    by_cases c2 : Cl n i y
    · have := c2.map h.c; rw [h.ty] at this
      exact hc ((c2.symm.trans (ci.trans this)).symm)
    exact h1 (h.fix i c1 c2)
  unfold cz
  rw [if_neg this]; omega

theorem cz_mir {x y k : ℤ} (h : Tr n t x y) (hk : x + y = (2 * n + 2) * k) :
    cz a b n t q = if ed a b k = .short then ((rg n q y - rg n q x).natAbs : ℤ)
      else 2 * ((rg n q y - rg n q x).natAbs : ℤ) := by
  have s := h.fs InC.one hk
  rw [one_mul] at s
  have e := s.fv (q := q)
  have e1 := dcE (n := n) (w := t) (q := q) x
  have e3 := dc_1 (n := n) (q := q) x
  have e5 := fc_1 (n := n) (q := q)
  rw [h.tx] at e1
  have : Lng a b n t ↔ ed a b k ≠ .short := by
    constructor
    · rintro ⟨i, m, h1, h2, h3⟩
      have c1 : Cl n i x := by
        by_contra c1
        exact h1 (h.fix i c1 fun c' => c1 (c'.trans (Tr.cl_mir hk).symm))
      obtain ⟨m', h4, h5⟩ := h.at hk c1
      have : m = m' := by
        have : (2 * n + 2 : ℤ) * m = (2 * n + 2) * m' := by linarith
        exact mul_left_cancel₀ (by omega) this
      have : (2 : ℤ) ∣ m ↔ (2 : ℤ) ∣ k := by omega
      unfold ed at h3 ⊢
      simpa only [this] using h3
    · intro h3
      exact ⟨x, k, by rw [h.tx]; exact h.ne.symm, by rw [h.tx]; exact hk, h3⟩
  unfold cz
  simp only [this]
  split_ifs <;> first | omega | contradiction

/-! ### Both bounds for one cut -/

/-- Twice the formula. -/
noncomputable def tw (a b : End) (n : ℕ) (w : Equiv.Perm ℤ) (q : ℤ) : ℤ :=
  if a = .short then ps n 1 w q else if b = .short then ps n 0 w q else 2 * phic n w q

theorem ps_nonneg {p : ℤ} : 0 ≤ ps n p w q := by
  have : 0 ≤ fc n w q := sum_nonneg fun _ _ => dc_nonneg _
  have : 0 ≤ bp n p w q := by unfold bp; split_ifs <;> omega
  unfold ps; omega

theorem tw_nonneg (h : InC n w) : 0 ≤ tw a b n w q := by
  unfold tw
  split_ifs
  · exact ps_nonneg
  · exact ps_nonneg
  · have := (dc_nonneg 0).trans (le_phic2 (q := q) h 0); omega

theorem ps_1 {p : ℤ} : ps n p 1 q = 0 := by
  have : bp n p 1 q = 0 := by
    unfold bp; rw [if_neg]; rintro ⟨_, h⟩; exact h (by rw [fc_1]; exact dvd_zero _)
  unfold ps; rw [fc_1, this]; rfl

theorem tw_1 : tw a b n 1 q ≤ 0 := by
  unfold tw
  split_ifs
  · exact ps_1.le
  · exact ps_1.le
  · have : phic n 1 q ≤ 0 := by
      refine phic_le InC.one ?_ fun i => (dc_1 i).le
      rcases bc_cases (n := n) (w := 1) (q := q) with ⟨_, _, c⟩ | c
      · exact absurd (by rw [fc_1]; exact dvd_zero _) c
      · rw [fc_1, c]; rfl
    omega

theorem tw_low (hw : InC n w) (ht : IsRf a b n t) (hab : a ≠ .short ∨ b ≠ .short) :
    tw a b n (w * t) q ≤ tw a b n w q + cz a b n t q := by
  obtain ⟨ht, x, y, h1, h2, h3, h4⟩ := ht
  have h : Tr n t x y := ⟨ht.1, h1, h2, h3, h4⟩
  by_cases hc : Cl n x y
  · obtain ⟨k, hk⟩ : ∃ k, x + y = (2 * n + 2) * k := by
      rcases hc with ⟨p, hp⟩ | hc
      · exfalso
        have e : x = y + (2 * n + 2) * p := by linarith
        have h1 := h.tx
        rw [e, h.c.shiftk, h.ty] at h1
        exact h.ne (by linarith)
      · exact hc
    have s := (h.fs hw hk).symm
    have k1 := low_flip (q := q) s
    have k2 := ps_long (q := q) (p := 0) s
    have k3 := ps_long (q := q) (p := 1) s
    rw [cz_mir h hk]
    unfold tw ed
    by_cases hk2 : (2 : ℤ) ∣ k
    · have k4 := ps_flip (q := q) (p := 1) s (by omega)
      simp only [if_pos hk2]
      split_ifs <;> first | omega | simp_all
    · have k4 := ps_flip (q := q) (p := 0) s (by omega)
      simp only [if_neg hk2]
      split_ifs <;> first | omega | simp_all
  · have s := (h.sw hw hc).symm
    have k1 := low_cut (q := q) s
    have k2 := ps_low (q := q) (p := 0) s
    have k3 := ps_low (q := q) (p := 1) s
    rw [cz_diff h hc]
    unfold tw
    split_ifs <;> omega

theorem tw_step (hn : 2 ≤ n) (hab : a ≠ .short ∨ b ≠ .short) (hw : InG a b n w)
    (hne : ∃ i, w i ≠ i) : ∃ t x y, IsRf a b n t ∧ t * t = 1 ∧ x < y ∧
      (∀ q, rg n q y - rg n q x ≤ cz a b n t q) ∧
      ∀ q, tw a b n (w * t) q + cz a b n t q ≤ tw a b n w q := by
  have D : ∀ x y, x < y → ¬ Cl n x y → ¬ (2 * n + 2 : ℤ) ∣ 2 * x → ¬ (2 * n + 2 : ℤ) ∣ 2 * y →
      (∀ v, InG a b n v → Sw n w v x y →
        ∀ q, tw a b n v q + 2 * (rg n q y - rg n q x) ≤ tw a b n w q) →
      ∃ t x y, IsRf a b n t ∧ t * t = 1 ∧ x < y ∧
      (∀ q, rg n q y - rg n q x ≤ cz a b n t q) ∧
      ∀ q, tw a b n (w * t) q + cz a b n t q ≤ tw a b n w q := by
    intro x y xy hc hx hy H
    obtain ⟨t, h, ht, hs⟩ := exD hc hx hy
    have hG : InG a b n t := ⟨ht.1, fun _ => ht.2.1, fun _ => ht.2.2⟩
    refine ⟨t, x, y, ⟨hG, x, y, h.ne, h.tx, h.ty, h.fix⟩, hs, xy, fun q => ?_, fun q => ?_⟩
    · rw [cz_diff h hc]; omega
    · have := H _ (hw.mul hG) (h.sw hw.1 hc) q
      have := rg_mono (n := n) q xy.le
      rw [cz_diff h hc]; omega
  have F : ∀ x y k : ℤ, x < y → x + y = (2 * n + 2) * k → ¬ (2 * n + 2 : ℤ) ∣ 2 * x →
      ¬ (2 * n + 2 : ℤ) ∣ 2 * y → ed a b k ≠ .even → (∀ v, Fs n w v x y k →
        ∀ q, tw a b n v q + (if ed a b k = .short then 1 else 2) * (rg n q y - rg n q x) ≤
          tw a b n w q) →
      ∃ t x y, IsRf a b n t ∧ t * t = 1 ∧ x < y ∧
      (∀ q, rg n q y - rg n q x ≤ cz a b n t q) ∧
      ∀ q, tw a b n (w * t) q + cz a b n t q ≤ tw a b n w q := by
    intro x y k xy hk hx hy he H
    obtain ⟨t, h, hs⟩ := exists_tr (n := n) (x := x) (y := y) (fun c => hx (by
      rw [show 2 * x = (x - y) + (2 * n + 2) * k by linarith]
      exact dvd_add c ⟨k, rfl⟩)) hx hy
    refine ⟨t, x, y, ⟨h.inG hk he, x, y, h.ne, h.tx, h.ty, h.fix⟩, hs, xy, fun q => ?_,
      fun q => ?_⟩
    · rw [cz_mir h hk]; split_ifs <;> omega
    · have h1 := H _ (h.fs hw.1 hk) q
      have := rg_mono (n := n) q xy.le
      rw [cz_mir h hk]
      split_ifs at h1 ⊢ <;> omega
  have e0 : a ≠ .short → a = .long ∨ a = .even := by cases a <;> simp
  have e1 : b ≠ .short → b = .long ∨ b = .even := by cases b <;> simp
  by_cases ha : a = .short
  · have hb : b ≠ .short := by simpa [ha] using hab
    obtain ⟨x, y, xy, hx, hy, ⟨hc, H⟩ | ⟨k, hk, k2, H⟩ | ⟨k, hk, k2, al, H⟩⟩ :=
      stepS hw.1 1 (b = .long) ((e1 hb).imp id fun e q k k2 hq =>
        fourM hw.1 (hw.2.2 e) (by omega) hq) hne
    · exact D x y xy hc hx hy fun v _ s q => by unfold tw; simpa only [if_pos ha] using H v s q
    · have e : ed a b k = .short := by unfold ed; rw [if_pos (by omega), ha]
      refine F x y k xy hk hx hy (by rw [e]; simp) fun v s q => ?_
      have := H v s q
      unfold tw; rw [if_pos e, if_pos ha, if_pos ha]; omega
    · have e : ed a b k = .long := by unfold ed; rw [if_neg (by omega), al]
      refine F x y k xy hk hx hy (by rw [e]; simp) fun v s q => ?_
      have := H v s q
      unfold tw; rw [if_neg (show ¬ ed a b k = .short by rw [e]; simp), if_pos ha, if_pos ha]; omega
  by_cases hb : b = .short
  · obtain ⟨x, y, xy, hx, hy, ⟨hc, H⟩ | ⟨k, hk, k2, H⟩ | ⟨k, hk, k2, al, H⟩⟩ :=
      stepS hw.1 0 (a = .long) ((e0 ha).imp id fun e q k k2 hq =>
        four0 hw.1 (hw.2.1 e) (by omega) hq) hne
    · exact D x y xy hc hx hy fun v _ s q => by
        unfold tw; simpa only [if_neg ha, if_pos hb] using H v s q
    · have e : ed a b k = .short := by unfold ed; rw [if_neg (by omega), hb]
      refine F x y k xy hk hx hy (by rw [e]; simp) fun v s q => ?_
      have := H v s q
      unfold tw; rw [if_pos e, if_neg ha, if_neg ha, if_pos hb, if_pos hb]; omega
    · have e : ed a b k = .long := by unfold ed; rw [if_pos (by omega), al]
      refine F x y k xy hk hx hy (by rw [e]; simp) fun v s q => ?_
      have := H v s q
      unfold tw; rw [if_neg (show ¬ ed a b k = .short by rw [e]; simp), if_neg ha, if_neg ha, if_pos hb, if_pos hb]; omega
  obtain ⟨x, y, xy, hx, hy, ⟨hc, H⟩ | ⟨k, hk, al, H⟩⟩ :=
    stepL hn (InG a b n) (fun k => ed a b k = .long) (fun k => by
      by_cases k2 : (2 : ℤ) ∣ k
      · rcases e0 ha with e | e
        · exact Or.inl (by unfold ed; rw [if_pos k2, e])
        · exact Or.inr fun v hv q hq => four0 hv.1 (hv.2.1 e) k2 hq
      · rcases e1 hb with e | e
        · exact Or.inl (by unfold ed; rw [if_neg k2, e])
        · exact Or.inr fun v hv q hq => fourM hv.1 (hv.2.2 e) k2 hq) hw.1 hw hne
  · refine D x y xy hc hx hy fun v hv s q => ?_
    have := H v hv s q
    unfold tw; simp only [if_neg ha, if_neg hb]; omega
  · refine F x y k xy hk hx hy (by rw [al]; simp) fun v s q => ?_
    have := H v s q
    unfold tw; rw [if_neg (show ¬ ed a b k = .short by rw [al]; simp)]; simp only [if_neg ha, if_neg hb]; omega

/-! ### Factorizations -/

theorem tw_list (hab : a ≠ .short ∨ b ≠ .short) (l : List (Equiv.Perm ℤ)) :
    (∀ t ∈ l, IsRf a b n t) → InC n l.prod ∧
      ∀ q, tw a b n l.prod q ≤ (l.map fun t => cz a b n t q).sum := by
  induction l using List.reverseRecOn with
  | nil => intro _; exact ⟨InC.one, fun q => tw_1⟩
  | append_singleton l t ih =>
    intro hl
    obtain ⟨h1, h2⟩ := ih fun s hs => hl s (by simp [hs])
    have ht := hl t (by simp)
    rw [show (l ++ [t]).prod = l.prod * t by simp]
    refine ⟨h1.mul ht.1.1, fun q => ?_⟩
    have := tw_low (q := q) h1 ht hab
    have := h2 q
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil]
    linarith

theorem tw_up (hn : 2 ≤ n) (hab : a ≠ .short ∨ b ≠ .short) (d : ℕ) : ∀ w, InG a b n w →
    ∑ q ∈ Icc (1 : ℤ) (n + 1), tw a b n w q = d →
    ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsRf a b n t) ∧ l.prod = w ∧
      ∀ q, (l.map fun t => cz a b n t q).sum ≤ tw a b n w q := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hw hd
    by_cases hne : ∃ i, w i ≠ i
    swap
    · push_neg at hne
      obtain rfl : w = 1 := by ext i; rw [hne i]; rfl
      exact ⟨[], by simp, by simp, fun q => by simpa using tw_nonneg hw.1⟩
    obtain ⟨t, x, y, ht, hs, xy, h1, h2⟩ := tw_step hn hab hw hne
    have hv := hw.mul ht.1
    have h3 : ∑ q ∈ Icc (1 : ℤ) (n + 1), tw a b n (w * t) q + (y - x) ≤
        ∑ q ∈ Icc (1 : ℤ) (n + 1), tw a b n w q := by
      rw [← sum_rg (n := n) y, ← sum_rg (n := n) x, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_le_sum fun q _ => by have := h1 q; have := h2 q; omega
    have h4 : 0 ≤ ∑ q ∈ Icc (1 : ℤ) (n + 1), tw a b n (w * t) q :=
      sum_nonneg fun q _ => tw_nonneg hv.1
    obtain ⟨l, l1, l2, l3⟩ := ih (∑ q ∈ Icc (1 : ℤ) (n + 1), tw a b n (w * t) q).toNat (by omega)
      _ hv (by omega)
    refine ⟨l ++ [t], ?_, ?_, fun q => ?_⟩
    · intro s hs
      rcases List.mem_append.1 hs with c | c
      · exact l1 s c
      · rw [List.mem_singleton.1 c]; exact ht
    · rw [List.prod_append, l2, List.prod_singleton, mul_assoc, hs, mul_one]
    · have := l3 q; have := h2 q
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil]
      linarith

/-! ### The elementary formula -/

theorem pre_iff (h : InC n w) (q m : ℤ) :
    (∀ i, rg n q i = m → rg n q (w i) = m) ↔ Pre n w q m := by
  constructor
  · intro H i hi
    obtain ⟨⟨s, _, s2, s3⟩, _⟩ := lift (q := q) h i m (by omega)
    have := H s s2; omega
  · intro H i hi
    have := H i (by rw [hi, sub_self]; exact dvd_zero _)
    unfold dc at this; omega

open Classical in
theorem htf_eq (h : InC n w) {j : ℕ} (hj : j ≤ n) (hab : a ≠ .short ∨ b ≠ .short) :
    2 * (htf a b n w j : ℤ) = tw a b n w (j + 1) := by
  have f := fc_even (q := j + 1) h
  have k0 := pre_iff h (j + 1) 0
  have k1 := pre_iff h (j + 1) 1
  simp only [rg_zero hj, rg_oneD hj] at k0 k1
  rw [fc_eq] at f
  have o : (¬ (4 : ℤ) ∣ crs n w j) ↔ Odd (crs n w j / 2) := by rw [Nat.odd_iff]; omega
  unfold htf tw KeepsE
  by_cases ha : a = .short
  · have hb : b ≠ .short := by simpa [ha] using hab
    simp only [ha, ne_eq, not_true_eq_false, false_and, false_or, if_true, if_false, hb,
      not_false_eq_true, true_and]
    unfold ps bp
    simp only [k1, fc_eq, o]
    split_ifs <;> push_cast <;> omega
  by_cases hb : b = .short
  · simp only [ha, ne_eq, not_true_eq_false, false_and, or_false, if_true, if_false, hb,
      not_false_eq_true, true_and, and_false]
    unfold ps bp
    simp only [k0, fc_eq, o]
    split_ifs <;> push_cast <;> omega
  · have K := keeps_iff h hj
    unfold Keeps at K
    simp only [ha, hb, ne_eq, not_false_eq_true, true_and, if_true, if_false, and_self]
    unfold phic bc
    simp only [K, fc_eq, o, dc_eq, Int.toNat_natCast]
    push_cast; rfl

theorem cz_sum (l : List (Equiv.Perm ℤ)) (hl : ∀ t ∈ l, IsRf a b n t) (j : ℕ) :
    (l.map fun t => cz a b n t (j + 1)).sum = 2 * ((l.map fun t => coef a b n t j).sum : ℕ) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have := ih fun s hs => hl s (by simp [hs])
    have := coef_cz (a := a) (b := b) (hl t (by simp)).1.1 j
    simp only [List.map_cons, List.sum_cons]
    push_cast at *
    linarith

/-- **An answer to Question 4.8 of Lewis and Tenner.**  Let `w` be an element of a group with at most
one short end.  There is a factorization of `w` into reflections that minimizes the sum of the
coefficients at every cut `j` at the same time, and the minimum is `htf a b n w j`. -/
theorem height_formula (hn : 2 ≤ n) (hab : a ≠ .short ∨ b ≠ .short) (hw : InG a b n w) :
    (∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsRf a b n t) ∧ l.prod = w ∧
      ∀ j ≤ n, (l.map fun t => coef a b n t j).sum = htf a b n w j) ∧
    ∀ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsRf a b n t) → l.prod = w →
      ∀ j ≤ n, htf a b n w j ≤ (l.map fun t => coef a b n t j).sum := by
  have low : ∀ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsRf a b n t) → l.prod = w →
      ∀ j ≤ n, htf a b n w j ≤ (l.map fun t => coef a b n t j).sum := by
    rintro l h1 rfl j hj
    have h2 := (tw_list hab l h1).2 (j + 1)
    rw [cz_sum l h1, ← htf_eq hw.1 hj hab] at h2
    omega
  refine ⟨?_, low⟩
  have h0 : 0 ≤ ∑ q ∈ Icc (1 : ℤ) (n + 1), tw a b n w q := sum_nonneg fun q _ => tw_nonneg hw.1
  obtain ⟨l, h1, h2, h3⟩ := tw_up hn hab _ w hw (Int.toNat_of_nonneg h0).symm
  refine ⟨l, h1, h2, fun j hj => le_antisymm ?_ (low l h1 h2 j hj)⟩
  have h3 := h3 (j + 1)
  rw [cz_sum l h1, ← htf_eq hw.1 hj hab] at h3
  omega

/-- The height with respect to nonnegative weights `c j` of the cuts. -/
theorem weighted_height (hn : 2 ≤ n) (hab : a ≠ .short ∨ b ≠ .short) (hw : InG a b n w)
    (c : ℕ → ℚ) (hc : ∀ j, 0 ≤ c j) :
    IsLeast {h : ℚ | ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsRf a b n t) ∧ l.prod = w ∧
      (l.map fun t => ∑ j ∈ range (n + 1), c j * coef a b n t j).sum = h}
      (∑ j ∈ range (n + 1), c j * htf a b n w j) := by
  have S : ∀ l : List (Equiv.Perm ℤ),
      (l.map fun t => ∑ j ∈ range (n + 1), c j * coef a b n t j).sum =
        ∑ j ∈ range (n + 1), c j * ((l.map fun t => coef a b n t j).sum : ℕ) := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, ih, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by push_cast; ring
  obtain ⟨⟨l, h1, h2, h3⟩, low⟩ := height_formula hn hab hw
  constructor
  · exact ⟨l, h1, h2, by
      rw [S]; exact sum_congr rfl fun j hj => by rw [h3 j (by rw [mem_range] at hj; omega)]⟩
  · rintro _ ⟨l, h1, h2, rfl⟩
    rw [S]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hc j)
    exact_mod_cast low l h1 h2 j (by rw [mem_range] at hj; omega)

/-- The finite case: if `w` maps `[-n, n]` to itself, then all reflections of the optimal
factorization can be chosen with this property. -/
theorem finite_height (hn : 2 ≤ n) (hab : a ≠ .short ∨ b ≠ .short) (hw : InG a b n w)
    (hf : ∀ i : ℤ, |i| ≤ n → |w i| ≤ n) :
    ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsRf a b n t ∧ ∀ i : ℤ, |i| ≤ n → |t i| ≤ n) ∧
      l.prod = w ∧ ∀ j ≤ n, (l.map fun t => coef a b n t j).sum = htf a b n w j := by
  obtain ⟨⟨l, h1, h2, h3⟩, -⟩ := height_formula hn hab hw
  have e0 : ∀ i ∈ Icc (1 : ℤ) n, cr n n i (w i) = 0 := by
    intro i hi
    rw [mem_Icc] at hi
    have a0 : |i| ≤ n := abs_le.2 ⟨by omega, by omega⟩
    have a1 := (rg_zero (n := n) le_rfl).2 a0
    have a2 := (rg_zero (n := n) le_rfl).2 (hf i a0)
    have := dc_eq (n := n) (w := w) n i
    unfold dc at this; omega
  have e1 : crs n w n = 0 := sum_eq_zero e0
  have e2 : htf a b n w n = 0 := by
    unfold htf
    rw [e1, sup_congr rfl e0]
    simp
  have e3 := h3 n le_rfl
  rw [e2, List.sum_eq_zero_iff] at e3
  refine ⟨l, fun t ht => ⟨h1 t ht, fun i hi => ?_⟩, h2, h3⟩
  have e4 := e3 _ (List.mem_map.2 ⟨t, ht, rfl⟩)
  have hC := (h1 t ht).1.1
  have e5 : fc n t (n + 1) = 0 := by
    have := fc_even (q := n + 1) hC
    rw [fc_eq] at this ⊢
    unfold coef at e4
    split_ifs at e4 <;> omega
  have a1 := (rg_zero (n := n) le_rfl).2 hi
  have e6 : dc n t (n + 1) i = 0 := by
    by_cases c : (2 * n + 2 : ℤ) ∣ 2 * i
    · exact dc_central hC c
    · have := cf_le1 (dc_cf (q := n + 1) hC) dc_nonneg c
      have : fc n t (n + 1) = ∑ i ∈ Icc (1 : ℤ) n, dc n t (n + 1) i := rfl
      have := dc_nonneg (n := n) (w := t) (q := n + 1) i
      omega
  unfold dc at e6
  exact (rg_zero (n := n) le_rfl).1 (by omega)

end Bargain
