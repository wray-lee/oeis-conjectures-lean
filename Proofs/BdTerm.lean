import Proofs.BdMove

/-!
# Affine type D: elements without a pair that moves in the right direction
-/

namespace Bargain
open Finset

variable {n : ℕ} {w v t : Equiv.Perm ℤ}

theorem ext_win (h : InC n w) (h' : InC n v) (e : ∀ i ∈ Icc (1 : ℤ) n, w i = v i) : w = v := by
  ext i
  by_cases hx : (2 * n + 2 : ℤ) ∣ 2 * i
  · rw [by_contra fun hh => h.nonfix hh hx, by_contra fun hh => h'.nonfix hh hx]
  · obtain ⟨r, hr, k, rfl | rfl⟩ := exists_rep hx
    · rw [h.shiftk, h'.shiftk, e r hr]
    · rw [h.shiftk, h'.shiftk, h.odd, h'.odd, e r hr]

theorem dis2 {a b : ℤ} (ha : a ∈ Icc (1 : ℤ) n) (hb : b ∈ Icc (1 : ℤ) n) (hab : a ≠ b)
    (h : ∀ i ∈ Icc (1 : ℤ) n, i ≠ a → i ≠ b → v i = w i) :
    dis n v = dis n w + (|v a - a| - |w a - a|) + (|v b - b| - |w b - b|) :=
  sum_two (F := fun i => |v i - i|) (G := fun i => |w i - i|) ha hb hab
    fun i hi h1 h2 => by simp only [h i hi h1 h2]

theorem dis_ge2 {a b : ℤ} (ha : a ∈ Icc (1 : ℤ) n) (hb : b ∈ Icc (1 : ℤ) n) (hab : a ≠ b) :
    |w a - a| + |w b - b| ≤ dis n w := by
  have h : ({a, b} : Finset ℤ) ⊆ Icc (1 : ℤ) n := by simp [insert_subset_iff, -mem_Icc, ha, hb]
  have := sum_le_sum_of_subset_of_nonneg (f := fun i => |w i - i|) h fun _ _ _ => abs_nonneg _
  rwa [sum_pair hab] at this

/-! ### Elements that preserve the window -/

theorem img (hi : ∀ i ∈ Icc (1 : ℤ) n, w i ∈ Icc (1 : ℤ) n) :
    (Icc (1 : ℤ) n).image w = Icc (1 : ℤ) n := by
  refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨i, h, rfl⟩ := mem_image.1 hk; exact hi i h
  · rw [card_image_of_injective _ w.injective]

theorem inner_two (hi : ∀ i ∈ Icc (1 : ℤ) n, w i ∈ Icc (1 : ℤ) n) {a : ℤ}
    (ha : a ∈ Icc (1 : ℤ) n) : 2 * |w a - a| ≤ dis n w := by
  have h0 : ∑ i ∈ Icc (1 : ℤ) n, w i = ∑ i ∈ Icc (1 : ℤ) n, i := by
    conv_rhs => rw [← img hi]
    rw [sum_image fun x _ y _ h => w.injective h]
  have h1 : ∑ i ∈ Icc (1 : ℤ) n, (w i - i) = 0 := by rw [sum_sub_distrib, h0, sub_self]
  rw [← add_sum_erase _ _ ha] at h1
  have h2 := abs_sum_le_sum_abs (fun i => w i - i) ((Icc (1 : ℤ) n).erase a)
  have h3 : dis n w = |w a - a| + ∑ i ∈ (Icc (1 : ℤ) n).erase a, |w i - i| :=
    (add_sum_erase _ (fun i => |w i - i|) ha).symm
  have h4 : ∑ i ∈ (Icc (1 : ℤ) n).erase a, (w i - i) = -(w a - a) := by linarith
  rw [h4, abs_neg] at h2
  linarith

/-- Between a value that is moved up and a later one that is moved down there is a good pair. -/
theorem ea_pair (d : ℕ) : ∀ z z' : ℤ, z' - z = d → z < z' → z < w z → w z' < z' →
    ∃ x y, z ≤ x ∧ x < y ∧ y ≤ z' ∧ y ≤ w x ∧ w y ≤ x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro z z' hd h h1 h2
    by_cases c : ∃ i, z < i ∧ i < z' ∧ w i ≠ i
    · obtain ⟨i, i1, i2, i3⟩ := c
      rcases lt_or_gt_of_ne i3 with i3 | i3
      · obtain ⟨x, y, a, b, c, e⟩ := ih (i - z).toNat (by omega) z i (by omega) i1 h1 i3
        exact ⟨x, y, a, b, by omega, e⟩
      · obtain ⟨x, y, a, b, c, e⟩ := ih (z' - i).toNat (by omega) i z' (by omega) i2 i3 h2
        exact ⟨x, y, by omega, b, c, e⟩
    · push_neg at c
      refine ⟨z, z', le_rfl, h, le_rfl, ?_, ?_⟩
      · by_contra hc
        have := w.injective (c (w z) h1 (by omega)); omega
      · by_contra hc
        have := w.injective (c (w z') (by omega) h2); omega

theorem first_nf (h : ¬ ∀ i ∈ Icc (1 : ℤ) n, w i = i) : ∃ a ∈ Icc (1 : ℤ) n, w a ≠ a ∧
    ∀ i, 1 ≤ i → i < a → w i = i := by
  push_neg at h
  obtain ⟨j, hj, hj'⟩ := h
  obtain ⟨a, ha, hm⟩ := exists_min_image {i ∈ Icc (1 : ℤ) n | w i ≠ i} id
    ⟨j, mem_filter.2 ⟨hj, hj'⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 ha
  refine ⟨a, h1, h2, fun i hi hia => ?_⟩
  by_contra hc
  have := hm i (mem_filter.2 ⟨mem_Icc.2 ⟨hi, by have := (mem_Icc.1 h1).2; omega⟩, hc⟩)
  simp only [id] at this; omega

theorem last_nf (h : ¬ ∀ i ∈ Icc (1 : ℤ) n, w i = i) : ∃ a ∈ Icc (1 : ℤ) n, w a ≠ a ∧
    ∀ i, a < i → i ≤ n → w i = i := by
  push_neg at h
  obtain ⟨j, hj, hj'⟩ := h
  obtain ⟨a, ha, hm⟩ := exists_max_image {i ∈ Icc (1 : ℤ) n | w i ≠ i} id
    ⟨j, mem_filter.2 ⟨hj, hj'⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 ha
  refine ⟨a, h1, h2, fun i hi hia => ?_⟩
  by_contra hc
  have := hm i (mem_filter.2 ⟨mem_Icc.2 ⟨by have := (mem_Icc.1 h1).1; omega, hia⟩, hc⟩)
  simp only [id] at this; omega

theorem dis_nn : 0 ≤ dis n w := sum_nonneg fun _ _ => abs_nonneg _

/-- An element that preserves the window has cost at most half of its displacement. -/
theorem inner (d : ℕ) : ∀ w, InD n w → dis n w = d → (∀ i ∈ Icc (1 : ℤ) n, w i ∈ Icc (1 : ℤ) n) →
    ∃ c, Cost n w c ∧ 2 * c ≤ dis n w := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hw hd hi
    by_cases hf : ∀ i ∈ Icc (1 : ℤ) n, w i = i
    · obtain rfl : w = 1 := ext_win hw.1 InC.one hf
      exact ⟨0, Cost.one, by rw [dis_one]; simp⟩
    obtain ⟨a, ha, h1, h2⟩ := first_nf hf
    have ha' := mem_Icc.1 ha
    have hwa := mem_Icc.1 (hi a ha)
    have h3 : a < w a := by
      by_contra hc
      exact h1 (w.injective (h2 (w a) hwa.1 (by omega)))
    obtain ⟨y, hy, hya⟩ := mem_image.1 (by rw [img hi]; exact ha : a ∈ (Icc (1 : ℤ) n).image w)
    have hy' := mem_Icc.1 hy
    have h4 : a < y := by
      by_contra hc
      rcases lt_or_eq_of_le (not_lt.1 hc) with h | rfl
      · have := h2 y hy'.1 h; omega
      · exact h1 hya
    obtain ⟨x, z, b1, b2, b3, b4, b5⟩ := ea_pair (w := w) (y - a).toNat a y (by omega) h4 h3
      (by omega)
    have hx : x ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨by omega, by omega⟩
    have hz : z ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨by omega, by omega⟩
    obtain ⟨w', c1, c2, c3, c4, c5⟩ := wstep hw hx hz b2.ne 1 0 (Or.inl rfl)
    have c2 : w' x = w z := by rw [c2]; ring
    have c3 : w' z = w x := by rw [c3]; ring
    have e := dis2 hx hz b2.ne c4
    rw [c2, c3, abs_of_nonpos (by omega : w z - x ≤ 0), abs_of_nonneg (by omega : 0 ≤ w x - x),
      abs_of_nonneg (by omega : 0 ≤ w x - z), abs_of_nonpos (by omega : w z - z ≤ 0)] at e
    have dn := dis_nn (n := n) (w := w')
    obtain ⟨c, d1, d2⟩ := ih (dis n w').toNat (by omega) w' c1 (by omega) fun i h => by
      by_cases e1 : i = x
      · rw [e1, c2]; exact hi z hz
      by_cases e2 : i = z
      · rw [e2, c3]; exact hi x hx
      rw [c4 i h e1 e2]; exact hi i h
    refine ⟨_, c5 c d1, ?_⟩
    rw [abs_of_pos (by linarith)]; linarith

/-! ### Terminal elements -/

/-- No pair of different classes moves in the right direction. -/
def NF (n : ℕ) (w : Equiv.Perm ℤ) : Prop :=
  ∀ x y, x < y → ¬ Cl n x y → y ≤ w x → w y ≤ x → False

/-- At most one place `h` of the window has `w h ≤ -h`. -/
def SA (n : ℕ) (w : Equiv.Perm ℤ) : Prop :=
  ∀ h h' : ℤ, 1 ≤ h → h < h' → h' ≤ n → w h ≤ -h → w h' ≤ -h' → False

theorem NF.fl (h : NF n w) : NF n (fl n w) := by
  intro x y h1 h2 h3 h4
  rw [fl_apply] at h3 h4
  refine h (n + 1 - y) (n + 1 - x) (by omega) (fun c => h2 ?_) (by omega) (by omega)
  have := c.rv.symm
  rwa [show (n + 1 - (n + 1 - x) : ℤ) = x by ring, show (n + 1 - (n + 1 - y) : ℤ) = y by ring]
    at this

theorem ncl {a b : ℤ} (ha : a ∈ Icc (1 : ℤ) n) (hb : b ∈ Icc (1 : ℤ) n) (hab : a ≠ b) :
    ¬ Cl n a b := fun c => hab (cl_unique ha hb c)

/-- No place that is moved up is followed by one that is moved down. -/
theorem NF.ea (h : NF n w) {z z' : ℤ} (h0 : 1 ≤ z) (h1 : z < z') (h2 : z' ≤ n) (h3 : z < w z)
    (h4 : w z' < z') : False := by
  obtain ⟨x, y, b1, b2, b3, b4, b5⟩ := ea_pair (w := w) (z' - z).toNat z z' (by omega) h1 h3 h4
  exact h x y b2 (ncl (mem_Icc.2 ⟨by omega, by omega⟩) (mem_Icc.2 ⟨by omega, by omega⟩) b2.ne) b4 b5

theorem fix_abs (hw : InC n w) {a i : ℤ} (h2 : ∀ i, 1 ≤ i → i < a → w i = i) (h : |i| < a) :
    w i = i := by
  rw [abs_lt] at h
  rcases lt_trichotomy i 0 with c | c | c
  · have := h2 (-i) (by omega) (by omega); rw [hw.odd] at this; omega
  · rw [c, hw.zero]
  · exact h2 i (by omega) h.2

theorem crossA (hw : InC n w) {a : ℤ} (h1 : w a < a) (h2 : ∀ i, 1 ≤ i → i < a → w i = i) :
    w a ≤ -a := by
  by_contra hc
  have := w.injective (fix_abs hw h2 (i := w a) (abs_lt.2 ⟨by omega, h1⟩)); omega

theorem innerA (hw : InC n w) (nf : NF n w) (sa : SA n w) {a : ℤ} (ha : a ∈ Icc (1 : ℤ) n)
    (h1 : w a < a) (h2 : ∀ i, 1 ≤ i → i < a → w i = i) {h : ℤ} (hh : h ∈ Icc (1 : ℤ) n)
    (hha : h ≠ a) (h3 : w h < h) : 0 < w h := by
  have ha' := mem_Icc.1 ha
  have hh' := mem_Icc.1 hh
  have h4 := crossA hw h1 h2
  have h5 : a < h := by
    by_contra hc; have := h2 h hh'.1 (by omega); omega
  have h6 : -h < w h := by
    by_contra hc; exact sa a h ha'.1 h5 hh'.2 h4 (by omega)
  by_contra hc
  have h7 : w h ≠ 0 := hw.ne_zero (by omega)
  have h8 : w h ≤ -a := by
    by_contra hd
    have := w.injective (fix_abs hw h2 (i := w h) (abs_lt.2 ⟨by omega, by omega⟩)); omega
  have h9 : h ≤ -w a := by
    by_contra hd
    have key : ∀ i, 1 ≤ i → i < h → |w i| < h := by
      intro i i1 i2
      rw [abs_lt]
      by_cases e : i = a
      · subst e; omega
      have i3 : w i ≤ i := by
        by_contra he; exact nf.ea i1 i2 hh'.2 (by omega) h3
      refine ⟨?_, by omega⟩
      by_contra he
      by_cases i4 : i < a
      · have := h2 i i1 i4; omega
      · exact sa a i ha'.1 (by omega) (by omega) h4 (by omega)
    have sub : (Icc (-(h - 1)) (h - 1)).image w ⊆ Icc (-(h - 1)) (h - 1) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
      rw [mem_Icc] at hi ⊢
      rcases lt_trichotomy i 0 with c | c | c
      · have := abs_lt.1 (key (-i) (by omega) (by omega)); rw [hw.odd] at this; omega
      · rw [c, hw.zero]; omega
      · have := abs_lt.1 (key i (by omega) (by omega)); omega
    have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ w.injective])
    have : w h ∈ (Icc (-(h - 1)) (h - 1)).image w := by rw [eq, mem_Icc]; omega
    obtain ⟨i, hi, e⟩ := mem_image.1 this
    have := w.injective e
    rw [mem_Icc] at hi; omega
  refine nf (-a) h (by omega) (fun c => ncl ha hh h5.ne (Cl.trans (Or.inr ⟨0, by ring⟩) c)) ?_ h8
  rw [hw.odd]; exact h9

/-! ### The moves for terminal elements -/

/-- The elements with `$ = dis`. -/
def Sp (n : ℕ) (w : Equiv.Perm ℤ) : Prop :=
  ∃ i ∈ Icc (1 : ℤ) n, ∃ k : ℤ, w i = i + (2 * n + 2) * (2 * k) ∧
    ∀ j ∈ Icc (1 : ℤ) n, j ≠ i → w j = j

/-- The statement that we prove by induction. -/
def Mn (n : ℕ) (w : Equiv.Perm ℤ) : Prop :=
  ∃ c, Cost n w c ∧ c ≤ dis n w ∧ (c = dis n w → Sp n w)

theorem Mn.lt {c : ℤ} (h : Cost n w c) (h' : c < dis n w) : Mn n w :=
  ⟨c, h, h'.le, fun e => absurd e h'.ne⟩

theorem Mn.fl (h : Mn n (fl n w)) : Mn n w := by
  obtain ⟨c, h1, h2, h3⟩ := h
  rw [dis_fl] at h2 h3
  refine ⟨c, h1.fl, h2, fun e => ?_⟩
  obtain ⟨i, hi, k, h4, h5⟩ := h3 e
  rw [mem_Icc] at hi
  refine ⟨n + 1 - i, mem_Icc.2 ⟨by omega, by omega⟩, -k, ?_, fun j hj hji => ?_⟩
  · rw [fl_apply] at h4; linarith
  · rw [mem_Icc] at hj
    have := h5 (n + 1 - j) (mem_Icc.2 ⟨by omega, by omega⟩) (by omega)
    rw [fl_apply, show (n + 1 - (n + 1 - j) : ℤ) = j by ring] at this; omega

/-- Two sign changes. -/
theorem sgn (hw : InD n w) (IH : ∀ w', InD n w' → dis n w' < dis n w → Mn n w') {h h' : ℤ}
    (h0 : 1 ≤ h) (h1 : h < h') (h2 : h' ≤ n) (h3 : w h ≤ -h) (h4 : w h' ≤ -h') : Mn n w := by
  have hh : h ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨by omega, by omega⟩
  have hh' : h' ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨by omega, by omega⟩
  obtain ⟨w1, a1, a2, a3, a4, a5⟩ := wstep hw hh hh' h1.ne 1 0 (Or.inl rfl)
  obtain ⟨w2, b1, b2, b3, b4, b5⟩ := wstep a1 hh hh' h1.ne (-1) 0 (Or.inr rfl)
  have e1 : w2 h = -w h := by rw [b2, a3]; ring
  have e2 : w2 h' = -w h' := by rw [b3, a2]; ring
  have e := dis2 (v := w2) (w := w) hh hh' h1.ne fun i hi c1 c2 => by rw [b4 i hi c1 c2, a4 i hi c1 c2]
  rw [e1, e2, abs_of_nonneg (by omega : 0 ≤ -w h - h), abs_of_nonpos (by omega : w h - h ≤ 0),
    abs_of_nonneg (by omega : 0 ≤ -w h' - h'), abs_of_nonpos (by omega : w h' - h' ≤ 0)] at e
  obtain ⟨c, d1, d2, _⟩ := IH w2 b1 (by omega)
  refine Mn.lt (a5 _ (b5 c d1)) ?_
  rw [abs_of_neg (by linarith : -1 * h' + (2 * n + 2 : ℤ) * 0 - h < 0),
    abs_of_pos (by linarith : 0 < 1 * h' + (2 * n + 2 : ℤ) * 0 - h)]
  linarith

/-- Translation of one class. -/
theorem tmove (hn : 2 ≤ n) (hw : InD n w) {a : ℤ} (ha : a ∈ Icc (1 : ℤ) n) :
    ∃ w', InD n w' ∧ w' a = w a + (2 * n + 2) * 2 ∧
      (∀ i ∈ Icc (1 : ℤ) n, i ≠ a → w' i = w i) ∧
      ∀ c, Cost n w' c → Cost n w (c + (2 * n + 2) * 2) := by
  have ha' := mem_Icc.1 ha
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ Icc (1 : ℤ) n, a ≠ b := by
    by_cases h : a = 1
    · exact ⟨2, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · exact ⟨1, mem_Icc.2 ⟨by omega, by omega⟩, h⟩
  have hb' := mem_Icc.1 hb
  -- translation of `a` by `2 n + 2` and of `b` by `-(2 n + 2)`
  obtain ⟨w2, b1, b2, b3, b4, b5⟩ : ∃ w', InD n w' ∧ w' a = w a + (2 * n + 2) ∧
      w' b = w b - (2 * n + 2) ∧ (∀ i ∈ Icc (1 : ℤ) n, i ≠ a → i ≠ b → w' i = w i) ∧
      ∀ c, Cost n w' c → Cost n w (c + (2 * n + 2)) := by
    rcases lt_or_gt_of_ne hab with h | h
    · obtain ⟨w1, a1, a2, a3, a4, a5⟩ := wstep hw ha hb hab 1 (-1) (Or.inl rfl)
      obtain ⟨w2, b1, b2, b3, b4, b5⟩ := wstep a1 ha hb hab 1 0 (Or.inl rfl)
      refine ⟨w2, b1, by rw [b2, a3]; ring, by rw [b3, a2]; ring,
        fun i hi c1 c2 => by rw [b4 i hi c1 c2, a4 i hi c1 c2], fun c hc => ?_⟩
      have := a5 _ (b5 c hc)
      rw [abs_of_neg (by linarith : 1 * b + (2 * n + 2 : ℤ) * -1 - a < 0),
        abs_of_pos (by linarith : 0 < 1 * b + (2 * n + 2 : ℤ) * 0 - a)] at this
      convert this using 1; ring
    · obtain ⟨w1, a1, a2, a3, a4, a5⟩ := wstep hw ha hb hab 1 0 (Or.inl rfl)
      obtain ⟨w2, b1, b2, b3, b4, b5⟩ := wstep a1 ha hb hab 1 1 (Or.inl rfl)
      refine ⟨w2, b1, by rw [b2, a3]; ring, by rw [b3, a2]; ring,
        fun i hi c1 c2 => by rw [b4 i hi c1 c2, a4 i hi c1 c2], fun c hc => ?_⟩
      have := a5 _ (b5 c hc)
      rw [abs_of_pos (by linarith : 0 < 1 * b + (2 * n + 2 : ℤ) * 1 - a),
        abs_of_neg (by linarith : 1 * b + (2 * n + 2 : ℤ) * 0 - a < 0)] at this
      convert this using 1; ring
  obtain ⟨w3, c1, c2, c3, c4, c5⟩ := wstep b1 ha hb hab (-1) 0 (Or.inr rfl)
  obtain ⟨w4, d1, d2, d3, d4, d5⟩ := wstep c1 ha hb hab (-1) 1 (Or.inr rfl)
  refine ⟨w4, d1, by rw [d2, c3, b2]; ring, fun i hi h => ?_, fun c hc => ?_⟩
  · by_cases h' : i = b
    · rw [h', d3, c2, b3]; ring
    · rw [d4 i hi h h', c4 i hi h h', b4 i hi h h']
  · have := b5 _ (c5 _ (d5 c hc))
    rw [abs_of_neg (by linarith : -1 * b + (2 * n + 2 : ℤ) * 0 - a < 0),
      abs_of_pos (by linarith : 0 < -1 * b + (2 * n + 2 : ℤ) * 1 - a)] at this
    convert this using 1; ring

theorem tstep (hn : 2 ≤ n) (hw : InD n w) (IH : ∀ w', InD n w' → dis n w' < dis n w → Mn n w')
    {a : ℤ} (ha : a ∈ Icc (1 : ℤ) n) (h1 : w a ≤ a - (2 * n + 2) * 2)
    (ho : ∀ i ∈ Icc (1 : ℤ) n, i ≠ a → 0 < w i ∧ w i < 2 * n + 2) : Mn n w := by
  have ha' := mem_Icc.1 ha
  obtain ⟨w', a1, a2, a3, a4⟩ := tmove hn hw ha
  have e : dis n w' = dis n w - (2 * n + 2) * 2 := by
    have := sum_one (F := fun i => |w' i - i|) (G := fun i => |w i - i|) ha
      fun i hi h => by simp only [a3 i hi h]
    simp only [a2] at this
    rw [abs_of_nonpos (by linarith : w a + (2 * n + 2 : ℤ) * 2 - a ≤ 0),
      abs_of_nonpos (by linarith : w a - a ≤ 0)] at this
    unfold dis; rw [this]; ring
  obtain ⟨c, d1, d2, d3⟩ := IH w' a1 (by linarith)
  refine ⟨_, a4 c d1, by linarith, fun h => ?_⟩
  obtain ⟨i, hi, k, e1, e2⟩ := d3 (by linarith)
  have hi' := mem_Icc.1 hi
  by_cases hia : i = a
  · subst hia
    exact ⟨i, hi, k - 1, by linarith, fun j hj hji => by rw [← a3 j hj hji]; exact e2 j hj hji⟩
  · have h2 := ho i hi hia
    rw [a3 i hi hia] at e1
    have k1 := kge (n := n) (m := -1) (k := 2 * k) (by linarith)
    have k2 := kge (n := n) (m := 2 * k) (k := 1) (by linarith)
    obtain rfl : k = 0 := by omega
    refine ⟨a, ha, -1, ?_, fun j hj hja => ?_⟩
    · have := e2 a ha (Ne.symm hia); linarith
    · by_cases hji : j = i
      · rw [hji, e1]; ring
      · rw [← a3 j hj hja]; exact e2 j hj hji

end Bargain
