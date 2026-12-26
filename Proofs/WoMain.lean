import Proofs.WoDel

/-!
# Root heights and words without short braids

J. B. Lewis and B. E. Tenner, "Disarray, reduced words, and 321-avoidance in George groups",
Monatsh. Math. 211 (2026), arXiv:2404.06379, Question 4.7.
-/

namespace GoodWord
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℤ}

/-- No reduced word for the element of `w` has a factor `s r s` with `A s r = -1`. -/
def Good (A : Matrix ι ι ℤ) (w : List ι) : Prop :=
  ∀ v, act A v = act A w → Red A v → ∀ a b s r, v = a ++ [s, r, s] ++ b → A s r ≠ -1

/-- `t` is a reflection with the positive root `β`. -/
def IsRefl (A : Matrix ι ι ℤ) (t : (ι → ℤ) → ι → ℤ) (β : ι → ℤ) : Prop :=
  ∃ u i, t = act A (u ++ i :: u.reverse) ∧ β = act A u (al i) ∧ 0 ≤ β

/-- The sum of the coefficients. -/
def ht (β : ι → ℤ) : ℤ := ∑ i, β i

theorem Good.mid {a u b : List ι} (hr : Red A (a ++ u ++ b)) (h : Good A (a ++ u ++ b)) :
    Good A u := by
  intro v h1 h2 p q s r e
  have l1 : v.length = u.length := le_antisymm (h2 u h1.symm) (hr.mid v h1)
  refine h (a ++ v ++ b) (act_mid h1 a b) (hr.of_eq (act_mid h1 a b) (by simp [l1])) (a ++ p)
    (q ++ b) s r (by rw [e]; simp only [List.append_assoc])

/-! ### Gaps between equal letters -/

/-- The weight of the letter `r` in a gap between two letters `s`. -/
def wt (A : Matrix ι ι ℤ) (s r : ι) : ℤ := if r = s then 0 else -A s r

theorem wt_nonneg (h : Cartan A d) (s r : ι) : 0 ≤ wt A s r := by
  unfold wt; split_ifs with c
  · exact le_rfl
  · have := h.off s r (Ne.symm c); omega

theorem wt_sum_nonneg (h : Cartan A d) (s : ι) (m : List ι) : 0 ≤ (m.map (wt A s)).sum := by
  induction m with
  | nil => simp
  | cons r m ih => rw [List.map_cons, List.sum_cons]; have := wt_nonneg h s r; omega

theorem comm (h : Cartan A d) {s r : ι} (hs : r ≠ s) (h0 : A s r = 0) :
    act A [s, r] = act A [r, s] := by
  have h1 : A r s = 0 := by
    have := h.sym s r
    rw [h0, mul_zero] at this
    rcases mul_eq_zero.1 this.symm with c | c
    · have := h.pos r; omega
    · exact c
  funext x i
  simp only [act_cons, act_nil, rf, sub_eq_add_neg, ← neg_smul, pr_add, pr_smul, pr_al, h0, h1,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A letter commutes with a word of weight `0`. -/
theorem comm_word (h : Cartan A d) {s : ι} (m : List ι) (hs : s ∉ m)
    (h0 : (m.map (wt A s)).sum = 0) : act A (s :: m) = act A (m ++ [s]) := by
  induction m with
  | nil => rfl
  | cons r m ih =>
    rw [List.mem_cons, not_or] at hs
    rw [List.map_cons, List.sum_cons] at h0
    have a1 := wt_nonneg h s r
    have a2 := wt_sum_nonneg h s m
    have a3 : A s r = 0 := by
      have : wt A s r = 0 := by omega
      unfold wt at this; rw [if_neg (Ne.symm hs.1)] at this; omega
    have := ih hs.2 (by omega)
    funext x
    rw [show s :: r :: m = [s, r] ++ m from rfl, act_append, comm h (Ne.symm hs.1) a3, act_cons,
      act_cons, act_nil, ← act_cons, this]
    rfl

/-- Between two letters `s` of a good reduced word there is a weight of at least `2`. -/
theorem gap (h : Cartan A d) {s : ι} {m : List ι} (hr : Red A (s :: m ++ [s]))
    (hg : Good A (s :: m ++ [s])) (hs : s ∉ m) : 2 ≤ (m.map (wt A s)).sum := by
  have key : ∀ m : List ι, s ∉ m → (m.map (wt A s)).sum = 1 →
      ∃ m1 r m2, m = m1 ++ r :: m2 ∧ (m1.map (wt A s)).sum = 0 ∧ A s r = -1 ∧
        (m2.map (wt A s)).sum = 0 := by
    intro m
    induction m with
    | nil => intro _ c; simp at c
    | cons r m ih =>
      intro hs h0
      rw [List.mem_cons, not_or] at hs
      rw [List.map_cons, List.sum_cons] at h0
      have a1 := wt_nonneg h s r
      have a2 := wt_sum_nonneg h s m
      by_cases c : wt A s r = 0
      · obtain ⟨m1, r', m2, e, b1, b2, b3⟩ := ih hs.2 (by omega)
        exact ⟨r :: m1, r', m2, by rw [e]; rfl, by rw [List.map_cons, List.sum_cons, b1, c]; rfl,
          b2, b3⟩
      · refine ⟨[], r, m, rfl, rfl, ?_, by omega⟩
        have : wt A s r = 1 := by omega
        unfold wt at this; rw [if_neg (Ne.symm hs.1)] at this; omega
  have a2 := wt_sum_nonneg h s m
  by_contra hc
  rcases (by omega : (m.map (wt A s)).sum = 0 ∨ (m.map (wt A s)).sum = 1) with c | c
  · have e := comm_word h m hs c
    have : act A m = act A (s :: m ++ [s]) := by
      funext x
      rw [act_append, e, ← act_append, act_cancel h]
    have := hr m this
    simp only [List.length_append, List.length_cons] at this
    omega
  · obtain ⟨m1, r, m2, rfl, b1, b2, b3⟩ := key m hs c
    simp only [List.mem_append, List.mem_cons, not_or] at hs
    have e1 := comm_word h m1 hs.1 b1
    have e2 := comm_word h m2 hs.2.2 b3
    have e : act A (m1 ++ [s, r, s] ++ m2) = act A (s :: (m1 ++ r :: m2) ++ [s]) := by
      funext x
      rw [show s :: (m1 ++ r :: m2) ++ [s] = (s :: m1) ++ ([r] ++ (m2 ++ [s])) by simp,
        show m1 ++ [s, r, s] ++ m2 = (m1 ++ [s]) ++ ([r] ++ (s :: m2)) by simp,
        act_append, act_append [r], e2, ← e1, act_append (s :: m1), act_append [r]]
    exact hg _ e (hr.of_eq e (by simp; omega)) m1 m2 s r rfl b2

/-- Counting of the gaps. -/
theorem gaps (A : Matrix ι ι ℤ) (s : ι) (z : List ι) : ∀ m : List ι, s ∉ m →
    (∀ a m' b, s :: m ++ z = a ++ (s :: m' ++ [s]) ++ b → s ∉ m' → 2 ≤ (m'.map (wt A s)).sum) →
    (∀ y ∈ m, 0 ≤ wt A s y) → (∀ y ∈ z, 0 ≤ wt A s y) →
    2 * (z.count s : ℤ) ≤ (m.map (wt A s)).sum + (z.map (wt A s)).sum := by
  induction z with
  | nil =>
    intro m _ _ h0 _
    simpa using List.sum_nonneg (by simpa using h0)
  | cons x z ih =>
    intro m hm H h0 h1
    by_cases hx : x = s
    · subst hx
      have a1 := H [] m z (by simp) hm
      have a2 := ih [] (by simp) (fun a m' b e => H (x :: m ++ a) m' b (by
          rw [show x :: m ++ x :: z = (x :: m) ++ (x :: [] ++ z) by simp, e]
          simp only [List.append_assoc])) (by simp) fun y hy => h1 y (by simp [hy])
      have : wt A x x = 0 := if_pos rfl
      rw [List.count_cons_self, List.map_cons, List.sum_cons, this]
      push_cast
      simp only [List.map_nil, List.sum_nil] at a2
      linarith
    · have := ih (m ++ [x]) (by simp [hm, Ne.symm hx]) (fun a m' b e => H a m' b (by
          rw [← e]; simp)) (by
          intro y hy
          rcases List.mem_append.1 hy with c | c
          · exact h0 y c
          · rw [List.mem_singleton.1 c]; exact h1 x (by simp)) fun y hy => h1 y (by simp [hy])
      rw [List.count_cons_of_ne hx, List.map_cons, List.sum_cons]
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil] at this
      linarith

theorem sum_count (f : ι → ℤ) (z : List ι) : (z.map f).sum = ∑ r, f r * (z.count r : ℤ) := by
  induction z with
  | nil => simp
  | cons x z ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.count_cons, beq_iff_eq]
    push_cast
    simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    ring

/-! ### The word of a reflection -/

/-- Every reflection has a word `W` such that the good reduced subwords of `W` contain every letter at
most as often as the coefficient of the root says. -/
theorem refl_word (h : Cartan A d) (n : ℕ) : ∀ (u : List ι) (i : ι), 0 ≤ act A u (al i) →
    ht (act A u (al i)) ≤ n → ∃ W : List ι, act A W = act A (u ++ i :: u.reverse) ∧
      ∀ z, z.Sublist W → Red A z → Good A z → ∀ j, (z.count j : ℤ) ≤ act A u (al i) j := by
  induction n with
  | zero =>
    intro u i h0 h1
    exfalso
    have : act A u (al i) = 0 := by
      have := (sum_eq_zero_iff_of_nonneg fun j _ => h0 j).1
        (le_antisymm (by simpa [ht] using h1) (sum_nonneg fun j _ => h0 j))
      funext j; exact this j (mem_univ j)
    have e := act_rev h u (al i)
    rw [this] at e
    have e2 := act_smul (A := A) u.reverse 0 0
    rw [zero_smul, zero_smul, e] at e2
    have := congrFun e2 i
    rw [al_self] at this; simp at this
  | succ n ih =>
    intro u i h0 h1
    by_cases hs : ∃ s, act A u (al i) = al s
    · obtain ⟨s, hs⟩ := hs
      refine ⟨[s], (refl_simple h hs).symm ▸ rfl, fun z hz _ _ j => ?_⟩
      have := hz.count_le j
      rw [hs]
      by_cases c : j = s
      · subst c; rw [al_self]; simp at this; exact_mod_cast this
      · rw [al_ne c]; rw [List.count_singleton] at this
        have e : (s == j) = false := by simpa using Ne.symm c
        simp [e] at this
        simp [this]
    push_neg at hs
    set β := act A u (al i) with hβ
    -- a simple reflection that makes the root smaller
    obtain ⟨s, d1⟩ : ∃ s, 0 < pr A s β := by
      by_contra hc
      push_neg at hc
      have a1 := bf_act h u (al i) (al i)
      rw [← hβ, bf_al, pr_al, h.diag] at a1
      have a2 : bf A d β β ≤ 0 := sum_nonpos fun r _ =>
        mul_nonpos_of_nonneg_of_nonpos (h0 r) (mul_nonpos_of_nonneg_of_nonpos (h.pos r).le (hc r))
      have := h.pos i
      omega
    have b1 : act A (s :: u) (al i) = rf A s β := rfl
    have b2 : 0 ≤ act A (s :: u) (al i) := by
      refine (nonneg_or h (s :: u) i).resolve_right fun c => hs s ?_
      refine root_simple h h0 fun r hr => le_antisymm ?_ (h0 r)
      have := c r
      rwa [b1, rf_ne hr] at this
    have b3 : ht (rf A s β) = ht β - pr A s β := by
      have : ∑ r, al s r = 1 := by simp [al]
      simp only [ht, rf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, this,
        mul_one]
    obtain ⟨W, h2, h3⟩ := ih (s :: u) i b2 (by rw [b1, b3]; push_cast at h1; omega)
    refine ⟨s :: W ++ [s], ?_, ?_⟩
    · funext x
      rw [act_append, act_cons, h2, act_append, act_append, act_cons s u, rf_rf h, act_cons i,
        act_cons i, List.reverse_cons, act_append, act_cons s [], act_cons s [], act_nil, act_nil,
        rf_rf h]
    intro z hz hr hg j
    -- the parts of the subword
    obtain ⟨y, z2, rfl, hy, hz2⟩ := List.sublist_append_iff.1 hz
    obtain ⟨z1, z', rfl, hz1, hz'⟩ : ∃ z1 z' : List ι, y = z1 ++ z' ∧ (z1 = [] ∨ z1 = [s]) ∧
        z'.Sublist W := by
      rcases List.sublist_cons_iff.1 hy with c | ⟨r, rfl, c⟩
      · exact ⟨[], y, rfl, Or.inl rfl, c⟩
      · exact ⟨[s], r, rfl, Or.inr rfl, c⟩
    have hz2 : z2 = [] ∨ z2 = [s] := List.sublist_singleton.1 hz2
    have c1 := h3 z' hz' hr.mid (hg.mid hr)
    rw [b1] at c1
    simp only [List.count_append]
    by_cases hj : j = s
    swap
    · have e1 : z1.count j = 0 := by rcases hz1 with rfl | rfl <;> simp [Ne.symm hj]
      have e2 : z2.count j = 0 := by rcases hz2 with rfl | rfl <;> simp [Ne.symm hj]
      have := c1 j
      rw [rf_ne hj] at this
      rw [e1, e2]; simpa using this
    subst hj
    have c2 := c1 j
    rw [rf_at] at c2
    have e1 : z1.count j ≤ 1 := by rcases hz1 with rfl | rfl <;> simp
    have e2 : z2.count j ≤ 1 := by rcases hz2 with rfl | rfl <;> simp
    by_contra hc
    push_cast at hc
    -- only one case remains
    have p1 : pr A j β = 1 := by omega
    have p2 : z1 = [j] := by
      rcases hz1 with rfl | rfl
      · simp at hc; omega
      · rfl
    have p3 : z2 = [j] := by
      rcases hz2 with rfl | rfl
      · simp at hc; omega
      · rfl
    subst p2 p3
    have p4 : (z'.count j : ℤ) = β j - 1 := by simp at hc; omega
    have g := gaps A j (z' ++ [j]) [] (by simp) (fun a m b e hm => by
      have e' : [j] ++ z' ++ [j] = a ++ (j :: m ++ [j]) ++ b := by rw [← e]; simp
      rw [e'] at hr hg
      exact gap h hr.mid (hg.mid hr) hm) (by simp) fun y _ => wt_nonneg h j y
    have w0 : wt A j j = 0 := if_pos rfl
    simp only [List.count_append, List.count_singleton_self, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, w0] at g
    push_cast at g
    rw [sum_count] at g
    -- the value of the smaller root on the coroot
    have q1 : pr A j (rf A j β) = -1 := by
      have : rf A j β = β + (- pr A j β) • al j := by rw [neg_smul, ← sub_eq_add_neg]; rfl
      rw [this, pr_add, pr_smul, pr_al, h.diag, p1]; ring
    have q2 : ∑ r, wt A j r * (z'.count r : ℤ) ≤ ∑ r, wt A j r * rf A j β r :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (c1 r) (wt_nonneg h j r)
    have q3 : ∑ r, wt A j r * rf A j β r = 2 * rf A j β j - pr A j (rf A j β) := by
      have : ∀ r, wt A j r * rf A j β r = (if r = j then 2 * rf A j β j else 0) -
          A j r * rf A j β r := by
        intro r
        unfold wt
        split_ifs with c
        · subst c; rw [h.diag]; ring
        · ring
      rw [sum_congr rfl fun r _ => this r, sum_sub_distrib, sum_ite_eq' univ j, if_pos (mem_univ j)]
      rfl
    rw [q3, q1, rf_at, p1] at q2
    linarith

/-! ### Factorizations -/

/-- The composition of a list of maps. -/
def comp (l : List (((ι → ℤ) → ι → ℤ) × (ι → ℤ))) : (ι → ℤ) → ι → ℤ :=
  l.foldr (fun p f => p.1 ∘ f) id

/-- In a factorization of the element of a good reduced word `w` into reflections, the sum of the
positive roots has every coefficient at least as large as the number of the letters in `w`. -/
theorem count_le (h : Cartan A d) (l : List (((ι → ℤ) → ι → ℤ) × (ι → ℤ)))
    (hl : ∀ p ∈ l, IsRefl A p.1 p.2) : ∃ W : List ι, act A W = comp l ∧
      ∀ z, z.Sublist W → Red A z → Good A z → ∀ j, (z.count j : ℤ) ≤ (l.map Prod.snd).sum j := by
  induction l with
  | nil =>
    refine ⟨[], rfl, fun z hz _ _ j => ?_⟩
    rw [List.sublist_nil.1 hz]; simp
  | cons p l ih =>
    obtain ⟨W, h1, h2⟩ := ih fun q hq => hl q (by simp [hq])
    obtain ⟨u, i, e1, e2, e3⟩ := hl p (by simp)
    rw [e2] at e3
    obtain ⟨V, h3, h4⟩ := refl_word h _ u i e3 (Int.self_le_toNat _)
    refine ⟨V ++ W, ?_, fun z hz hr hg j => ?_⟩
    · funext x; rw [act_append, h1, h3, ← e1]; rfl
    · obtain ⟨z1, z2, rfl, a1, a2⟩ := List.sublist_append_iff.1 hz
      have b1 := h4 z1 a1 hr.left (Good.mid (a := []) (b := z2) (by simpa using hr)
        (by simpa using hg)) j
      have b2 := h2 z2 a2 hr.right (Good.mid (a := z1) (b := []) (by simpa using hr)
        (by simpa using hg)) j
      rw [← e2] at b1
      rw [List.count_append, List.map_cons, List.sum_cons, Pi.add_apply]
      push_cast; linarith

/-- The coefficientwise bound for all factorizations of the element of a good reduced word. -/
theorem good_count (h : Cartan A d) {w : List ι} (hr : Red A w) (hg : Good A w)
    (l : List (((ι → ℤ) → ι → ℤ) × (ι → ℤ))) (hl : ∀ p ∈ l, IsRefl A p.1 p.2)
    (e : comp l = act A w) :
    ∃ z, Red A z ∧ act A z = act A w ∧ ∀ j, (z.count j : ℤ) ≤ (l.map Prod.snd).sum j := by
  obtain ⟨W, h1, h2⟩ := count_le h l hl
  obtain ⟨z, h3, h4, h5⟩ := red_sublist h W
  have e' : act A z = act A w := by rw [h4, h1, e]
  exact ⟨z, h5, e', h2 z h3 h5 fun v a => hg v (a.trans e')⟩

/-! ### Lengths -/

theorem comp_append (l l' : List (((ι → ℤ) → ι → ℤ) × (ι → ℤ))) :
    comp (l ++ l') = comp l ∘ comp l' := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.cons_append, comp, List.foldr_cons, ← comp, ih]; rfl

theorem ht_al (s : ι) : ht (al s) = 1 := by simp [ht, al]

/-- The factorization into simple reflections. -/
theorem simple (A : Matrix ι ι ℤ) (w : List ι) : ∃ l : List (((ι → ℤ) → ι → ℤ) × (ι → ℤ)),
    (∀ p ∈ l, IsRefl A p.1 p.2) ∧ comp l = act A w ∧
      (l.map fun p => ht p.2).sum = w.length := by
  induction w with
  | nil => exact ⟨[], by simp, rfl, by simp⟩
  | cons s w ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    refine ⟨(act A [s], al s) :: l, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨[], s, rfl, rfl, al_nonneg s⟩
      · exact h1 p hp
    · funext x; rw [act_cons, ← h2]; rfl
    · rw [List.map_cons, List.sum_cons, h3, ht_al, List.length_cons]; push_cast; ring

theorem sum_ht (l : List (((ι → ℤ) → ι → ℤ) × (ι → ℤ))) :
    (l.map fun p => ht p.2).sum = ∑ j, (l.map Prod.snd).sum j := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    simp only [Pi.add_apply, sum_add_distrib]; rfl

theorem sum_count_length (z : List ι) : ∑ j, (z.count j : ℤ) = z.length := by
  have := sum_count (fun _ : ι => (1 : ℤ)) z
  simp only [one_mul] at this
  rw [← this]; simp

/-- **An answer to Question 4.7 of Lewis and Tenner.**  Let `w` be a reduced word.  The smallest total
height of a factorization of its element into reflections is the length of `w` if and only if no
reduced word for the element has a factor `s r s` with `A s r = -1`. -/
theorem height_eq_length_iff (h : Cartan A d) {w : List ι} (hr : Red A w) :
    Good A w ↔ IsLeast {c : ℤ | ∃ l : List (((ι → ℤ) → ι → ℤ) × (ι → ℤ)),
      (∀ p ∈ l, IsRefl A p.1 p.2) ∧ comp l = act A w ∧ (l.map fun p => ht p.2).sum = c}
      w.length := by
  constructor
  · intro hg
    refine ⟨simple A w, ?_⟩
    rintro _ ⟨l, h1, h2, rfl⟩
    obtain ⟨z, a1, a2, a3⟩ := good_count h hr hg l h1 h2
    have : (w.length : ℤ) ≤ z.length := by exact_mod_cast hr z a2
    rw [sum_ht]
    refine this.trans ?_
    rw [← sum_count_length]
    exact sum_le_sum fun j _ => a3 j
  · rintro ⟨_, H⟩ v hv hr' a b s r e hA
    obtain ⟨l1, a1, a2, a3⟩ := simple A a
    obtain ⟨l2, b1, b2, b3⟩ := simple A b
    have c : act A [s] (al r) = al r + al s := by
      funext i
      simp only [act_cons, act_nil, rf, pr_al, hA, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.add_apply]
      ring
    have := H ⟨l1 ++ (act A [s, r, s], act A [s] (al r)) :: l2, ?_, ?_, rfl⟩
    · rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, a3, b3, c] at this
      have e1 : ht (al r + al s) = ht (al r) + ht (al s) := by
        simp only [ht, Pi.add_apply, sum_add_distrib]
      rw [e1, ht_al, ht_al] at this
      have l := hr' w hv.symm
      rw [e] at l
      simp only [List.length_append, List.length_cons, List.length_nil] at l
      omega
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact a1 p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨[s], r, rfl, rfl, by rw [c]; exact add_nonneg (al_nonneg r) (al_nonneg s)⟩
      · exact b1 p hp
    · rw [comp_append, a2, comp, List.foldr_cons, ← comp, b2, ← hv, e]
      funext x
      rw [act_append, act_append]; rfl

end GoodWord
