import Proofs.WoBase

/-!
# Roots are nonnegative or nonpositive

The proof is the one in J. E. Humphreys, Reflection groups and Coxeter groups, Section 5.4.
-/

namespace GoodWord
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℤ}

/-! ### Two simple reflections -/

/-- The alternating word of length `k` in `r` and `x` that ends in `r`. -/
def alt (r x : ι) : ℕ → List ι
  | 0 => []
  | k + 1 => alt x r k ++ [r]

theorem alt_length (k : ℕ) : ∀ r x : ι, (alt r x k).length = k := by
  induction k with
  | zero => intro r x; rfl
  | succ k ih => intro r x; simp [alt, ih]

theorem alt_suffix (n j : ℕ) : ∀ r x : ι, ∃ p, alt r x (n + j) = p ++ alt r x n := by
  induction n with
  | zero => intro r x; exact ⟨_, by simp [alt]; rfl⟩
  | succ n ih =>
    intro r x
    obtain ⟨p, hp⟩ := ih x r
    exact ⟨p, by rw [show n + 1 + j = n + j + 1 by omega, alt, alt, hp, List.append_assoc]⟩

/-- The coefficients of `alt r x k` applied to `c α_r + e α_x`, where `a = - A r x`, `b = - A x r`. -/
def co : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ × ℤ
  | 0, _, _, c, e => (c, e)
  | k + 1, a, b, c, e => (co k b a e (-c + a * e)).swap

theorem rf_two (h : Cartan A d) (r x : ι) (y : ι → ℤ) (c e : ℤ) :
    rf A r (y + (c • al r + e • al x)) =
      y + ((-c + -A r x * e - pr A r y) • al r + e • al x) := by
  funext i
  simp only [rf, pr_add, pr_smul, pr_al, h.diag, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem act_alt (h : Cartan A d) (k : ℕ) : ∀ (r x : ι) (c e : ℤ),
    act A (alt r x k) (c • al r + e • al x) =
      (co k (-A r x) (-A x r) c e).1 • al r + (co k (-A r x) (-A x r) c e).2 • al x := by
  induction k with
  | zero => intro r x c e; rfl
  | succ k ih =>
    intro r x c e
    have := rf_two h r x 0 c e
    rw [zero_add, zero_add, show pr A r (0 : ι → ℤ) = 0 by simp [pr], sub_zero] at this
    rw [alt, act_append, act_cons, act_nil, this, add_comm, ih x r]
    simp only [co, Prod.fst_swap, Prod.snd_swap]
    rw [add_comm]

/-- For `a b ≥ 4` all coefficients are nonnegative. -/
theorem co_grow (k : ℕ) : ∀ a b c e : ℤ, 0 ≤ a → 0 ≤ b → 4 ≤ a * b → 0 ≤ c → 0 ≤ e →
    2 * c ≤ a * e → 0 ≤ (co k a b c e).1 ∧ 0 ≤ (co k a b c e).2 := by
  induction k with
  | zero => intro a b c e _ _ _ h1 h2 _; exact ⟨h1, h2⟩
  | succ k ih =>
    intro a b c e ha hb hab hc he h
    have := ih b a e (-c + a * e) hb ha (by rwa [mul_comm]) he (by linarith)
      (by nlinarith [mul_le_mul_of_nonneg_left h hb, mul_le_mul_of_nonneg_right hab he])
    exact ⟨this.2, this.1⟩

/-- The order of the product of two simple reflections, if it is finite. -/
theorem braid (h : Cartan A d) {r x : ι} (hrx : r ≠ x) (hs : A r x * A x r < 4) :
    ∃ m, 0 < m ∧ act A (alt r x m) = act A (alt x r m) ∧
      ∀ k < m, 0 ≤ (co k (-A r x) (-A x r) 0 1).1 ∧ 0 ≤ (co k (-A r x) (-A x r) 0 1).2 := by
  have o1 := h.off r x hrx
  have o2 := h.off x r hrx.symm
  have s := h.sym r x
  have p1 := h.pos r
  have p2 := h.pos x
  have z1 : A r x = 0 → A x r = 0 := fun e => by
    rw [e, mul_zero] at s; rcases mul_eq_zero.1 s.symm with c | c <;> omega
  have z2 : A x r = 0 → A r x = 0 := fun e => by
    rw [e, mul_zero] at s; rcases mul_eq_zero.1 s with c | c <;> omega
  have cases : (A r x = 0 ∧ A x r = 0) ∨ (A r x = -1 ∧ A x r = -1) ∨ (A r x = -1 ∧ A x r = -2) ∨
      (A r x = -2 ∧ A x r = -1) ∨ (A r x = -1 ∧ A x r = -3) ∨ (A r x = -3 ∧ A x r = -1) := by
    by_cases e : A r x = 0
    · exact Or.inl ⟨e, z1 e⟩
    have e' : A x r ≠ 0 := fun c => e (z2 c)
    have b1 : -3 ≤ A r x := by nlinarith [show A x r ≤ -1 by omega]
    have b2 : -3 ≤ A x r := by nlinarith [show A r x ≤ -1 by omega]
    generalize A r x = a at *
    generalize A x r = b at *
    have : a = -1 ∨ a = -2 ∨ a = -3 := by omega
    have : b = -1 ∨ b = -2 ∨ b = -3 := by omega
    rcases ‹a = -1 ∨ _› with rfl | rfl | rfl <;> rcases ‹b = -1 ∨ _› with rfl | rfl | rfl <;> omega
  have st : ∀ (y : ι → ℤ) (c e : ℤ), rf A x (y + (c • al r + e • al x)) =
      y + (c • al r + (-e + -A x r * c - pr A x y) • al x) := fun y c e => by
    rw [add_comm (c • al r), rf_two h x r y e c, add_comm (c • al r)]
  have y0 : ∀ y : ι → ℤ, y = y + ((0 : ℤ) • al r + (0 : ℤ) • al x) := fun y => by simp
  have fin : ∀ m, m ≤ 6 → (∀ y : ι → ℤ, act A (alt r x m) (y + ((0 : ℤ) • al r + (0 : ℤ) • al x)) =
      act A (alt x r m) (y + ((0 : ℤ) • al r + (0 : ℤ) • al x))) →
      act A (alt r x m) = act A (alt x r m) := fun m _ H => by
    funext y; have := H y; rwa [← y0] at this
  rcases cases with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · refine ⟨2, by omega, fin 2 (by omega) fun y => ?_, ?_⟩
    · simp only [alt, List.nil_append, List.cons_append, act_cons, act_nil, rf_two h r x, st, e1, e2]
      congr 3 <;> ring
    · rw [e1, e2]; decide
  · refine ⟨3, by omega, fin 3 (by omega) fun y => ?_, ?_⟩
    · simp only [alt, List.nil_append, List.cons_append, act_cons, act_nil, rf_two h r x, st, e1, e2]
      congr 3 <;> ring
    · rw [e1, e2]; decide
  · refine ⟨4, by omega, fin 4 (by omega) fun y => ?_, ?_⟩
    · simp only [alt, List.nil_append, List.cons_append, act_cons, act_nil, rf_two h r x, st, e1, e2]
      congr 3 <;> ring
    · rw [e1, e2]; decide
  · refine ⟨4, by omega, fin 4 (by omega) fun y => ?_, ?_⟩
    · simp only [alt, List.nil_append, List.cons_append, act_cons, act_nil, rf_two h r x, st, e1, e2]
      congr 3 <;> ring
    · rw [e1, e2]; decide
  · refine ⟨6, by omega, fin 6 (by omega) fun y => ?_, ?_⟩
    · simp only [alt, List.nil_append, List.cons_append, act_cons, act_nil, rf_two h r x, st, e1, e2]
      congr 3 <;> ring
    · rw [e1, e2]; decide
  · refine ⟨6, by omega, fin 6 (by omega) fun y => ?_, ?_⟩
    · simp only [alt, List.nil_append, List.cons_append, act_cons, act_nil, rf_two h r x, st, e1, e2]
      congr 3 <;> ring
    · rw [e1, e2]; decide

/-- A reduced word in two letters is alternating. -/
theorem red_alt (h : Cartan A d) (p : List ι) : ∀ {r x : ι}, (∀ y ∈ p, y = r ∨ y = x) →
    Red A (p ++ [x]) → p = alt r x p.length := by
  induction p using List.reverseRecOn with
  | nil => intro r x _ _; rfl
  | append_singleton p y ih =>
    intro r x hp hr
    obtain rfl : y = r := by
      rcases hp y (by simp) with c | rfl
      · exact c
      · exact absurd hr (not_red_twice h)
    have := ih (r := x) (x := y) (fun z hz => (hp z (by simp [hz])).symm) hr.left
    rw [List.length_append, List.length_singleton, alt, ← this]

/-- The case of two generators. -/
theorem dihedral (h : Cartan A d) {r x : ι} (hrx : r ≠ x) {p : List ι}
    (hp : ∀ y ∈ p, y = r ∨ y = x) (hr : Red A (p ++ [x])) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ act A p (al x) = a • al r + b • al x := by
  have e := red_alt h p hp hr
  have key := act_alt h p.length r x 0 1
  rw [← e, zero_smul, one_smul, zero_add] at key
  suffices H : 0 ≤ (co p.length (-A r x) (-A x r) 0 1).1 ∧
      0 ≤ (co p.length (-A r x) (-A x r) 0 1).2 from ⟨_, _, H.1, H.2, key⟩
  have o1 := h.off r x hrx
  have o2 := h.off x r hrx.symm
  by_cases hs : A r x * A x r < 4
  swap
  · exact co_grow p.length (-A r x) (-A x r) 0 1 (by omega) (by omega) (by rw [neg_mul_neg]; omega)
      le_rfl zero_le_one (by omega)
  obtain ⟨m, m0, h1, h2⟩ := braid h hrx hs
  refine h2 _ ?_
  by_contra hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
  obtain ⟨q, hq⟩ := alt_suffix (m + 1) j x r
  have e2 : p ++ [x] = q ++ (alt r x m ++ [x]) := by
    rw [show m + 1 + j = p.length + 1 by omega] at hq
    calc p ++ [x] = alt r x p.length ++ [x] := by rw [← e]
      _ = _ := hq
  rw [e2] at hr
  have h3 : Red A (alt x r m ++ [x]) := hr.right.of_eq
    (by funext y; rw [act_append, act_append, h1]) (by simp [alt_length])
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact not_red_twice h h3

/-! ### All roots -/

/-- If `w s` is reduced, then `w` maps the simple root `s` to a nonnegative vector. -/
theorem red_nonneg (h : Cartan A d) (n : ℕ) : ∀ (w : List ι) (x : ι), w.length = n →
    Red A (w ++ [x]) → 0 ≤ act A w (al x) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w x hn hr
    rcases List.eq_nil_or_concat w with rfl | ⟨w0, r, rfl⟩
    · exact al_nonneg x
    rw [List.concat_eq_append] at hn hr ⊢
    have hrx : r ≠ x := by rintro rfl; exact not_red_twice h hr
    classical
    have ex : ∃ k, ∃ v p : List ι, act A (v ++ p) = act A (w0 ++ [r]) ∧
        v.length + p.length = n ∧ (∀ y ∈ p, y = r ∨ y = x) ∧ v.length = k :=
      ⟨_, w0, [r], rfl, by simpa using hn, by simp, rfl⟩
    obtain ⟨v, p, h1, h2, h3, h4⟩ := Nat.find_spec ex
    have hmin : ∀ v' p' : List ι, act A (v' ++ p') = act A (w0 ++ [r]) →
        v'.length + p'.length = n → (∀ y ∈ p', y = r ∨ y = x) → v.length ≤ v'.length :=
      fun v' p' a b c => by rw [h4]; exact Nat.find_min' ex ⟨v', p', a, b, c, rfl⟩
    have hv : v.length < n := by
      have := hmin w0 [r] rfl (by simpa using hn) (by simp)
      simp only [List.length_append, List.length_singleton] at hn; omega
    have hr1 : Red A (v ++ p) := hr.left.of_eq h1 (by rw [List.length_append, h2, hn])
    have hr2 : Red A (p ++ [x]) := by
      refine (Red.of_eq (v := v ++ (p ++ [x])) hr ?_ ?_).right
      · funext y; rw [← List.append_assoc, act_append, h1, ← act_append]
      · simp only [List.length_append, List.length_singleton] at hn ⊢; omega
    have good : ∀ y, y = r ∨ y = x → 0 ≤ act A v (al y) := by
      intro y hy
      by_cases hc : Red A (v ++ [y])
      · exact ih _ hv v y rfl hc
      exfalso
      obtain ⟨v', a1, a2, _, a4⟩ := drop_red h hr1.left hc
      have := hmin v' (y :: p) (by
          rw [← h1]; funext z
          rw [show v' ++ y :: p = v' ++ [y] ++ p by simp, act_append, a4, act_append])
        (by rw [List.length_cons]; omega) (by
          intro z hz; rcases List.mem_cons.1 hz with rfl | hz
          · exact hy
          · exact h3 z hz)
      omega
    obtain ⟨a, b, ha, hb, e⟩ := dihedral h hrx h3 hr2
    rw [← h1, act_append, e, act_add, act_smul, act_smul]
    exact add_nonneg (smul_nonneg ha (good r (Or.inl rfl))) (smul_nonneg hb (good x (Or.inr rfl)))

/-- If `w` is reduced and `w s` is not, then `w` maps the simple root `s` to a nonpositive vector. -/
theorem not_red_nonpos (h : Cartan A d) {w : List ι} {x : ι} (hw : Red A w)
    (hr : ¬ Red A (w ++ [x])) : act A w (al x) ≤ 0 := by
  obtain ⟨v, _, _, a3, a4⟩ := drop_red h hw hr
  rw [← a4, act_append, act_cons, act_nil, rf_al h, act_neg]
  exact neg_nonpos.2 (red_nonneg h _ v x rfl a3)

/-- Every root is nonnegative or nonpositive. -/
theorem nonneg_or (h : Cartan A d) (w : List ι) (x : ι) :
    0 ≤ act A w (al x) ∨ act A w (al x) ≤ 0 := by
  obtain ⟨v, h1, h2⟩ := exists_red (A := A) w
  rw [← h1]
  by_cases hr : Red A (v ++ [x])
  · exact Or.inl (red_nonneg h _ v x rfl hr)
  · exact Or.inr (not_red_nonpos h h2 hr)

end GoodWord
