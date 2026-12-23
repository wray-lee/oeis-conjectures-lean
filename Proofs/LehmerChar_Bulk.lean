import Proofs.LehmerChar_PhiD
import Proofs.LehmerHomomesy_Projection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Signed counts of permutations with free letters.

A family of `t` free positions is compared with one distinguished position.
Removing the free letters one at a time shows that the signed sum over all
permutations of the positions equals a sum over the permutations of the
remaining positions, weighted by a function `G` that depends only on the number
of remaining letters and on the rank of the distinguished one.
-/

namespace LehmerHomomesy

open Finset

/-- Signed count obtained by inserting `t` free letters into `N` letters,
`b` of which lie below the distinguished letter. -/
def G : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | t + 1, N, b => (N - b : ℤ) * G t (N + 1) b - (b + 1 : ℤ) * G t (N + 1) (b + 1)

theorem G_zero (N b : ℕ) : G 0 N b = 1 := rfl

theorem G_succ (t N b : ℕ) :
    G (t + 1) N b = (N - b : ℤ) * G t (N + 1) b - (b + 1 : ℤ) * G t (N + 1) (b + 1) := rfl

open Classical in
/-- Sign factor: `-1` if the proposition holds, else `1`. -/
noncomputable def sg (p : Prop) : ℤ := if p then -1 else 1

theorem sg_pos {p : Prop} (h : p) : sg p = -1 := if_pos h
theorem sg_neg {p : Prop} (h : ¬p) : sg p = 1 := if_neg h

/-- A sum over `Perm (Fin (N + 1))` splits according to the first value. -/
theorem sum_perm_succ {N : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Equiv.Perm (Fin (N + 1)) → M) :
    ∑ τ, f τ = ∑ x : Fin (N + 1), ∑ τ : Equiv.Perm (Fin N), f (insertFirst x τ) := by
  rw [← Equiv.sum_comp (insertFirstEquiv N) f, Fintype.sum_prod_type]
  rfl

theorem succAbove_val' {N : ℕ} (x : Fin (N + 1)) (z : Fin N) :
    (x.succAbove z).1 = if x.1 ≤ z.1 then z.1 + 1 else z.1 := by
  by_cases h : x.1 ≤ z.1
  · rw [if_pos h, Fin.succAbove_of_le_castSucc x z (by rw [Fin.le_def]; exact h), Fin.val_succ]
  · rw [if_neg h, Fin.succAbove_of_castSucc_lt x z (by
      rw [Fin.lt_def, Fin.val_castSucc]; omega), Fin.val_castSucc]

theorem lt_succAbove_iff_val {N : ℕ} (x : Fin (N + 1)) (z : Fin N) :
    x < x.succAbove z ↔ x.1 ≤ z.1 := by
  rw [Fin.lt_def, succAbove_val']
  split_ifs <;> omega

theorem succAbove_lt_iff' {N : ℕ} (x : Fin (N + 1)) (z : Fin N) :
    x.succAbove z < x ↔ z.1 < x.1 := by
  rw [Fin.lt_def, succAbove_val']
  split_ifs <;> omega

theorem sum_range_ite_lt {N a : ℕ} (ha : a ≤ N) (α β : ℤ) :
    ∑ i ∈ range N, (if i < a then α else β) = a * α + (N - a) * β := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [sum_range_add, sum_congr rfl fun i hi => if_pos (mem_range.mp hi),
    sum_congr rfl fun i _ => if_neg (by omega : ¬ a + i < a)]
  simp

/-- One insertion. -/
theorem sum_one_insert {N : ℕ} (z : Fin N) (H : ℕ → ℤ) :
    ∑ x : Fin (N + 1), sg (x < x.succAbove z) * H (x.succAbove z).1 =
      (N - z.1 : ℤ) * H z.1 - (z.1 + 1 : ℤ) * H (z.1 + 1) := by
  have hz := z.2
  have h : ∀ x : Fin (N + 1), sg (x < x.succAbove z) * H (x.succAbove z).1 =
      (fun i : ℕ => if i < z.1 + 1 then -H (z.1 + 1) else H z.1) x.1 := by
    intro x
    rw [succAbove_val']
    by_cases hx : x.1 ≤ z.1
    · rw [sg_pos ((lt_succAbove_iff_val x z).2 hx), if_pos hx]
      simp only [if_pos (Nat.lt_succ_of_le hx)]
      ring
    · rw [sg_neg (mt (lt_succAbove_iff_val x z).1 hx), if_neg hx]
      simp only [if_neg (show ¬ x.1 < z.1 + 1 by omega)]
      ring
  rw [sum_congr rfl fun x _ => h x,
    Fin.sum_univ_eq_sum_range (fun i => if i < z.1 + 1 then -H (z.1 + 1) else H z.1) (N + 1),
    sum_range_ite_lt (by omega)]
  push_cast
  ring

/-- Removing the free letters. The positions `Fin r` split into `t` free ones
(`u`) and `N` others (`c`); the distinguished position is `c p`. -/
theorem sum_free {r : ℕ} : ∀ (t N : ℕ) (u : Fin t → Fin r) (c : Fin N → Fin r)
    (_ : Function.Injective u) (_ : Function.Injective c) (_ : ∀ i a, u i ≠ c a)
    (_ : t + N = r) (p : Fin N) (Φ : (Fin N → Fin N → Prop) → ℤ),
    ∑ ρ : Equiv.Perm (Fin r), (∏ i, sg (ρ (u i) < ρ (c p))) * Φ (fun a b => ρ (c a) < ρ (c b)) =
      ∑ τ : Equiv.Perm (Fin N), Φ (fun a b => τ a < τ b) * G t N (τ p).1 := by
  intro t
  induction t with
  | zero =>
    intro N u c _ hc _ hr p Φ
    have hr' : N = r := by omega
    subst hr'
    have h := Equiv.sum_comp (Equiv.mulRight (Equiv.ofBijective c (Finite.injective_iff_bijective.1 hc)))
      (fun τ : Equiv.Perm (Fin N) => Φ (fun a b => τ a < τ b))
    simp only [Fin.prod_univ_zero, one_mul, G_zero, mul_one]
    rw [← h]
    rfl
  | succ t ih =>
    intro N u c hu hc hd hr p Φ
    have h := ih (N + 1) (fun i => u i.succ) (Fin.cons (u 0) c)
      (fun i j hij => Fin.succ_injective _ (hu hij))
      (by
        rw [Fin.cons_injective_iff]
        exact ⟨fun ⟨a, ha⟩ => hd 0 a ha.symm, hc⟩)
      (by
        intro i a
        refine Fin.cases ?_ (fun b => ?_) a
        · rw [Fin.cons_zero]
          exact fun hh => absurd (hu hh) (Fin.succ_ne_zero i)
        · rw [Fin.cons_succ]
          exact hd _ _)
      (by omega) p.succ
      (fun R => sg (R 0 p.succ) * Φ (fun a b => R a.succ b.succ))
    simp only [Fin.cons_succ, Fin.cons_zero] at h
    have hL : ∀ ρ : Equiv.Perm (Fin r),
        (∏ i, sg (ρ (u i) < ρ (c p))) * Φ (fun a b => ρ (c a) < ρ (c b)) =
        (∏ i : Fin t, sg (ρ (u i.succ) < ρ (c p))) *
          (sg (ρ (u 0) < ρ (c p)) * Φ (fun a b => ρ (c a) < ρ (c b))) := by
      intro ρ
      rw [Fin.prod_univ_succ]
      ring
    rw [sum_congr rfl fun ρ _ => hL ρ, h, sum_perm_succ, sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    simp only [insertFirst_zero, insertFirst_succ, Fin.succAbove_lt_succAbove_iff]
    rw [G_succ, ← sum_one_insert (τ p) (fun b => G t (N + 1) b), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    ring

/-- A permutation is determined by its comparisons. -/
theorem perm_eq_of_lt {k : ℕ} {τ π : Equiv.Perm (Fin k)}
    (h : ∀ a b, τ a < τ b ↔ π a < π b) : τ = π := by
  let e : Fin k ≃o Fin k :=
    { toEquiv := π.symm.trans τ
      map_rel_iff' := by
        intro a b
        have h' := h (π.symm b) (π.symm a)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
        change τ (π.symm a) ≤ τ (π.symm b) ↔ a ≤ b
        rw [← not_lt, h', not_lt] }
  have he : e = OrderIso.refl _ := Subsingleton.elim _ _
  ext a
  have h1 := congrArg (fun f : Fin k ≃o Fin k => f (π a)) he
  change τ (π.symm (π a)) = π a at h1
  rw [Equiv.symm_apply_apply] at h1
  rw [h1]

open Classical in
/-- Only the pattern itself matches the pattern. -/
theorem sum_match {k : ℕ} (pat : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin k) → ℤ) :
    ∑ τ : Equiv.Perm (Fin k), (if ∀ a b, τ a < τ b ↔ pat a < pat b then f τ else 0) = f pat := by
  rw [sum_eq_single pat]
  · exact if_pos fun a b => Iff.rfl
  · intro τ _ hne
    exact if_neg fun h => hne (perm_eq_of_lt h)
  · intro h
    exact absurd (mem_univ _) h

/-! ### The two bulk sums -/

/-- Sum over the inserted last letter, the distinguished letter having rank
`g` and the last pattern letter value `v`. -/
def wSum (H : ℕ → ℤ) (k v g : ℕ) : ℤ :=
  if g ≤ v then (g + 1 : ℤ) * H (g + 1) + (k - 2 * v - 1 + g : ℤ) * H g
  else -(g - 2 * v - 1 : ℤ) * H (g + 1) + (k + 1 - g : ℤ) * H g

theorem sum_last {k : ℕ} (v : Fin k) (z : Fin (k + 1)) (H : ℕ → ℤ) :
    ∑ w : Fin (k + 2), sg (w < w.succAbove (z.succAbove v)) *
        (sg (w < w.succAbove z) * H (w.succAbove z).1) = wSum H k v.1 z.1 := by
  have hv := v.2
  have hz := z.2
  have h : ∀ w : Fin (k + 2), sg (w < w.succAbove (z.succAbove v)) *
      (sg (w < w.succAbove z) * H (w.succAbove z).1) =
      (fun i : ℕ => (if i < (if z.1 ≤ v.1 then v.1 + 1 else v.1) + 1 then (-1 : ℤ) else 1) *
        (if i < z.1 + 1 then -H (z.1 + 1) else H z.1)) w.1 := by
    intro w
    have h1 : sg (w < w.succAbove (z.succAbove v)) =
        if w.1 < (if z.1 ≤ v.1 then v.1 + 1 else v.1) + 1 then (-1 : ℤ) else 1 := by
      have e := lt_succAbove_iff_val w (z.succAbove v)
      rw [succAbove_val' z v] at e
      split_ifs at e ⊢ <;> first
        | exact sg_pos (e.2 (by omega))
        | exact sg_neg (fun hh => by have := e.1 hh; omega)
    have h2 : sg (w < w.succAbove z) * H (w.succAbove z).1 =
        if w.1 < z.1 + 1 then -H (z.1 + 1) else H z.1 := by
      rw [succAbove_val']
      by_cases hx : w.1 ≤ z.1
      · rw [sg_pos ((lt_succAbove_iff_val w z).2 hx), if_pos hx, if_pos (by omega)]
        ring
      · rw [sg_neg (mt (lt_succAbove_iff_val w z).1 hx), if_neg hx, if_neg (by omega)]
        ring
    rw [h1, h2]
  rw [sum_congr rfl fun x _ => h x, Fin.sum_univ_eq_sum_range
    (fun i => (if i < (if z.1 ≤ v.1 then v.1 + 1 else v.1) + 1 then (-1 : ℤ) else 1) *
      (if i < z.1 + 1 then -H (z.1 + 1) else H z.1)) (k + 2)]
  unfold wSum
  by_cases hzv : z.1 ≤ v.1
  · simp only [if_pos hzv]
    have e : ∀ i ∈ range (k + 2), (if i < v.1 + 1 + 1 then (-1 : ℤ) else 1) *
        (if i < z.1 + 1 then -H (z.1 + 1) else H z.1) =
        (if i < z.1 + 1 then H (z.1 + 1) + H z.1 else 0) +
          (if i < v.1 + 1 + 1 then -H z.1 else H z.1) := by
      intro i _
      split_ifs <;> first | omega | ring
    rw [sum_congr rfl e, sum_add_distrib, sum_range_ite_lt (by omega),
      sum_range_ite_lt (by omega)]
    push_cast
    ring
  · simp only [if_neg hzv]
    have e : ∀ i ∈ range (k + 2), (if i < v.1 + 1 then (-1 : ℤ) else 1) *
        (if i < z.1 + 1 then -H (z.1 + 1) else H z.1) =
        (if i < v.1 + 1 then 2 * H (z.1 + 1) else 0) +
          (if i < z.1 + 1 then -H (z.1 + 1) else H z.1) := by
      intro i _
      split_ifs <;> first | omega | ring
    rw [sum_congr rfl e, sum_add_distrib, sum_range_ite_lt (by omega),
      sum_range_ite_lt (by omega)]
    push_cast
    ring

/-- First bulk sum: the pattern ends at the last two positions. -/
noncomputable def sumA (t k v3 v4 : ℕ) : ℤ :=
  ∑ g ∈ range (k + 1), sg (v4 < v3) * (sg (v3 < g) * sg (v4 < g)) * G t (k + 1) g

/-- Second bulk sum: one free letter follows the pattern. -/
noncomputable def sumB (t k v3 v4 : ℕ) : ℤ :=
  ∑ g ∈ range (k + 1), sg (v3 < g) * sg (v4 < g) * wSum (G t (k + 2)) k v4 g

open Classical in
/-- The first bulk sum as a signed count over permutations. -/
theorem sum_bulkA {t k r : ℕ} (hr : t + (k + 1) = r) (pat : Equiv.Perm (Fin k)) (x y : Fin k)
    (u : Fin t → Fin r) (z : Fin r) (g : Fin k → Fin r) (hu : Function.Injective u)
    (hg : Function.Injective g) (huz : ∀ i, u i ≠ z) (hug : ∀ i a, u i ≠ g a)
    (hzg : ∀ a, g a ≠ z) :
    ∑ ρ : Equiv.Perm (Fin r), (if MatchesR pat ρ g then
        (∏ i, sg (ρ (u i) < ρ z)) *
          (sg (ρ (g y) < ρ (g x)) * (sg (ρ (g x) < ρ z) * sg (ρ (g y) < ρ z))) else 0) =
      sumA t k (pat x).1 (pat y).1 := by
  have h := sum_free t (k + 1) u (Fin.cons z g) hu
    (by rw [Fin.cons_injective_iff]; exact ⟨fun ⟨a, ha⟩ => hzg a ha, hg⟩)
    (by intro i a; refine Fin.cases ?_ (fun b => ?_) a
        · rw [Fin.cons_zero]; exact huz i
        · rw [Fin.cons_succ]; exact hug i b) hr 0
    (fun R => if ∀ a b : Fin k, R a.succ b.succ ↔ pat a < pat b then
      sg (R y.succ x.succ) * (sg (R x.succ 0) * sg (R y.succ 0)) else 0)
  simp only [Fin.cons_succ, Fin.cons_zero] at h
  refine (Eq.trans (sum_congr rfl fun ρ _ => ?_) h).trans ?_
  · rw [mul_ite, mul_zero]
    exact if_congr Iff.rfl rfl rfl
  rw [sum_perm_succ]
  simp only [insertFirst_zero, insertFirst_succ, Fin.succAbove_lt_succAbove_iff, ite_mul, zero_mul]
  rw [sum_congr rfl fun z' _ => sum_match pat (fun τ => sg (τ y < τ x) *
    (sg (z'.succAbove (τ x) < z') * sg (z'.succAbove (τ y) < z')) * G t (k + 1) z'.1)]
  unfold sumA
  rw [← Fin.sum_univ_eq_sum_range (fun g => sg ((pat y).1 < (pat x).1) *
    (sg ((pat x).1 < g) * sg ((pat y).1 < g)) * G t (k + 1) g)]
  refine sum_congr rfl fun z' _ => ?_
  simp only [succAbove_lt_iff']
  simp only [Fin.lt_def]

open Classical in
/-- The second bulk sum as a signed count over permutations. -/
theorem sum_bulkB {t k r : ℕ} (hr : t + (k + 2) = r) (pat : Equiv.Perm (Fin k)) (x y : Fin k)
    (u : Fin t → Fin r) (z w : Fin r) (g : Fin k → Fin r) (hu : Function.Injective u)
    (hg : Function.Injective g) (huz : ∀ i, u i ≠ z) (huw : ∀ i, u i ≠ w)
    (hug : ∀ i a, u i ≠ g a) (hzg : ∀ a, g a ≠ z) (hwg : ∀ a, g a ≠ w) (hzw : z ≠ w) :
    ∑ ρ : Equiv.Perm (Fin r), (if MatchesR pat ρ g then
        (∏ i, sg (ρ (u i) < ρ z)) *
          (sg (ρ w < ρ (g y)) * (sg (ρ (g x) < ρ z) * sg (ρ (g y) < ρ z) * sg (ρ w < ρ z)))
          else 0) =
      sumB t k (pat x).1 (pat y).1 := by
  have h := sum_free t (k + 2) u (Fin.cons w (Fin.cons z g)) hu
    (by
      rw [Fin.cons_injective_iff, Fin.cons_injective_iff]
      refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨a, ha⟩ => hzg a ha, hg⟩
      revert ha
      refine Fin.cases ?_ (fun b => ?_) a
      · rw [Fin.cons_zero]; exact hzw
      · rw [Fin.cons_succ]; exact hwg b)
    (by
      intro i a; refine Fin.cases ?_ (fun b => ?_) a
      · rw [Fin.cons_zero]; exact huw i
      · rw [Fin.cons_succ]
        refine Fin.cases ?_ (fun c => ?_) b
        · rw [Fin.cons_zero]; exact huz i
        · rw [Fin.cons_succ]; exact hug i c) hr (Fin.succ 0)
    (fun R => if ∀ a b : Fin k, R a.succ.succ b.succ.succ ↔ pat a < pat b then
      sg (R 0 y.succ.succ) * (sg (R x.succ.succ (Fin.succ 0)) * sg (R y.succ.succ (Fin.succ 0)) *
        sg (R 0 (Fin.succ 0))) else 0)
  simp only [Fin.cons_succ, Fin.cons_zero] at h
  refine (Eq.trans (sum_congr rfl fun ρ _ => ?_) h).trans ?_
  · rw [mul_ite, mul_zero]
    exact if_congr Iff.rfl rfl rfl
  rw [sum_perm_succ, sum_congr rfl fun w' _ => sum_perm_succ _, sum_comm]
  simp only [insertFirst_zero, insertFirst_succ, Fin.succAbove_lt_succAbove_iff, ite_mul, zero_mul]
  unfold sumB
  rw [← Fin.sum_univ_eq_sum_range (fun g => sg ((pat x).1 < g) * sg ((pat y).1 < g) *
    wSum (G t (k + 2)) k (pat y).1 g)]
  refine sum_congr rfl fun z' _ => ?_
  rw [sum_congr rfl fun w' _ => sum_match pat (fun τ =>
    sg (w' < w'.succAbove (z'.succAbove (τ y))) *
      (sg (z'.succAbove (τ x) < z') * sg (z'.succAbove (τ y) < z') * sg (w' < w'.succAbove z')) *
      G t (k + 2) (w'.succAbove z').1), ← sum_last, mul_sum]
  refine sum_congr rfl fun w' _ => ?_
  simp only [succAbove_lt_iff']
  ring

end LehmerHomomesy
