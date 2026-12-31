import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finite.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subsemigroup.Basic
import Mathlib.Data.List.Chain
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Knit degree of finite monogenic inverse semigroups

`M k n` is the monogenic inverse semigroup of index `k` and period `n`: the walks of width less
than `k` (the free monogenic inverse semigroup), together with the cyclic group `ZMod n` which
receives every walk of width at least `k`.

Main results:
* `knitDegree_three`: `M 3 n` has knit degree 2 when `3 ≤ n`.
* `knitDegree_one`: `M k n` has knit degree 1 when `4 ≤ k`, or `k = 3` and `n ∈ {1, 2}`.
* `no_leftPath`: `M k n` has no left path when `k ≤ 2`.
* `exists_inverse_semigroup_knitDegree_two`: a 16-element inverse semigroup of knit degree 2,
  which answers Problem 7.2 of arXiv:2511.10612.
-/

namespace KnitMono

/-- A walk on `ℤ` starting at `0` with range `[lo, hi]` and end point `sh`, of width less
than `k`. -/
@[ext]
structure Tri (k : ℕ) where
  lo : ℤ
  hi : ℤ
  sh : ℤ
  lo_le : lo ≤ 0
  le_hi : 0 ≤ hi
  lo_le_sh : lo ≤ sh
  sh_le_hi : sh ≤ hi
  pos : lo < hi
  width : hi - lo < k

/-- The monogenic inverse semigroup of index `k` and period `n`. -/
abbrev M (k n : ℕ) := Tri k ⊕ ZMod n

variable {k n : ℕ}

/-- The image of an element in the group of units of the period. -/
def deg : M k n → ZMod n
  | .inl x => (x.sh : ZMod n)
  | .inr g => g

/-- Multiplication of walks; walks which become too wide fall into the cyclic group. -/
def mul : M k n → M k n → M k n
  | .inl x, .inl y =>
    if h : max x.hi (x.sh + y.hi) - min x.lo (x.sh + y.lo) < k then
      .inl ⟨min x.lo (x.sh + y.lo), max x.hi (x.sh + y.hi), x.sh + y.sh,
        by have := x.lo_le; omega, by have := x.le_hi; omega,
        by have := y.lo_le_sh; omega, by have := y.sh_le_hi; omega,
        by have := x.pos; omega, h⟩
    else .inr ((x.sh + y.sh : ℤ) : ZMod n)
  | .inl x, .inr g => .inr ((x.sh : ZMod n) + g)
  | .inr g, .inl y => .inr (g + (y.sh : ZMod n))
  | .inr g, .inr h => .inr (g + h)

theorem deg_mul' (u v : M k n) : deg (mul u v) = deg u + deg v := by
  rcases u with x | g <;> rcases v with y | h
  · simp only [mul]; split_ifs <;> simp [deg]
  all_goals rfl

theorem inr_mul' (g : ZMod n) (v : M k n) : mul (.inr g) v = .inr (g + deg v) := by
  cases v <;> rfl

theorem mul_inr' (g : ZMod n) (v : M k n) : mul v (.inr g) = .inr (deg v + g) := by
  cases v <;> rfl

instance : Semigroup (M k n) where
  mul := mul
  mul_assoc u v w := by
    change mul (mul u v) w = mul u (mul v w)
    rcases u with x | g
    swap
    · simp only [inr_mul', deg_mul', add_assoc]
    rcases v with y | h
    swap
    · simp only [inr_mul', mul_inr', deg_mul', add_assoc]
    rcases w with z | i
    swap
    · simp only [mul_inr', deg_mul', add_assoc]
    simp only [mul]
    split_ifs <;> (try simp only [mul]) <;> (try split_ifs)
    all_goals first
      | (exfalso; omega)
      | (simp only [Sum.inl.injEq, Tri.mk.injEq]; omega)
      | (simp only [Sum.inr.injEq]; push_cast; ring)

theorem deg_mul (u v : M k n) : deg (u * v) = deg u + deg v := deg_mul' u v

@[simp]
theorem inr_mul (g : ZMod n) (v : M k n) : (.inr g : M k n) * v = .inr (g + deg v) := inr_mul' g v

@[simp]
theorem mul_inr (g : ZMod n) (v : M k n) : v * (.inr g : M k n) = .inr (deg v + g) := mul_inr' g v

theorem inl_mul_inl (x y : Tri k) : (.inl x : M k n) * .inl y =
    if h : max x.hi (x.sh + y.hi) - min x.lo (x.sh + y.lo) < k then
      .inl ⟨min x.lo (x.sh + y.lo), max x.hi (x.sh + y.hi), x.sh + y.sh,
        by have := x.lo_le; omega, by have := x.le_hi; omega,
        by have := y.lo_le_sh; omega, by have := y.sh_le_hi; omega,
        by have := x.pos; omega, h⟩
    else .inr ((x.sh + y.sh : ℤ) : ZMod n) := rfl

theorem mul_small {x y z : Tri k} (hlo : z.lo = min x.lo (x.sh + y.lo))
    (hhi : z.hi = max x.hi (x.sh + y.hi)) (hsh : z.sh = x.sh + y.sh) :
    (.inl x : M k n) * .inl y = .inl z := by
  rw [inl_mul_inl, dif_pos (by have := z.width; omega)]
  exact congrArg Sum.inl (Tri.ext hlo.symm hhi.symm hsh.symm)

theorem mul_big {x y : Tri k} (h : (k : ℤ) ≤ max x.hi (x.sh + y.hi) - min x.lo (x.sh + y.lo)) :
    (.inl x : M k n) * .inl y = .inr ((x.sh + y.sh : ℤ) : ZMod n) := by
  rw [inl_mul_inl, dif_neg (by omega)]

/-- What an equality of two products of walks says about their ranges. -/
theorem prod_eq {x y z w : Tri k} (h : (.inl x : M k n) * .inl y = .inl z * .inl w) :
    (max x.hi (x.sh + y.hi) - min x.lo (x.sh + y.lo) < k ∧
        min x.lo (x.sh + y.lo) = min z.lo (z.sh + w.lo) ∧
        max x.hi (x.sh + y.hi) = max z.hi (z.sh + w.hi) ∧ x.sh + y.sh = z.sh + w.sh) ∨
      ((k : ℤ) ≤ max x.hi (x.sh + y.hi) - min x.lo (x.sh + y.lo) ∧
        (k : ℤ) ≤ max z.hi (z.sh + w.hi) - min z.lo (z.sh + w.lo)) := by
  rw [inl_mul_inl, inl_mul_inl] at h
  split_ifs at h with h1 h2 h2
  · simp only [Sum.inl.injEq, Tri.mk.injEq] at h
    exact Or.inl ⟨h1, h⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-! ### Commuting graph, left paths and knit degree -/

section Graph

variable {S : Type*} [Mul S]

/-- A vertex of the commuting graph: a non-central element. -/
def Noncentral (a : S) : Prop := ∃ b, a * b ≠ b * a

/-- A left path `a = a₁ - ⋯ - aₘ = b` of the commuting graph: a path with `a ≠ b` and
`a * aᵢ = b * aᵢ` for every `i`. -/
def IsLeftPath (p : List S) : Prop :=
  p.Nodup ∧ (∀ x ∈ p, Noncentral x) ∧ p.IsChain (fun x y => x * y = y * x) ∧
    ∃ a b, p.head? = some a ∧ p.getLast? = some b ∧ a ≠ b ∧ ∀ x ∈ p, a * x = b * x

variable (S) in
/-- The shortest left path has length `d` (a path with `d + 1` vertices). -/
def KnitDegree (d : ℕ) : Prop :=
  (∃ p : List S, IsLeftPath p ∧ p.length = d + 1) ∧ ∀ p : List S, IsLeftPath p → d + 1 ≤ p.length

theorem IsLeftPath.ends {p : List S} (h : IsLeftPath p) :
    ∃ a b : S, a ≠ b ∧ Noncentral a ∧ Noncentral b ∧ a * a = b * a ∧ a * b = b * b := by
  obtain ⟨_, hnc, _, a, b, ha, hb, hab, hx⟩ := h
  have ma : a ∈ p := List.mem_of_head? ha
  have mb : b ∈ p := List.mem_of_getLast? hb
  exact ⟨a, b, hab, hnc a ma, hnc b mb, hx a ma, hx b mb⟩

theorem IsLeftPath.two_le {p : List S} (h : IsLeftPath p) : 2 ≤ p.length := by
  obtain ⟨_, _, _, a, b, ha, hb, hab, _⟩ := h
  match p, ha, hb with
  | [], ha, _ => simp at ha
  | [c], ha, hb => simp at ha hb; exact absurd (ha.symm.trans hb) hab
  | _ :: _ :: _, _, _ => simp

theorem IsLeftPath.three_le {p : List S} (h : IsLeftPath p)
    (hno : ∀ a b : S, a ≠ b → Noncentral a → Noncentral b → a * a = b * a → a * b = b * b →
      a * b = b * a → False) : 3 ≤ p.length := by
  have h2 := h.two_le
  obtain ⟨_, hnc, hc, a, b, ha, hb, hab, hx⟩ := h
  match p, h2, ha, hb, hnc, hc, hx with
  | [c, d], _, ha, hb, hnc, hc, hx =>
    simp at ha hb
    subst ha hb
    exact (hno c d hab (hnc c (by simp)) (hnc d (by simp)) (hx c (by simp)) (hx d (by simp))
      (by simpa using hc)).elim
  | _ :: _ :: _ :: _, _, _, _, _, _, _ => simp

theorem isLeftPath_pair {x y c : S} (hne : x ≠ y) (hx : Noncentral x) (hy : Noncentral y)
    (h1 : x * x = c) (h2 : x * y = c) (h3 : y * x = c) (h4 : y * y = c) : IsLeftPath [x, y] := by
  refine ⟨by simp [hne], by simp [hx, hy], by simp [h2, h3], x, y, rfl, rfl, hne, ?_⟩
  simp [h1, h2, h3, h4]

end Graph

theorem exists_inl_of_noncentral {a : M k n} (h : Noncentral a) : ∃ x : Tri k, a = .inl x := by
  rcases a with x | g
  · exact ⟨x, rfl⟩
  · obtain ⟨b, hb⟩ := h
    exact absurd (by simp [add_comm]) hb

theorem noncentral_of_ne {a b u v : M k n} (h1 : a * b = u) (h2 : b * a = v) (h : u ≠ v) :
    Noncentral a := ⟨b, by rw [h1, h2]; exact h⟩

/-! ### Index at most two: no left path -/

theorem no_leftPath (hk : k ≤ 2) : ¬ ∃ p : List (M k n), IsLeftPath p := by
  rintro ⟨p, hp⟩
  obtain ⟨a, b, hab, ha, hb, h1, h2⟩ := hp.ends
  obtain ⟨x, rfl⟩ := exists_inl_of_noncentral ha
  obtain ⟨y, rfl⟩ := exists_inl_of_noncentral hb
  have hne : ¬ (x.lo = y.lo ∧ x.hi = y.hi ∧ x.sh = y.sh) :=
    fun h => hab (congrArg Sum.inl (Tri.ext h.1 h.2.1 h.2.2))
  replace h1 := prod_eq h1
  replace h2 := prod_eq h2
  have := x.lo_le; have := x.le_hi; have := x.pos; have := x.width
  have := y.lo_le; have := y.le_hi; have := y.pos; have := y.width
  have := x.lo_le_sh; have := x.sh_le_hi; have := y.lo_le_sh; have := y.sh_le_hi
  rcases (show x.lo = -1 ∨ x.lo = 0 by omega) with a1 | a1 <;>
  rcases (show x.sh = x.lo ∨ x.sh = x.lo + 1 by omega) with a2 | a2 <;>
  rcases (show y.lo = -1 ∨ y.lo = 0 by omega) with a3 | a3 <;>
  rcases (show y.sh = y.lo ∨ y.sh = y.lo + 1 by omega) with a4 | a4 <;>
  omega

/-! ### Index three -/

theorem tri_three (x : Tri 3) :
    (x.lo = 0 ∧ x.hi = 1 ∧ x.sh = 0) ∨ (x.lo = 0 ∧ x.hi = 1 ∧ x.sh = 1) ∨
    (x.lo = 0 ∧ x.hi = 2 ∧ x.sh = 0) ∨ (x.lo = 0 ∧ x.hi = 2 ∧ x.sh = 1) ∨
    (x.lo = 0 ∧ x.hi = 2 ∧ x.sh = 2) ∨ (x.lo = -1 ∧ x.hi = 0 ∧ x.sh = -1) ∨
    (x.lo = -1 ∧ x.hi = 0 ∧ x.sh = 0) ∨ (x.lo = -1 ∧ x.hi = 1 ∧ x.sh = -1) ∨
    (x.lo = -1 ∧ x.hi = 1 ∧ x.sh = 0) ∨ (x.lo = -1 ∧ x.hi = 1 ∧ x.sh = 1) ∨
    (x.lo = -2 ∧ x.hi = 0 ∧ x.sh = -2) ∨ (x.lo = -2 ∧ x.hi = 0 ∧ x.sh = -1) ∨
    (x.lo = -2 ∧ x.hi = 0 ∧ x.sh = 0) := by
  have := x.lo_le; have := x.le_hi; have := x.pos; have := x.width
  have := x.lo_le_sh; have := x.sh_le_hi
  rcases (show x.lo = -2 ∨ x.lo = -1 ∨ x.lo = 0 by omega) with a | a | a <;>
  rcases (show x.hi = 0 ∨ x.hi = 1 ∨ x.hi = 2 by omega) with b | b | b <;>
  rcases (show x.sh = -2 ∨ x.sh = -1 ∨ x.sh = 0 ∨ x.sh = 1 ∨ x.sh = 2 by omega)
    with c | c | c | c | c <;>
  first
    | (exfalso; omega)
    | simp [a, b, c]

theorem no_short_leftPath_three (hn : 3 ≤ n) (a b : M 3 n) (hab : a ≠ b) (ha : Noncentral a)
    (hb : Noncentral b) (h1 : a * a = b * a) (h2 : a * b = b * b) (h3 : a * b = b * a) :
    False := by
  obtain ⟨x, rfl⟩ := exists_inl_of_noncentral ha
  obtain ⟨y, rfl⟩ := exists_inl_of_noncentral hb
  have hne : ¬ (x.lo = y.lo ∧ x.hi = y.hi ∧ x.sh = y.sh) :=
    fun h => hab (congrArg Sum.inl (Tri.ext h.1 h.2.1 h.2.2))
  have hdeg : (y.sh : ZMod n) = (x.sh : ZMod n) := by
    have := congrArg deg h1
    rw [deg_mul, deg_mul] at this
    exact (add_right_cancel this).symm
  have hdvd : (n : ℤ) ∣ x.sh - y.sh := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hdeg
  have hd : x.sh - y.sh = 0 ∨ x.sh - y.sh = n ∨ x.sh - y.sh = -n := by
    obtain ⟨t, ht⟩ := hdvd
    have := x.lo_le_sh; have := x.sh_le_hi; have := y.lo_le_sh; have := y.sh_le_hi
    have := x.width; have := y.width; have := x.lo_le; have := x.le_hi
    have := y.lo_le; have := y.le_hi
    have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
    rcases (show t ≤ -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with h | h | h | h | h
    · have : (n : ℤ) * t ≤ n * (-2) := mul_le_mul_of_nonneg_left h (by omega)
      omega
    · subst h; omega
    · subst h; omega
    · subst h; omega
    · have : (n : ℤ) * 2 ≤ n * t := mul_le_mul_of_nonneg_left h (by omega)
      omega
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  replace h1 := prod_eq h1
  replace h2 := prod_eq h2
  replace h3 := prod_eq h3
  rcases tri_three x with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ |
    ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ |
    ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
  rcases tri_three y with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ |
    ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ |
    ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
  rw [a1, a2, a3, b1, b2, b3] at h1 h2 h3 hne <;>
  rw [a3, b3] at hd <;>
  omega

/-- The generator of `M 3 n`. -/
def a₃ : Tri 3 := ⟨0, 1, 1, by omega, by omega, by omega, by omega, by omega, by norm_num⟩
def a₃' : Tri 3 := ⟨-1, 0, -1, by omega, by omega, by omega, by omega, by omega, by norm_num⟩
def c₃ : Tri 3 := ⟨0, 2, 2, by omega, by omega, by omega, by omega, by omega, by norm_num⟩
def b₃ : Tri 3 := ⟨0, 2, 1, by omega, by omega, by omega, by omega, by omega, by norm_num⟩

theorem leftPath_three : IsLeftPath [(.inl a₃ : M 3 n), .inl c₃, .inl b₃] := by
  have aa : (.inl a₃ : M 3 n) * .inl a₃ = .inl c₃ :=
    mul_small (by simp [a₃, c₃]) (by simp [a₃, c₃]) (by simp [a₃, c₃])
  have ba : (.inl b₃ : M 3 n) * .inl a₃ = .inl c₃ :=
    mul_small (by simp [a₃, b₃, c₃]) (by simp [a₃, b₃, c₃]) (by simp [a₃, b₃, c₃])
  have ac : (.inl a₃ : M 3 n) * .inl c₃ = .inr ((3 : ℤ) : ZMod n) :=
    mul_big (by simp [a₃, c₃])
  have ca : (.inl c₃ : M 3 n) * .inl a₃ = .inr ((3 : ℤ) : ZMod n) :=
    mul_big (by simp [a₃, c₃])
  have bc : (.inl b₃ : M 3 n) * .inl c₃ = .inr ((3 : ℤ) : ZMod n) :=
    mul_big (by simp [b₃, c₃])
  have cb : (.inl c₃ : M 3 n) * .inl b₃ = .inr ((3 : ℤ) : ZMod n) :=
    mul_big (by simp [b₃, c₃])
  have ab : (.inl a₃ : M 3 n) * .inl b₃ = .inr ((2 : ℤ) : ZMod n) :=
    mul_big (by simp [a₃, b₃])
  have bb : (.inl b₃ : M 3 n) * .inl b₃ = .inr ((2 : ℤ) : ZMod n) :=
    mul_big (by simp [b₃])
  have aa' : (.inl a₃ : M 3 n) * .inl a₃' =
      .inl ⟨0, 1, 0, by omega, by omega, by omega, by omega, by omega, by norm_num⟩ :=
    mul_small (by simp [a₃, a₃']) (by simp [a₃, a₃']) (by simp [a₃, a₃'])
  have a'a : (.inl a₃' : M 3 n) * .inl a₃ =
      .inl ⟨-1, 0, 0, by omega, by omega, by omega, by omega, by omega, by norm_num⟩ :=
    mul_small (by simp [a₃, a₃']) (by simp [a₃, a₃']) (by simp [a₃, a₃'])
  have ca' : (.inl c₃ : M 3 n) * .inl a₃' = .inl b₃ :=
    mul_small (by simp [a₃', b₃, c₃]) (by simp [a₃', b₃, c₃]) (by simp [a₃', b₃, c₃])
  have a'c : (.inl a₃' : M 3 n) * .inl c₃ =
      .inl ⟨-1, 1, 1, by omega, by omega, by omega, by omega, by omega, by norm_num⟩ :=
    mul_small (by simp [a₃', c₃]) (by simp [a₃', c₃]) (by simp [a₃', c₃])
  refine ⟨by simp [a₃, b₃, c₃], ?_, by simp [ac, ca, bc, cb], .inl a₃, .inl b₃, rfl, rfl,
    by simp [a₃, b₃], by simp [aa, ba, ac, bc, ab, bb]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl)
  · exact noncentral_of_ne aa' a'a (by simp)
  · exact noncentral_of_ne ca' a'c (by simp [b₃])
  · exact noncentral_of_ne ba ab (by simp)

theorem knitDegree_three (hn : 3 ≤ n) : KnitDegree (M 3 n) 2 :=
  ⟨⟨_, leftPath_three, rfl⟩, fun _ hp => hp.three_le (no_short_leftPath_three hn)⟩

/-! ### The cases of knit degree one -/

theorem knitDegree_one_of_four_le (hk : 4 ≤ k) : KnitDegree (M k n) 1 := by
  refine ⟨?_, fun _ hp => hp.two_le⟩
  let a : Tri k := ⟨0, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  let a' : Tri k := ⟨-1, 0, -1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  let x : Tri k := ⟨0, k - 1, 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  let y : Tri k := ⟨-2, k - 3, 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have big : ∀ u v : Tri k, u.sh = 1 → v.sh = 1 →
      (k : ℤ) ≤ max u.hi (u.sh + v.hi) - min u.lo (u.sh + v.lo) →
      (.inl u : M k n) * .inl v = .inr ((2 : ℤ) : ZMod n) := fun u v hu hv h => by
    rw [mul_big h, hu, hv]; norm_num
  have nx : Noncentral (.inl x : M k n) := by
    have h1 : (.inl a : M k n) * .inl x = .inr ((2 : ℤ) : ZMod n) :=
      big a x rfl rfl (by simp only [a, x]; omega)
    have h2 : (.inl x : M k n) * .inl a =
        .inl ⟨0, k - 1, 2, by omega, by omega, by omega, by omega, by omega, by omega⟩ :=
      mul_small (by simp only [a, x]; omega) (by simp only [a, x]; omega)
        (by simp only [a, x]; omega)
    exact noncentral_of_ne h2 h1 (by simp)
  have ny : Noncentral (.inl y : M k n) := by
    have h1 : (.inl y : M k n) * .inl a' =
        .inl ⟨-2, k - 3, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩ :=
      mul_small (by simp only [a', y]; omega) (by simp only [a', y]; omega)
        (by simp only [a', y]; omega)
    have h2 : (.inl a' : M k n) * .inl y =
        .inl ⟨-3, k - 4, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩ :=
      mul_small (by simp only [a', y]; omega) (by simp only [a', y]; omega)
        (by simp only [a', y]; omega)
    exact noncentral_of_ne h1 h2 (by simp)
  have hne : (.inl x : M k n) ≠ .inl y := by simp [x, y]
  exact ⟨_, isLeftPath_pair hne nx ny
    (big x x rfl rfl (by simp only [x]; omega)) (big x y rfl rfl (by simp only [x, y]; omega))
    (big y x rfl rfl (by simp only [x, y]; omega)) (big y y rfl rfl (by simp only [y]; omega)),
    rfl⟩

theorem knitDegree_one_of_period (hn : n = 1 ∨ n = 2) : KnitDegree (M 3 n) 1 := by
  refine ⟨?_, fun _ hp => hp.two_le⟩
  let x : Tri 3 := b₃
  let y : Tri 3 := ⟨-2, 0, -1, by omega, by omega, by omega, by omega, by omega, by norm_num⟩
  have h2 : ((2 : ℤ) : ZMod n) = 0 := by rcases hn with rfl | rfl <;> decide
  have hm2 : ((-2 : ℤ) : ZMod n) = 0 := by rcases hn with rfl | rfl <;> decide
  have xx : (.inl x : M 3 n) * .inl x = .inr 0 := by
    rw [mul_big (by simp [x, b₃])]; exact congrArg Sum.inr h2
  have yy : (.inl y : M 3 n) * .inl y = .inr 0 := by
    rw [mul_big (by simp [y])]; exact congrArg Sum.inr hm2
  have xy : (.inl x : M 3 n) * .inl y = .inr 0 := by
    rw [mul_big (by simp [x, y, b₃])]; simp [x, y, b₃]
  have yx : (.inl y : M 3 n) * .inl x = .inr 0 := by
    rw [mul_big (by simp [x, y, b₃])]; simp [x, y, b₃]
  have nx : Noncentral (.inl x : M 3 n) := by
    have h1 : (.inl x : M 3 n) * .inl a₃ = .inl c₃ :=
      mul_small (by simp [x, a₃, b₃, c₃]) (by simp [x, a₃, b₃, c₃]) (by simp [x, a₃, b₃, c₃])
    have h3 : (.inl a₃ : M 3 n) * .inl x = .inr ((2 : ℤ) : ZMod n) :=
      mul_big (by simp [x, a₃, b₃])
    exact noncentral_of_ne h1 h3 (by simp)
  have ny : Noncentral (.inl y : M 3 n) := by
    have h1 : (.inl y : M 3 n) * .inl a₃' =
        .inl ⟨-2, 0, -2, by omega, by omega, by omega, by omega, by omega, by norm_num⟩ :=
      mul_small (by simp [y, a₃']) (by simp [y, a₃']) (by simp [y, a₃'])
    have h3 : (.inl a₃' : M 3 n) * .inl y = .inr ((-2 : ℤ) : ZMod n) :=
      mul_big (by simp [y, a₃'])
    exact noncentral_of_ne h1 h3 (by simp)
  have hne : (.inl x : M 3 n) ≠ .inl y := by simp [x, y, b₃]
  exact ⟨_, isLeftPath_pair hne nx ny xx xy yx yy, rfl⟩

theorem knitDegree_one (h : 4 ≤ k ∨ (k = 3 ∧ (n = 1 ∨ n = 2))) : KnitDegree (M k n) 1 := by
  rcases h with h | ⟨rfl, h⟩
  · exact knitDegree_one_of_four_le h
  · exact knitDegree_one_of_period h

/-! ### `M k n` is a finite monogenic inverse semigroup -/

/-- The inverse of an element. -/
def inv : M k n → M k n
  | .inl x => .inl ⟨x.lo - x.sh, x.hi - x.sh, -x.sh,
      by have := x.lo_le_sh; omega, by have := x.sh_le_hi; omega,
      by have := x.lo_le; omega, by have := x.le_hi; omega,
      by have := x.pos; omega, by have := x.width; omega⟩
  | .inr g => .inr (-g)

theorem mul_inv_mul (a : M k n) : a * inv a * a = a ∧ inv a * a * inv a = inv a := by
  rcases a with x | g
  swap
  · simp [inv, deg]
  have := x.lo_le; have := x.le_hi; have := x.pos; have := x.width
  have := x.lo_le_sh; have := x.sh_le_hi
  let e : Tri k := ⟨x.lo, x.hi, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩
  let f : Tri k := ⟨x.lo - x.sh, x.hi - x.sh, 0,
    by omega, by omega, by omega, by omega, by omega, by omega⟩
  let x' : Tri k := ⟨x.lo - x.sh, x.hi - x.sh, -x.sh,
    by omega, by omega, by omega, by omega, by omega, by omega⟩
  change (.inl x : M k n) * .inl x' * .inl x = .inl x ∧
    (.inl x' : M k n) * .inl x * .inl x' = .inl x'
  have h1 : (.inl x : M k n) * .inl x' = .inl e :=
    mul_small (by simp only [e, x']; omega) (by simp only [e, x']; omega)
      (by simp only [e, x']; omega)
  have h2 : (.inl x' : M k n) * .inl x = .inl f :=
    mul_small (by simp only [f, x']; omega) (by simp only [f, x']; omega)
      (by simp only [f, x']; omega)
  rw [h1, h2]
  exact ⟨mul_small (by simp only [e]; omega) (by simp only [e]; omega) (by simp only [e]; omega),
    mul_small (by simp only [f, x']; omega) (by simp only [f, x']; omega)
      (by simp only [f, x']; omega)⟩

theorem idem_commute {e f : M k n} (he : e * e = e) (hf : f * f = f) : e * f = f * e := by
  rcases e with x | g
  swap
  · simp [add_comm]
  rcases f with y | h
  swap
  · simp [add_comm]
  have key : ∀ z : Tri k, (.inl z : M k n) * .inl z = .inl z → z.sh = 0 := fun z hz => by
    rw [inl_mul_inl] at hz
    split_ifs at hz
    simp only [Sum.inl.injEq] at hz
    have := congrArg Tri.sh hz
    simp only at this
    omega
  have hx := key x he
  have hy := key y hf
  rw [inl_mul_inl, inl_mul_inl]
  have e1 : max x.hi (x.sh + y.hi) = max y.hi (y.sh + x.hi) := by omega
  have e2 : min x.lo (x.sh + y.lo) = min y.lo (y.sh + x.lo) := by omega
  have e3 : x.sh + y.sh = y.sh + x.sh := add_comm _ _
  simp only [e1, e2, e3]

/-- Every element has exactly one inverse. -/
theorem existsUnique_inverse (a : M k n) : ∃! b, a * b * a = a ∧ b * a * b = b := by
  refine ⟨inv a, mul_inv_mul a, ?_⟩
  rintro b ⟨h1, h2⟩
  obtain ⟨g1, g2⟩ := mul_inv_mul a
  generalize inv a = c at g1 g2 ⊢
  have idem : ∀ u v : M k n, u * v * u = u → (u * v) * (u * v) = u * v ∧
      (v * u) * (v * u) = v * u := fun u v h =>
    ⟨by rw [← mul_assoc (u * v), h], by rw [mul_assoc v, ← mul_assoc u, h]⟩
  have p : (b * a) * (c * a) = (c * a) * (b * a) := idem_commute (idem a b h1).2 (idem a c g1).2
  have q : (a * b) * (a * c) = (a * c) * (a * b) := idem_commute (idem a b h1).1 (idem a c g1).1
  have hb : b = c * a * b := calc
    b = b * a * b := h2.symm
    _ = b * (a * c * a) * b := by rw [g1]
    _ = (b * a) * (c * a) * b := by simp only [mul_assoc]
    _ = (c * a) * (b * a) * b := by rw [p]
    _ = c * a * (b * a * b) := by simp only [mul_assoc]
    _ = c * a * b := by rw [h2]
  have hc : c = c * a * b := calc
    c = c * a * c := g2.symm
    _ = c * (a * b * a) * c := by rw [h1]
    _ = c * ((a * b) * (a * c)) := by simp only [mul_assoc]
    _ = c * ((a * c) * (a * b)) := by rw [q]
    _ = (c * a * c) * (a * b) := by simp only [mul_assoc]
    _ = c * a * b := by rw [g2, ← mul_assoc]
  exact hb.trans hc.symm

/-- `M k n` is generated by a single element and its inverse. -/
theorem closure_generator (hk : 2 ≤ k) [NeZero n] :
    let a : M k n := .inl ⟨0, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
    Subsemigroup.closure {a, inv a} = ⊤ := by
  intro a
  set C := Subsemigroup.closure ({a, inv a} : Set (M k n)) with hC
  have ha : a ∈ C := Subsemigroup.subset_closure (by simp)
  have ha' : inv a ∈ C := Subsemigroup.subset_closure (by simp)
  let g : Tri k := ⟨0, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  let g' : Tri k := ⟨-1, 0, -1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hg : (.inl g : M k n) ∈ C := ha
  have hg' : (.inl g' : M k n) ∈ C := ha'
  have up : ∀ p : ℕ, (h1 : 1 ≤ p) → (h2 : p < k) →
      (.inl ⟨0, p, p, by omega, by omega, by omega, by omega, by omega, by omega⟩ : M k n) ∈ C := by
    intro p h1
    induction p, h1 using Nat.le_induction with
    | base => intro _; exact hg
    | succ p h1 ih =>
      intro h2
      have h := C.mul_mem (ih (by omega)) hg
      rwa [mul_small (z := ⟨0, (p + 1 : ℕ), (p + 1 : ℕ), by omega, by omega, by omega, by omega,
        by omega, by omega⟩) (by simp only [g]; omega) (by simp only [g]; omega)
        (by simp only [g]; omega)] at h
  have down : ∀ p : ℕ, (h1 : 1 ≤ p) → (h2 : p < k) →
      (.inl ⟨-p, 0, -p, by omega, by omega, by omega, by omega, by omega, by omega⟩ : M k n) ∈ C := by
    intro p h1
    induction p, h1 using Nat.le_induction with
    | base => intro _; exact hg'
    | succ p h1 ih =>
      intro h2
      have h := C.mul_mem (ih (by omega)) hg'
      rwa [mul_small (z := ⟨-(p + 1 : ℕ), 0, -(p + 1 : ℕ), by omega, by omega, by omega, by omega,
        by omega, by omega⟩) (by simp only [g']; omega) (by simp only [g']; omega)
        (by simp only [g']; omega)] at h
  have grp : ∀ m : ℕ, k ≤ m → (.inr (m : ZMod n) : M k n) ∈ C := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h := C.mul_mem (up (k - 1) (by omega) (by omega)) hg
      rw [mul_big (by simp only [g]; omega)] at h
      have e : (((k - 1 : ℕ) : ℤ) + g.sh) = (k : ℤ) := by simp only [g]; omega
      simp only [e, Int.cast_natCast] at h
      exact h
    | succ m _ ih =>
      have h := C.mul_mem ih hg
      simpa [deg, g] using h
  rw [eq_top_iff]
  rintro u -
  rcases u with x | z
  swap
  · have h := grp (z.val + k * n) (by have := NeZero.pos n; nlinarith)
    simpa using h
  have := x.lo_le; have := x.le_hi; have := x.pos; have := x.width
  have := x.lo_le_sh; have := x.sh_le_hi
  obtain ⟨p, hp⟩ : ∃ p : ℕ, x.lo = -p := ⟨(-x.lo).toNat, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = x.hi - x.lo := ⟨(x.hi - x.lo).toNat, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = x.hi - x.sh := ⟨(x.hi - x.sh).toNat, by omega⟩
  let w : Tri k := ⟨x.lo, x.hi, x.hi, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hw : (.inl w : M k n) ∈ C := by
    have hmid := up q (by omega) (by omega)
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · convert hmid using 2
      exact Tri.ext (by simp only [w]; omega) (by simp only [w]; omega) (by simp only [w]; omega)
    · have h := C.mul_mem (down p h0 (by omega)) hmid
      rwa [mul_small (z := w) (by simp only [w]; omega) (by simp only [w]; omega)
        (by simp only [w]; omega)] at h
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · convert hw using 2
    exact Tri.ext rfl rfl (by simp only [w]; omega)
  · have h := C.mul_mem hw (down r h0 (by omega))
    rwa [mul_small (z := x) (by simp only [w]; omega) (by simp only [w]; omega)
      (by simp only [w]; omega)] at h

instance : Finite (Tri k) :=
  Finite.of_injective (β := Set.Icc (-(k : ℤ)) k × Set.Icc (-(k : ℤ)) k × Set.Icc (-(k : ℤ)) k)
    (fun x => (⟨x.lo, by have := x.lo_le; have := x.le_hi; have := x.width; constructor <;> omega⟩,
      ⟨x.hi, by have := x.lo_le; have := x.le_hi; have := x.width; constructor <;> omega⟩,
      ⟨x.sh, by
        have := x.lo_le; have := x.le_hi; have := x.width; have := x.lo_le_sh
        have := x.sh_le_hi; constructor <;> omega⟩))
    (fun x y h => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Tri.ext h.1 h.2.1 h.2.2)

theorem card_tri_three : Nat.card (Tri 3) = 13 := by
  let s : Finset (ℤ × ℤ × ℤ) :=
    {(0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 2, 2), (-1, 0, -1), (-1, 0, 0), (-1, 1, -1),
      (-1, 1, 0), (-1, 1, 1), (-2, 0, -2), (-2, 0, -1), (-2, 0, 0)}
  let f : Tri 3 → s := fun x => ⟨(x.lo, x.hi, x.sh), by
    simpa only [s, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using tri_three x⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      simp only [f, Subtype.mk.injEq, Prod.mk.injEq] at h
      exact Tri.ext h.1 h.2.1 h.2.2
    · rintro ⟨⟨l, h, c⟩, ht⟩
      have hb : l ≤ 0 ∧ 0 ≤ h ∧ l ≤ c ∧ c ≤ h ∧ l < h ∧ h - l < 3 := by
        simp only [s, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
        rcases ht with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> omega
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
      exact ⟨⟨l, h, c, h1, h2, h3, h4, h5, h6⟩, rfl⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-- There is an inverse semigroup with 16 elements and knit degree 2. -/
theorem exists_inverse_semigroup_knitDegree_two :
    ∃ (S : Type) (_ : Semigroup S), Finite S ∧ Nat.card S = 16 ∧
      (∀ a : S, ∃! b, a * b * a = a ∧ b * a * b = b) ∧ (∃ a b : S, a * b ≠ b * a) ∧
      KnitDegree S 2 := by
  refine ⟨M 3 3, inferInstance, inferInstance, ?_, existsUnique_inverse, ?_,
    knitDegree_three le_rfl⟩
  · rw [Nat.card_sum, card_tri_three, Nat.card_zmod]
  · obtain ⟨p, hp, _⟩ := (knitDegree_three (n := 3) le_rfl).1
    obtain ⟨a, _, _, ha, _⟩ := hp.ends
    exact ⟨a, ha⟩

end KnitMono
