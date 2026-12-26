import Proofs.LdCore
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Gold functions and a conjecture of Liu and Ding

Let q = 2 ^ m and gcd(h, m) = 1. We decide for which c the affine orbit of
{u ∈ GF(q) | Tr(u ^ (2 ^ h + 1) + c u) = 1} is a 3-design. For h = c = 1 this settles Conjecture 1
of Liu and Ding, Infinite families of 2-designs from GA_1(q) actions, arXiv:1707.02003.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace LiuDing

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

/-- The Gold function u ↦ Tr(u ^ (2 ^ h + 1) + c u). -/
noncomputable def gold (h : ℕ) (c : F) (u : F) : ZMod 2 :=
  Algebra.trace (ZMod 2) F (u ^ (2 ^ h + 1) + c * u)

/-- The base block {u | Tr(u ^ 3 - u) = 1} of Liu and Ding. -/
noncomputable def liuDingBlock (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] : Finset F := {u | Algebra.trace (ZMod 2) F (u ^ 3 - u) = 1}

/-! ### Frobenius and trace -/

lemma trace_sq (x : F) : Algebra.trace (ZMod 2) F (x ^ 2) = Algebra.trace (ZMod 2) F x := by
  have h := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F) x
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at h
  simpa [ZMod.card] using h

lemma trace_pow (x : F) (n : ℕ) :
    Algebra.trace (ZMod 2) F (x ^ 2 ^ n) = Algebra.trace (ZMod 2) F x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, trace_sq, ih]

lemma exists_trace_eq_one : ∃ z : F, Algebra.trace (ZMod 2) F z = 1 :=
  Algebra.trace_surjective (ZMod 2) F 1

lemma eq_zero_of_trace {a : F} (h : ∀ y, Algebra.trace (ZMod 2) F (a * y) = 0) : a = 0 := by
  by_contra ha
  obtain ⟨z, hz⟩ := exists_trace_eq_one (F := F)
  have := h (a⁻¹ * z)
  rw [mul_inv_cancel_left₀ ha, hz] at this
  exact one_ne_zero this

lemma iter_eq (n : ℕ) (x : F) : (fun y : F => y ^ 2)^[n] x = x ^ 2 ^ n := by
  rw [pow_iterate]

/-- Fixed points of two powers of Frobenius are fixed by the power given by the gcd. -/
lemma pow_gcd {a b : ℕ} {x : F} (ha : x ^ 2 ^ a = x) (hb : x ^ 2 ^ b = x) :
    x ^ 2 ^ Nat.gcd a b = x := by
  have h1 : Function.IsPeriodicPt (fun y : F => y ^ 2) a x := by
    change _^[a] x = x
    rw [iter_eq, ha]
  have h2 : Function.IsPeriodicPt (fun y : F => y ^ 2) b x := by
    change _^[b] x = x
    rw [iter_eq, hb]
  have h3 := h1.gcd h2
  change _^[_] x = x at h3
  rwa [iter_eq] at h3

lemma pow_card' {m : ℕ} (hq : Fintype.card F = 2 ^ m) (x : F) : x ^ 2 ^ m = x := by
  rw [← hq, FiniteField.pow_card]

variable [CharP F 2]

lemma add_pow_two_pow (x y : F) (n : ℕ) : (x + y) ^ 2 ^ n = x ^ 2 ^ n + y ^ 2 ^ n :=
  add_pow_char_pow x y 2 n

lemma pow_surj (n : ℕ) (z : F) : ∃ y : F, y ^ 2 ^ n = z := by
  have hinj : Function.Injective fun y : F => y ^ 2 ^ n := by
    intro x y hxy
    have hxy' : x ^ 2 ^ n = y ^ 2 ^ n := hxy
    have h : (x + y) ^ 2 ^ n = 0 := by
      rw [add_pow_two_pow, hxy', CharTwo.add_self_eq_zero]
    exact CharTwo.add_eq_zero.1 (eq_zero_of_pow_eq_zero h)
  exact Finite.surjective_of_injective hinj z

/-! ### Gold functions are quadratic -/

lemma pol_gold (h : ℕ) (c x y : F) :
    pol (gold h c) x y = Algebra.trace (ZMod 2) F (x ^ 2 ^ h * y + x * y ^ 2 ^ h) := by
  unfold pol gold
  rw [← map_add, ← map_add]
  congr 1
  rw [pow_succ, pow_succ, pow_succ, add_pow_two_pow]
  linear_combination (x ^ 2 ^ h * x + y ^ 2 ^ h * y + c * x + c * y)
    * (CharTwo.two_eq_zero : (2 : F) = 0)

lemma isQuad_gold (h : ℕ) (c : F) : IsQuad (gold h c) where
  zero := by simp [gold]
  add_left x x' y := by
    rw [pol_gold, pol_gold, pol_gold, ← map_add, add_pow_two_pow]
    congr 1
    ring

lemma pol_gold' (h : ℕ) (c x y : F) :
    pol (gold h c) x y = Algebra.trace (ZMod 2) F ((x ^ 2 ^ (2 * h) + x) * y ^ 2 ^ h) := by
  rw [pol_gold, map_add, ← trace_pow (x ^ 2 ^ h * y) h, ← map_add]
  congr 1
  rw [mul_pow, ← pow_mul, ← pow_add, two_mul]
  ring

lemma mem_radical_gold {h : ℕ} {c r : F} :
    r ∈ radical (gold h c) ↔ r ^ 2 ^ (2 * h) = r := by
  rw [mem_radical]
  constructor
  · intro H
    refine CharTwo.add_eq_zero.1 (eq_zero_of_trace fun z => ?_)
    obtain ⟨y, rfl⟩ := pow_surj h z
    rw [← pol_gold' h c, H]
  · intro H y
    rw [pol_gold', H, CharTwo.add_self_eq_zero, zero_mul, map_zero]

lemma sq_eq_self {x : F} (h : x ^ 2 = x) : x = 0 ∨ x = 1 := by
  have : x * (x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

section Coprime

variable {m h : ℕ} (hq : Fintype.card F = 2 ^ m) (hm : Nat.Coprime h m)
include hq hm

lemma fix_of_coprime {x : F} (hx : x ^ 2 ^ h = x) : x = 0 ∨ x = 1 := by
  have := pow_gcd hx (pow_card' hq x)
  rw [hm, pow_one] at this
  exact sq_eq_self this

lemma mem_radical_odd (ho : Odd m) {c r : F} : r ∈ radical (gold h c) ↔ r = 0 ∨ r = 1 := by
  rw [mem_radical_gold]
  constructor
  · intro H
    have h1 := pow_gcd H (pow_card' hq r)
    have h2 : Nat.gcd (2 * h) m = 1 :=
      Nat.Coprime.mul_left (Nat.coprime_two_left.2 ho) hm
    rw [h2, pow_one] at h1
    exact sq_eq_self h1
  · rintro (rfl | rfl)
    · exact zero_pow (by positivity)
    · exact one_pow _

lemma mem_radical_even (he : Even m) {c r : F} : r ∈ radical (gold h c) ↔ r ^ 4 = r := by
  rw [mem_radical_gold]
  constructor
  · intro H
    have h1 := pow_gcd H (pow_card' hq r)
    have h2 : Nat.gcd (2 * h) m = 2 := by
      rw [Nat.Coprime.gcd_mul_right_cancel _ hm]
      exact Nat.gcd_eq_left he.two_dvd
    rw [h2] at h1
    exact h1
  · intro H
    have : ∀ n, r ^ 2 ^ (2 * n) = r := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, pow_mul, ih]
        exact H
    exact this h

/-- For odd m all twists of a Gold function are equal to -1. -/
lemma twist_gold (ho : Odd m) (c : F) {l : F} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    twist (gold h c) l = -1 := by
  have hd : l + l ^ 2 ^ h ≠ 0 := fun H => by
    rcases fix_of_coprime hq hm (CharTwo.add_eq_zero.1 H).symm with H | H
    · exact h0 H
    · exact h1 H
  -- the power map is a bijection of the unit group
  have hinj : Function.Injective (powMonoidHom (2 ^ h + 1) : Fˣ →* Fˣ) := by
    refine (injective_iff_map_eq_one _).2 fun u hu => ?_
    have hu1 : u ^ 2 ^ h * u = 1 := by
      rw [← pow_succ]
      exact hu
    have hu2 : u ^ 2 ^ h = u⁻¹ := eq_inv_of_mul_eq_one_left hu1
    have hu3 : u ^ 2 ^ (2 * h) = u := by
      rw [two_mul, pow_add, pow_mul, hu2, inv_pow, hu2, inv_inv]
    have hu4 : (u : F) ∈ radical (gold h c) := by
      rw [mem_radical_gold]
      exact_mod_cast congrArg (Units.val) hu3
    rcases (mem_radical_odd hq hm ho).1 hu4 with H | H
    · exact absurd H u.ne_zero
    · exact Units.ext H
  have hbij : Function.Bijective (powMonoidHom (2 ^ h + 1) : Fˣ →* Fˣ) :=
    Finite.injective_iff_bijective.1 hinj
  have e : ∀ a : Fˣ, chi (pol (gold h c) a (l * a))
      = chi (Algebra.trace (ZMod 2) F
          ((l + l ^ 2 ^ h) * ((powMonoidHom (2 ^ h + 1) : Fˣ →* Fˣ) a : Fˣ))) := fun a => by
    rw [pol_gold]
    congr 2
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, pow_succ, mul_pow]
    ring
  unfold twist
  rw [sum_congr rfl fun a _ => e a,
    hbij.sum_comp fun v : Fˣ => chi (Algebra.trace (ZMod 2) F ((l + l ^ 2 ^ h) * (v : F)))]
  have hs := sum_units fun x : F => chi (Algebra.trace (ZMod 2) F ((l + l ^ 2 ^ h) * x))
  have hz : ∑ x : F, chi (Algebra.trace (ZMod 2) F ((l + l ^ 2 ^ h) * x)) = 0 := by
    obtain ⟨z, hz⟩ := exists_trace_eq_one (F := F)
    refine sum_chi_eq_zero (fun x => Algebra.trace (ZMod 2) F ((l + l ^ 2 ^ h) * x))
      ((l + l ^ 2 ^ h)⁻¹ * z) fun x => ?_
    rw [mul_add, mul_inv_cancel_left₀ hd, map_add, hz]
  rw [hz, mul_zero, map_zero, chi_zero] at hs
  linarith

lemma card_radical_odd (ho : Odd m) (c : F) : #(radical (gold h c)) = 2 := by
  have : radical (gold h c) = {0, 1} := by
    ext r
    rw [mem_radical_odd hq hm ho]
    simp
  rw [this, card_pair zero_ne_one]

omit hm in
/-- An element of order three. -/
lemma exists_omega (he : Even m) : ∃ w : F, w ^ 2 + w + 1 = 0 ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ^ 3 = 1 := by
  obtain ⟨k, hk⟩ := he
  have h3 : 3 ∣ Fintype.card Fˣ := by
    have h1 := Fintype.card_eq_card_units_add_one (α := F)
    have h2 : 2 ^ m % 3 = 1 := by
      rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
      simp
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hu3 : u ^ 3 = 1 := hu ▸ pow_orderOf_eq_one u
  have hu1 : u ≠ 1 := fun H => by simp [H] at hu
  have hw3 : (u : F) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hu3, Units.val_one]
  have hw1 : (u : F) ≠ 1 := fun H => hu1 (Units.ext H)
  refine ⟨u, ?_, u.ne_zero, hw1, hw3⟩
  have : ((u : F) - 1) * ((u : F) ^ 2 + u + 1) = 0 := by linear_combination hw3
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hw1)

lemma card_radical_even (he : Even m) (c : F) : #(radical (gold h c)) ≠ 2 := by
  obtain ⟨w, -, h0, h1, h3⟩ := exists_omega hq he
  have hs : ({0, 1, w} : Finset F) ⊆ radical (gold h c) := by
    intro x hx
    rw [mem_radical_even hq hm he]
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simp
    · linear_combination x * h3
  have hc : #({0, 1, w} : Finset F) = 3 :=
    card_eq_three.2 ⟨0, 1, w, zero_ne_one, Ne.symm h0, Ne.symm h1, rfl⟩
  have := card_le_card hs
  omega

end Coprime

omit [DecidableEq F] [CharP F 2] in
lemma finrank_eq {m : ℕ} (hq : Fintype.card F = 2 ^ m) : Module.finrank (ZMod 2) F = m := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
  rw [hq, ZMod.card] at h
  exact (Nat.pow_right_injective le_rfl h).symm

omit [DecidableEq F] [CharP F 2] in
lemma trace_one_even {m : ℕ} (hq : Fintype.card F = 2 ^ m) (he : Even m) :
    Algebra.trace (ZMod 2) F 1 = 0 := by
  have h := Algebra.trace_algebraMap (R := ZMod 2) (S := F) 1
  rw [map_one, finrank_eq hq] at h
  rw [h, nsmul_eq_mul, mul_one]
  exact (ZMod.natCast_eq_zero_iff_even).2 he

/-- The trace of an element of GF(4). -/
lemma trace_gf4 {m k : ℕ} (hq : Fintype.card F = 2 ^ m) (hk : m = 2 * k) {r : F} (hr : r ^ 4 = r) :
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F r) = k * (r + r ^ 2) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_eq hq, hk, Nat.card_zmod]
  have e : ∀ n, r ^ 2 ^ (2 * n) = r := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, pow_mul, ih]
      exact hr
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    have e2 : r ^ 2 ^ (2 * k + 1) = r ^ 2 := by rw [pow_succ, pow_mul, e]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, e, e2]
    push_cast
    ring

omit [CharP F 2] in
/-- **Theorem (Gold functions).** Let q = 2 ^ m with m ≥ 4 and gcd(h, m) = 1. The affine orbit of
{u | Tr(u ^ (2 ^ h + 1) + c u) = 1} is a 3-design if and only if m is odd or Tr(c r) = 1 for some r
with r ^ 4 = r. -/
theorem gold_isThreeDesign_iff {m h : ℕ} (hq : Fintype.card F = 2 ^ m) (h4 : 4 ≤ m)
    (hm : Nat.Coprime h m) (c : F) :
    IsThreeDesign (affineOrbit ({u | Algebra.trace (ZMod 2) F (u ^ (2 ^ h + 1) + c * u) = 1} :
      Finset F)) ↔ Odd m ∨ ∃ r : F, r ^ 4 = r ∧ Algebra.trace (ZMod 2) F (c * r) = 1 := by
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hq16 : 16 ≤ Fintype.card F := by
    rw [hq]
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h4
  have main := isThreeDesign_iff hq16 (isQuad_gold h c)
  change IsThreeDesign (affineOrbit (supp (gold h c))) ↔ _
  rw [main]
  rcases Nat.even_or_odd m with he | ho
  · have hno : ¬ Odd m := Nat.not_odd_iff_even.2 he
    have ho : Odd h := by
      rcases Nat.even_or_odd h with hh | hh
      · have := Nat.dvd_gcd hh.two_dvd he.two_dvd
        rw [hm] at this
        omega
      · exact hh
    have hval : ∀ r : F, r ^ 4 = r → gold h c r = Algebra.trace (ZMod 2) F (c * r) := by
      intro r hr
      unfold gold
      rw [map_add]
      by_cases h0 : r = 0
      · simp [h0]
      · have h3 : r ^ 3 = 1 := mul_left_cancel₀ h0 (by linear_combination hr)
        obtain ⟨j, hj⟩ : 3 ∣ 2 ^ h + 1 := by
          obtain ⟨i, rfl⟩ := ho
          have : 2 ^ (2 * i + 1) % 3 = 2 := by
            rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
            simp
          exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, this])
        rw [hj, pow_mul, h3, one_pow, trace_one_even hq he, zero_add]
    simp only [mem_radical_even hq hm he, card_radical_even hq hm he, hno, false_and, or_false,
      false_or]
    exact exists_congr fun r => and_congr_right fun hr => by rw [hval r hr]
  · simp only [ho, true_or, iff_true]
    exact Or.inr ⟨card_radical_odd hq hm ho c, fun l a b => twist_gold hq hm ho c a b⟩

omit [CharP F 2] in
/-- **Conjecture 1 of Liu and Ding**, in sharp form. Let q = 2 ^ m with m ≥ 3. The affine orbit of
{u ∈ GF(q) | Tr(u ^ 3 - u) = 1} is a 3-design if and only if m is not divisible by 4. -/
theorem liu_ding_iff {m : ℕ} (hq : Fintype.card F = 2 ^ m) (h3 : 3 ≤ m) :
    IsThreeDesign (affineOrbit (liuDingBlock F)) ↔ ¬ 4 ∣ m := by
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hB : liuDingBlock F = supp (gold 1 (1 : F)) := by
    unfold liuDingBlock supp gold
    congr 1
    funext u
    rw [CharTwo.sub_eq_add, one_mul]
    norm_num
  rw [hB]
  rcases Nat.lt_or_ge m 4 with hlt | h4
  · -- the case m = 3
    obtain rfl : m = 3 := by omega
    have hm : Nat.Coprime 1 3 := by norm_num
    have ho : Odd 3 := by decide
    have hf := isQuad_gold 1 (1 : F)
    simp only [show ¬ 4 ∣ 3 by norm_num, not_false_eq_true, iff_true]
    refine isThreeDesign_of hf ?_ (K := -tau (gold 1 (1 : F))) fun l a b => by
      rw [twist_gold hq hm ho 1 a b]
      ring
    have hR : ∀ r ∈ radical (gold 1 (1 : F)), gold 1 (1 : F) r = 0 := by
      intro r hr
      rcases (mem_radical_odd hq hm ho).1 hr with rfl | rfl
      · exact hf.zero
      · simp [gold, CharTwo.add_self_eq_zero]
    have hsq := tau_sq_of_vanish hf hR
    rw [card_radical_odd hq hm ho, hq] at hsq
    have hk := two_card_supp (gold 1 (1 : F))
    rw [hq] at hk
    norm_num at hsq hk
    obtain ⟨x, hx⟩ : (supp (gold 1 (1 : F))).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rw [he, card_empty] at hk
      have ht : tau (gold 1 (1 : F)) = 8 := by
        push_cast at hk
        linarith
      rw [ht] at hsq
      norm_num at hsq
    have hx1 : gold 1 (1 : F) x = 1 := by simpa [supp] using hx
    have hxR : x ∉ radical (gold 1 (1 : F)) := fun H => by
      rw [hR x H] at hx1
      exact zero_ne_one hx1
    have hx01 : ¬ (x = 0 ∨ x = 1) := fun H => hxR ((mem_radical_odd hq hm ho).2 H)
    have h1R : (1 : F) ∈ radical (gold 1 (1 : F)) := (mem_radical_odd hq hm ho).2 (Or.inr rfl)
    have m1 : x + 1 ∈ supp (gold 1 (1 : F)) := by
      simp only [supp, mem_filter, mem_univ, true_and]
      rw [add_eq (gold 1 (1 : F)) x 1, hx1, hR 1 h1R, pol_comm, mem_radical.1 h1R]
      rfl
    have m2 : x ^ 2 ∈ supp (gold 1 (1 : F)) := by
      simp only [supp, mem_filter, mem_univ, true_and]
      rw [← hx1]
      unfold gold
      rw [← trace_sq (x ^ (2 ^ 1 + 1) + 1 * x), CharTwo.add_sq]
      congr 1
      ring
    have hs : ({x, x + 1, x ^ 2} : Finset F) ⊆ supp (gold 1 (1 : F)) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hx
      · exact m1
      · exact m2
    have hc : #({x, x + 1, x ^ 2} : Finset F) = 3 := by
      refine card_eq_three.2 ⟨x, x + 1, x ^ 2, ?_, ?_, ?_, rfl⟩
      · intro H
        exact one_ne_zero (left_eq_add.1 H)
      · intro H
        exact hx01 (sq_eq_self H.symm)
      · intro H
        apply hxR
        rw [mem_radical_gold]
        have h2 : (x + 1) ^ 2 = x ^ 2 + 1 := by rw [CharTwo.add_sq, one_pow]
        calc x ^ 2 ^ (2 * 1) = (x ^ 2) ^ 2 := by ring
          _ = x ^ 2 + 1 := by rw [← h2, H]
          _ = x := by rw [← H, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [← hc]
    exact card_le_card hs
  · have main := gold_isThreeDesign_iff hq h4 (Nat.coprime_one_left m) (1 : F)
    change IsThreeDesign (affineOrbit (supp (gold 1 (1 : F)))) ↔ _ at main
    rw [main]
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨k, hk⟩ := he.two_dvd
      have hno : ¬ Odd m := Nat.not_odd_iff_even.2 he
      simp only [hno, false_or, one_mul]
      have hinj := (algebraMap (ZMod 2) F).injective
      constructor
      · rintro ⟨r, hr, ht⟩ ⟨j, hj⟩
        have := trace_gf4 hq hk hr
        have hk2 : k = 2 * j := by omega
        rw [ht, map_one, hk2] at this
        push_cast at this
        rw [CharTwo.two_eq_zero, zero_mul, zero_mul] at this
        exact one_ne_zero this
      · intro hn
        obtain ⟨w, hw, -, -, hw3⟩ := exists_omega hq he
        have hw4 : w ^ 4 = w := by linear_combination w * hw3
        refine ⟨w, hw4, hinj ?_⟩
        rw [trace_gf4 hq hk hw4, map_one]
        have hko : Odd k := by
          rcases Nat.even_or_odd k with ⟨j, hj⟩ | hh
          · exact absurd ⟨j, by omega⟩ hn
          · exact hh
        obtain ⟨j, rfl⟩ := hko
        push_cast
        linear_combination hw + ((j : F) * (w + w ^ 2) - 1) * (CharTwo.two_eq_zero : (2 : F) = 0)
    · simp only [ho, true_or, true_iff]
      rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := ho
      omega

/-- The conjecture for the field GF(2 ^ m). -/
theorem liu_ding_galoisField (m : ℕ) (h3 : 3 ≤ m) (h4 : ¬ 4 ∣ m)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    IsThreeDesign (affineOrbit (liuDingBlock (GaloisField 2 m))) := by
  refine (liu_ding_iff ?_ h3).2 h4
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]

end LiuDing
