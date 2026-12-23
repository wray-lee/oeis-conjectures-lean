import Proofs.LehmerCob_Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Extracting coefficients by forward differences

`fd j f` is the `j`-th forward difference of `f : ℕ → ℚ` at `0`. It is a combination of the values
`f 0, …, f j`. Tensor products of these functionals show that two families of products of
polynomials in one variable are linearly independent on a finite grid.
-/

open Finset

namespace LehmerHomomesy

/-- The difference `gB b m (x + 1) - gB b m x`. -/
def dB (b : ℕ) (m x : ℤ) : ℤ := gB b m (x + 1) - gB b m x

/-- The `j`-th forward difference at `0`. -/
def fd : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | j + 1, f => fd j (fun t => f (t + 1) - f t)

theorem fd_add (j : ℕ) (f g : ℕ → ℚ) : fd j (fun t => f t + g t) = fd j f + fd j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    simp only [fd]
    rw [← ih]
    congr 1; funext t; ring

theorem fd_smul (j : ℕ) (c : ℚ) (f : ℕ → ℚ) : fd j (fun t => c * f t) = c * fd j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    simp only [fd]
    rw [← ih]
    congr 1; funext t; ring

/-- `fd j (f ∘ succ) = fd j f + fd (j + 1) f`. -/
theorem fd_shift (j : ℕ) (f : ℕ → ℚ) : fd j (fun t => f (t + 1)) = fd j f + fd (j + 1) f := by
  rw [fd, ← fd_add]
  congr 1; funext t; ring

/-- A forward difference is a combination of values. -/
theorem fd_eq_sum (j : ℕ) : ∃ w : ℕ → ℚ, ∀ f, fd j f = ∑ t ∈ range (j + 1), w t * f t := by
  induction j with
  | zero => exact ⟨fun _ => 1, fun f => by simp [fd]⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨fun t => (if t = 0 then 0 else w (t - 1)) - if t ≤ j then w t else 0, fun f => ?_⟩
    have h1 : ∑ t ∈ range (j + 2), (if t = 0 then 0 else w (t - 1)) * f t =
        ∑ t ∈ range (j + 1), w t * f (t + 1) := by
      rw [sum_range_succ']; simp
    have h2 : ∑ t ∈ range (j + 2), (if t ≤ j then w t else 0) * f t =
        ∑ t ∈ range (j + 1), w t * f t := by
      rw [sum_range_succ, if_neg (by omega), zero_mul, add_zero]
      exact sum_congr rfl fun t ht => by rw [if_pos (by have := mem_range.mp ht; omega)]
    simp only [fd, hw, sub_mul, sum_sub_distrib, h1, h2, mul_sub]

/-- The tensor product of forward differences, as a functional on functions on a grid. -/
theorem exists_tensor {r : ℕ} (e : Fin r → ℕ) :
    ∃ w : (Fin r → ℕ) → ℚ, ∀ f : Fin r → ℕ → ℚ,
      ∑ x ∈ Fintype.piFinset (fun i => range (e i + 1)), w x * ∏ i, f i (x i) =
        ∏ i, fd (e i) (f i) := by
  choose w hw using fun i => fd_eq_sum (e i)
  refine ⟨fun x => ∏ i, w i (x i), fun f => ?_⟩
  simp only [hw, prod_univ_sum, prod_mul_distrib]

/-! ### Values on falling factorials and powers -/

theorem fd_fall (j s : ℕ) (hj : s ≤ j) :
    fd j (fun t => (fall s (t : ℤ) : ℚ)) = if j = s then (s.factorial : ℚ) else 0 := by
  induction j generalizing s with
  | zero =>
    obtain rfl : s = 0 := by omega
    simp [fd, fall]
  | succ j ih =>
    cases s with
    | zero =>
      have h : fd j (fun _ => (0 : ℚ)) = 0 := by simpa using fd_smul j 0 (fun _ => 0)
      simp [fd, fall, h]
    | succ s =>
      have h : (fun t : ℕ => (fall (s + 1) ((t + 1 : ℕ) : ℤ) : ℚ) - fall (s + 1) (t : ℤ)) =
          fun t : ℕ => ((s + 1 : ℕ) : ℚ) * (fall s (t : ℤ) : ℚ) := by
        funext t
        have h := fall_add_one s t
        push_cast
        rw [h]; push_cast; ring
      rw [fd, h, fd_smul, ih s (by omega), Nat.factorial_succ]
      split_ifs with h1 h2 h2 <;> first | omega | (push_cast; ring) | simp

/-- `dB (b + 2)` in falling factorials. -/
theorem dB_eq (b : ℕ) (m x : ℤ) :
    dB (b + 2) m x = (b + 1) * (m - b - 1) * fall b x - (b + 2) * fall (b + 1) x := by
  rw [dB, gB_add_one, fall_succ]; ring

theorem fd_dB (b : ℕ) (m : ℤ) (j : ℕ) (hj : b + 1 ≤ j) :
    fd j (fun t => (dB (b + 2) m (t : ℤ) : ℚ)) =
      if j = b + 1 then -((b + 2) * (b + 1).factorial : ℚ) else 0 := by
  have h : (fun t : ℕ => (dB (b + 2) m (t : ℤ) : ℚ)) = fun t : ℕ =>
      ((b + 1) * (m - b - 1) : ℚ) * (fall b (t : ℤ) : ℚ) +
        (-(b + 2) : ℚ) * (fall (b + 1) (t : ℤ) : ℚ) := by
    funext t; rw [dB_eq]; push_cast; ring
  rw [h, fd_add, fd_smul, fd_smul, fd_fall j b (by omega), fd_fall j (b + 1) hj,
    if_neg (by omega)]
  split_ifs <;> ring

theorem fd_linear_mul (j : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    fd (j + 1) (fun t => (c + t) * f t) = (c + (j + 1)) * fd (j + 1) f + (j + 1) * fd j f := by
  induction j generalizing c f with
  | zero => simp only [fd]; push_cast; ring
  | succ j ih =>
    have h : (fun t : ℕ => (c + ((t + 1 : ℕ) : ℚ)) * f (t + 1) - (c + t) * f t) = fun t : ℕ =>
        ((c + 1) + t) * (f (t + 1) - f t) + f t := by
      funext t; push_cast; ring
    rw [fd, h, fd_add, ih (c + 1) (fun t => f (t + 1) - f t)]
    change (c + 1 + (j + 1)) * fd (j + 2) f + (j + 1) * fd (j + 1) f + fd (j + 1) f = _
    push_cast; ring

theorem fd_pow (c a j : ℕ) (hj : a ≤ j) :
    fd j (fun t => ((c + t : ℕ) : ℚ) ^ a) = if j = a then (a.factorial : ℚ) else 0 := by
  induction a generalizing j with
  | zero =>
    have h := fd_fall j 0 (Nat.zero_le _)
    simpa [fall] using h
  | succ a ih =>
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h : (fun t : ℕ => ((c + t : ℕ) : ℚ) ^ (a + 1)) =
        fun t : ℕ => ((c : ℚ) + t) * ((c + t : ℕ) : ℚ) ^ a := by
      funext t; push_cast; ring
    rw [h, fd_linear_mul, ih (j + 1) (by omega), ih j (by omega), if_neg (by omega),
      Nat.factorial_succ]
    split_ifs with h1 h2 h2 <;> first | omega | (subst h1; push_cast; ring) | simp

/-! ### The two independence statements -/

/-- Products of powers are linearly independent on a translated grid. -/
theorem lam_eq_zero {r K : ℕ} (A : Finset (Fin r → ℕ)) (ha : ∀ a ∈ A, ∀ i, a i < K)
    (c : Fin r → ℕ) (lam : (Fin r → ℕ) → ℚ)
    (h : ∀ t : Fin r → ℕ, (∀ i, t i < K) →
      ∑ a ∈ A, lam a * ∏ i, ((c i + t i : ℕ) : ℚ) ^ a i = 0) : ∀ a ∈ A, lam a = 0 := by
  classical
  by_contra hne
  push_neg at hne
  obtain ⟨a₀, ha₀, hl₀⟩ := hne
  obtain ⟨e, he, hmax⟩ := exists_max_image (A.filter fun a => lam a ≠ 0) (fun a => ∑ i, a i)
    ⟨a₀, mem_filter.mpr ⟨ha₀, hl₀⟩⟩
  obtain ⟨heA, hle⟩ := mem_filter.mp he
  obtain ⟨w, hw⟩ := exists_tensor e
  have h0 : ∑ a ∈ A, lam a * ∏ i, fd (e i) (fun t => ((c i + t : ℕ) : ℚ) ^ a i) = 0 := by
    calc _ = ∑ a ∈ A, lam a * ∑ x ∈ Fintype.piFinset (fun i => range (e i + 1)),
          w x * ∏ i, ((c i + x i : ℕ) : ℚ) ^ a i :=
          sum_congr rfl fun a _ => by rw [← hw]
      _ = ∑ x ∈ Fintype.piFinset (fun i => range (e i + 1)),
          w x * ∑ a ∈ A, lam a * ∏ i, ((c i + x i : ℕ) : ℚ) ^ a i := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by ring
      _ = 0 := sum_eq_zero fun x hx => by
          rw [h x fun i => ?_, mul_zero]
          have h1 := mem_range.mp (Fintype.mem_piFinset.mp hx i)
          have h2 := ha e heA i
          omega
  rw [sum_eq_single_of_mem e heA] at h0
  · refine (mul_ne_zero hle (prod_ne_zero_iff.mpr fun i _ => ?_)) h0
    rw [fd_pow _ _ _ le_rfl, if_pos rfl]
    exact_mod_cast (Nat.factorial_pos _).ne'
  · intro a haA hae
    by_cases hla : lam a = 0
    · rw [hla, zero_mul]
    have hs := hmax a (mem_filter.mpr ⟨haA, hla⟩)
    obtain ⟨i, hi⟩ : ∃ i, a i < e i := by
      by_contra hcon
      push_neg at hcon
      exact hae (funext fun i => ((sum_eq_sum_iff_of_le fun i _ => hcon i).mp
        (le_antisymm (sum_le_sum fun i _ => hcon i) hs) i (mem_univ i)).symm)
    rw [prod_eq_zero (mem_univ i), mul_zero]
    rw [fd_pow _ _ _ hi.le, if_neg hi.ne']

/-- If `∑ mu b * ∏ dB (b i)` is invariant under the diagonal shift, then all `mu b` vanish. -/
theorem mu_eq_zero {r K : ℕ} (hr : 0 < r) (B : Finset (Fin r → ℕ))
    (hb : ∀ b ∈ B, ∀ i, 2 ≤ b i ∧ b i ≤ K) (m : Fin r → ℤ) (mu : (Fin r → ℕ) → ℚ)
    (h : ∀ x : Fin r → ℕ, (∀ i, x i < K) →
      ∑ b ∈ B, mu b * ((∏ i, (dB (b i) (m i) (x i + 1) : ℚ)) -
        ∏ i, (dB (b i) (m i) (x i) : ℚ)) = 0) : ∀ b ∈ B, mu b = 0 := by
  classical
  by_contra hne
  push_neg at hne
  obtain ⟨b₀, hb₀, hl₀⟩ := hne
  let z : Fin r := ⟨0, hr⟩
  -- among the indices of maximal total, take one with the smallest first entry
  obtain ⟨b₁, hb₁, hmax₁⟩ := exists_max_image (B.filter fun b => mu b ≠ 0) (fun b => ∑ i, b i)
    ⟨b₀, mem_filter.mpr ⟨hb₀, hl₀⟩⟩
  obtain ⟨q, hq, hmin⟩ := exists_min_image
    ((B.filter fun b => mu b ≠ 0).filter fun b => ∑ i, b i = ∑ i, b₁ i) (fun b => b z)
    ⟨b₁, mem_filter.mpr ⟨hb₁, rfl⟩⟩
  obtain ⟨hq1, hqs⟩ := mem_filter.mp hq
  obtain ⟨hqB, hqmu⟩ := mem_filter.mp hq1
  have hmax : ∀ b ∈ B, mu b ≠ 0 → ∑ i, b i ≤ ∑ i, q i := fun b hbB hbm => by
    rw [hqs]; exact hmax₁ b (mem_filter.mpr ⟨hbB, hbm⟩)
  let e : Fin r → ℕ := fun i => if i = z then q i - 2 else q i - 1
  obtain ⟨w, hw⟩ := exists_tensor e
  let f : (Fin r → ℕ) → Fin r → ℕ → ℚ := fun b i t => (dB (b i) (m i) (t : ℤ) : ℚ)
  have h0 : ∑ b ∈ B, mu b * (∏ i, fd (e i) (fun t => f b i (t + 1)) - ∏ i, fd (e i) (f b i)) = 0 := by
    calc _ = ∑ b ∈ B, mu b * ∑ x ∈ Fintype.piFinset (fun i => range (e i + 1)),
          w x * ((∏ i, f b i (x i + 1)) - ∏ i, f b i (x i)) :=
          sum_congr rfl fun b _ => by
            rw [← hw, ← hw, ← sum_sub_distrib]
            congr 1
            exact sum_congr rfl fun x _ => (mul_sub _ _ _).symm
      _ = ∑ x ∈ Fintype.piFinset (fun i => range (e i + 1)),
          w x * ∑ b ∈ B, mu b * ((∏ i, f b i (x i + 1)) - ∏ i, f b i (x i)) := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by ring
      _ = 0 := sum_eq_zero fun x hx => by
          have hx' : ∀ i, x i < K := fun i => by
            have h1 := mem_range.mp (Fintype.mem_piFinset.mp hx i)
            have h2 := hb q hqB i
            have h3 : e i ≤ q i - 1 := by dsimp only [e]; split_ifs <;> omega
            omega
          have h1 := h x hx'
          simp only [f]
          push_cast
          rw [h1, mul_zero]
  -- values of the functionals
  have hv0 : ∀ b ∈ B, ∀ i j, b i ≤ j → fd j (f b i) = 0 := fun b hbB i j hj => by
    obtain ⟨s, hs⟩ : ∃ s, b i = s + 2 := ⟨b i - 2, by have := (hb b hbB i).1; omega⟩
    simp only [f, hs]
    rw [fd_dB s (m i) j (by omega), if_neg (by omega)]
  have hv1 : ∀ b ∈ B, ∀ i, fd (b i - 1) (f b i) ≠ 0 := fun b hbB i => by
    obtain ⟨s, hs⟩ : ∃ s, b i = s + 2 := ⟨b i - 2, by have := (hb b hbB i).1; omega⟩
    simp only [f, hs]
    rw [show s + 2 - 1 = s + 1 from rfl, fd_dB s (m i) (s + 1) le_rfl, if_pos rfl]
    have := Nat.factorial_pos (s + 1)
    exact neg_ne_zero.mpr (by positivity)
  have hshift : ∀ b ∈ B, ∀ i j, b i ≤ j + 1 →
      fd j (fun t => f b i (t + 1)) = fd j (f b i) := fun b hbB i j hj => by
    rw [fd_shift, hv0 b hbB i (j + 1) hj, add_zero]
  rw [sum_eq_single_of_mem q hqB] at h0
  · refine mul_ne_zero hqmu ?_ h0
    have hrest : ∀ i ∈ univ.erase z, fd (e i) (fun t => f q i (t + 1)) = fd (e i) (f q i) :=
      fun i hi => hshift q hqB i _ (by
        have := (hb q hqB i).1
        simp only [e, if_neg (ne_of_mem_erase hi)]; omega)
    rw [← mul_prod_erase univ _ (mem_univ z), ← mul_prod_erase univ (fun i => fd (e i) (f q i)) (mem_univ z),
      prod_congr rfl hrest, ← sub_mul, fd_shift, add_sub_cancel_left]
    refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun i hi => ?_)
    · have := (hb q hqB z).1
      simp only [e, if_true]
      rw [show q z - 2 + 1 = q z - 1 by omega]
      exact hv1 q hqB z
    · simp only [e, if_neg (ne_of_mem_erase hi)]
      exact hv1 q hqB i
  · intro b hbB hbq
    by_cases hmb : mu b = 0
    · rw [hmb, zero_mul]
    have hs := hmax b hbB hmb
    have hqz := (hb q hqB z).1
    by_cases hall : ∀ i, b i ≤ e i + 1
    · -- the top differences do not see the shift
      rw [prod_congr rfl fun i _ => hshift b hbB i (e i) (hall i), sub_self, mul_zero]
    · push_neg at hall
      obtain ⟨i₀, hi₀⟩ := hall
      -- some entry is too small, so both products vanish
      obtain ⟨i, hi⟩ : ∃ i, b i ≤ e i := by
        by_contra hcon
        push_neg at hcon
        have hsplit : ∀ g : Fin r → ℕ, ∑ i, g i = g z + ∑ i ∈ univ.erase z, g i := fun g =>
          (add_sum_erase univ g (mem_univ z)).symm
        have hge : ∀ i ∈ univ.erase z, q i ≤ b i := fun i hi => by
          have h1 := hcon i
          have h2 := (hb q hqB i).1
          simp only [e, if_neg (ne_of_mem_erase hi)] at h1; omega
        have hz : q z ≤ b z + 1 := by
          have h1 := hcon z
          simp only [e, if_true] at h1; omega
        rcases Nat.lt_or_ge (b z) (q z) with hlt | hge'
        · -- equal totals contradict minimality; a smaller total forces equality off `z`
          have hne : ∑ i, b i ≠ ∑ i, q i := fun heq => by
            have := hmin b (mem_filter.mpr ⟨mem_filter.mpr ⟨hbB, hmb⟩, heq.trans hqs⟩)
            omega
          have h1 := sum_le_sum hge
          have h2 := hsplit b
          have h3 := hsplit q
          have h4 : ∑ i ∈ univ.erase z, q i = ∑ i ∈ univ.erase z, b i := by omega
          have h5 := (sum_eq_sum_iff_of_le hge).mp h4
          by_cases hiz : i₀ = z
          · subst hiz
            simp only [e, if_true] at hi₀; omega
          · have h6 := h5 i₀ (mem_erase.mpr ⟨hiz, mem_univ _⟩)
            have h7 := (hb q hqB i₀).1
            simp only [e, if_neg hiz] at hi₀; omega
        · have h1 := sum_le_sum hge
          have h2 := hsplit b
          have h3 := hsplit q
          have h4 : ∑ i ∈ univ.erase z, q i = ∑ i ∈ univ.erase z, b i := by omega
          have h5 := (sum_eq_sum_iff_of_le hge).mp h4
          refine hbq (funext fun i => ?_)
          by_cases hiz : i = z
          · subst hiz; omega
          · exact (h5 i (mem_erase.mpr ⟨hiz, mem_univ _⟩)).symm
      rw [prod_eq_zero (mem_univ i), prod_eq_zero (mem_univ i), sub_self, mul_zero]
      · exact hv0 b hbB i _ hi
      · rw [hshift b hbB i _ (by omega)]
        exact hv0 b hbB i _ hi

end LehmerHomomesy
