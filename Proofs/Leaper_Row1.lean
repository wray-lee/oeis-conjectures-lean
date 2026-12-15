import Proofs.Leaper_Bridge
import Proofs.Leaper_ListCycle
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Row `a = 1`: Lemma R1/R2, odd `b`, even `b`, and `(1,2)`

Notation for the row `a = 1` analysis: `x l` is the indicator of the long edge `(l, l+b)`
(here `indB E b l`), `y i` the indicator of the short edge `(i, i+1)`
(here `indA E 1 i`), `q = max 0 (n - b)`, `p i = 2 - [i<q]·x i - [i≥b]·x (i-b)`,
`d i = 1 - x i`, `A_j = Σ_{t≤j} (-1)^t d_t`. The
alternating sign is `altSign i : ℤ` (not `(-1)^i`), and the prefix sum is the
computable `prefA` below. Hypotheses `hx : ∀ i, x i ≤ 1` and `hdeg`/`hsweep` are
the Lemma R1 degree equations, supplied by `Leaper_Bridge.row1_sweep_eq` in the
assembly; the lemmas here are pure indicator arithmetic on `ℕ → ℕ` functions.

Every statement below is proved in full; there is no `sorry` in this module.
-/

namespace Leaper

/-- Alternating sign as an integer, `(-1)^t`. -/
def altSign (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

/-- Prefix alternating sum `A_j = Σ_{t≤j} (-1)^t (1 - x t)`. -/
def prefA (x : ℕ → ℕ) (j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (j + 1), altSign t * ((1 : ℤ) - (x t : ℤ))

variable {b n : ℕ} {x y : ℕ → ℕ} {E : Finset (Sym2 (Fin n))}


/-- `altSign` takes values `±1`. -/
theorem altSign_cases (i : ℕ) : altSign i = 1 ∨ altSign i = -1 := by
  unfold altSign
  split_ifs <;> tauto

/-- `altSign` flips each step. -/
theorem altSign_succ (i : ℕ) : altSign (i + 1) = - altSign i := by
  unfold altSign
  by_cases h : i % 2 = 0
  · have h2 : (i + 1) % 2 ≠ 0 := by omega
    simp [h, h2]
  · have h2 : (i + 1) % 2 = 0 := by omega
    simp [h, h2]

/-- `prefA` extends by one term. -/
theorem prefA_succ (x : ℕ → ℕ) (j : ℕ) :
    prefA x (j + 1) = prefA x j + altSign (j + 1) * ((1 : ℤ) - (x (j + 1) : ℤ)) := by
  unfold prefA
  rw [Finset.sum_range_succ]

/-- `prefA` at `0`. -/
theorem prefA_zero (x : ℕ → ℕ) : prefA x 0 = 1 - (x 0 : ℤ) := by
  unfold prefA
  simp [altSign]

/-! ## Lemma R1/R2 -/

/-- Lemma R2(i) closed form: `y i = [i even] + (-1)^i · A_i` over `ℤ`. -/
theorem short_eq_of_prefA (hsweep : ∀ v < n, (if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) = 2)
    (hb : b ≤ n) (hb1 : 1 ≤ b) (hn2 : n ≤ 2 * b) :
    ∀ i < n - b, (y i : ℤ) = (if i % 2 = 0 then 1 else 0) + altSign i * prefA x i := by
  intro i hi
  induction i with
  | zero =>
    have h0 := hsweep 0 (by omega)
    simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add,
      show ¬ b ≤ 0 by omega, if_false, add_zero] at h0
    rw [prefA_zero]
    simp only [altSign]
    norm_num
    have h0z : (y 0 : ℤ) + (x 0 : ℤ) = 2 := by exact_mod_cast h0
    omega
  | succ k ih =>
    have hk : k < n - b := by omega
    have ih' := ih hk
    have hstep := hsweep (k + 1) (by omega)
    -- at v = k+1 <= n-b <= b (since n <= 2b), the x_{v-b} guard vanishes
    have hkle : ¬ b ≤ k + 1 ∨ k + 1 = b := by omega
    by_cases hkb : b ≤ k + 1
    · -- k+1 = b possible only if n-b > b-1 i.e. n > 2b-1; with n<=2b, k+1=b gives x_{0} term; handle via omega contradiction? k < n-b and k+1=b => b <= n-b => n >= 2b, so n=2b and k=b-1: sweep at b includes x_0. The closed form at i=b-1 uses prefA up to b-1; step from k=b-2 to b-1 does NOT involve x_{v-b} (v=b-1<b). Wait succ case is i=k+1; if k+1=b then i=b, but hi : b < n-b requires n>2b, excluded. So hkb impossible.
      exfalso; omega
    · simp only [show (1 ≤ k + 1) by omega, if_true, hkb, if_false, add_zero] at hstep
      have hstepz : (y k : ℤ) + (y (k + 1) : ℤ) + (x (k + 1) : ℤ) = 2 := by
        have h1 : y ((k + 1) - 1) = y k := by simp
        rw [h1] at hstep
        exact_mod_cast hstep
      rw [prefA_succ x k] 
      by_cases hke : k % 2 = 0
      · have hk1 : ¬ ((k + 1) % 2 = 0) := by omega
        simp only [hke, if_true, hk1, if_false] at ih' ⊢
        have hsign : altSign k = 1 := by unfold altSign; rw [if_pos hke]
        have hsign1 : altSign (k + 1) = -1 := by unfold altSign; rw [if_neg hk1]
        rw [hsign1]
        rw [hsign] at ih'
        omega
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hke, if_false, hk1, if_true] at ih' ⊢
        have hsign : altSign k = -1 := by unfold altSign; rw [if_neg hke]
        have hsign1 : altSign (k + 1) = 1 := by unfold altSign; rw [if_pos hk1]
        rw [hsign1]
        rw [hsign] at ih'
        omega

/-- Lemma R2(i) bounds: the left-block conditions `0 ≤ y i ≤ 1` are equivalent to
`prefA x i ∈ {-1, 0}` for `i < q`. -/
theorem prefA_mem_of_sweep (hq : ∀ i, i < n - b → y i ≤ 1)
    (hsweep : ∀ v < n, (if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) = 2)
    (hx : ∀ i, x i ≤ 1) (hb1 : 1 ≤ b) (hn2 : n ≤ 2 * b) (hb : b ≤ n) :
    ∀ j < n - b, prefA x j = -1 ∨ prefA x j = 0 := by
  intro j hj
  have hform := short_eq_of_prefA hsweep hb hb1 hn2 j hj
  have hy1 : y j ≤ 1 := hq j hj
  have hsign := altSign_cases j
  by_cases hje : j % 2 = 0
  · have hsign1 : altSign j = 1 := by unfold altSign; rw [if_pos hje]
    simp only [hje, if_true, hsign1, mul_one] at hform
    have hy1z : (y j : ℤ) ≤ 1 := by exact_mod_cast hy1
    have hy0z : (0 : ℤ) ≤ y j := by positivity
    have hval : y j = 0 ∨ y j = 1 := by omega
    rcases hval with h0 | h1
    · left; omega
    · right; omega
  · have hsign1 : altSign j = -1 := by unfold altSign; rw [if_neg hje]
    simp only [hje, if_false, hsign1] at hform
    have hy1z : (y j : ℤ) ≤ 1 := by exact_mod_cast hy1
    have hy0z : (0 : ℤ) ≤ y j := by positivity
    have hval : y j = 0 ∨ y j = 1 := by omega
    rcases hval with h0 | h1
    · right; omega
    · left; omega

/-- The left endpoint forces `d₀ = 0`, i.e. `x 0 = 1` whenever `0 < q` (Lemma R2(i)). -/
theorem long_zero_eq_one (hx0 : x 0 ≤ 1) (hy0 : y 0 ≤ 1) (hb1 : 1 ≤ b)
    (hsweep : ∀ v < n, (if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) = 2) (hq : 0 < n - b) :
    x 0 = 1 := by
  have h0 := hsweep 0 (by omega)
  simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add,
    show ¬ b ≤ 0 by omega, if_false, add_zero] at h0
  omega



/-- Telescope: `∑ alt_v (y_{v-1} + y_v) = alt_{n-1} y_{n-1}` (guarded `y_{-1}=0`). -/
theorem altSum_y_telescope (hn1 : 1 ≤ n) :
    ∑ v ∈ Finset.range n, altSign v * ((if 1 ≤ v then (y (v - 1) : ℤ) else 0) + (y v : ℤ)) =
      altSign (n - 1) * (y (n - 1) : ℤ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp [Finset.sum_range_succ, altSign]
    · have ih' := ih (by omega : 1 ≤ m)
      rw [Finset.sum_range_succ] at *
      have hflip : altSign (m - 1) = - altSign m := by
        have h : m - 1 + 1 = m := by omega
        have hsucc := altSign_succ (m - 1)
        rw [h] at hsucc
        omega
      rw [ih', hflip]
      simp only [Nat.add_sub_cancel]
      have hm1 : (1 ≤ m) := by omega
      simp only [hm1, if_true]
      ring

/-- `altSign (i + b)` for even/odd `b`. -/
theorem altSign_add_even {b : ℕ} (hb : Even b) (i : ℕ) : altSign (i + b) = altSign i := by
  unfold altSign
  obtain ⟨k, rfl⟩ := hb
  have h1 : (i + (k + k)) % 2 = i % 2 := by omega
  rw [h1]

theorem altSign_add_odd {b : ℕ} (hb : Odd b) (i : ℕ) : altSign (i + b) = - altSign i := by
  unfold altSign
  obtain ⟨k, rfl⟩ := hb
  by_cases hi : i % 2 = 0
  · have h2 : ¬ ((i + (2 * k + 1)) % 2 = 0) := by omega
    simp [hi, h2]
  · have h2 : (i + (2 * k + 1)) % 2 = 0 := by omega
    simp [hi, h2]

/-- Alternating sum of sweep equations: for `n ≤ 2b` with the out-of-range
conventions (`x i = 0` for `i ≥ n-b`, `y (n-1) = 0`), the alternating sum
`∑ altSign i * x i` over the left block relates to `[n odd]` and the parity
of `b`. Proof: sum `altSign v * (sweep at v)` over `v < n` in `ℤ`; the
`y`-part telescopes to `altSign (n-1) * y (n-1) = 0`, the `x`-part splits
into left block (future term) and right block (past term, shift by `b`). -/
theorem altSum_master (hn : n ≤ 2 * b) (hn1 : 1 ≤ n)
    (hsweep : ∀ v < n, (if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) = 2)
    (hxout : ∀ i, n - b ≤ i → x i = 0) (hylast : y (n - 1) = 0) :
    (∑ i ∈ Finset.range (n - b), altSign i * (x i : ℤ)) +
    (∑ i ∈ Finset.range (n - b), altSign (i + b) * (x i : ℤ)) =
    2 * (if n % 2 = 1 then (1 : ℤ) else 0) := by
  set q := n - b with hqdef
  have hnpos : 0 < n := hn1
  -- multiply sweep at v by altSign v and sum over v < n
  have hsum : ∑ v ∈ Finset.range n, altSign v *
      (((if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) : ℕ) : ℤ) =
      ∑ v ∈ Finset.range n, altSign v * (2 : ℤ) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_range] at hv
    have := hsweep v hv
    have hcast : (((if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) : ℕ) : ℤ) = 2 := by
      exact_mod_cast this
    rw [hcast]
  -- RHS: alternating sum of 2 over range n
  have hRHS : ∑ v ∈ Finset.range n, altSign v * (2 : ℤ) =
      2 * (if n % 2 = 1 then (1 : ℤ) else 0) := by
    rw [Finset.sum_congr rfl (s₂ := Finset.range n) (fun v _ => by rw [mul_comm]), ← Finset.mul_sum]
    have hpair : ∀ m : ℕ, ∑ v ∈ Finset.range (2 * m), altSign v = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have h1 : altSign (2 * m) = 1 := by unfold altSign; simp [show (2 * m) % 2 = 0 by omega]
        have h2 : altSign (2 * m + 1) = -1 := by unfold altSign; simp [show ¬ ((2 * m + 1) % 2 = 0) by omega]
        rw [h1, h2]; ring
    by_cases hodd : n % 2 = 1
    · have hn2 : n = 2 * (n / 2) + 1 := by omega
      rw [hn2, Finset.sum_range_succ, hpair]
      have hlast : altSign (2 * (n / 2)) = 1 := by unfold altSign; simp [show (2 * (n / 2)) % 2 = 0 by omega]
      rw [hlast]
      simp [hodd]
    · have hneven : n = 2 * (n / 2) := by omega
      rw [hneven, hpair]
      simp [hodd]
  -- LHS split: y-part telescopes to 0 (hylast), x-part splits into future (left block) and past (shift)
  have hLHS : ∑ v ∈ Finset.range n, altSign v *
        (((if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) : ℕ) : ℤ) =
      (∑ i ∈ Finset.range q, altSign i * (x i : ℤ)) +
      (∑ i ∈ Finset.range q, altSign (i + b) * (x i : ℤ)) := by
    have hcast : ∀ v : ℕ, (((if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) : ℕ) : ℤ) =
        ((if 1 ≤ v then (y (v - 1) : ℤ) else 0) + (y v : ℤ) + (x v : ℤ) + (if b ≤ v then (x (v - b) : ℤ) else 0)) := by
      intro v
      by_cases h1 : 1 ≤ v <;> by_cases h2 : b ≤ v <;> simp [h1, h2]
    have hterm : ∀ v ∈ Finset.range n, altSign v *
        (((if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) : ℕ) : ℤ) =
        altSign v * ((if 1 ≤ v then (y (v - 1) : ℤ) else 0) + (y v : ℤ)) +
        altSign v * (x v : ℤ) +
        altSign v * (if b ≤ v then (x (v - b) : ℤ) else 0) := by
      intro v _
      rw [hcast v]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hy_part : (∑ v ∈ Finset.range n, altSign v * ((if 1 ≤ v then (y (v - 1) : ℤ) else 0) + (y v : ℤ))) = 0 := by
      have ht := altSum_y_telescope (y := y) hn1
      rw [hylast] at ht
      simpa using ht
    rw [hy_part, zero_add]
    -- future x-sum: terms with v >= q vanish by hxout
    have hfut : (∑ v ∈ Finset.range n, altSign v * (x v : ℤ)) =
        ∑ i ∈ Finset.range q, altSign i * (x i : ℤ) := by
      have hsplit : n = q + (n - q) := by omega
      conv_lhs => rw [hsplit, Finset.sum_range_add]
      have hzero : (∑ i ∈ Finset.range (n - q), altSign (q + i) * (x (q + i) : ℤ)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hx0 : x (q + i) = 0 := hxout (q + i) (by omega)
        simp [hx0]
      rw [hzero, add_zero]
    rw [hfut]
    -- past x-sum: shift by b
    have hpast : (∑ v ∈ Finset.range n, altSign v * (if b ≤ v then (x (v - b) : ℤ) else 0)) =
        ∑ i ∈ Finset.range q, altSign (i + b) * (x i : ℤ) := by
      by_cases hbn : b ≤ n
      · have hsplit : n = b + q := by omega
        conv_lhs => rw [hsplit, Finset.sum_range_add]
        have hzero1 : (∑ v ∈ Finset.range b, altSign v * (if b ≤ v then (x (v - b) : ℤ) else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          rw [Finset.mem_range] at hv
          simp [show ¬ b ≤ v by omega]
        rw [hzero1, zero_add]
        apply Finset.sum_congr rfl
        intro i _
        have hge : b ≤ b + i := by omega
        rw [if_pos hge]
        have hsub : b + i - b = i := by omega
        rw [hsub]
        congr 2
        omega
      · have hq0 : q = 0 := by omega
        rw [hq0]
        simp only [Finset.range_zero, Finset.sum_empty]
        apply Finset.sum_eq_zero
        intro v hv
        rw [Finset.mem_range] at hv
        simp [show ¬ b ≤ v by omega]
    rw [hpast]
  rw [hLHS, hRHS] at hsum
  exact hsum

/-- Lemma R2(ii) alternating-sum identity, even `b`: `Σ_{i<q} (-1)^i x i = [n odd]`. -/
theorem altSum_eq_even (hb : Even b) (hn : n ≤ 2 * b) (hn1 : 1 ≤ n)
    (hsweep : ∀ v < n, (if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) = 2)
    (hxout : ∀ i, n - b ≤ i → x i = 0) (hylast : y (n - 1) = 0) (hy1 : ∀ i, y i ≤ 1) :
    ∑ i ∈ Finset.range (n - b), altSign i * (x i : ℤ) = (if n % 2 = 1 then 1 else 0) := by
  have hm := altSum_master hn hn1 hsweep hxout hylast
  have hshift : (∑ i ∈ Finset.range (n - b), altSign (i + b) * (x i : ℤ)) =
      ∑ i ∈ Finset.range (n - b), altSign i * (x i : ℤ) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [altSign_add_even hb]
  rw [hshift] at hm
  have h2 : (2 : ℤ) * (∑ i ∈ Finset.range (n - b), altSign i * (x i : ℤ)) =
      2 * (if n % 2 = 1 then (1 : ℤ) else 0) := by
    have htmp := hm
    ring_nf at htmp ⊢
    exact htmp
  have h2ne : (2 : ℤ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h2ne h2

/-- Lemma R2(ii), odd `b`: no 2-factor exists for odd `n ≤ 2b` (the alternating sum
equals 2). Contrapositive form used downstream: odd `n` forces a contradiction. -/
theorem altSum_odd_contra (hb : Odd b) (hn : n ≤ 2 * b) (hnodd : Odd n) (hn1 : 1 ≤ n)
    (hsweep : ∀ v < n, (if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) = 2)
    (hxout : ∀ i, n - b ≤ i → x i = 0) (hylast : y (n - 1) = 0) (hy1 : ∀ i, y i ≤ 1) :
    False := by
  have hm := altSum_master hn hn1 hsweep hxout hylast
  have hshift : (∑ i ∈ Finset.range (n - b), altSign (i + b) * (x i : ℤ)) =
      - ∑ i ∈ Finset.range (n - b), altSign i * (x i : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [altSign_add_odd hb]
    ring
  rw [hshift] at hm
  have hodd1 : (if n % 2 = 1 then (1 : ℤ) else 0) = 1 := by
    obtain ⟨k, hk⟩ := hnodd
    have hmod : n % 2 = 1 := by omega
    simp [hmod]
  rw [hodd1] at hm
  simp at hm

/-- Formula (R): if `y (b-1) = 1` then for `j ≤ q-2`,
`y (b+j) = A_j` (j even) resp. `1 - A_j` (j odd); unified sign form below. -/
theorem right_block_formula (hy : y (b - 1) = 1)
    (hsweep : ∀ v < n, (if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) = 2) (hn : n ≤ 2 * b)
    (hxout : ∀ i, n - b ≤ i → x i = 0) (hb1 : 1 ≤ b) :
    ∀ j, b + j < n - 1 → (y (b + j) : ℤ) =
      (if j % 2 = 1 then 1 else 0) + altSign j * (prefA x j + 1 - (y (b - 1) : ℤ)) := by
  intro j hj
  induction j with
  | zero =>
    have hv := hsweep b (by omega)
    simp only [show (1 ≤ b) by omega, if_true, show b ≤ b by omega, if_true] at hv
    have hxout0 : x b = 0 := hxout b (by omega)
    have hsub0 : b - b = 0 := by omega
    rw [hsub0, hxout0] at hv
    have hvz : (y (b - 1) : ℤ) + (y b : ℤ) + (x 0 : ℤ) = 2 := by
      have h1 : (b - 1 + 1) = b := by omega
      -- hv : y (b-1) + y b + 0 + x 0 = 2 in Nat
      have hv' : y (b - 1) + y b + x 0 = 2 := by omega
      exact_mod_cast hv'
    rw [prefA_zero, hy]
    simp only [show (0 : ℕ) % 2 ≠ 1 by omega, if_false, zero_add]
    have hs0 : altSign 0 = 1 := by unfold altSign; simp
    rw [hs0]
    simp only [Nat.cast_one, Nat.add_zero]
    have hyz : (y (b - 1) : ℤ) = 1 := by exact_mod_cast hy
    omega
  | succ k ih =>
    have hk : b + k < n - 1 := by omega
    have ih' := ih hk
    have hv := hsweep (b + k + 1) (by omega)
    simp only [show (1 ≤ b + k + 1) by omega, if_true, show b ≤ b + k + 1 by omega, if_true] at hv
    have hxout1 : x (b + k + 1) = 0 := hxout (b + k + 1) (by omega)
    rw [hxout1] at hv
    have hsub1 : b + k + 1 - b = k + 1 := by omega
    have hsub2 : b + k + 1 - 1 = b + k := by omega
    rw [hsub1, hsub2] at hv
    have hvz : (y (b + k) : ℤ) + (y (b + k + 1) : ℤ) + (x (k + 1) : ℤ) = 2 := by
      have hv' : y (b + k) + y (b + k + 1) + x (k + 1) = 2 := by omega
      exact_mod_cast hv'
    rw [prefA_succ x k] 
    by_cases hke : k % 2 = 1
    · have hk1 : (k + 1) % 2 ≠ 1 := by omega
      simp only [hke, if_true, hk1, if_false] at ih' ⊢
      have hsignk : altSign k = -1 := by
        unfold altSign
        have : ¬ (k % 2 = 0) := by omega
        rw [if_neg this]
      have hsignk1 : altSign (k + 1) = 1 := by
        unfold altSign
        have : ((k + 1) % 2 = 0) := by omega
        rw [if_pos this]
      simp only [hsignk1] at ih' ⊢
      simp only [hsignk] at ih'
      have hidx : b + (k + 1) = b + k + 1 := by omega
      rw [hidx]
      omega
    · have hk0 : k % 2 = 0 := by omega
      have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [hke, if_false, hk1, if_true] at ih' ⊢
      have hsignk : altSign k = 1 := by
        unfold altSign
        rw [if_pos hk0]
      have hsignk1 : altSign (k + 1) = -1 := by
        unfold altSign
        have : ¬ ((k + 1) % 2 = 0) := by omega
        rw [if_neg this]
      simp only [hsignk1] at ih' ⊢
      simp only [hsignk] at ih'
      have hidx : b + (k + 1) = b + k + 1 := by omega
      rw [hidx]
      omega

/-- Middle-block forcing: in `q ≤ i < b`, `p_i = 2`, so `y` is forced to `1`
throughout once `y (q-1) = 1`; in particular `y (b-1) = 1`. -/
theorem middle_block_one (hq : 1 ≤ n - b) (hqb : n - b ≤ b)
    (hsweep : ∀ v < n, (if 1 ≤ v then y (v - 1) else 0) + y v + x v + (if b ≤ v then x (v - b) else 0) = 2) (hx : ∀ i, x i ≤ 1)
    (hy : ∀ i, y i ≤ 1) (hxout : ∀ i, n - b ≤ i → x i = 0) (hyq : y (n - b - 1) = 1) :
    y (b - 1) = 1 := by
  set q := n - b with hqdef
  have hstep : ∀ i, q - 1 ≤ i → i + 1 < b → y i = 1 → y (i + 1) = 1 := by
    intro i hi hib hyi
    have hv := hsweep (i + 1) (by omega)
    simp only [show (1 ≤ i + 1) by omega, if_true] at hv
    have h1 : y (i + 1 - 1) = y i := by simp
    rw [h1, hyi] at hv
    have hx1 : x (i + 1) = 0 := hxout (i + 1) (by omega)
    rw [hx1] at hv
    have hbk : ¬ b ≤ i + 1 := by omega
    simp only [hbk, if_false, add_zero] at hv
    omega
  have hq1 : 1 ≤ q := by omega
  have hmain : ∀ d, q - 1 + d < b → y (q - 1 + d) = 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      have : q - 1 + 0 = n - b - 1 := by omega
      rw [this]
      exact hyq
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hidx : q - 1 + (d + 1) = (q - 1 + d) + 1 := by omega
      rw [hidx]
      apply hstep
      · omega
      · omega
      · exact ih'
  have hfin := hmain (b - q) (by omega)
  have hidx2 : q - 1 + (b - q) = b - 1 := by omega
  rw [hidx2] at hfin
  exact hfin


/-- Tour edge sets have card `n` (Hamiltonian cycle length, edges nodup). -/
theorem tour_card {m : ℕ} {E : Finset (Sym2 (Fin m))} {G : SimpleGraph (Fin m)}
    (h : IsTour G E) : E.card = m := by
  obtain ⟨v, p, hp, rfl⟩ := h
  rw [List.toFinset_card_of_nodup hp.isCycle.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
  have := hp.length_eq
  rwa [Fintype.card_fin] at this

/-- Edge-set extensionality for `Pi(1, b, n)`: an edge of `E₁` is determined by
its endpoints, adjacent in `Pi(1,b,n)` iff it is a short edge `(i, i+1)` or a
long edge `(i, i+b)`; membership of each is read off from `indA`/`indB`. -/
theorem edgeSet_eq_of_ind_eq {m b : ℕ} {E₁ E₂ : Finset (Sym2 (Fin m))}
    (hsub1 : E₁ ⊆ (piGraph 1 b m).edgeFinset) (hsub2 : E₂ ⊆ (piGraph 1 b m).edgeFinset)
    (hind : ∀ i, indA E₁ 1 i = indA E₂ 1 i ∧ indB E₁ b i = indB E₂ b i) :
    E₁ = E₂ := by
  ext e
  constructor
  · intro he
    have heG : e ∈ (piGraph 1 b m).edgeFinset := hsub1 he
    rw [SimpleGraph.mem_edgeFinset] at heG
    obtain ⟨u, w, rfl⟩ := Sym2.exists.mp (⟨e, rfl⟩ : ∃ x : Sym2 (Fin m), x = e)
    rw [SimpleGraph.mem_edgeSet] at heG
    rw [piGraph_adj] at heG
    obtain ⟨huw, h | h | h | h⟩ := heG
    · -- u.val + 1 = w.val : short edge forward
      have hmem : s(⟨u.val, by omega⟩, ⟨u.val + 1, by omega⟩) ∈ E₁ := by
        have hw : w = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hw] at he
        exact he
      have h1 : indA E₁ 1 u.val = 1 := (indA_eq_one_iff (by omega)).mpr hmem
      have h2 := (hind u.val).1
      rw [h1] at h2
      have hmem2 : s(⟨u.val, by omega⟩, ⟨u.val + 1, by omega⟩) ∈ E₂ :=
        (indA_eq_one_iff (by omega)).mp h2.symm
      have hw : w = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hw]
      exact hmem2
    · have hmem : s(⟨w.val, by omega⟩, ⟨w.val + 1, by omega⟩) ∈ E₁ := by
        have hu : u = ⟨w.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hu, Sym2.eq_swap] at he
        exact he
      have h1 : indA E₁ 1 w.val = 1 := (indA_eq_one_iff (by omega)).mpr hmem
      have h2 := (hind w.val).1
      rw [h1] at h2
      have hmem2 : s(⟨w.val, by omega⟩, ⟨w.val + 1, by omega⟩) ∈ E₂ :=
        (indA_eq_one_iff (by omega)).mp h2.symm
      have hu : u = ⟨w.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hu, Sym2.eq_swap]
      exact hmem2
    · have hmem : s(⟨u.val, by omega⟩, ⟨u.val + b, by omega⟩) ∈ E₁ := by
        have hw : w = ⟨u.val + b, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hw] at he
        exact he
      have h1 : indB E₁ b u.val = 1 := (indB_eq_one_iff (by omega)).mpr hmem
      have h2 := (hind u.val).2
      rw [h1] at h2
      have hmem2 : s(⟨u.val, by omega⟩, ⟨u.val + b, by omega⟩) ∈ E₂ :=
        (indB_eq_one_iff (by omega)).mp h2.symm
      have hw : w = ⟨u.val + b, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hw]
      exact hmem2
    · have hmem : s(⟨w.val, by omega⟩, ⟨w.val + b, by omega⟩) ∈ E₁ := by
        have hu : u = ⟨w.val + b, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hu, Sym2.eq_swap] at he
        exact he
      have h1 : indB E₁ b w.val = 1 := (indB_eq_one_iff (by omega)).mpr hmem
      have h2 := (hind w.val).2
      rw [h1] at h2
      have hmem2 : s(⟨w.val, by omega⟩, ⟨w.val + b, by omega⟩) ∈ E₂ :=
        (indB_eq_one_iff (by omega)).mp h2.symm
      have hu : u = ⟨w.val + b, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hu, Sym2.eq_swap]
      exact hmem2
  · intro he
    have heG : e ∈ (piGraph 1 b m).edgeFinset := hsub2 he
    rw [SimpleGraph.mem_edgeFinset] at heG
    obtain ⟨u, w, rfl⟩ := Sym2.exists.mp (⟨e, rfl⟩ : ∃ x : Sym2 (Fin m), x = e)
    rw [SimpleGraph.mem_edgeSet] at heG
    rw [piGraph_adj] at heG
    obtain ⟨huw, h | h | h | h⟩ := heG
    · have hmem : s(⟨u.val, by omega⟩, ⟨u.val + 1, by omega⟩) ∈ E₂ := by
        have hw : w = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hw] at he
        exact he
      have h1 : indA E₂ 1 u.val = 1 := (indA_eq_one_iff (by omega)).mpr hmem
      have h2 := (hind u.val).1
      have hmem1 : s(⟨u.val, by omega⟩, ⟨u.val + 1, by omega⟩) ∈ E₁ :=
        (indA_eq_one_iff (by omega)).mp (by rw [h2, h1])
      have hw : w = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hw]
      exact hmem1
    · have hmem : s(⟨w.val, by omega⟩, ⟨w.val + 1, by omega⟩) ∈ E₂ := by
        have hu : u = ⟨w.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hu, Sym2.eq_swap] at he
        exact he
      have h1 : indA E₂ 1 w.val = 1 := (indA_eq_one_iff (by omega)).mpr hmem
      have h2 := (hind w.val).1
      have hmem1 : s(⟨w.val, by omega⟩, ⟨w.val + 1, by omega⟩) ∈ E₁ :=
        (indA_eq_one_iff (by omega)).mp (by rw [h2, h1])
      have hu : u = ⟨w.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hu, Sym2.eq_swap]
      exact hmem1
    · have hmem : s(⟨u.val, by omega⟩, ⟨u.val + b, by omega⟩) ∈ E₂ := by
        have hw : w = ⟨u.val + b, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hw] at he
        exact he
      have h1 : indB E₂ b u.val = 1 := (indB_eq_one_iff (by omega)).mpr hmem
      have h2 := (hind u.val).2
      have hmem1 : s(⟨u.val, by omega⟩, ⟨u.val + b, by omega⟩) ∈ E₁ :=
        (indB_eq_one_iff (by omega)).mp (by rw [h2, h1])
      have hw : w = ⟨u.val + b, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hw]
      exact hmem1
    · have hmem : s(⟨w.val, by omega⟩, ⟨w.val + b, by omega⟩) ∈ E₂ := by
        have hu : u = ⟨w.val + b, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hu, Sym2.eq_swap] at he
        exact he
      have h1 : indB E₂ b w.val = 1 := (indB_eq_one_iff (by omega)).mpr hmem
      have h2 := (hind w.val).2
      have hmem1 : s(⟨w.val, by omega⟩, ⟨w.val + b, by omega⟩) ∈ E₁ :=
        (indB_eq_one_iff (by omega)).mp (by rw [h2, h1])
      have hu : u = ⟨w.val + b, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hu, Sym2.eq_swap]
      exact hmem1

/-- Long indicators vanish at or beyond `n - b` (self-guard of `indB`). -/
theorem indB_eq_zero_of_ge {m b : ℕ} {E : Finset (Sym2 (Fin m))} (hb : b ≤ m)
    {i : ℕ} (hi : m - b ≤ i) : indB E b i = 0 := by
  unfold indB
  rw [dif_neg (by omega : ¬ (i + b < m))]

/-- Short indicators at the last index vanish (self-guard of `indA`). -/
theorem indA_last_eq_zero {m : ℕ} {E : Finset (Sym2 (Fin m))} :
    indA E 1 (m - 1) = 0 := by
  unfold indA
  rw [dif_neg (by omega : ¬ (m - 1 + 1 < m))]

/-- Short indicators are determined by long indicators via the sweep:
if two edge sets have the same long row, they have the same short row. -/
theorem indA_eq_of_indB_eq {m b : ℕ} {E₁ E₂ : Finset (Sym2 (Fin m))}
    (hsweep₁ : ∀ v < m, (if 1 ≤ v then indA E₁ 1 (v - 1) else 0) + indA E₁ 1 v +
      indB E₁ b v + (if b ≤ v then indB E₁ b (v - b) else 0) = 2)
    (hsweep₂ : ∀ v < m, (if 1 ≤ v then indA E₂ 1 (v - 1) else 0) + indA E₂ 1 v +
      indB E₂ b v + (if b ≤ v then indB E₂ b (v - b) else 0) = 2)
    (hxeq : ∀ i, indB E₁ b i = indB E₂ b i) (i : ℕ) :
    indA E₁ 1 i = indA E₂ 1 i := by
  induction i with
  | zero =>
    by_cases hm : 0 < m
    · have h1 := hsweep₁ 0 hm
      have h2 := hsweep₂ 0 hm
      simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add] at h1 h2
      have hxb : indB E₁ b 0 = indB E₂ b 0 := hxeq 0
      by_cases hb0 : b ≤ 0
      · simp only [hb0, if_true] at h1 h2
        have hsub0 : (0 : ℕ) - b = 0 := by omega
        rw [hsub0] at h1 h2
        omega
      · simp only [hb0, if_false] at h1 h2
        omega
    · have hz1 : indA E₁ 1 0 = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ (0 + 1 < m))]
      have hz2 : indA E₂ 1 0 = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ (0 + 1 < m))]
      omega
  | succ k ih =>
    by_cases hk : k + 1 < m
    · have h1 := hsweep₁ (k + 1) hk
      have h2 := hsweep₂ (k + 1) hk
      simp only [show (1 ≤ k + 1) by omega, if_true] at h1 h2
      have hsub1 : k + 1 - 1 = k := by omega
      rw [hsub1] at h1 h2
      have hxk : indB E₁ b (k + 1) = indB E₂ b (k + 1) := hxeq (k + 1)
      by_cases hbk : b ≤ k + 1
      · show indA E₁ 1 (k + 1) = indA E₂ 1 (k + 1)
        simp only [hbk, if_true] at h1 h2
        have hxp : indB E₁ b (k + 1 - b) = indB E₂ b (k + 1 - b) := hxeq (k + 1 - b)
        omega
      · show indA E₁ 1 (k + 1) = indA E₂ 1 (k + 1)
        simp only [hbk, if_false] at h1 h2
        omega
    · have hz1 : indA E₁ 1 (k + 1) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ (k + 1 + 1 < m))]
      have hz2 : indA E₂ 1 (k + 1) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ (k + 1 + 1 < m))]
      omega

/-- All long indicators are `1` in range once every prefix sum `A_j` is `0`. -/
theorem indB_eq_one_of_prefA_eq_zero {E : Finset (Sym2 (Fin n))} {b : ℕ}
    (hA : ∀ j < n - b, prefA (indB E b) j = 0) :
    ∀ j < n - b, indB E b j = 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := hA 0 (by omega)
    rw [prefA_zero] at h0
    have hle := indB_le_one (E := E) b 0
    omega
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hkA := hA (k + 1) hk
    have hkA' := hA k (by omega)
    rw [prefA_succ] at hkA
    rw [hkA'] at hkA
    have hcases := altSign_cases (k + 1)
    have hle := indB_le_one (E := E) b (k + 1)
    rcases hcases with h | h <;> rw [h] at hkA <;> omega

/-! ## Odd `b ≥ 3`: `muVar 1 b = 2b` -/

/-- For odd `b` and even `n < 2b` there is at most one 2-factor, the
all-long one (`x ≡ 1` on `range q`). Hence at most one tour below `2b`. -/
theorem row1_odd_unique_below {b n : ℕ} (hb : 3 ≤ b) (hbodd : Odd b) (hn : n < 2 * b)
    {E₁ E₂ : Finset (Sym2 (Fin n))}
    (h₁ : IsTour (piGraph 1 b n) E₁) (h₂ : IsTour (piGraph 1 b n) E₂) :
    E₁ = E₂ := by
  have key : ∀ {E : Finset (Sym2 (Fin n))}, IsTour (piGraph 1 b n) E →
      (∀ i, indB E b i = (if i < n - b then 1 else 0)) := by
    intro E hE
    have hdeg : ∀ v : Fin n, degIn E v = 2 := degEqTwo_of_tour hE
    have hsub : E ⊆ (piGraph 1 b n).edgeFinset := tour_subset_edgeFinset hE
    have hn0 : 0 < n := by
      obtain ⟨v, p, hp, -⟩ := hE
      have hlen := hp.length_eq
      rw [Fintype.card_fin] at hlen
      have h3 := hp.isCycle.isCircuit.three_le_length
      omega
    have hsweep : ∀ v < n, (if 1 ≤ v then indA E 1 (v - 1) else 0) + indA E 1 v +
        indB E b v + (if b ≤ v then indB E b (v - b) else 0) = 2 :=
      row1_sweep_eq hdeg hsub
    by_cases hnb : n ≤ b
    · exfalso
      have h0 := hsweep 0 hn0
      rw [if_neg (by omega : ¬ (1 ≤ 0)), if_neg (by omega : ¬ b ≤ 0)] at h0
      simp only [zero_add, add_zero] at h0
      have hx0 : indB E b 0 = 0 := by unfold indB; rw [dif_neg (by omega : ¬ (0 + b < n))]
      have hy0 := indA_le_one (E := E) 1 0
      omega
    · have hb1 : b ≤ n := by omega
      have hn2 : n ≤ 2 * b := by omega
      have hxout : ∀ i, n - b ≤ i → indB E b i = 0 :=
        fun i hi => indB_eq_zero_of_ge hb1 hi
      have hylast : indA E 1 (n - 1) = 0 := indA_last_eq_zero
      by_cases hnodd : Odd n
      · exact (altSum_odd_contra hbodd hn2 hnodd hn0 hsweep hxout hylast
          (fun i => indA_le_one 1 i)).elim
      · have hneven : Even n := by
          obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd n
          · exact ⟨k, hk⟩
          · exact absurd ⟨k, hk⟩ hnodd
        obtain ⟨kb, hkb⟩ := hbodd
        obtain ⟨kn, hkn⟩ := hneven
        -- y_{q-1} = 1 from sweep at q
        have hq1 : 1 ≤ n - b := by omega
        have hyq : indA E 1 (n - b - 1) = 1 := by
          have hv := hsweep (n - b) (by omega)
          simp only [show (1 ≤ n - b) by omega, if_true,
            show ¬ b ≤ n - b by omega, if_false, add_zero] at hv
          have hsub1 : n - b - 1 = n - b - 1 := rfl
          have hxq : indB E b (n - b) = 0 := hxout (n - b) le_rfl
          have h1y := indA_le_one (E := E) 1 (n - b - 1)
          have h2y := indA_le_one (E := E) 1 (n - b)
          omega
        have hAmem : ∀ j < n - b, prefA (indB E b) j = -1 ∨ prefA (indB E b) j = 0 :=
          prefA_mem_of_sweep (fun i _ => indA_le_one 1 i) hsweep
            (fun i => indB_le_one b i) (by omega) hn2 hb1
        have hAqlast : prefA (indB E b) (n - b - 1) = 0 := by
          have hform := short_eq_of_prefA hsweep hb1 (by omega) hn2 (n - b - 1) (by omega)
          have hpar : (n - b - 1) % 2 = 0 := by omega
          have hsign : altSign (n - b - 1) = 1 := by
            unfold altSign
            rw [if_pos hpar]
          simp only [hpar, if_true, hsign, mul_one] at hform
          have hyqz : (indA E 1 (n - b - 1) : ℤ) = 1 := by exact_mod_cast hyq
          omega
        have hymid : indA E 1 (b - 1) = 1 :=
          middle_block_one hq1 (by omega) hsweep (fun i => indB_le_one b i)
            (fun i => indA_le_one 1 i) hxout hyq
        have hA0 : ∀ j < n - b, prefA (indB E b) j = 0 := by
          intro j hj
          by_cases hjlast : j = n - b - 1
          · subst hjlast
            exact hAqlast
          · have hjle : j ≤ n - b - 2 := by omega
            have hform := right_block_formula hymid hsweep hn2 hxout (by omega) j (by omega)
            have hymidz : (indA E 1 (b - 1) : ℤ) = 1 := by exact_mod_cast hymid
            rw [hymidz] at hform
            have hy1z : (indA E 1 (b + j) : ℤ) ≤ 1 := by
              have := indA_le_one (E := E) 1 (b + j)
              exact_mod_cast this
            have hy0z : (0 : ℤ) ≤ indA E 1 (b + j) := by positivity
            have hcases := altSign_cases j
            have hmem := hAmem j hj
            by_cases hje : j % 2 = 1
            · have hsign : altSign j = -1 := by
                unfold altSign
                rw [if_neg (by omega : ¬ (j % 2 = 0))]
              simp only [hje, if_true, hsign] at hform
              rcases hmem with h | h <;> omega
            · have hsign : altSign j = 1 := by
                unfold altSign
                rw [if_pos (by omega : j % 2 = 0)]
              simp only [hje, if_false, hsign, mul_one] at hform
              rcases hmem with h | h <;> omega
        intro i
        by_cases hi : i < n - b
        · rw [if_pos hi]
          exact indB_eq_one_of_prefA_eq_zero hA0 i hi
        · rw [if_neg hi]
          exact hxout i (by omega)
  apply edgeSet_eq_of_ind_eq (tour_subset_edgeFinset h₁) (tour_subset_edgeFinset h₂)
  intro i
  have hxeq : ∀ k, indB E₁ b k = indB E₂ b k := by
    intro k
    rw [key h₁ k, key h₂ k]
  have hs1 : ∀ v < n, (if 1 ≤ v then indA E₁ 1 (v - 1) else 0) + indA E₁ 1 v +
      indB E₁ b v + (if b ≤ v then indB E₁ b (v - b) else 0) = 2 :=
    row1_sweep_eq (degEqTwo_of_tour h₁) (tour_subset_edgeFinset h₁)
  have hs2 : ∀ v < n, (if 1 ≤ v then indA E₂ 1 (v - 1) else 0) + indA E₂ 1 v +
      indB E₂ b v + (if b ≤ v then indB E₂ b (v - b) else 0) = 2 :=
    row1_sweep_eq (degEqTwo_of_tour h₂) (tour_subset_edgeFinset h₂)
  exact ⟨indA_eq_of_indB_eq hs1 hs2 hxeq i, hxeq i⟩


/-! ## Explicit-list builder () and the threshold vertex orders -/

/-- Adjacency in `piGraph 1 b m` between two values `u v < m` whose difference
is `1` or `b` (either direction). -/
theorem piGraph_adj_of_diff {m b : ℕ} (hb : 1 ≤ b) {u v : Fin m}
    (h : u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ u.val + b = v.val ∨ v.val + b = u.val) :
    (piGraph 1 b m).Adj u v := by
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  rw [piGraph_adj]
  refine ⟨?_, h⟩
  intro hne
  have hval : u.val = v.val := congrArg Fin.val hne
  rcases h with h | h | h | h <;> omega

/-- The canonical vertex list for a value order `f`. -/
def valList {m : ℕ} (f : Fin m → ℕ) (hval : ∀ i, f i < m) : List (Fin m) :=
  List.ofFn (fun i => (⟨f i, hval i⟩ : Fin m))

theorem valList_length {m : ℕ} (f : Fin m → ℕ) (hval : ∀ i, f i < m) :
    (valList f hval).length = m := List.length_ofFn

theorem valList_getElem {m : ℕ} (f : Fin m → ℕ) (hval : ∀ i, f i < m)
    (i : ℕ) (hi : i < (valList f hval).length) :
    (valList f hval)[i] = (⟨f ⟨i, by rw [valList_length] at hi; exact hi⟩,
      hval ⟨i, by rw [valList_length] at hi; exact hi⟩⟩ : Fin m) := by
  simp only [valList, List.getElem_ofFn]

theorem valList_ne_nil {m : ℕ} (hm : 0 < m) (f : Fin m → ℕ) (hval : ∀ i, f i < m) :
    valList f hval ≠ [] := by
  intro hnil
  have hlen := valList_length f hval
  rw [hnil] at hlen
  simp at hlen
  omega

theorem valList_head {m : ℕ} (hm : 0 < m) (f : Fin m → ℕ) (hval : ∀ i, f i < m) :
    (valList f hval).head (valList_ne_nil hm f hval) =
      (⟨f ⟨0, by omega⟩, hval ⟨0, by omega⟩⟩ : Fin m) := by
  have h1 := (List.head_eq_getElem_zero (l := valList f hval) (valList_ne_nil hm f hval)).symm
  rw [valList_getElem] at h1
  exact h1.symm

theorem valList_getLast {m : ℕ} (hm : 0 < m) (f : Fin m → ℕ) (hval : ∀ i, f i < m) :
    (valList f hval).getLast (valList_ne_nil hm f hval) =
      (⟨f ⟨m - 1, by omega⟩, hval ⟨m - 1, by omega⟩⟩ : Fin m) := by
  have h2 := (List.getLast_eq_getElem (l := valList f hval) (valList_ne_nil hm f hval)).symm
  have hlen := valList_length f hval
  have hidx : (valList f hval).length - 1 = m - 1 := by rw [hlen]
  have hle : (valList f hval).length - 1 < (valList f hval).length := by omega
  have hcast : (valList f hval)[(valList f hval).length - 1]'hle =
      (valList f hval)[m - 1]'(by rw [← hidx]; exact hle) := by
    simp only [hidx]
  rw [hcast] at h2
  rw [valList_getElem] at h2
  exact h2.symm

/-- Chain condition for the canonical list, from the value-step condition. -/
theorem valList_isChain {m b : ℕ} (hb : 1 ≤ b) (f : Fin m → ℕ) (hval : ∀ i, f i < m)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < m),
      f ⟨i, by omega⟩ + 1 = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + 1 = f ⟨i, by omega⟩ ∨
      f ⟨i, by omega⟩ + b = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + b = f ⟨i, by omega⟩) :
    (valList f hval).IsChain (piGraph 1 b m).Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [valList_length] at hi
  have him : i < m := by omega
  have hi1m : i + 1 < m := hi
  rw [valList_getElem, valList_getElem]
  apply piGraph_adj_of_diff hb
  exact hstep i hi1m

/-- Closing adjacency for the canonical list. -/
theorem valList_closeAdj {m b : ℕ} (hm : 3 ≤ m) (hb : 1 ≤ b) (f : Fin m → ℕ)
    (hval : ∀ i, f i < m)
    (hclose : f ⟨m - 1, by omega⟩ + 1 = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + 1 = f ⟨m - 1, by omega⟩ ∨
      f ⟨m - 1, by omega⟩ + b = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + b = f ⟨m - 1, by omega⟩) :
    (piGraph 1 b m).Adj ((valList f hval).getLast (valList_ne_nil (show 0 < m by omega) f hval))
      ((valList f hval).head (valList_ne_nil (show 0 < m by omega) f hval)) := by
  simp only [valList_getLast (show 0 < m by omega) f hval, valList_head (show 0 < m by omega) f hval]
  apply piGraph_adj_of_diff hb
  exact hclose

/-- The canonical tour edge set of a value order. -/
noncomputable def valEdges {m b : ℕ} (hm : 3 ≤ m) (hb : 1 ≤ b) (f : Fin m → ℕ)
    (hval : ∀ i, f i < m)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < m),
      f ⟨i, by omega⟩ + 1 = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + 1 = f ⟨i, by omega⟩ ∨
      f ⟨i, by omega⟩ + b = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + b = f ⟨i, by omega⟩)
    (hclose : f ⟨m - 1, by omega⟩ + 1 = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + 1 = f ⟨m - 1, by omega⟩ ∨
      f ⟨m - 1, by omega⟩ + b = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + b = f ⟨m - 1, by omega⟩) :
    Finset (Sym2 (Fin m)) :=
  cycleEdges (valList f hval) (valList_ne_nil (show 0 < m by omega) f hval)
    (valList_isChain hb f hval hstep) (valList_closeAdj hm hb f hval hclose)

/-- Explicit-tour builder for row `a = 1`: a value order `f` that hits every
value below `m` with consecutive steps of size `1` or `b` (closing included)
gives a tour with edge set `valEdges`. -/
theorem isTour_valEdges {m b : ℕ} (hm3 : 3 ≤ m) (hb : 1 ≤ b) (f : Fin m → ℕ)
    (hval : ∀ i, f i < m)
    (hsurj : ∀ v : ℕ, v < m → ∃ i : Fin m, f i = v)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < m),
      f ⟨i, by omega⟩ + 1 = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + 1 = f ⟨i, by omega⟩ ∨
      f ⟨i, by omega⟩ + b = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + b = f ⟨i, by omega⟩)
    (hclose : f ⟨m - 1, by omega⟩ + 1 = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + 1 = f ⟨m - 1, by omega⟩ ∨
      f ⟨m - 1, by omega⟩ + b = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + b = f ⟨m - 1, by omega⟩) :
    IsTour (piGraph 1 b m) (valEdges hm3 hb f hval hstep hclose) := by
  have hinj : Function.Injective (fun i : Fin m => (⟨f i, hval i⟩ : Fin m)) := by
    have hsurjF : Function.Surjective (fun i : Fin m => (⟨f i, hval i⟩ : Fin m)) := by
      intro v
      obtain ⟨i, hi⟩ := hsurj v.val v.isLt
      exact ⟨i, Fin.ext hi⟩
    exact Finite.injective_iff_surjective.mpr hsurjF
  unfold valEdges
  exact isTour_of_listCycle (valList_ne_nil (show 0 < m by omega) f hval)
    (valList_isChain hb f hval hstep) (valList_closeAdj hm3 hb f hval hclose)
    (List.nodup_ofFn.mpr hinj) (valList_length f hval) hm3

/-- Pair-infix extraction for `valList`: if `[x, y]` is an infix, then
`x = F i`, `y = F (i+1)` for some `i` with `i + 1 < m`. -/
theorem valList_pair_infix {m : ℕ} {f : Fin m → ℕ} {hval : ∀ i, f i < m}
    {x y : Fin m} (h : ([x, y] : List (Fin m)) <:+: valList f hval) :
    ∃ i : ℕ, ∃ hi : i + 1 < m,
      x = (⟨f ⟨i, by omega⟩, hval ⟨i, by omega⟩⟩ : Fin m) ∧
      y = (⟨f ⟨i + 1, hi⟩, hval ⟨i + 1, hi⟩⟩ : Fin m) := by
  obtain ⟨l₁, l₂, hl⟩ := h
  have hlen := valList_length f hval
  have h1 : m = l₁.length + 2 + l₂.length := by
    have h2 : (valList f hval).length = l₁.length + 2 + l₂.length := by
      rw [← hl]
      simp [List.length_append]
      omega
    omega
  refine ⟨l₁.length, by omega, ?_, ?_⟩
  · have hget : (valList f hval)[l₁.length]'(by rw [hlen]; omega) = x := by
      have h3 : (l₁ ++ ([x, y] ++ l₂))[l₁.length]'(by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega) = x := by
        rw [List.getElem_append_right (by omega : l₁.length ≤ l₁.length),
          List.getElem_append_left (by simp : l₁.length - l₁.length < [x, y].length)]
        simp
      have h4 : l₁ ++ ([x, y] ++ l₂) = valList f hval :=
        (List.append_assoc l₁ [x, y] l₂).symm.trans hl
      simp only [h4] at h3
      exact h3
    rw [valList_getElem] at hget
    exact hget.symm
  · have hget : (valList f hval)[l₁.length + 1]'(by rw [hlen]; omega) = y := by
      have h3 : (l₁ ++ ([x, y] ++ l₂))[l₁.length + 1]'(by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega) = y := by
        rw [List.getElem_append_right (by omega : l₁.length ≤ l₁.length + 1),
          List.getElem_append_left (by simp : l₁.length + 1 - l₁.length < [x, y].length)]
        simp
      have h4 : l₁ ++ ([x, y] ++ l₂) = valList f hval :=
        (List.append_assoc l₁ [x, y] l₂).symm.trans hl
      simp only [h4] at h3
      exact h3
    rw [valList_getElem] at hget
    exact hget.symm

/-- Non-membership for the valOrder tour: a value pair that is never
consecutive (either direction) and is not the closing pair is absent. -/
theorem notMem_valEdges {m b : ℕ} (hm3 : 3 ≤ m) (hb : 1 ≤ b) (f : Fin m → ℕ)
    (hval : ∀ i, f i < m)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < m),
      f ⟨i, by omega⟩ + 1 = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + 1 = f ⟨i, by omega⟩ ∨
      f ⟨i, by omega⟩ + b = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + b = f ⟨i, by omega⟩)
    (hclose : f ⟨m - 1, by omega⟩ + 1 = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + 1 = f ⟨m - 1, by omega⟩ ∨
      f ⟨m - 1, by omega⟩ + b = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + b = f ⟨m - 1, by omega⟩)
    {u v : Fin m}
    (h1 : ∀ i (hi : i + 1 < m), ¬ (f ⟨i, by omega⟩ = u.val ∧ f ⟨i + 1, hi⟩ = v.val))
    (h2 : ∀ i (hi : i + 1 < m), ¬ (f ⟨i, by omega⟩ = v.val ∧ f ⟨i + 1, hi⟩ = u.val))
    (h3 : ¬ (f ⟨m - 1, by omega⟩ = u.val ∧ f ⟨0, by omega⟩ = v.val))
    (h4 : ¬ (f ⟨m - 1, by omega⟩ = v.val ∧ f ⟨0, by omega⟩ = u.val)) :
    s(u, v) ∉ valEdges hm3 hb f hval hstep hclose := by
  unfold valEdges
  apply notMem_cycleEdges
  · intro hinf
    obtain ⟨i, hi, hx, hy⟩ := valList_pair_infix hinf
    apply h1 i hi
    constructor
    · have hv : u.val = f ⟨i, by omega⟩ := by rw [hx]
      exact hv.symm
    · have hv : v.val = f ⟨i + 1, hi⟩ := by rw [hy]
      exact hv.symm
  · intro hinf
    obtain ⟨i, hi, hx, hy⟩ := valList_pair_infix hinf
    apply h2 i hi
    constructor
    · have hv : v.val = f ⟨i, by omega⟩ := by rw [hx]
      exact hv.symm
    · have hv : u.val = f ⟨i + 1, hi⟩ := by rw [hy]
      exact hv.symm
  · rintro ⟨hgl, hgh⟩
    apply h3
    constructor
    · simp only [valList_getLast (show 0 < m by omega) f hval] at hgl
      exact (congrArg Fin.val hgl).symm
    · simp only [valList_head (show 0 < m by omega) f hval] at hgh
      exact (congrArg Fin.val hgh).symm
  · rintro ⟨hgl, hgh⟩
    apply h4
    constructor
    · simp only [valList_getLast (show 0 < m by omega) f hval] at hgl
      exact (congrArg Fin.val hgl).symm
    · simp only [valList_head (show 0 < m by omega) f hval] at hgh
      exact (congrArg Fin.val hgh).symm

/-- Membership for the valOrder tour: a consecutive pair of the order is an
edge. -/
theorem mem_valEdges_step {m b : ℕ} (hm3 : 3 ≤ m) (hb : 1 ≤ b) (f : Fin m → ℕ)
    (hval : ∀ i, f i < m)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < m),
      f ⟨i, by omega⟩ + 1 = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + 1 = f ⟨i, by omega⟩ ∨
      f ⟨i, by omega⟩ + b = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + b = f ⟨i, by omega⟩)
    (hclose : f ⟨m - 1, by omega⟩ + 1 = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + 1 = f ⟨m - 1, by omega⟩ ∨
      f ⟨m - 1, by omega⟩ + b = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + b = f ⟨m - 1, by omega⟩)
    (i : ℕ) (hi : i + 1 < m) :
    s((⟨f ⟨i, by omega⟩, hval ⟨i, by omega⟩⟩ : Fin m),
      (⟨f ⟨i + 1, hi⟩, hval ⟨i + 1, hi⟩⟩ : Fin m)) ∈ valEdges hm3 hb f hval hstep hclose := by
  unfold valEdges
  apply mem_cycleEdges_of_chain
  left
  have hsplit : valList f hval =
      (valList f hval).take i ++
        [(⟨f ⟨i, by omega⟩, hval ⟨i, by omega⟩⟩ : Fin m),
         (⟨f ⟨i + 1, hi⟩, hval ⟨i + 1, hi⟩⟩ : Fin m)] ++
        (valList f hval).drop (i + 2) := by
    conv_lhs => rw [← List.take_append_drop i (valList f hval), ← List.take_append_drop 2 ((valList f hval).drop i)]
    have htake2 : ((valList f hval).drop i).take 2 =
        [(⟨f ⟨i, by omega⟩, hval ⟨i, by omega⟩⟩ : Fin m),
         (⟨f ⟨i + 1, hi⟩, hval ⟨i + 1, hi⟩⟩ : Fin m)] := by
      apply List.ext_getElem
      · simp [valList_length]
        omega
      · intro j hj1 hj2
        have hj : j < 2 := by
          have h2len : ([(⟨f ⟨i, by omega⟩, hval ⟨i, by omega⟩⟩ : Fin m),
            (⟨f ⟨i + 1, hi⟩, hval ⟨i + 1, hi⟩⟩ : Fin m)] : List (Fin m)).length = 2 := rfl
          omega
        interval_cases j
        · simp [List.getElem_take, List.getElem_drop, valList_getElem]
        · simp [List.getElem_take, List.getElem_drop, valList_getElem]
    rw [htake2, List.append_assoc, List.drop_drop]
  refine ⟨List.take i (valList f hval), List.drop (i + 2) (valList f hval), ?_⟩
  exact hsplit.symm

/-- Membership for the valOrder tour: the closing pair is an edge. -/
theorem mem_valEdges_close {m b : ℕ} (hm3 : 3 ≤ m) (hb : 1 ≤ b) (f : Fin m → ℕ)
    (hval : ∀ i, f i < m)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < m),
      f ⟨i, by omega⟩ + 1 = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + 1 = f ⟨i, by omega⟩ ∨
      f ⟨i, by omega⟩ + b = f ⟨i + 1, hi⟩ ∨ f ⟨i + 1, hi⟩ + b = f ⟨i, by omega⟩)
    (hclose : f ⟨m - 1, by omega⟩ + 1 = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + 1 = f ⟨m - 1, by omega⟩ ∨
      f ⟨m - 1, by omega⟩ + b = f ⟨0, by omega⟩ ∨ f ⟨0, by omega⟩ + b = f ⟨m - 1, by omega⟩) :
    s((⟨f ⟨m - 1, by omega⟩, hval ⟨m - 1, by omega⟩⟩ : Fin m),
      (⟨f ⟨0, by omega⟩, hval ⟨0, by omega⟩⟩ : Fin m)) ∈ valEdges hm3 hb f hval hstep hclose := by
  unfold valEdges
  apply mem_cycleEdges_of_chain
  right
  constructor
  · simp only [valList_getLast (show 0 < m by omega) f hval]
  · simp only [valList_head (show 0 < m by omega) f hval]

/-- All-long order at `n = 2b` (odd `b`): pairs `(s, s+1)` for even `s < b` and
`(s+b, s+b+1)` for odd `s < b`, by pair index `s = i / 2`. -/
def oddAllLong (b : ℕ) (i : Fin (2 * b)) : ℕ :=
  i.val / 2 + i.val % 2 + (if (i.val / 2) % 2 = 1 then b else 0)

/-- Perimeter order at `n = 2b`: `0, …, b-1, 2b-1, …, b`. -/
def oddPerim (b : ℕ) (i : Fin (2 * b)) : ℕ :=
  if i.val < b then i.val else 3 * b - 1 - i.val

theorem oddAllLong_val {b : ℕ} (hb : 3 ≤ b) (hbodd : Odd b) :
    ∀ (iF : Fin (2 * b)), oddAllLong b iF < 2 * b := by
  intro iF
  have hbpar : b % 2 = 1 := by
    obtain ⟨k, hk⟩ := hbodd
    omega
  have hi : iF.val < 2 * b := iF.isLt
  unfold oddAllLong
  split_ifs <;> omega

theorem oddAllLong_surj {b : ℕ} (hb : 3 ≤ b) (hbodd : Odd b) :
    ∀ v : ℕ, v < 2 * b → ∃ i : Fin (2 * b), oddAllLong b i = v := by
  intro v hv
  have hbpar : b % 2 = 1 := by
    obtain ⟨k, hk⟩ := hbodd
    omega
  by_cases hvb : v < b
  · by_cases hvp : v % 2 = 0
    · refine ⟨⟨2 * v, by omega⟩, ?_⟩
      show oddAllLong b ⟨2 * v, by omega⟩ = v
      unfold oddAllLong
      simp only [Fin.val]
      split_ifs <;> omega
    · refine ⟨⟨2 * v - 1, by omega⟩, ?_⟩
      show oddAllLong b ⟨2 * v - 1, by omega⟩ = v
      unfold oddAllLong
      simp only [Fin.val]
      split_ifs <;> omega
  · by_cases hvpar : v % 2 = 0
    · -- v even, v ≥ b: u = v - b odd, index 2u
      refine ⟨⟨2 * (v - b), by omega⟩, ?_⟩
      show oddAllLong b ⟨2 * (v - b), by omega⟩ = v
      unfold oddAllLong
      simp only [Fin.val]
      split_ifs <;> omega
    · by_cases hveq : v = b
      · refine ⟨⟨2 * b - 1, by omega⟩, ?_⟩
        show oddAllLong b ⟨2 * b - 1, by omega⟩ = v
        rw [hveq]
        unfold oddAllLong
        simp only [Fin.val]
        split_ifs <;> omega
      · refine ⟨⟨2 * (v - b) - 1, by omega⟩, ?_⟩
        show oddAllLong b ⟨2 * (v - b) - 1, by omega⟩ = v
        unfold oddAllLong
        simp only [Fin.val]
        split_ifs <;> omega

theorem oddAllLong_step {b : ℕ} (hb : 3 ≤ b) (hbodd : Odd b) :
    ∀ (i : ℕ) (hi : i + 1 < 2 * b),
      oddAllLong b ⟨i, by omega⟩ + 1 = oddAllLong b ⟨i + 1, hi⟩ ∨
      oddAllLong b ⟨i + 1, hi⟩ + 1 = oddAllLong b ⟨i, by omega⟩ ∨
      oddAllLong b ⟨i, by omega⟩ + b = oddAllLong b ⟨i + 1, hi⟩ ∨
      oddAllLong b ⟨i + 1, hi⟩ + b = oddAllLong b ⟨i, by omega⟩ := by
  intro i hi
  have hbpar : b % 2 = 1 := by
    obtain ⟨k, hk⟩ := hbodd
    omega
  unfold oddAllLong
  simp only [Fin.val]
  split_ifs <;> omega

theorem oddAllLong_close {b : ℕ} (hb : 3 ≤ b) (hbodd : Odd b) :
    oddAllLong b ⟨2 * b - 1, by omega⟩ + 1 = oddAllLong b ⟨0, by omega⟩ ∨
    oddAllLong b ⟨0, by omega⟩ + 1 = oddAllLong b ⟨2 * b - 1, by omega⟩ ∨
    oddAllLong b ⟨2 * b - 1, by omega⟩ + b = oddAllLong b ⟨0, by omega⟩ ∨
    oddAllLong b ⟨0, by omega⟩ + b = oddAllLong b ⟨2 * b - 1, by omega⟩ := by
  have hbpar : b % 2 = 1 := by
    obtain ⟨k, hk⟩ := hbodd
    omega
  have hdiv : (2 * b - 1) / 2 = b - 1 := by omega
  have hmod : (2 * b - 1) % 2 = 1 := by omega
  unfold oddAllLong
  simp only [Fin.val]
  rw [if_neg (by omega : ¬ ((0 / 2) % 2 = 1))]
  split_ifs <;> omega

theorem oddPerim_val {b : ℕ} (hb : 3 ≤ b) :
    ∀ i : Fin (2 * b), oddPerim b i < 2 * b := by
  intro i
  have hi : i.val < 2 * b := i.isLt
  unfold oddPerim
  split_ifs <;> omega

theorem oddPerim_surj {b : ℕ} (hb : 3 ≤ b) :
    ∀ v : ℕ, v < 2 * b → ∃ i : Fin (2 * b), oddPerim b i = v := by
  intro v hv
  by_cases hvb : v < b
  · refine ⟨⟨v, hv⟩, ?_⟩
    show oddPerim b ⟨v, hv⟩ = v
    unfold oddPerim
    simp only [Fin.val]
    split_ifs <;> omega
  · refine ⟨⟨3 * b - 1 - v, by omega⟩, ?_⟩
    show oddPerim b ⟨3 * b - 1 - v, by omega⟩ = v
    unfold oddPerim
    simp only [Fin.val]
    split_ifs <;> omega

theorem oddPerim_step {b : ℕ} (hb : 3 ≤ b) :
    ∀ (i : ℕ) (hi : i + 1 < 2 * b),
      oddPerim b ⟨i, by omega⟩ + 1 = oddPerim b ⟨i + 1, hi⟩ ∨
      oddPerim b ⟨i + 1, hi⟩ + 1 = oddPerim b ⟨i, by omega⟩ ∨
      oddPerim b ⟨i, by omega⟩ + b = oddPerim b ⟨i + 1, hi⟩ ∨
      oddPerim b ⟨i + 1, hi⟩ + b = oddPerim b ⟨i, by omega⟩ := by
  intro i hi
  unfold oddPerim
  simp only [Fin.val]
  split_ifs <;> omega

theorem oddPerim_close {b : ℕ} (hb : 3 ≤ b) :
    oddPerim b ⟨2 * b - 1, by omega⟩ + 1 = oddPerim b ⟨0, by omega⟩ ∨
    oddPerim b ⟨0, by omega⟩ + 1 = oddPerim b ⟨2 * b - 1, by omega⟩ ∨
    oddPerim b ⟨2 * b - 1, by omega⟩ + b = oddPerim b ⟨0, by omega⟩ ∨
    oddPerim b ⟨0, by omega⟩ + b = oddPerim b ⟨2 * b - 1, by omega⟩ := by
  unfold oddPerim
  simp only [Fin.val]
  split_ifs <;> omega

/-- Existence for odd `b`: all-long tour and perimeter tour at `n = 2b`,
separated by the long edge `(1, 1+b)`. -/
theorem odd_two_at_proof {b : ℕ} (hb : 3 ≤ b) (hbodd : Odd b) :
    ∃ E₁ E₂ : Finset (Sym2 (Fin (2 * b))),
      IsTour (piGraph 1 b (2 * b)) E₁ ∧ IsTour (piGraph 1 b (2 * b)) E₂ ∧
      s(⟨1, by omega⟩, ⟨1 + b, by omega⟩) ∈ E₁ ∧
      s(⟨1, by omega⟩, ⟨1 + b, by omega⟩) ∉ E₂ := by
  have hb1 : 1 ≤ b := by omega
  have hm3 : 3 ≤ 2 * b := by omega
  have hvA := oddAllLong_val hb hbodd
  have hsA := oddAllLong_surj hb hbodd
  have hstA := oddAllLong_step hb hbodd
  have hclA := oddAllLong_close hb hbodd
  have hvP := oddPerim_val hb
  have hsP := oddPerim_surj hb
  have hstP := oddPerim_step hb
  have hclP := oddPerim_close hb
  refine ⟨valEdges hm3 hb1 (oddAllLong b) hvA hstA hclA,
    valEdges hm3 hb1 (oddPerim b) hvP hstP hclP,
    isTour_valEdges hm3 hb1 (oddAllLong b) hvA hsA hstA hclA,
    isTour_valEdges hm3 hb1 (oddPerim b) hvP hsP hstP hclP, ?_, ?_⟩
  · -- (1, 1+b) is the step at position 1 of the all-long order
    have hmem := mem_valEdges_step hm3 hb1 (oddAllLong b) hvA hstA hclA 1 (by omega)
    have hf1 : oddAllLong b ⟨1, by omega⟩ = 1 := by
      unfold oddAllLong
      simp
    have hf2 : oddAllLong b ⟨2, by omega⟩ = 1 + b := by
      unfold oddAllLong
      simp
    have e1 : (⟨oddAllLong b ⟨1, by omega⟩, hvA ⟨1, by omega⟩⟩ : Fin (2 * b)) =
        (⟨1, by omega⟩ : Fin (2 * b)) := Fin.ext hf1
    have e2 : (⟨oddAllLong b ⟨1 + 1, by omega⟩, hvA ⟨1 + 1, by omega⟩⟩ : Fin (2 * b)) =
        (⟨1 + b, by omega⟩ : Fin (2 * b)) := Fin.ext hf2
    rw [e1, e2] at hmem
    exact hmem
  · -- not consecutive in the perimeter order
    apply notMem_valEdges hm3 hb1 (oddPerim b) hvP hstP hclP
    · intro i hi hcon
      obtain ⟨h1, h2⟩ := hcon
      unfold oddPerim at h1 h2
      simp only [Fin.val] at h1 h2
      split_ifs at h1 h2 <;> omega
    · intro i hi hcon
      obtain ⟨h1, h2⟩ := hcon
      unfold oddPerim at h1 h2
      simp only [Fin.val] at h1 h2
      split_ifs at h1 h2 <;> omega
    · intro hcon
      obtain ⟨h1, h2⟩ := hcon
      unfold oddPerim at h1 h2
      simp only [Fin.val] at h1 h2
      split_ifs at h1 h2 <;> omega
    · intro hcon
      obtain ⟨h1, h2⟩ := hcon
      unfold oddPerim at h1 h2
      simp only [Fin.val] at h1 h2
      split_ifs at h1 h2 <;> omega

/-! ## Even `b`: tours `P` and `Q` at `n = 2b+2` -/


/-- Tour `P` order at `n = 2b+2`:
`0, …, b-1, 2b-1, …, b+1, 2b+1, 2b, b`. -/
def tourP (b : ℕ) (i : Fin (2 * b + 2)) : ℕ :=
  if i.val < b then i.val
  else if i.val < 2 * b - 1 then 3 * b - 1 - i.val
  else if i.val = 2 * b - 1 then 2 * b + 1
  else if i.val = 2 * b then 2 * b
  else b

/-- Tour `Q` order at `n = 2b+2`:
`0, …, b-2, 2b-2, …, b+1, 2b+1, 2b, 2b-1, b-1, b`. -/
def tourQ (b : ℕ) (i : Fin (2 * b + 2)) : ℕ :=
  if i.val < b - 1 then i.val
  else if i.val < 2 * b - 3 then 3 * b - 3 - i.val
  else if i.val = 2 * b - 3 then 2 * b + 1
  else if i.val = 2 * b - 2 then 2 * b
  else if i.val = 2 * b - 1 then 2 * b - 1
  else if i.val = 2 * b then b - 1
  else b

theorem tourP_val {b : ℕ} (hb : 4 ≤ b) :
    ∀ (iF : Fin (2 * b + 2)), tourP b iF < 2 * b + 2 := by
  intro iF
  have hi : iF.val < 2 * b + 2 := iF.isLt
  unfold tourP
  split_ifs <;> omega

theorem tourP_surj {b : ℕ} (hb : 4 ≤ b) :
    ∀ v : ℕ, v < 2 * b + 2 → ∃ i : Fin (2 * b + 2), tourP b i = v := by
  intro v hv
  by_cases hvb : v < b
  · refine ⟨⟨v, hv⟩, ?_⟩
    show tourP b ⟨v, hv⟩ = v
    unfold tourP
    simp only [Fin.val]
    split_ifs <;> omega
  · by_cases hveq : v = b
    · refine ⟨⟨2 * b + 1, by omega⟩, ?_⟩
      show tourP b ⟨2 * b + 1, by omega⟩ = v
      rw [hveq]
      unfold tourP
      simp only [Fin.val]
      split_ifs <;> omega
    · by_cases hv2 : v = 2 * b
      · refine ⟨⟨2 * b, by omega⟩, ?_⟩
        show tourP b ⟨2 * b, by omega⟩ = v
        rw [hv2]
        unfold tourP
        simp only [Fin.val]
        split_ifs <;> omega
      · by_cases hv3 : v = 2 * b + 1
        · refine ⟨⟨2 * b - 1, by omega⟩, ?_⟩
          show tourP b ⟨2 * b - 1, by omega⟩ = v
          rw [hv3]
          unfold tourP
          simp only [Fin.val]
          split_ifs <;> omega
        · refine ⟨⟨3 * b - 1 - v, by omega⟩, ?_⟩
          show tourP b ⟨3 * b - 1 - v, by omega⟩ = v
          unfold tourP
          simp only [Fin.val]
          split_ifs <;> omega

theorem tourP_step {b : ℕ} (hb : 4 ≤ b) :
    ∀ (i : ℕ) (hi : i + 1 < 2 * b + 2),
      tourP b ⟨i, by omega⟩ + 1 = tourP b ⟨i + 1, hi⟩ ∨
      tourP b ⟨i + 1, hi⟩ + 1 = tourP b ⟨i, by omega⟩ ∨
      tourP b ⟨i, by omega⟩ + b = tourP b ⟨i + 1, hi⟩ ∨
      tourP b ⟨i + 1, hi⟩ + b = tourP b ⟨i, by omega⟩ := by
  intro i hi
  unfold tourP
  simp only [Fin.val]
  split_ifs <;> omega

theorem tourP_close {b : ℕ} (hb : 4 ≤ b) :
    tourP b ⟨2 * b + 1, by omega⟩ + 1 = tourP b ⟨0, by omega⟩ ∨
    tourP b ⟨0, by omega⟩ + 1 = tourP b ⟨2 * b + 1, by omega⟩ ∨
    tourP b ⟨2 * b + 1, by omega⟩ + b = tourP b ⟨0, by omega⟩ ∨
    tourP b ⟨0, by omega⟩ + b = tourP b ⟨2 * b + 1, by omega⟩ := by
  unfold tourP
  simp only [Fin.val]
  split_ifs <;> omega

theorem tourQ_val {b : ℕ} (hb : 4 ≤ b) :
    ∀ (iF : Fin (2 * b + 2)), tourQ b iF < 2 * b + 2 := by
  intro iF
  have hi : iF.val < 2 * b + 2 := iF.isLt
  unfold tourQ
  split_ifs <;> omega

theorem tourQ_surj {b : ℕ} (hb : 4 ≤ b) :
    ∀ v : ℕ, v < 2 * b + 2 → ∃ i : Fin (2 * b + 2), tourQ b i = v := by
  intro v hv
  by_cases hvb : v < b - 1
  · refine ⟨⟨v, hv⟩, ?_⟩
    show tourQ b ⟨v, hv⟩ = v
    unfold tourQ
    simp only [Fin.val]
    split_ifs <;> omega
  · by_cases hveq : v = b
    · refine ⟨⟨2 * b + 1, by omega⟩, ?_⟩
      show tourQ b ⟨2 * b + 1, by omega⟩ = v
      rw [hveq]
      unfold tourQ
      simp only [Fin.val]
      split_ifs <;> omega
    · by_cases hv2 : v = b - 1
      · refine ⟨⟨2 * b, by omega⟩, ?_⟩
        show tourQ b ⟨2 * b, by omega⟩ = v
        rw [hv2]
        unfold tourQ
        simp only [Fin.val]
        split_ifs <;> omega
      · by_cases hv3 : v = 2 * b
        · refine ⟨⟨2 * b - 2, by omega⟩, ?_⟩
          show tourQ b ⟨2 * b - 2, by omega⟩ = v
          rw [hv3]
          unfold tourQ
          simp only [Fin.val]
          split_ifs <;> omega
        · by_cases hv4 : v = 2 * b + 1
          · refine ⟨⟨2 * b - 3, by omega⟩, ?_⟩
            show tourQ b ⟨2 * b - 3, by omega⟩ = v
            rw [hv4]
            unfold tourQ
            simp only [Fin.val]
            split_ifs <;> omega
          · by_cases hv5 : v = 2 * b - 1
            · refine ⟨⟨2 * b - 1, by omega⟩, ?_⟩
              show tourQ b ⟨2 * b - 1, by omega⟩ = v
              simp only [hv5]
              unfold tourQ
              simp only [Fin.val]
              split_ifs <;> omega
            · refine ⟨⟨3 * b - 3 - v, by omega⟩, ?_⟩
              show tourQ b ⟨3 * b - 3 - v, by omega⟩ = v
              unfold tourQ
              simp only [Fin.val]
              split_ifs <;> omega

theorem tourQ_step {b : ℕ} (hb : 4 ≤ b) :
    ∀ (i : ℕ) (hi : i + 1 < 2 * b + 2),
      tourQ b ⟨i, by omega⟩ + 1 = tourQ b ⟨i + 1, hi⟩ ∨
      tourQ b ⟨i + 1, hi⟩ + 1 = tourQ b ⟨i, by omega⟩ ∨
      tourQ b ⟨i, by omega⟩ + b = tourQ b ⟨i + 1, hi⟩ ∨
      tourQ b ⟨i + 1, hi⟩ + b = tourQ b ⟨i, by omega⟩ := by
  intro i hi
  unfold tourQ
  simp only [Fin.val]
  split_ifs <;> omega

theorem tourQ_close {b : ℕ} (hb : 4 ≤ b) :
    tourQ b ⟨2 * b + 1, by omega⟩ + 1 = tourQ b ⟨0, by omega⟩ ∨
    tourQ b ⟨0, by omega⟩ + 1 = tourQ b ⟨2 * b + 1, by omega⟩ ∨
    tourQ b ⟨2 * b + 1, by omega⟩ + b = tourQ b ⟨0, by omega⟩ ∨
    tourQ b ⟨0, by omega⟩ + b = tourQ b ⟨2 * b + 1, by omega⟩ := by
  unfold tourQ
  simp only [Fin.val]
  split_ifs <;> omega

/-- Existence for even `b`: tours `P` and `Q` at `n = 2b+2`, separated
by the long edge `(b, 2b)`. -/
theorem even_two_at_proof {b : ℕ} (hb : 4 ≤ b) (hbeven : Even b) :
    ∃ E₁ E₂ : Finset (Sym2 (Fin (2 * b + 2))),
      IsTour (piGraph 1 b (2 * b + 2)) E₁ ∧ IsTour (piGraph 1 b (2 * b + 2)) E₂ ∧
      s(⟨b, by omega⟩, ⟨2 * b, by omega⟩) ∈ E₁ ∧
      s(⟨b, by omega⟩, ⟨2 * b, by omega⟩) ∉ E₂ := by
  have hb1 : 1 ≤ b := by omega
  have hm3 : 3 ≤ 2 * b + 2 := by omega
  have hvP := tourP_val hb
  have hsP := tourP_surj hb
  have hstP := tourP_step hb
  have hclP := tourP_close hb
  have hvQ := tourQ_val hb
  have hsQ := tourQ_surj hb
  have hstQ := tourQ_step hb
  have hclQ := tourQ_close hb
  refine ⟨valEdges hm3 hb1 (tourP b) hvP hstP hclP,
    valEdges hm3 hb1 (tourQ b) hvQ hstQ hclQ,
    isTour_valEdges hm3 hb1 (tourP b) hvP hsP hstP hclP,
    isTour_valEdges hm3 hb1 (tourQ b) hvQ hsQ hstQ hclQ, ?_, ?_⟩
  · -- (b, 2b) is the step at position 2b of the P order: tourP(2b)=2b, tourP(2b+1)=b.
    have hmem := mem_valEdges_step hm3 hb1 (tourP b) hvP hstP hclP (2 * b) (by omega)
    have hf1 : tourP b ⟨2 * b, by omega⟩ = 2 * b := by
      unfold tourP
      simp only [Fin.val]
      split_ifs <;> omega
    have hf2 : tourP b ⟨2 * b + 1, by omega⟩ = b := by
      unfold tourP
      simp only [Fin.val]
      split_ifs <;> omega
    have e1 : (⟨tourP b ⟨2 * b, by omega⟩, hvP ⟨2 * b, by omega⟩⟩ : Fin (2 * b + 2)) =
        (⟨2 * b, by omega⟩ : Fin (2 * b + 2)) := Fin.ext hf1
    have e2 : (⟨tourP b ⟨2 * b + 1, by omega⟩, hvP ⟨2 * b + 1, by omega⟩⟩ : Fin (2 * b + 2)) =
        (⟨b, by omega⟩ : Fin (2 * b + 2)) := Fin.ext hf2
    rw [e1, e2] at hmem
    rw [Sym2.eq_swap]
    exact hmem
  · -- (b, 2b) is never consecutive in the Q order.
    have hQval : ∀ (i : Fin (2 * b + 2)), tourQ b i < 2 * b + 2 := hvQ
    have hconsec : ∀ (i : ℕ) (hi : i + 1 < 2 * b + 2),
        ¬ (tourQ b ⟨i, by omega⟩ = b ∧ tourQ b ⟨i + 1, hi⟩ = 2 * b) ∧
        ¬ (tourQ b ⟨i, by omega⟩ = 2 * b ∧ tourQ b ⟨i + 1, hi⟩ = b) := by
      intro i hi
      unfold tourQ
      simp only [Fin.val]
      split_ifs <;> omega
    have hcloseQ : ¬ (tourQ b ⟨2 * b + 1, by omega⟩ = b ∧ tourQ b ⟨0, by omega⟩ = 2 * b) ∧
        ¬ (tourQ b ⟨2 * b + 1, by omega⟩ = 2 * b ∧ tourQ b ⟨0, by omega⟩ = b) := by
      unfold tourQ
      simp only [Fin.val]
      split_ifs <;> omega
    apply notMem_valEdges hm3 hb1 (tourQ b) hvQ hstQ hclQ
    · intro i hi hcon
      exact (hconsec i hi).1 hcon
    · intro i hi hcon
      exact (hconsec i hi).2 hcon
    · intro hcon
      exact hcloseQ.1 hcon
    · intro hcon
      exact hcloseQ.2 hcon

/-- At `n = 2b` (odd `b`) the two tours are all-long (`x ≡ 1`) and perimeter
(`x 0 = x (b-1) = 1`, others `0`), separated by the long edge `(1, 1+b)`.
Existence is via `Leaper_ListCycle`; uniqueness of the factor shapes is the
`c = A_{b-1} ∈ {-1, 0}` analysis with the `S_j` cut sets. -/
theorem row1_odd_two_at {b : ℕ} (hb : 3 ≤ b) (hbodd : Odd b) :
    ∃ E₁ E₂ : Finset (Sym2 (Fin (2 * b))),
      IsTour (piGraph 1 b (2 * b)) E₁ ∧ IsTour (piGraph 1 b (2 * b)) E₂ ∧
      s(⟨1, by omega⟩, ⟨1 + b, by omega⟩) ∈ E₁ ∧
      s(⟨1, by omega⟩, ⟨1 + b, by omega⟩) ∉ E₂ :=
  odd_two_at_proof hb hbodd

/-- Odd `b ≥ 3`: `muVar 1 b = 2b`. Assembly of the two lemmas above via the
`Leaper_Bridge` muVar interfaces; this is the statement that `Leaper_Main`
re-exports character-for-character. -/
theorem muVar_one_odd_aux (b : ℕ) (hb : 3 ≤ b) (hodd : Odd b) :
    muVar 1 b = ((2 * b : ℕ) : WithTop ℕ) := by
  obtain ⟨E₁, E₂, hE₁, hE₂, hmem, hnotmem⟩ := row1_odd_two_at hb hodd
  apply le_antisymm
  · exact muVar_le_of_two_tours hE₁ hE₂ (tour_ne_of_mem_notMem hmem hnotmem)
  · apply le_muVar_of_unique_below
    intro m hm F₁ F₂ hF₁ hF₂
    exact row1_odd_unique_below hb hodd hm hF₁ hF₂

/-! ## Even `b ≥ 4`: `muVar 1 b = 2b + 2` -/

/-- For even `b` and `n < 2b` at most one tour (none for even `n`,
the all-long tour for odd `n` in `(b, 2b)`). -/
theorem row1_even_unique_below_2b {b n : ℕ} (hb : 4 ≤ b) (hbeven : Even b) (hn : n < 2 * b)
    {E₁ E₂ : Finset (Sym2 (Fin n))}
    (h₁ : IsTour (piGraph 1 b n) E₁) (h₂ : IsTour (piGraph 1 b n) E₂) :
    E₁ = E₂ := by
  have key : ∀ {E : Finset (Sym2 (Fin n))}, IsTour (piGraph 1 b n) E →
      (∀ i, indB E b i = (if i < n - b then 1 else 0)) := by
    intro E hE
    have hdeg : ∀ v : Fin n, degIn E v = 2 := degEqTwo_of_tour hE
    have hsub : E ⊆ (piGraph 1 b n).edgeFinset := tour_subset_edgeFinset hE
    have hn0 : 0 < n := by
      obtain ⟨v, p, hp, -⟩ := hE
      have hlen := hp.length_eq
      rw [Fintype.card_fin] at hlen
      have h3 := hp.isCycle.isCircuit.three_le_length
      omega
    have hsweep : ∀ v < n, (if 1 ≤ v then indA E 1 (v - 1) else 0) + indA E 1 v +
        indB E b v + (if b ≤ v then indB E b (v - b) else 0) = 2 :=
      row1_sweep_eq hdeg hsub
    by_cases hnb : n ≤ b
    · exfalso
      have h0 := hsweep 0 hn0
      rw [if_neg (by omega : ¬ (1 ≤ 0)), if_neg (by omega : ¬ b ≤ 0)] at h0
      simp only [zero_add, add_zero] at h0
      have hx0 : indB E b 0 = 0 := by unfold indB; rw [dif_neg (by omega : ¬ (0 + b < n))]
      have hy0 := indA_le_one (E := E) 1 0
      omega
    · have hb1 : b ≤ n := by omega
      have hn2 : n ≤ 2 * b := by omega
      have hxout : ∀ i, n - b ≤ i → indB E b i = 0 :=
        fun i hi => indB_eq_zero_of_ge hb1 hi
      have hq1 : 1 ≤ n - b := by omega
      have hyq : indA E 1 (n - b - 1) = 1 := by
        have hv := hsweep (n - b) (by omega)
        simp only [show (1 ≤ n - b) by omega, if_true,
          show ¬ b ≤ n - b by omega, if_false, add_zero] at hv
        have hxq : indB E b (n - b) = 0 := hxout (n - b) le_rfl
        have h1y := indA_le_one (E := E) 1 (n - b - 1)
        have h2y := indA_le_one (E := E) 1 (n - b)
        omega
      have hAmem : ∀ j < n - b, prefA (indB E b) j = -1 ∨ prefA (indB E b) j = 0 :=
        prefA_mem_of_sweep (fun i _ => indA_le_one 1 i) hsweep
          (fun i => indB_le_one b i) (by omega) hn2 hb1
      have hymid : indA E 1 (b - 1) = 1 :=
        middle_block_one hq1 (by omega) hsweep (fun i => indB_le_one b i)
          (fun i => indA_le_one 1 i) hxout hyq
      have hAright : ∀ j ≤ n - b - 2, prefA (indB E b) j = 0 ∨ prefA (indB E b) j = 1 := by
        intro j hj
        by_cases hq2 : 2 ≤ n - b
        · have hjlt : b + j < n - 1 := by omega
          have hform := right_block_formula hymid hsweep hn2 hxout (by omega) j hjlt
          have hymidz : (indA E 1 (b - 1) : ℤ) = 1 := by exact_mod_cast hymid
          rw [hymidz] at hform
          have hy1z : (indA E 1 (b + j) : ℤ) ≤ 1 := by
            have := indA_le_one (E := E) 1 (b + j)
            exact_mod_cast this
          have hy0z : (0 : ℤ) ≤ indA E 1 (b + j) := by positivity
          by_cases hje : j % 2 = 1
          · have hsign : altSign j = -1 := by
              unfold altSign
              rw [if_neg (by omega : ¬ (j % 2 = 0))]
            simp only [hje, if_true, hsign] at hform
            omega
          · have hsign : altSign j = 1 := by
              unfold altSign
              rw [if_pos (by omega : j % 2 = 0)]
            simp only [hje, if_false, hsign, mul_one] at hform
            omega
        · have hj0 : j = 0 := by omega
          subst hj0
          left
          rw [prefA_zero]
          have h0 := hsweep 0 hn0
          rw [if_neg (by omega : ¬ (1 ≤ 0)), if_neg (by omega : ¬ b ≤ 0)] at h0
          simp only [zero_add, add_zero] at h0
          have hx0le := indB_le_one (E := E) b 0
          have hy0le := indA_le_one (E := E) 1 0
          have hx0eq : indB E b 0 = 1 := by omega
          rw [hx0eq]
          simp
      by_cases hqodd : Odd (n - b)
      · -- q odd: A_{q-1} = 0, hence all A_j = 0, all long edges present
        have hAqlast : prefA (indB E b) (n - b - 1) = 0 := by
          have hform := short_eq_of_prefA hsweep hb1 (by omega) hn2 (n - b - 1) (by omega)
          obtain ⟨kq, hkq⟩ := hqodd
          have hpar : (n - b - 1) % 2 = 0 := by omega
          have hsign : altSign (n - b - 1) = 1 := by
            unfold altSign
            rw [if_pos hpar]
          simp only [hpar, if_true, hsign, mul_one] at hform
          have hyqz : (indA E 1 (n - b - 1) : ℤ) = 1 := by exact_mod_cast hyq
          omega
        have hA0 : ∀ j < n - b, prefA (indB E b) j = 0 := by
          intro j hj
          by_cases hjlast : j = n - b - 1
          · subst hjlast
            exact hAqlast
          · have hjle : j ≤ n - b - 2 := by omega
            rcases hAright j hjle with h | h
            · exact h
            · rcases hAmem j hj with h2 | h2
              · omega
              · exact h2
        intro i
        by_cases hi : i < n - b
        · rw [if_pos hi]
          exact indB_eq_one_of_prefA_eq_zero hA0 i hi
        · rw [if_neg hi]
          exact hxout i (by omega)
      · exfalso
        have hqeven : Even (n - b) := by
          obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd (n - b)
          · exact ⟨k, hk⟩
          · exact absurd ⟨k, hk⟩ hqodd
        obtain ⟨kq, hkq⟩ := hqeven
        have hAqlast : prefA (indB E b) (n - b - 1) = -1 := by
          have hform := short_eq_of_prefA hsweep hb1 (by omega) hn2 (n - b - 1) (by omega)
          have hpar : (n - b - 1) % 2 = 1 := by omega
          have hsign : altSign (n - b - 1) = -1 := by
            unfold altSign
            rw [if_neg (by omega : ¬ ((n - b - 1) % 2 = 0))]
          simp only [show ¬ ((n - b - 1) % 2 = 0) by omega, if_false, hpar, if_true, hsign] at hform
          have hyqz : (indA E 1 (n - b - 1) : ℤ) = 1 := by exact_mod_cast hyq
          omega
        have hAqm2 : prefA (indB E b) (n - b - 2) = 0 := by
          rcases hAright (n - b - 2) le_rfl with h | h
          · exact h
          · have hmem := hAmem (n - b - 2) (by omega)
            rcases hmem with h2 | h2
            · omega
            · exact h2
        have hxqlast : indB E b (n - b - 1) = 0 := by
          have hsucc := prefA_succ (indB E b) (n - b - 2)
          have hidx : n - b - 2 + 1 = n - b - 1 := by omega
          rw [hidx, hAqlast, hAqm2] at hsucc
          have hpar : ((n - b - 2) + 1) % 2 = 1 := by omega
          have hsign : altSign (n - b - 1) = -1 := by
            unfold altSign
            rw [if_neg (by omega : ¬ ((n - b - 1) % 2 = 0))]
          rw [hsign] at hsucc
          have hle := indB_le_one (E := E) b (n - b - 1)
          omega
        -- boundary sweep at n-1 contradicts right-block value at j = q-2
        have hv := hsweep (n - 1) (by omega)
        have hnm1 : n - 1 - 1 = n - 2 := by omega
        simp only [show (1 ≤ n - 1) by omega, if_true, hnm1] at hv
        rw [if_pos (by omega : b ≤ n - 1)] at hv
        have hsub2 : n - 1 - b = n - b - 1 := by omega
        rw [hsub2, hxqlast] at hv
        have hxlast : indB E b (n - 1) = 0 := hxout (n - 1) (by omega)
        have hylast : indA E 1 (n - 1) = 0 := indA_last_eq_zero
        rw [hxlast, hylast] at hv
        have hymid2 : indA E 1 (n - 2) = 0 := by
          have hform := right_block_formula hymid hsweep hn2 hxout (by omega)
            (n - b - 2) (by omega)
          have hymidz : (indA E 1 (b - 1) : ℤ) = 1 := by exact_mod_cast hymid
          rw [hymidz, hAqm2] at hform
          have hpar : (n - b - 2) % 2 ≠ 1 := by omega
          have hsign : altSign (n - b - 2) = 1 := by
            unfold altSign
            rw [if_pos (by omega : (n - b - 2) % 2 = 0)]
          simp only [hpar, if_false, hsign, mul_one, add_zero] at hform
          have hidx : b + (n - b - 2) = n - 2 := by omega
          rw [hidx] at hform
          have h0z : (indA E 1 (n - 2) : ℤ) = 0 := by omega
          exact_mod_cast h0z
        rw [hymid2] at hv
        omega
  apply edgeSet_eq_of_ind_eq (tour_subset_edgeFinset h₁) (tour_subset_edgeFinset h₂)
  intro i
  have hxeq : ∀ k, indB E₁ b k = indB E₂ b k := by
    intro k
    rw [key h₁ k, key h₂ k]
  have hs1 : ∀ v < n, (if 1 ≤ v then indA E₁ 1 (v - 1) else 0) + indA E₁ 1 v +
      indB E₁ b v + (if b ≤ v then indB E₁ b (v - b) else 0) = 2 :=
    row1_sweep_eq (degEqTwo_of_tour h₁) (tour_subset_edgeFinset h₁)
  have hs2 : ∀ v < n, (if 1 ≤ v then indA E₂ 1 (v - 1) else 0) + indA E₂ 1 v +
      indB E₂ b v + (if b ≤ v then indB E₂ b (v - b) else 0) = 2 :=
    row1_sweep_eq (degEqTwo_of_tour h₂) (tour_subset_edgeFinset h₂)
  exact ⟨indA_eq_of_indB_eq hs1 hs2 hxeq i, hxeq i⟩


/-- At `n = 2b+1` (even `b`) there is exactly one tour (the all-long factor). -/
theorem even_unique_at_2b1_proof {b : ℕ} (hb : 4 ≤ b) (hbeven : Even b)
    {E₁ E₂ : Finset (Sym2 (Fin (2 * b + 1)))}
    (h₁ : IsTour (piGraph 1 b (2 * b + 1)) E₁) (h₂ : IsTour (piGraph 1 b (2 * b + 1)) E₂) :
    E₁ = E₂ := by
  have key : ∀ {E : Finset (Sym2 (Fin (2 * b + 1)))} (hE : IsTour (piGraph 1 b (2 * b + 1)) E),
      (∀ i, indB E b i = (if i ≤ b then 1 else 0)) := by
    intro E hE
    have hdeg : ∀ v : Fin (2 * b + 1), degIn E v = 2 := degEqTwo_of_tour hE
    have hsub : E ⊆ (piGraph 1 b (2 * b + 1)).edgeFinset := tour_subset_edgeFinset hE
    have hsweep : ∀ v < 2 * b + 1, (if 1 ≤ v then indA E 1 (v - 1) else 0) + indA E 1 v +
        indB E b v + (if b ≤ v then indB E b (v - b) else 0) = 2 :=
      row1_sweep_eq hdeg hsub
    have hbpar : b % 2 = 0 := by
      obtain ⟨k, hk⟩ := hbeven
      omega
    -- left-block formula for i < b (own induction; sweep at v ≤ b has no past long term)
    have hshort : ∀ i < b, (indA E 1 i : ℤ) =
        (if i % 2 = 0 then 1 else 0) + altSign i * prefA (indB E b) i := by
      intro i hi
      induction i with
      | zero =>
        have h0 := hsweep 0 (by omega)
        simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add,
          show ¬ b ≤ 0 by omega, if_false, add_zero] at h0
        rw [prefA_zero]
        simp only [altSign]
        norm_num
        have h0z : (indA E 1 0 : ℤ) + (indB E b 0 : ℤ) = 2 := by exact_mod_cast h0
        omega
      | succ k ih =>
        have ih' := ih (by omega)
        have hstep := hsweep (k + 1) (by omega)
        have hkb : ¬ b ≤ k + 1 := by omega
        simp only [show (1 ≤ k + 1) by omega, if_true, hkb, if_false, add_zero] at hstep
        have hstepz : (indA E 1 k : ℤ) + (indA E 1 (k + 1) : ℤ) + (indB E b (k + 1) : ℤ) = 2 := by
          have h1 : ((k + 1) - 1) = k := by omega
          rw [h1] at hstep
          exact_mod_cast hstep
        rw [prefA_succ (indB E b) k]
        by_cases hke : k % 2 = 0
        · have hk1 : ¬ ((k + 1) % 2 = 0) := by omega
          simp only [hke, if_true, hk1, if_false] at ih' ⊢
          have hsign : altSign k = 1 := by unfold altSign; rw [if_pos hke]
          have hsign1 : altSign (k + 1) = -1 := by unfold altSign; rw [if_neg hk1]
          rw [hsign] at ih'
          rw [hsign1]
          omega
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hke, if_false, hk1, if_true] at ih' ⊢
          have hsign : altSign k = -1 := by unfold altSign; rw [if_neg hke]
          have hsign1 : altSign (k + 1) = 1 := by unfold altSign; rw [if_pos hk1]
          rw [hsign] at ih'
          rw [hsign1]
          omega
    have hAmem : ∀ j < b, prefA (indB E b) j = -1 ∨ prefA (indB E b) j = 0 := by
      intro j hj
      have hform := hshort j hj
      have hy1 : indA E 1 j ≤ 1 := indA_le_one 1 j
      have hy1z : (indA E 1 j : ℤ) ≤ 1 := by exact_mod_cast hy1
      have hy0z : (0 : ℤ) ≤ indA E 1 j := by positivity
      by_cases hje : j % 2 = 0
      · have hsign1 : altSign j = 1 := by unfold altSign; rw [if_pos hje]
        simp only [hje, if_true, hsign1, mul_one] at hform
        have hval : indA E 1 j = 0 ∨ indA E 1 j = 1 := by omega
        rcases hval with h0 | h1
        · left; omega
        · right; omega
      · have hsign1 : altSign j = -1 := by unfold altSign; rw [if_neg hje]
        simp only [hje, if_false, hsign1] at hform
        have hval : indA E 1 j = 0 ∨ indA E 1 j = 1 := by omega
        rcases hval with h0 | h1
        · right; omega
        · left; omega
    have hx0 : indB E b 0 = 1 := by
      have h0 := hsweep 0 (by omega)
      simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add,
        show ¬ b ≤ 0 by omega, if_false, add_zero] at h0
      have h1 := indB_le_one (E := E) b 0
      have h2 := indA_le_one (E := E) 1 0
      omega
    have hybm1 : (indA E 1 (b - 1) : ℤ) = - prefA (indB E b) (b - 1) := by
      have hform := hshort (b - 1) (by omega)
      have hpar : ¬ ((b - 1) % 2 = 0) := by omega
      have hsign : altSign (b - 1) = -1 := by
        unfold altSign
        rw [if_neg hpar]
      simp only [hpar, if_false, hsign] at hform
      omega
    -- (*) x_b = d_b + A_{b-1}
    have hxb : (indA E 1 b : ℤ) = (1 - (indB E b b : ℤ)) + prefA (indB E b) (b - 1) := by
      have hv := hsweep b (by omega)
      simp only [show (1 ≤ b) by omega, if_true, show b ≤ b by omega, if_true] at hv
      have hsub0 : b - b = 0 := by omega
      rw [hsub0] at hv
      have hvz : (indA E 1 (b - 1) : ℤ) + (indA E 1 b : ℤ) + (indB E b b : ℤ) + (indB E b 0 : ℤ) = 2 := by
        have hv' : indA E 1 (b - 1) + indA E 1 b + indB E b b + indB E b 0 = 2 := by omega
        exact_mod_cast hv'
      have hx0z : (indB E b 0 : ℤ) = 1 := by exact_mod_cast hx0
      rw [hx0z] at hvz
      omega
    -- B_j closed form: B_j = [j odd] + (-1)^j (A_j + x_b) for j ≤ b-1
    have hBform : ∀ j, j ≤ b - 1 → (indA E 1 (b + j) : ℤ) =
        (if j % 2 = 1 then 1 else 0) + altSign j * (prefA (indB E b) j + (indA E 1 b : ℤ)) := by
      intro j hj
      induction j with
      | zero =>
        simp only [show (0 : ℕ) % 2 ≠ 1 by omega, if_false, zero_add]
        have hs0 : altSign 0 = 1 := by unfold altSign; simp
        rw [show b + (0 : ℕ) = b by omega]
        -- goal: (x_b : ℤ) = 0 + 1 * (A_0 + x_b); A_0 = 1 - x_0 = 0
        rw [prefA_zero]
        have hx0z : (indB E b 0 : ℤ) = 1 := by exact_mod_cast hx0
        rw [hx0z, hs0]
        simp
      | succ k ih =>
        have ih' := ih (by omega)
        have hv := hsweep (b + (k + 1)) (by omega)
        simp only [show (1 ≤ b + (k + 1)) by omega, if_true, show b ≤ b + (k + 1) by omega, if_true] at hv
        have hsub1 : b + (k + 1) - 1 = b + k := by omega
        have hsub2 : b + (k + 1) - b = k + 1 := by omega
        rw [hsub1, hsub2] at hv
        have hxout : indB E b (b + (k + 1)) = 0 := indB_eq_zero_of_ge (by omega) (by omega)
        rw [hxout] at hv
        have hvz : (indA E 1 (b + k) : ℤ) + (indA E 1 (b + (k + 1)) : ℤ) + (indB E b (k + 1) : ℤ) = 2 := by
          have hv' : indA E 1 (b + k) + indA E 1 (b + (k + 1)) + indB E b (k + 1) = 2 := by omega
          exact_mod_cast hv'
        rw [prefA_succ (indB E b) k]
        have hidx : b + (k + 1) = b + k + 1 := by omega
        by_cases hke : k % 2 = 1
        · have hk1 : (k + 1) % 2 ≠ 1 := by omega
          have hsignk : altSign k = -1 := by
            unfold altSign
            rw [if_neg (by omega : ¬ (k % 2 = 0))]
          have hsignk1 : altSign (k + 1) = 1 := by
            unfold altSign
            rw [if_pos (by omega : (k + 1) % 2 = 0)]
          simp only [hke, if_true, hk1, if_false, hsignk, hsignk1] at ih' ⊢
          rw [hidx] at hvz ⊢
          omega
        · have hk0 : k % 2 = 0 := by omega
          have hk1 : (k + 1) % 2 = 1 := by omega
          have hsignk : altSign k = 1 := by
            unfold altSign
            rw [if_pos hk0]
          have hsignk1 : altSign (k + 1) = -1 := by
            unfold altSign
            rw [if_neg (by omega : ¬ ((k + 1) % 2 = 0))]
          simp only [hke, if_false, hk1, if_true, hsignk, hsignk1] at ih' ⊢
          rw [hidx] at hvz ⊢
          omega
    -- E_j ∈ {0,1}
    have hE01 : ∀ j, 1 ≤ j → j ≤ b - 1 → (0 : ℤ) ≤ prefA (indB E b) j + (indA E 1 b : ℤ) ∧
        prefA (indB E b) j + (indA E 1 b : ℤ) ≤ 1 := by
      intro j hj1 hj2
      have hform := hBform j hj2
      have hy1z : (indA E 1 (b + j) : ℤ) ≤ 1 := by
        have := indA_le_one (E := E) 1 (b + j)
        exact_mod_cast this
      have hy0z : (0 : ℤ) ≤ indA E 1 (b + j) := by positivity
      by_cases hje : j % 2 = 1
      · have hsign : altSign j = -1 := by
          unfold altSign
          rw [if_neg (by omega : ¬ (j % 2 = 0))]
        simp only [hje, if_true, hsign] at hform
        omega
      · have hsign : altSign j = 1 := by
          unfold altSign
          rw [if_pos (by omega : j % 2 = 0)]
        simp only [hje, if_false, hsign, mul_one, zero_add] at hform
        omega
    -- (**): B_{b-1} = 1 + d_b
    have hbound : (indA E 1 (b + (b - 1)) : ℤ) = 1 + (1 - (indB E b b : ℤ)) := by
      have hv := hsweep (2 * b) (by omega)
      simp only [show (1 ≤ 2 * b) by omega, if_true, show b ≤ 2 * b by omega, if_true] at hv
      have hsub1 : 2 * b - 1 = b + (b - 1) := by omega
      have hsub2 : 2 * b - b = b := by omega
      rw [hsub1, hsub2] at hv
      have hxlast : indB E b (2 * b) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ (2 * b + b < 2 * b + 1))]
      have hylast : indA E 1 (2 * b) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ (2 * b + 1 < 2 * b + 1))]
      rw [hxlast, hylast] at hv
      have hvz : (indA E 1 (b + (b - 1)) : ℤ) + (indB E b b : ℤ) = 2 := by
        have hv' : indA E 1 (b + (b - 1)) + indB E b b = 2 := by omega
        exact_mod_cast hv'
      omega
    -- x_b = 0 (x_b = 1 contradicts (*),(**); x_b ≤ 1)
    have hxb0 : indA E 1 b = 0 := by
      have hle := indA_le_one (E := E) 1 b
      by_cases h1 : indA E 1 b = 1
      · exfalso
        have hform := hBform (b - 1) le_rfl
        have hpar : (b - 1) % 2 = 1 := by omega
        have hsign : altSign (b - 1) = -1 := by
          unfold altSign
          rw [if_neg (by omega : ¬ ((b - 1) % 2 = 0))]
        simp only [hpar, if_true, hsign] at hform
        have h1z : (indA E 1 b : ℤ) = 1 := by exact_mod_cast h1
        rw [h1z] at hform
        -- hform: B_{b-1} = 1 - (A_{b-1} + 1); hbound: B = 2 - l_b; hxb: 1 = d_b + A_{b-1}
        omega
      · omega
    -- A_j = 0 for j ≤ b-1
    have hA0 : ∀ j < b, prefA (indB E b) j = 0 := by
      intro j hj
      have hmem := hAmem j hj
      by_cases hj0 : j = 0
      · subst hj0
        rw [prefA_zero]
        have hx0z : (indB E b 0 : ℤ) = 1 := by exact_mod_cast hx0
        rw [hx0z]
        simp
      · have hE := hE01 j (by omega) (by omega)
        have hxbz : (indA E 1 b : ℤ) = 0 := by exact_mod_cast hxb0
        rw [hxbz, add_zero] at hE
        rcases hmem with h | h
        · omega
        · exact h
    -- all long edges 1 (including j = b: from (*) with A_{b-1} = 0, x_b = 0)
    have hdb : (indB E b b : ℤ) = 1 := by
      have hAb := hA0 (b - 1) (by omega)
      have hxbz : (indA E 1 b : ℤ) = 0 := by exact_mod_cast hxb0
      omega
    intro i
    by_cases hi : i ≤ b
    · rw [if_pos hi]
      by_cases hib : i < b
      · have hnb : 2 * b + 1 - b = b + 1 := by omega
        have hAb : prefA (indB E b) b = 0 := by
          obtain ⟨k, hk : b = k + 1⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
          have hstep := prefA_succ (indB E b) k
          rw [← hk] at hstep
          rw [hA0 k (by omega)] at hstep
          have hsignb : altSign b = 1 := by
            unfold altSign
            rw [if_pos (by omega : b % 2 = 0)]
          rw [hsignb] at hstep
          have hdbz : (indB E b b : ℤ) = 1 := hdb
          omega
        have hA0' : ∀ j < 2 * b + 1 - b, prefA (indB E b) j = 0 := by
          intro j hj
          rw [hnb] at hj
          by_cases hjb : j < b
          · exact hA0 j hjb
          · have hjeq : j = b := by omega
            subst hjeq
            exact hAb
        apply indB_eq_one_of_prefA_eq_zero hA0'
        rw [hnb]
        omega
      · have hieq : i = b := by omega
        subst hieq
        exact_mod_cast hdb
    · rw [if_neg hi]
      exact indB_eq_zero_of_ge (by omega) (by omega)
  apply edgeSet_eq_of_ind_eq (tour_subset_edgeFinset h₁) (tour_subset_edgeFinset h₂)
  intro i
  have hxeq : ∀ k, indB E₁ b k = indB E₂ b k := by
    intro k
    rw [key h₁ k, key h₂ k]
  have hs1 : ∀ v < 2 * b + 1, (if 1 ≤ v then indA E₁ 1 (v - 1) else 0) + indA E₁ 1 v +
      indB E₁ b v + (if b ≤ v then indB E₁ b (v - b) else 0) = 2 :=
    row1_sweep_eq (degEqTwo_of_tour h₁) (tour_subset_edgeFinset h₁)
  have hs2 : ∀ v < 2 * b + 1, (if 1 ≤ v then indA E₂ 1 (v - 1) else 0) + indA E₂ 1 v +
      indB E₂ b v + (if b ≤ v then indB E₂ b (v - b) else 0) = 2 :=
    row1_sweep_eq (degEqTwo_of_tour h₂) (tour_subset_edgeFinset h₂)
  exact ⟨indA_eq_of_indB_eq hs1 hs2 hxeq i, hxeq i⟩

/-- At `n = 2b` (even `b`) there is exactly one tour (the perimeter). -/
theorem even_unique_at_2b_proof {b : ℕ} (hb : 4 ≤ b) (hbeven : Even b)
    {E₁ E₂ : Finset (Sym2 (Fin (2 * b)))}
    (h₁ : IsTour (piGraph 1 b (2 * b)) E₁) (h₂ : IsTour (piGraph 1 b (2 * b)) E₂) :
    E₁ = E₂ := by
  have key : ∀ {E : Finset (Sym2 (Fin (2 * b)))} (hE : IsTour (piGraph 1 b (2 * b)) E),
      (∀ i, indB E b i = (if i = 0 ∨ i = b - 1 then 1 else 0)) := by
    intro E hE
    have hdeg : ∀ v : Fin (2 * b), degIn E v = 2 := degEqTwo_of_tour hE
    have hsub : E ⊆ (piGraph 1 b (2 * b)).edgeFinset := tour_subset_edgeFinset hE
    have hsweep : ∀ v < 2 * b, (if 1 ≤ v then indA E 1 (v - 1) else 0) + indA E 1 v +
        indB E b v + (if b ≤ v then indB E b (v - b) else 0) = 2 :=
      row1_sweep_eq hdeg hsub
    have hbpar : b % 2 = 0 := by
      obtain ⟨k, hk⟩ := hbeven
      omega
    -- left block: y_i = [i even] + (-1)^i A_i, A_j ∈ {-1,0}
    have hAmem : ∀ j < b, prefA (indB E b) j = -1 ∨ prefA (indB E b) j = 0 := by
      have h := prefA_mem_of_sweep (n := 2 * b) (x := indB E b) (y := indA E 1)
        (fun i _ => indA_le_one 1 i) hsweep (fun i => indB_le_one b i) (by omega) (by omega) (by omega)
      intro j hj
      exact h j (by omega)
    have hshort : ∀ i < b, (indA E 1 i : ℤ) =
        (if i % 2 = 0 then 1 else 0) + altSign i * prefA (indB E b) i := by
      intro i hi
      exact short_eq_of_prefA hsweep (by omega) (by omega) (by omega) i (by omega)
    -- c' = y_{b-1} = -A_{b-1}
    have hybm1 : (indA E 1 (b - 1) : ℤ) = - prefA (indB E b) (b - 1) := by
      have hform := hshort (b - 1) (by omega)
      have hpar : ¬ ((b - 1) % 2 = 0) := by omega
      have hsign : altSign (b - 1) = -1 := by
        unfold altSign
        rw [if_neg hpar]
      simp only [hpar, if_false, hsign] at hform
      omega
    -- R3: y_{b+j} = A_j + 1 - c' (even j), c' - A_j (odd j)
    have hR3 : ∀ j, j ≤ b - 2 → (indA E 1 (b + j) : ℤ) =
        (if j % 2 = 1 then (indA E 1 (b - 1) : ℤ) - prefA (indB E b) j
         else prefA (indB E b) j + 1 - (indA E 1 (b - 1) : ℤ)) := by
      intro j hj
      induction j with
      | zero =>
        have hv := hsweep b (by omega)
        simp only [show (1 ≤ b) by omega, if_true, show b ≤ b by omega, if_true] at hv
        have hsub0 : b - b = 0 := by omega
        rw [hsub0] at hv
        have hxout : indB E b b = 0 := indB_eq_zero_of_ge (by omega) (by omega)
        rw [hxout] at hv
        have hvz : (indA E 1 (b - 1) : ℤ) + (indA E 1 b : ℤ) + (indB E b 0 : ℤ) = 2 := by
          have hv' : indA E 1 (b - 1) + indA E 1 b + indB E b 0 = 2 := by omega
          exact_mod_cast hv'
        rw [show b + (0 : ℕ) = b by omega]
        simp only [show (0 : ℕ) % 2 ≠ 1 by omega, if_false]
        rw [prefA_zero] at *
        omega
      | succ k ih =>
        have ih' := ih (by omega)
        have hv := hsweep (b + (k + 1)) (by omega)
        simp only [show (1 ≤ b + (k + 1)) by omega, if_true, show b ≤ b + (k + 1) by omega, if_true] at hv
        have hsub1 : b + (k + 1) - 1 = b + k := by omega
        have hsub2 : b + (k + 1) - b = k + 1 := by omega
        rw [hsub1, hsub2] at hv
        have hxout : indB E b (b + (k + 1)) = 0 := indB_eq_zero_of_ge (by omega) (by omega)
        rw [hxout] at hv
        have hvz : (indA E 1 (b + k) : ℤ) + (indA E 1 (b + (k + 1)) : ℤ) + (indB E b (k + 1) : ℤ) = 2 := by
          have hv' : indA E 1 (b + k) + indA E 1 (b + (k + 1)) + indB E b (k + 1) = 2 := by omega
          exact_mod_cast hv'
        rw [prefA_succ (indB E b) k]
        have hidx : b + (k + 1) = b + k + 1 := by omega
        by_cases hke : k % 2 = 1
        · have hk1 : (k + 1) % 2 ≠ 1 := by omega
          have hsignk : altSign k = -1 := by
            unfold altSign
            rw [if_neg (by omega : ¬ (k % 2 = 0))]
          have hsignk1 : altSign (k + 1) = 1 := by
            unfold altSign
            rw [if_pos (by omega : (k + 1) % 2 = 0)]
          simp only [hke, if_true, hk1, if_false, hsignk, hsignk1] at ih' ⊢
          rw [hidx] at hvz ⊢
          omega
        · have hk0 : k % 2 = 0 := by omega
          have hk1 : (k + 1) % 2 = 1 := by omega
          have hsignk : altSign k = 1 := by
            unfold altSign
            rw [if_pos hk0]
          have hsignk1 : altSign (k + 1) = -1 := by
            unfold altSign
            rw [if_neg (by omega : ¬ ((k + 1) % 2 = 0))]
          simp only [hke, if_false, hk1, if_true, hsignk, hsignk1] at ih' ⊢
          rw [hidx] at hvz ⊢
          omega
    -- boundary at 2b-1: 1 + d_{b-1} = y_{2b-2} = A_{b-2} + 1 - c'
    have hbound : (1 : ℤ) + (1 - (indB E b (b - 1) : ℤ)) =
        prefA (indB E b) (b - 2) + 1 - (indA E 1 (b - 1) : ℤ) := by
      have hv := hsweep (2 * b - 1) (by omega)
      simp only [show (1 ≤ 2 * b - 1) by omega, if_true, show b ≤ 2 * b - 1 by omega, if_true] at hv
      have hsub1 : 2 * b - 1 - 1 = b + (b - 2) := by omega
      have hsub2 : 2 * b - 1 - b = b - 1 := by omega
      rw [hsub1, hsub2] at hv
      have hxlast : indB E b (2 * b - 1) = 0 := indB_eq_zero_of_ge (by omega) (by omega)
      have hylast : indA E 1 (2 * b - 1) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ (2 * b - 1 + 1 < 2 * b))]
      rw [hxlast, hylast] at hv
      have hvz : (indA E 1 (b + (b - 2)) : ℤ) + (indB E b (b - 1) : ℤ) = 2 := by
        have hv' : indA E 1 (b + (b - 2)) + indB E b (b - 1) = 2 := by omega
        exact_mod_cast hv'
      have hform := hR3 (b - 2) le_rfl
      have hpar : (b - 2) % 2 ≠ 1 := by omega
      simp only [hpar, if_false] at hform
      omega
    -- c' = 0
    have hcp0 : indA E 1 (b - 1) = 0 := by
      have hle := indA_le_one (E := E) 1 (b - 1)
      by_cases h1 : indA E 1 (b - 1) = 1
      · exfalso
        have h1z : (indA E 1 (b - 1) : ℤ) = 1 := by exact_mod_cast h1
        have hAm2 : prefA (indB E b) (b - 2) = 0 := by
          have hform := hR3 (b - 2) le_rfl
          have hpar : (b - 2) % 2 ≠ 1 := by omega
          simp only [hpar, if_false, h1z] at hform
          have hy1z : (indA E 1 (b + (b - 2)) : ℤ) ≤ 1 := by
            have := indA_le_one (E := E) 1 (b + (b - 2))
            exact_mod_cast this
          have hy0z : (0 : ℤ) ≤ indA E 1 (b + (b - 2)) := by positivity
          have hmem := hAmem (b - 2) (by omega)
          rcases hmem with h | h
          · omega
          · exact h
        have hble : (indB E b (b - 1) : ℤ) ≤ 1 := by
          have := indB_le_one (E := E) b (b - 1)
          exact_mod_cast this
        have hbge : (0 : ℤ) ≤ indB E b (b - 1) := by positivity
        omega
      · omega
    -- A_{b-1} = 0, A_{b-2} = 0, d_{b-1} = 0
    have hAb1 : prefA (indB E b) (b - 1) = 0 := by
      have hcpz : (indA E 1 (b - 1) : ℤ) = 0 := by exact_mod_cast hcp0
      omega
    have hdb1 : indB E b (b - 1) = 1 := by
      have hle := indB_le_one (E := E) b (b - 1)
      have hAm2 : prefA (indB E b) (b - 2) = 0 := by
        have hsucc := prefA_succ (indB E b) (b - 2)
        have hidx : b - 2 + 1 = b - 1 := by omega
        rw [hidx, hAb1] at hsucc
        have hsign : altSign (b - 1) = -1 := by
          unfold altSign
          rw [if_neg (by omega : ¬ ((b - 1) % 2 = 0))]
        rw [hsign] at hsucc
        have hmem := hAmem (b - 2) (by omega)
        omega
      have hcpz : (indA E 1 (b - 1) : ℤ) = 0 := by exact_mod_cast hcp0
      omega
    have hAb2 : prefA (indB E b) (b - 2) = 0 := by
      have hsucc := prefA_succ (indB E b) (b - 2)
      have hidx : b - 2 + 1 = b - 1 := by omega
      rw [hidx, hAb1] at hsucc
      have hsign : altSign (b - 1) = -1 := by
        unfold altSign
        rw [if_neg (by omega : ¬ ((b - 1) % 2 = 0))]
      rw [hsign] at hsucc
      have hdbz : (indB E b (b - 1) : ℤ) = 1 := by exact_mod_cast hdb1
      rw [hdbz] at hsucc
      simp at hsucc
      omega
    -- S_j closed whenever A_j deviates from perimeter pattern
    have hclosed_of : ∀ j, j ≤ b - 2 →
        ((j % 2 = 0 ∧ prefA (indB E b) j = -1) ∨ (j % 2 = 1 ∧ prefA (indB E b) j = 0)) → False := by
      intro j hj hbad
      set S : Finset (Fin (2 * b)) :=
        Finset.univ.filter (fun v => v.val ≤ j ∨ (b ≤ v.val ∧ v.val ≤ b + j)) with hSdef
      have hneS : S.Nonempty := ⟨⟨0, by omega⟩, by simp [hSdef]⟩
      have hproper : ∃ v : Fin (2 * b), v ∉ S := by
        refine ⟨⟨j + 1, by omega⟩, ?_⟩
        simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      -- both crossing shorts vanish
      have hyj0 : indA E 1 j = 0 := by
        have hform := hshort j (by omega)
        rcases hbad with ⟨hpar, hA⟩ | ⟨hpar, hA⟩
        · have hsign : altSign j = 1 := by unfold altSign; rw [if_pos hpar]
          simp only [hpar, if_true, hsign, hA] at hform
          have hz : (indA E 1 j : ℤ) = 0 := by omega
          exact_mod_cast hz
        · have hsign : altSign j = -1 := by
            unfold altSign
            rw [if_neg (by omega : ¬ (j % 2 = 0))]
          have hne : ¬ (j % 2 = 0) := by omega
          simp only [hne, if_false, hsign, hA] at hform
          have hz : (indA E 1 j : ℤ) = 0 := by omega
          exact_mod_cast hz
      have hybj0 : indA E 1 (b + j) = 0 := by
        have hform := hR3 j hj
        have hcpz : (indA E 1 (b - 1) : ℤ) = 0 := by exact_mod_cast hcp0
        rw [hcpz] at hform
        rcases hbad with ⟨hpar, hA⟩ | ⟨hpar, hA⟩
        · simp only [show ¬ (j % 2 = 1) by omega, if_false, hA, hcpz] at hform
          have hz : (indA E 1 (b + j) : ℤ) = 0 := by omega
          exact_mod_cast hz
        · simp only [hpar, if_true, hA, hcpz] at hform
          have hz : (indA E 1 (b + j) : ℤ) = 0 := by omega
          exact_mod_cast hz
      have hSclosed : ∀ u ∈ S, ∀ v, s(u, v) ∈ E → v ∈ S := by
        intro u hu v huv
        simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have heG : s(u, v) ∈ (piGraph 1 b (2 * b)).edgeFinset := hsub huv
        obtain ⟨a, b', heq, hd⟩ := piGraph_diff_of_mem heG
        have hEq : s(a, b') = s(u, v) := heq.symm
        rw [Sym2.eq, Sym2.rel_iff'] at hEq
        have hmemS : ∀ x : Fin (2 * b), x.val ≤ j ∨ (b ≤ x.val ∧ x.val ≤ b + j) →
            ∀ y : Fin (2 * b), s(x, y) ∈ E →
            y.val ≤ j ∨ (b ≤ y.val ∧ y.val ≤ b + j) := by
          intro x hx y hxy
          by_contra hy
          have hadj : (piGraph 1 b (2 * b)).Adj x y := by
            have h1 := hsub hxy
            rw [SimpleGraph.mem_edgeFinset] at h1
            exact (SimpleGraph.mem_edgeSet (G := piGraph 1 b (2 * b)) (v := x) (w := y)).mp h1
          rw [piGraph_adj] at hadj
          obtain ⟨hne, hd⟩ := hadj
          have hxlt : x.val < 2 * b := x.isLt
          have hylt : y.val < 2 * b := y.isLt
          have hxj0 : indA E 1 j = 0 := hyj0
          have hybj0' : indA E 1 (b + j) = 0 := hybj0
          have hcp0' : indA E 1 (b - 1) = 0 := hcp0
          rcases hd with hd | hd | hd | hd
          · -- x+1 = y
            by_cases hxl : x.val ≤ j
            · have hxeq : x.val = j := by omega
              have hyeq : y.val = j + 1 := by omega
              exfalso
              have hmem : s((⟨j, by omega⟩ : Fin (2 * b)), (⟨j + 1, by omega⟩ : Fin (2 * b))) ∈ E := by
                have hswap : s(x, y) = s((⟨j, by omega⟩ : Fin (2 * b)), (⟨j + 1, by omega⟩ : Fin (2 * b))) :=
                  congrArg₂ (fun a b => s(a, b)) (Fin.ext hxeq) (Fin.ext hyeq)
                rw [hswap] at hxy
                exact hxy
              have h1 : indA E 1 j = 1 := (indA_eq_one_iff (by omega)).mpr hmem
              omega
            · have hxbj : x.val = b + j := by omega
              have hybj1 : y.val = b + j + 1 := by omega
              exfalso
              have hmem : s((⟨b + j, by omega⟩ : Fin (2 * b)), (⟨b + j + 1, by omega⟩ : Fin (2 * b))) ∈ E := by
                have hswap : s(x, y) = s((⟨b + j, by omega⟩ : Fin (2 * b)), (⟨b + j + 1, by omega⟩ : Fin (2 * b))) :=
                  congrArg₂ (fun a b => s(a, b)) (Fin.ext hxbj) (Fin.ext hybj1)
                rw [hswap] at hxy
                exact hxy
              have h1 : indA E 1 (b + j) = 1 := (indA_eq_one_iff (by omega)).mpr hmem
              omega
          · -- y+1 = x
            by_cases hxl : x.val ≤ j
            · omega
            · by_cases hxb : x.val = b
              · have hyeq : y.val = b - 1 := by omega
                exfalso
                have hmem : s((⟨b - 1, by omega⟩ : Fin (2 * b)), (⟨b - 1 + 1, by omega⟩ : Fin (2 * b))) ∈ E := by
                  have hb1 : (⟨b, by omega⟩ : Fin (2 * b)) = (⟨b - 1 + 1, by omega⟩ : Fin (2 * b)) :=
                    Fin.ext (by simp only [Fin.val]; omega)
                  have hswap : s(x, y) = s((⟨b, by omega⟩ : Fin (2 * b)), (⟨b - 1, by omega⟩ : Fin (2 * b))) :=
                    congrArg₂ (fun a b => s(a, b)) (Fin.ext hxb) (Fin.ext hyeq)
                  rw [hswap, Sym2.eq_swap, hb1] at hxy
                  exact hxy
                have h1 : indA E 1 (b - 1) = 1 := (indA_eq_one_iff (by omega)).mpr hmem
                omega
              · have hxeq : x.val = b + j + 1 := by omega
                omega
          · -- x+b = y: long edge forward never crosses
            omega
          · -- y+b = x: long edge backward never crosses
            omega
        exact hmemS u hu v huv
      exact not_closed_of_tour hE hneS hproper hSclosed
    -- pattern forced: A_j = 0 (even), -1 (odd) for j ≤ b-2
    have hpattern : ∀ j, j ≤ b - 2 →
        (j % 2 = 0 ∧ prefA (indB E b) j = 0) ∨ (j % 2 = 1 ∧ prefA (indB E b) j = -1) := by
      intro j hj
      have hmem := hAmem j (by omega)
      by_cases hje : j % 2 = 0
      · refine Or.inl ⟨hje, ?_⟩
        rcases hmem with h | h
        · exact absurd (hclosed_of j hj (Or.inl ⟨hje, h⟩)) (by simp)
        · exact h
      · have hjo : j % 2 = 1 := by omega
        refine Or.inr ⟨hjo, ?_⟩
        rcases hmem with h | h
        · exact h
        · exact absurd (hclosed_of j hj (Or.inr ⟨hjo, h⟩)) (by simp)
    -- d forced: perimeter
    have hxeq : ∀ i, indB E b i = (if i = 0 ∨ i = b - 1 then 1 else 0) := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_pos (by omega : (0 : ℕ) = 0 ∨ (0 : ℕ) = b - 1)]
        have h0 := hsweep 0 (by omega)
        simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add,
          show ¬ b ≤ 0 by omega, if_false, add_zero] at h0
        have h1 := indB_le_one (E := E) b 0
        have h2 := indA_le_one (E := E) 1 0
        omega
      · by_cases hib1 : i = b - 1
        · subst hib1
          rw [if_pos (by omega : b - 1 = 0 ∨ b - 1 = b - 1)]
          exact hdb1
        · rw [if_neg (by omega : ¬ (i = 0 ∨ i = b - 1))]
          by_cases hiout : b ≤ i
          · exact indB_eq_zero_of_ge (by omega) (by omega)
          · -- 1 ≤ i ≤ b-1: use A pattern + steps
            have hAi := hpattern i (by omega)
            have hAi1 := hpattern (i - 1) (by omega)
            have hsucc := prefA_succ (indB E b) (i - 1)
            have hidx : i - 1 + 1 = i := by omega
            rw [hidx] at hsucc
            rcases hAi with ⟨hpar, hA⟩ | ⟨hpar, hA⟩ <;>
              rcases hAi1 with ⟨hpar1, hA1⟩ | ⟨hpar1, hA1⟩ <;>
              rw [hA, hA1] at hsucc
            all_goals
              have hle := indB_le_one (E := E) b i
              by_cases hpar : i % 2 = 0
              · have hsign : altSign i = 1 := by unfold altSign; rw [if_pos hpar]
                rw [hsign] at hsucc
                omega
              · have hsign : altSign i = -1 := by unfold altSign; rw [if_neg hpar]
                rw [hsign] at hsucc
                omega
    intro i
    exact hxeq i
  apply edgeSet_eq_of_ind_eq (tour_subset_edgeFinset h₁) (tour_subset_edgeFinset h₂)
  intro i
  have hxeq : ∀ k, indB E₁ b k = indB E₂ b k := by
    intro k
    rw [key h₁ k, key h₂ k]
  have hs1 : ∀ v < 2 * b, (if 1 ≤ v then indA E₁ 1 (v - 1) else 0) + indA E₁ 1 v +
      indB E₁ b v + (if b ≤ v then indB E₁ b (v - b) else 0) = 2 :=
    row1_sweep_eq (degEqTwo_of_tour h₁) (tour_subset_edgeFinset h₁)
  have hs2 : ∀ v < 2 * b, (if 1 ≤ v then indA E₂ 1 (v - 1) else 0) + indA E₂ 1 v +
      indB E₂ b v + (if b ≤ v then indB E₂ b (v - b) else 0) = 2 :=
    row1_sweep_eq (degEqTwo_of_tour h₂) (tour_subset_edgeFinset h₂)
  exact ⟨indA_eq_of_indB_eq hs1 hs2 hxeq i, hxeq i⟩

/-- At `n = 2b` (even `b`) there is exactly one tour (the perimeter), via the `S_j` cut
sets with `c' = x_{b-1}`. -/
theorem row1_even_unique_at_2b {b : ℕ} (hb : 4 ≤ b) (hbeven : Even b)
    {E₁ E₂ : Finset (Sym2 (Fin (2 * b)))}
    (h₁ : IsTour (piGraph 1 b (2 * b)) E₁) (h₂ : IsTour (piGraph 1 b (2 * b)) E₂) :
    E₁ = E₂ :=
  even_unique_at_2b_proof hb hbeven h₁ h₂

/-- At `n = 2b+1` (even `b`) there is exactly one tour (the all-long factor); the single
overlap at vertex `b` forces `x_b ∈ {0,1}` and hence uniqueness. -/
theorem row1_even_unique_at_2b1 {b : ℕ} (hb : 4 ≤ b) (hbeven : Even b)
    {E₁ E₂ : Finset (Sym2 (Fin (2 * b + 1)))}
    (h₁ : IsTour (piGraph 1 b (2 * b + 1)) E₁) (h₂ : IsTour (piGraph 1 b (2 * b + 1)) E₂) :
    E₁ = E₂ :=
  even_unique_at_2b1_proof hb hbeven h₁ h₂

/-- Tours `P` and `Q` at `n = 2b+2` (even `b`), separated by the long edge
`(b, 2b)` (present in `P`, absent in `Q`); the lists are the explicit vertex orders. -/
theorem row1_even_two_at {b : ℕ} (hb : 4 ≤ b) (hbeven : Even b) :
    ∃ E₁ E₂ : Finset (Sym2 (Fin (2 * b + 2))),
      IsTour (piGraph 1 b (2 * b + 2)) E₁ ∧ IsTour (piGraph 1 b (2 * b + 2)) E₂ ∧
      s(⟨b, by omega⟩, ⟨2 * b, by omega⟩) ∈ E₁ ∧
      s(⟨b, by omega⟩, ⟨2 * b, by omega⟩) ∉ E₂ :=
  even_two_at_proof hb hbeven

/-- Even `b ≥ 4`: `muVar 1 b = 2b + 2`. -/
theorem muVar_one_even_aux (b : ℕ) (hb : 4 ≤ b) (heven : Even b) :
    muVar 1 b = ((2 * b + 2 : ℕ) : WithTop ℕ) := by
  obtain ⟨E₁, E₂, hE₁, hE₂, hmem, hnotmem⟩ := row1_even_two_at hb heven
  apply le_antisymm
  · exact muVar_le_of_two_tours hE₁ hE₂ (tour_ne_of_mem_notMem hmem hnotmem)
  · apply le_muVar_of_unique_below
    intro m hm F₁ F₂ hF₁ hF₂
    by_cases hm1 : m < 2 * b
    · exact row1_even_unique_below_2b hb heven hm1 hF₁ hF₂
    · by_cases hm2 : m = 2 * b
      · subst hm2
        exact row1_even_unique_at_2b hb heven hF₁ hF₂
      · have hm3 : m = 2 * b + 1 := by omega
        subst hm3
        exact row1_even_unique_at_2b1 hb heven hF₁ hF₂

/-! ## `(1,2)`: unique tour for every `n ≥ 3` (Lemma 4 of Beluhov) -/

/-- `(1,2)` pattern: every tour of `Pi(1,2,n)` (`n ≥ 3`) has long edges all
present and short edges exactly `(0,1)`, `(n-2,n-1)` (Lemma 4). At the first
missing long edge `j`, the initial segment `[0..j+1]` is `E`-closed: the only
candidate crossing edges are the short edge `(j+1,j+2)`, whose absence follows
from the sweep at `j+2` together with the prefix pattern, and long edges
`(i,i+2)`, which never cross (lower endpoint `≤ j` iff upper `≤ j+2`).
This contradicts `not_closed_of_tour`. -/
theorem one_two_pattern_of_tour {n : ℕ} (hn : 3 ≤ n)
    {E : Finset (Sym2 (Fin n))} (hE : IsTour (piGraph 1 2 n) E) (i : ℕ) :
    (indA E 1 i = (if i = 0 ∨ i = n - 2 then 1 else 0)) ∧
      (indB E 2 i = (if i + 2 < n then 1 else 0)) := by
  have hdeg : ∀ v : Fin n, degIn E v = 2 := degEqTwo_of_tour hE
  have hsub : E ⊆ (piGraph 1 2 n).edgeFinset := tour_subset_edgeFinset hE
  have hsweep : ∀ v < n, (if 1 ≤ v then indA E 1 (v - 1) else 0) + indA E 1 v +
      indB E 2 v + (if 2 ≤ v then indB E 2 (v - 2) else 0) = 2 := by
    intro v hv
    have h := row1_sweep_eq (b := 2) hdeg hsub v hv
    omega
  have h1A : ∀ k, indA E 1 k ≤ 1 := fun k => indA_le_one 1 k
  have h1B : ∀ k, indB E 2 k ≤ 1 := fun k => indB_le_one 2 k
  have h0 := hsweep 0 (by omega)
  simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add,
    show ¬ (2 ≤ 0) by omega, if_false, add_zero] at h0
  have hy0 : indA E 1 0 = 1 := by have := h1A 0; have := h1B 0; omega
  have hx0 : indB E 2 0 = 1 := by have := h1A 0; have := h1B 0; omega
  -- Prefix shorts before a long deviation force the pattern y_t = [t=0].
  have hprefix : ∀ j, j + 2 ≤ n → (∀ i < j, i + 2 < n → indB E 2 i = 1) →
      (∀ t < j, indA E 1 t = (if t = 0 then 1 else 0)) ∧
      (j + 2 < n → indB E 2 j = 0 → indA E 1 j = 1 ∧ (j + 3 < n → indA E 1 (j + 1) = 0 ∧ indB E 2 (j + 1) = 0)) := by
    intro j hj2n hpre
    have hmain : ∀ t < j, indA E 1 t = (if t = 0 then 1 else 0) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [if_true]
        exact hy0
      | succ t ih =>
        intro htj
        have ih' := ih (by omega)
        have ht1 : t + 1 ≤ j := by omega
        have htn : t + 1 < n := by omega
        have hv := hsweep (t + 1) htn
        simp only [show (1 ≤ t + 1) by omega, if_true] at hv
        have hsub1 : t + 1 - 1 = t := by omega
        rw [hsub1] at hv
        by_cases ht2 : 2 ≤ t + 1
        · rw [if_pos ht2] at hv
          have hsub2 : t + 1 - 2 = t - 1 := by omega
          rw [hsub2] at hv
          have hxt : indB E 2 (t + 1) ≤ 1 := h1B (t + 1)
          have hyt1 : indA E 1 (t + 1) ≤ 1 := h1A (t + 1)
          by_cases ht0 : t = 0
          · subst ht0
            -- sweep at 1: y0 + y1 + x1 = 2 (guard 2≤1 false, handled below)
            omega
          · have hxpast : indB E 2 (t - 1) = 1 := by
              by_cases htm : t - 1 + 2 < n
              · exact hpre (t - 1) (by omega) htm
              · exfalso; omega
            have hxnext : indB E 2 (t + 1) = 1 := hpre (t + 1) htj (by omega)
            have hyt : indA E 1 t = 0 := by
              rw [ih']
              simp [ht0]
            rw [hyt, hxpast] at hv
            have hgoal : indA E 1 (t + 1) = 0 := by
              rw [hxnext] at hv; omega
            rw [hgoal]
            simp
        · have ht0 : t = 0 := by omega
          subst ht0
          rw [if_neg ht2, add_zero] at hv
          simp only [if_true] at ih'
          rw [ih'] at hv
          have hx1v : indB E 2 1 ≤ 1 := h1B 1
          have hy1v : indA E 1 1 ≤ 1 := h1A 1
          have hx1eq : indB E 2 1 = 1 ∨ n = 3 := by
            by_cases h13 : (1 : ℕ) + 2 < n
            · exact Or.inl (hpre 1 (by omega) h13)
            · unfold indB
              rw [dif_neg h13]
              omega
          rcases hx1eq with hx1eq | hn3
          · have hv' : (1 : ℕ) + indA E 1 1 + indB E 2 1 = 2 := by
              have h := hv
              exact h
            show indA E 1 1 = 0
            omega
          · exfalso
            omega
    refine ⟨hmain, fun _ hj0 => ?_⟩
    have hyj : indA E 1 j = 1 := by
      by_cases hj0' : j = 0
      · subst hj0'
        exact hy0
      · have hv := hsweep j (by omega)
        simp only [show (1 ≤ j) by omega, if_true] at hv
        have hym1 : indA E 1 (j - 1) = (if j - 1 = 0 then 1 else 0) :=
          hmain (j - 1) (by omega)
        by_cases hj2 : 2 ≤ j
        · rw [if_pos hj2] at hv
          have hxpast : indB E 2 (j - 2) = 1 := by
            by_cases hj20 : j = 2
            · subst hj20
              exact hx0
            · exact hpre (j - 2) (by omega) (by omega)
          have hj1 : j - 1 ≠ 0 := by omega
          simp only [hj1, if_false] at hym1
          rw [hym1, hj0, hxpast] at hv
          omega
        · -- j = 1: hv : y0 + y1 + x1 = 2, y0=1, x1=0 (hj0) → y1=1
          have hj1eq : j = 1 := by omega
          subst hj1eq
          rw [if_neg hj2, add_zero] at hv
          simp only [show ((1 : ℕ) - 1) = 0 by omega, if_true] at hym1
          rw [hym1, hj0] at hv
          omega
    refine ⟨hyj, fun hj3 => ?_⟩
    have hv := hsweep (j + 2) (by omega)
    simp only [show (1 ≤ j + 2) by omega, if_true, show (2 ≤ j + 2) by omega, if_true] at hv
    have hs1 : j + 2 - 1 = j + 1 := by omega
    have hs2 : j + 2 - 2 = j := by omega
    rw [hs1, hs2] at hv
    have hj0v : indB E 2 j = 0 := hj0
    have hyjv : indA E 1 j = 1 := hyj
    have hv1 := hsweep (j + 1) (by omega)
    simp only [show (1 ≤ j + 1) by omega, if_true] at hv1
    have hs11 : j + 1 - 1 = j := by omega
    rw [hs11, hyjv] at hv1
    by_cases hj2 : 2 ≤ j + 1
    · rw [if_pos hj2] at hv1
      have hs12 : j + 1 - 2 = j - 1 := by omega
      rw [hs12] at hv1
      have hxpast1 : indB E 2 (j - 1) = 1 ∨ j = 0 := by
        by_cases hj00 : j = 0
        · exact Or.inr hj00
        · refine Or.inl ?_
          by_cases hj1eq : j = 1
          · subst hj1eq
            exact hx0
          · exact hpre (j - 1) (by omega) (by omega)
      rcases hxpast1 with hp1 | hp1
      · rw [hp1] at hv1
        have hxle : indB E 2 (j + 1) ≤ 1 := h1B (j + 1)
        have hyle : indA E 1 (j + 1) ≤ 1 := h1A (j + 1)
        constructor <;> omega
      · subst hp1
        exfalso; omega
    · have hj00 : j = 0 := by omega
      subst hj00
      rw [if_neg hj2, add_zero] at hv1
      have hxle : indB E 2 1 ≤ 1 := h1B 1
      have hyle : indA E 1 1 ≤ 1 := h1A 1
      constructor <;> omega
  -- All long edges present
  have hlong : ∀ k, k + 2 < n → indB E 2 k = 1 := by
    intro k
    by_contra hcon
    push_neg at hcon
    have hex : ∃ k, k + 2 < n ∧ indB E 2 k = 0 := ⟨k, by omega, by have := h1B k; omega⟩
    obtain ⟨j, hj1, hj2, hjmin⟩ : ∃ j, j + 2 < n ∧ indB E 2 j = 0 ∧
        ∀ i < j, i + 2 < n → indB E 2 i = 1 := by
      refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
      intro i hi hik
      by_contra hne
      exact (Nat.find_min hex hi) ⟨hik, by have := h1B i; omega⟩
    have hpre : ∀ i < j, i + 2 < n → indB E 2 i = 1 := hjmin
    obtain ⟨hm, hdev⟩ := hprefix j (by omega) hpre
    obtain ⟨hyj, hyj1raw⟩ := hdev hj1 hj2
    have hj3lt : j + 3 < n := by
      by_contra hgt
      push_neg at hgt
      have hjeq : j + 3 = n := by omega
      have hv := hsweep (n - 1) (by omega)
      have hnm1 : n - 1 - 1 = n - 2 := by omega
      simp only [show (1 ≤ n - 1) by omega, if_true, hnm1] at hv
      rw [if_pos (by omega : 2 ≤ n - 1)] at hv
      have hsub2 : n - 1 - 2 = n - 3 := by omega
      rw [hsub2] at hv
      have hxlast : indB E 2 (n - 1) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ (n - 1 + 2 < n))]
      have hylast : indA E 1 (n - 1) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ (n - 1 + 1 < n))]
      rw [hxlast, hylast] at hv
      have hjn3 : n - 3 = j := by omega
      rw [hjn3, hj2] at hv
      have hle : indA E 1 (n - 2) ≤ 1 := h1A (n - 2)
      omega
    obtain ⟨hyj1, hxj1⟩ := hyj1raw hj3lt
    -- closed initial segment S = [0..j+1]
    set S : Finset (Fin n) := Finset.univ.filter (fun v => v.val ≤ j + 1) with hSdef
    have hneS : S.Nonempty := ⟨⟨0, by omega⟩, by simp [hSdef]⟩
    have hproper : ∃ v : Fin n, v ∉ S := by
      refine ⟨⟨j + 2, by omega⟩, ?_⟩
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hclosed : ∀ u ∈ S, ∀ v, s(u, v) ∈ E → v ∈ S := by
      intro u hu v huv
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have huval : u.val ≤ j + 1 := hu
      have heG : s(u, v) ∈ (piGraph 1 2 n).edgeFinset := hsub huv
      obtain ⟨a, b, heq, hd⟩ := piGraph_diff_of_mem heG
      have hEq : s(a, b) = s(u, v) := heq.symm
      rw [Sym2.eq, Sym2.rel_iff'] at hEq
      have hult : u.val < n := u.isLt
      have hvlt : v.val < n := v.isLt
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · try dsimp only at hd
        rcases hd with hd | hd | hd | hd
        · -- u+1 = v: crossing iff v = j+2 i.e. u = j+1: then edge (j+1,j+2) ∈ E, contra hyj1
          by_cases hvc : v.val ≤ j + 1
          · exact hvc
          · have huv2 : v.val = j + 2 := by omega
            have hu2 : u.val = j + 1 := by omega
            exfalso
            have hmem : s((⟨j + 1, by have hh := hj1; omega⟩ : Fin n), (⟨j + 2, hj1⟩ : Fin n)) ∈ E := by
              have hu' : u = (⟨j + 1, by have hh := hj1; omega⟩ : Fin n) := Fin.ext hu2
              have hv' : v = (⟨j + 2, hj1⟩ : Fin n) := Fin.ext huv2
              have hswap : s(u, v) = s((⟨j + 1, by have hh := hj1; omega⟩ : Fin n), (⟨j + 2, hj1⟩ : Fin n)) :=
                congrArg₂ (fun a b => s(a, b)) hu' hv'
              rw [hswap] at huv
              exact huv
            have h1 : indA E 1 (j + 1) = 1 := (indA_eq_one_iff (by have hh := hj1; omega)).mpr hmem
            omega
        · omega
        · -- u+2 = v: if u ≤ j+1 then v ≤ j+3; crossing v=j+2 means u=j: long edge (j,j+2) ∈ E contra hj2
          by_cases hvc : v.val ≤ j + 1
          · exact hvc
          · have hu2 : u.val = j ∨ u.val = j + 1 := by omega
            exfalso
            rcases hu2 with hu2 | hu2
            · have hmem : s((⟨j, by have hh := hj1; omega⟩ : Fin n), (⟨j + 2, hj1⟩ : Fin n)) ∈ E := by
                have hu' : u = (⟨j, by have hh := hj1; omega⟩ : Fin n) := Fin.ext hu2
                have hv' : v = (⟨j + 2, hj1⟩ : Fin n) := Fin.ext (by dsimp only; omega)
                have hswap : s(u, v) = s((⟨j, by have hh := hj1; omega⟩ : Fin n), (⟨j + 2, hj1⟩ : Fin n)) :=
                  congrArg₂ (fun a b => s(a, b)) hu' hv'
                rw [hswap] at huv
                exact huv
              have h1 : indB E 2 j = 1 := (indB_eq_one_iff (by omega)).mpr hmem
              omega
            · have hmem : s((⟨j + 1, by have hh := hj1; omega⟩ : Fin n), (⟨j + 3, hj3lt⟩ : Fin n)) ∈ E := by
                have hu' : u = (⟨j + 1, by have hh := hj1; omega⟩ : Fin n) := Fin.ext hu2
                have hv' : v = (⟨j + 3, hj3lt⟩ : Fin n) := Fin.ext (by dsimp only; omega)
                have hswap : s(u, v) = s((⟨j + 1, by have hh := hj1; omega⟩ : Fin n), (⟨j + 3, hj3lt⟩ : Fin n)) :=
                  congrArg₂ (fun a b => s(a, b)) hu' hv'
                rw [hswap] at huv
                exact huv
              have h1 : indB E 2 (j + 1) = 1 := (indB_eq_one_iff (by have hh := hj3lt; omega)).mpr hmem
              omega
        · omega
      · -- swapped: (a,b) = (v,u); diffs become v+1=u, u+1=v, v+2=u, u+2=v
        try dsimp only at hd
        rcases hd with hd | hd | hd | hd
        · omega
        · by_cases hvc : v.val ≤ j + 1
          · exact hvc
          · exfalso
            have huv2 : v.val = j + 2 := by omega
            have hu2 : u.val = j + 1 := by omega
            have hmem : s((⟨j + 1, by have hh := hj1; omega⟩ : Fin n), (⟨j + 2, hj1⟩ : Fin n)) ∈ E := by
              have hu' : u = (⟨j + 1, by have hh := hj1; omega⟩ : Fin n) := Fin.ext hu2
              have hv' : v = (⟨j + 2, hj1⟩ : Fin n) := Fin.ext huv2
              have hswap : s(u, v) = s((⟨j + 1, by have hh := hj1; omega⟩ : Fin n), (⟨j + 2, hj1⟩ : Fin n)) :=
                congrArg₂ (fun a b => s(a, b)) hu' hv'
              rw [hswap] at huv
              exact huv
            have h1 : indA E 1 (j + 1) = 1 := (indA_eq_one_iff (by have hh := hj1; omega)).mpr hmem
            omega
        · omega
        · by_cases hvc : v.val ≤ j + 1
          · exact hvc
          · exfalso
            have hu2 : u.val = j ∨ u.val = j + 1 := by omega
            rcases hu2 with hu2 | hu2
            · have hmem : s((⟨j, by have hh := hj1; omega⟩ : Fin n), (⟨j + 2, hj1⟩ : Fin n)) ∈ E := by
                have hu' : u = (⟨j, by have hh := hj1; omega⟩ : Fin n) := Fin.ext hu2
                have hv' : v = (⟨j + 2, hj1⟩ : Fin n) := Fin.ext (by dsimp only; omega)
                have hswap : s(u, v) = s((⟨j, by have hh := hj1; omega⟩ : Fin n), (⟨j + 2, hj1⟩ : Fin n)) :=
                  congrArg₂ (fun a b => s(a, b)) hu' hv'
                rw [hswap] at huv
                exact huv
              have h1 : indB E 2 j = 1 := (indB_eq_one_iff (by omega)).mpr hmem
              omega
            · have hmem : s((⟨j + 1, by have hh := hj1; omega⟩ : Fin n), (⟨j + 3, hj3lt⟩ : Fin n)) ∈ E := by
                have hu' : u = (⟨j + 1, by have hh := hj1; omega⟩ : Fin n) := Fin.ext hu2
                have hv' : v = (⟨j + 3, hj3lt⟩ : Fin n) := Fin.ext (by dsimp only; omega)
                have hswap : s(u, v) = s((⟨j + 1, by have hh := hj1; omega⟩ : Fin n), (⟨j + 3, hj3lt⟩ : Fin n)) :=
                  congrArg₂ (fun a b => s(a, b)) hu' hv'
                rw [hswap] at huv
                exact huv
              have h1 : indB E 2 (j + 1) = 1 := (indB_eq_one_iff (by have hh := hj3lt; omega)).mpr hmem
              omega
    exact not_closed_of_tour hE hneS hproper hclosed
  -- Short pattern: prefix up to n-3 gives zeros; right end forced
  constructor
  · by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos (by omega : (0 : ℕ) = 0 ∨ 0 = n - 2)]
      have hpre : ∀ k < n - 2, k + 2 < n → indB E 2 k = 1 := fun k _ hk => hlong k hk
      have h0v : indA E 1 0 = (if (0 : ℕ) = 0 then 1 else 0) :=
        (hprefix (n - 2) (by omega) hpre).1 0 (by omega)
      simp only [if_true] at h0v
      exact h0v
    · by_cases hilast : i = n - 2
      · subst hilast
        rw [if_pos (by omega : n - 2 = 0 ∨ n - 2 = n - 2)]
        have hv := hsweep (n - 1) (by omega)
        have hnm1 : n - 1 - 1 = n - 2 := by omega
        have hnm2 : (2 ≤ n - 1) := by omega
        simp only [show (1 ≤ n - 1) by omega, if_true, hnm1] at hv
        rw [if_pos hnm2] at hv
        have hsub2 : n - 1 - 2 = n - 3 := by omega
        rw [hsub2] at hv
        have hxlast : indB E 2 (n - 1) = 0 := by
          unfold indB
          rw [dif_neg (by omega : ¬ (n - 1 + 2 < n))]
        rw [hxlast] at hv
        have hxnm3 : indB E 2 (n - 3) = 1 := by
          by_cases hn3 : 3 ≤ n
          · by_cases hcase : n = 3
            · subst hcase
              simp [hx0]
            · exact hlong (n - 3) (by omega)
          · omega
        rw [hxnm3] at hv
        have hylast : indA E 1 (n - 1) = 0 := by
          unfold indA
          rw [dif_neg (by omega : ¬ (n - 1 + 1 < n))]
        rw [hylast] at hv
        have hle : indA E 1 (n - 2) ≤ 1 := h1A (n - 2)
        omega
      · rw [if_neg (by omega : ¬ (i = 0 ∨ i = n - 2))]
        by_cases hin : i + 1 < n
        · have hpre : ∀ k < i, k + 2 < n → indB E 2 k = 1 := fun k _ hk => hlong k hk
          have hmi : indA E 1 i = (if i = 0 then 1 else 0) :=
            (hprefix (i + 1) (show i + 1 + 2 ≤ n by omega) (fun k hk hik => hlong k hik)).1 i (by omega)
          rw [hmi]
          simp [hi0]
        · unfold indA
          rw [dif_neg (by omega : ¬ (i + 1 < n))]
  · by_cases hi2 : i + 2 < n
    · rw [if_pos hi2]
      exact hlong i hi2
    · rw [if_neg hi2]
      unfold indB
      rw [dif_neg hi2]

/-- Left-to-right induction (Lemma 4 of Beluhov): for `b = 2` every tour edge set is
forced vertex by vertex (short edges `0-1`, `(n-2)-(n-1)`, all long edges). -/
theorem one_two_unique_induction (n : ℕ) (hn : 3 ≤ n)
    {E₁ E₂ : Finset (Sym2 (Fin n))}
    (h₁ : IsTour (piGraph 1 2 n) E₁) (h₂ : IsTour (piGraph 1 2 n) E₂) :
    E₁ = E₂ := by
  apply edgeSet_eq_of_ind_eq (tour_subset_edgeFinset h₁) (tour_subset_edgeFinset h₂)
  intro i
  have hp1 := one_two_pattern_of_tour hn h₁ i
  have hp2 := one_two_pattern_of_tour hn h₂ i
  rw [hp1.1, hp2.1, hp1.2, hp2.2]
  exact ⟨rfl, rfl⟩


/-- `(1,2)`: `muVar 1 2 = ⊤`, via `Leaper_Bridge.muVar_eq_top_of_unique_all`. -/
theorem muVar_one_two_aux : muVar 1 2 = ⊤ := by
  apply muVar_eq_top_of_unique_all
  intro m F₁ F₂ hF₁ hF₂
  by_cases hm : 3 ≤ m
  · exact one_two_unique_induction m hm hF₁ hF₂
  · -- no tour for m < 3: Hamiltonian cycle length = m but >= 3
    obtain ⟨v, p, hp, -⟩ := hF₁
    have hlen : p.length = m := by
      have h := hp.length_eq
      rwa [Fintype.card_fin] at h
    have h3 : 3 ≤ p.length := hp.isCycle.isCircuit.three_le_length
    omega

end Leaper
