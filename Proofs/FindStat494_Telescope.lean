import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Telescoping algebra in `ZMod 31` for the simplex weights.

For a list `es` of exponents, `simplexValFrom acc es` is the product
`∏_k (acc + (e_0+1) + ... + (e_k+1))^{-1}` (with the convention that the
reciprocal of `0` or of a multiple of `31` is `0`, via the table `invTab`).
Inserting a new exponent `e` into `es` at slot `k` produces terms that
telescope: `(e+1) * term_{j+1} = Φ_{j+1} - Φ_j`, where the potential is
`Φ_j = F(take j) * Ffrom(A_j + e + 1, drop j)`.
-/

namespace FindStat494

/-- Reciprocal table in `ZMod 31`: `invTab s` is the multiplicative inverse
of `s` for `1 ≤ s ≤ 30`, and `0` otherwise. -/
def invTab : ℕ → ZMod 31
  | 1 => 1 | 2 => 16 | 3 => 21 | 4 => 8 | 5 => 25
  | 6 => 26 | 7 => 9 | 8 => 4 | 9 => 7 | 10 => 28
  | 11 => 17 | 12 => 13 | 13 => 12 | 14 => 20 | 15 => 29
  | 16 => 2 | 17 => 11 | 18 => 19 | 19 => 18 | 20 => 14
  | 21 => 3 | 22 => 24 | 23 => 27 | 24 => 22 | 25 => 5
  | 26 => 6 | 27 => 23 | 28 => 10 | 29 => 15 | 30 => 30
  | _ => 0

theorem mul_invTab {s : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ 30) :
    (s : ZMod 31) * invTab s = 1 := by
  interval_cases s <;> decide

theorem invTab_mul {s : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ 30) :
    invTab s * (s : ZMod 31) = 1 := by
  rw [mul_comm]; exact mul_invTab h1 h2

theorem natCast_ne_zero_zmod31 {s : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ 30) :
    (s : ZMod 31) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Partial fraction identity: `1/A - 1/(A+e+1) = (e+1)/(A(A+e+1))`. -/
theorem invTab_sub_invTab {A e : ℕ} (hA1 : 1 ≤ A) (hA2 : A + e + 1 ≤ 30) :
    invTab A - invTab (A + e + 1)
      = (e + 1 : ZMod 31) * invTab A * invTab (A + e + 1) := by
  have h1 : (1 : ℕ) ≤ A + e + 1 := by omega
  have h2 := mul_invTab hA1 (show A ≤ 30 by omega)
  have h3 := mul_invTab h1 hA2
  calc invTab A - invTab (A + e + 1)
      = invTab A * (((A + e + 1 : ℕ) : ZMod 31) * invTab (A + e + 1))
        - ((A : ZMod 31) * invTab A) * invTab (A + e + 1) := by
          rw [h2, h3]; ring
    _ = (((A + e + 1 : ℕ) : ZMod 31) - (A : ZMod 31))
        * invTab A * invTab (A + e + 1) := by ring
    _ = (e + 1 : ZMod 31) * invTab A * invTab (A + e + 1) := by
          push_cast; ring

/-- The simplex weight with starting accumulator `acc`. -/
def simplexValFrom (acc : ℕ) : List ℕ → ZMod 31
  | [] => 1
  | e :: rest => invTab (acc + e + 1) * simplexValFrom (acc + e + 1) rest

/-- The simplex weight of an exponent list. -/
def simplexVal (es : List ℕ) : ZMod 31 :=
  simplexValFrom 0 es

theorem simplexValFrom_cons (acc x : ℕ) (rest : List ℕ) :
    simplexValFrom acc (x :: rest)
      = invTab (acc + x + 1) * simplexValFrom (acc + x + 1) rest := rfl

/-- Total weight `∑ (e_i + 1)` of a list. -/
def weights (l : List ℕ) : ℕ := l.sum + l.length

theorem weights_cons (x : ℕ) (l : List ℕ) :
    weights (x :: l) = (x + 1) + weights l := by
  simp [weights]; omega

theorem simplexValFrom_append (acc : ℕ) (l₁ l₂ : List ℕ) :
    simplexValFrom acc (l₁ ++ l₂)
      = simplexValFrom acc l₁ * simplexValFrom (acc + weights l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => simp [simplexValFrom, weights]
  | cons x l₁ ih =>
    rw [List.cons_append, simplexValFrom_cons, simplexValFrom_cons, ih, weights_cons]
    have hacc : acc + x + 1 + weights l₁ = acc + ((x + 1) + weights l₁) := by omega
    rw [hacc]
    ring

theorem simplexVal_append (l₁ l₂ : List ℕ) :
    simplexVal (l₁ ++ l₂) = simplexVal l₁ * simplexValFrom (weights l₁) l₂ := by
  simpa [simplexVal] using simplexValFrom_append 0 l₁ l₂

/-- The telescoping potential at slot `j`. -/
def phiVal (acc : ℕ) (es : List ℕ) (e j : ℕ) : ZMod 31 :=
  simplexValFrom acc (es.take j)
    * simplexValFrom (acc + weights (es.take j) + e + 1) (es.drop j)

theorem phiVal_zero (acc : ℕ) (es : List ℕ) (e : ℕ) :
    phiVal acc es e 0 = simplexValFrom (acc + e + 1) es := by
  simp [phiVal, weights, simplexValFrom]

theorem phiVal_length (acc : ℕ) (es : List ℕ) (e : ℕ) :
    phiVal acc es e es.length = simplexValFrom acc es := by
  simp [phiVal, simplexValFrom]

theorem phiVal_succ_cons (acc x : ℕ) (es : List ℕ) (e j : ℕ) :
    phiVal acc (x :: es) e (j + 1)
      = invTab (acc + x + 1) * phiVal (acc + x + 1) es e j := by
  unfold phiVal
  rw [List.drop_succ_cons]
  have htake : (x :: es).take (j + 1) = x :: (es.take j) := List.take_succ_cons ..
  rw [htake]
  change simplexValFrom acc (x :: es.take j)
      * simplexValFrom (acc + weights (x :: es.take j) + e + 1) (es.drop j)
    = invTab (acc + x + 1)
      * (simplexValFrom (acc + x + 1) (es.take j)
        * simplexValFrom (acc + x + 1 + weights (es.take j) + e + 1) (es.drop j))
  rw [simplexValFrom_cons, weights_cons]
  have hacc : acc + (x + 1 + weights (es.take j)) + e + 1
      = acc + x + 1 + weights (es.take j) + e + 1 := by omega
  rw [hacc]
  ring

/-- One-step telescoping identity. -/
theorem phiVal_step {acc : ℕ} {es : List ℕ} {e j : ℕ}
    (hj : j < es.length)
    (hbound : acc + weights es + e + 1 ≤ 30) :
    (e + 1 : ZMod 31) * simplexValFrom acc (es.insertIdx (j + 1) e)
      = phiVal acc es e (j + 1) - phiVal acc es e j := by
  induction es generalizing acc j with
  | nil => simp at hj
  | cons x es ih =>
    cases j with
    | zero =>
      have h1 : (x :: es).insertIdx 1 e = x :: e :: es := rfl
      rw [h1, phiVal_succ_cons, phiVal_zero, phiVal_zero]
      rw [simplexValFrom_cons, simplexValFrom_cons, simplexValFrom_cons]
      have hA1 : 1 ≤ acc + x + 1 := by omega
      have hA2 : acc + x + 1 + e + 1 ≤ 30 := by
        have hw : weights (x :: es) = (x + 1) + weights es := weights_cons x es
        omega
      have hpf := invTab_sub_invTab (A := acc + x + 1) (e := e) hA1 hA2
      have heq : acc + e + 1 + x + 1 = acc + x + 1 + e + 1 := by omega
      rw [heq]
      calc (e + 1 : ZMod 31)
            * (invTab (acc + x + 1)
              * (invTab (acc + x + 1 + e + 1)
                * simplexValFrom (acc + x + 1 + e + 1) es))
          = ((e + 1 : ZMod 31) * invTab (acc + x + 1)
              * invTab (acc + x + 1 + e + 1))
            * simplexValFrom (acc + x + 1 + e + 1) es := by ring
        _ = (invTab (acc + x + 1) - invTab (acc + x + 1 + e + 1))
            * simplexValFrom (acc + x + 1 + e + 1) es := by rw [hpf]
        _ = invTab (acc + x + 1) * simplexValFrom (acc + x + 1 + e + 1) es
            - invTab (acc + x + 1 + e + 1)
              * simplexValFrom (acc + x + 1 + e + 1) es := by ring
    | succ j =>
      have hj' : j < es.length := by
        simp only [List.length_cons] at hj; omega
      have hb' : acc + x + 1 + weights es + e + 1 ≤ 30 := by
        have hw : weights (x :: es) = (x + 1) + weights es := weights_cons x es
        omega
      have hstep := ih hj' hb'
      have hins : (x :: es).insertIdx (j + 1 + 1) e
          = x :: (es.insertIdx (j + 1) e) := rfl
      rw [hins, simplexValFrom_cons, phiVal_succ_cons, phiVal_succ_cons]
      have hm := congrArg (fun z : ZMod 31 => invTab (acc + x + 1) * z) hstep
      simp only [mul_sub] at hm
      have e1 : (e + 1 : ZMod 31)
            * (invTab (acc + x + 1) * simplexValFrom (acc + x + 1) (es.insertIdx (j + 1) e))
          = invTab (acc + x + 1)
            * ((e + 1 : ZMod 31) * simplexValFrom (acc + x + 1) (es.insertIdx (j + 1) e)) := by
        ring
      rw [e1, hstep]
      ring

/-- The potential at slot `j` equals the simplex weight of `es` with entry
`j` increased by `e + 1`. -/
theorem phiVal_eq_simplexValFrom_mod (acc : ℕ) (es : List ℕ) (e j : ℕ)
    (hj : j < es.length) :
    phiVal acc es e j
      = simplexValFrom acc (es.set j (es.get ⟨j, hj⟩ + (e + 1))) := by
  induction es generalizing acc j with
  | nil => simp at hj
  | cons x es ih =>
    cases j with
    | zero =>
      rw [phiVal_zero]
      have hg : (x :: es).get ⟨0, hj⟩ = x := rfl
      rw [hg, List.set_cons_zero, simplexValFrom_cons, simplexValFrom_cons]
      have hacc : acc + e + 1 + x + 1 = acc + (x + (e + 1)) + 1 := by omega
      rw [hacc]
    | succ j =>
      have hj' : j < es.length := by
        simp only [List.length_cons] at hj; omega
      rw [phiVal_succ_cons]
      have hg : (x :: es).get ⟨j + 1, hj⟩ = es.get ⟨j, hj'⟩ := rfl
      have hset : (x :: es).set (j + 1) ((x :: es).get ⟨j + 1, hj⟩ + (e + 1))
          = x :: (es.set j (es.get ⟨j, hj'⟩ + (e + 1))) := by
        rw [hg, List.set_cons_succ]
      rw [hset, simplexValFrom_cons, ih (acc + x + 1) j hj']

/-- Product of the reciprocal table over a range. -/
theorem simplexValFrom_replicate (acc n : ℕ) :
    simplexValFrom acc (List.replicate n 0)
      = ∏ k ∈ Finset.range n, invTab (acc + k + 1) := by
  induction n generalizing acc with
  | zero => simp [simplexValFrom]
  | succ n ih =>
    rw [List.replicate_succ, simplexValFrom_cons, ih (acc := acc + 0 + 1),
      Finset.prod_range_succ', mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    congr 1
    omega

/-- The simplex weight of the zero list times the factorial is `1`, for
`n ≤ 30`. -/
theorem simplexVal_replicate_mul_factorial {n : ℕ} (hn : n ≤ 30) :
    simplexVal (List.replicate n 0) * ((Nat.factorial n : ℕ) : ZMod 31) = 1 := by
  have prod_eq : ∀ m : ℕ, m ≤ 30 →
      (∏ k ∈ Finset.range m, invTab (k + 1)) * ((Nat.factorial m : ℕ) : ZMod 31) = 1 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ 30 := by omega
      have ih' := ih hm'
      rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
      have hmul := invTab_mul (s := m + 1) (by omega) (by omega)
      calc (∏ k ∈ Finset.range m, invTab (k + 1)) * invTab (m + 1)
            * (((m + 1 : ℕ) : ZMod 31) * ((Nat.factorial m : ℕ) : ZMod 31))
          = ((∏ k ∈ Finset.range m, invTab (k + 1)) * ((Nat.factorial m : ℕ) : ZMod 31))
            * (invTab (m + 1) * ((m + 1 : ℕ) : ZMod 31)) := by ring
        _ = 1 := by rw [ih', hmul, mul_one]
  unfold simplexVal
  rw [simplexValFrom_replicate]
  have hpe := prod_eq n hn
  convert hpe using 2
  apply Finset.prod_congr rfl
  intro k _
  congr 1
  omega

/-- The sign factor product over a Finset of thresholds. -/
def threshSign (B : Finset ℕ) (pos : ℕ → ℕ) (k : ℕ) : ZMod 31 :=
  ∏ j ∈ B, (if pos j < k then (-1 : ZMod 31) else 1)

theorem threshSign_succ {B : Finset ℕ} {pos : ℕ → ℕ} {U : ℕ}
    (hinj : Set.InjOn pos B) :
    threshSign B pos (U + 1)
      = threshSign B pos U * (if U ∈ B.image pos then (-1 : ZMod 31) else 1) := by
  unfold threshSign
  have hfact : ∀ j ∈ B,
      (if pos j < U + 1 then (-1 : ZMod 31) else 1)
        = (if pos j < U then (-1 : ZMod 31) else 1)
          * (if pos j = U then (-1 : ZMod 31) else 1) := by
    intro j _
    by_cases h1 : pos j < U
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega)]; norm_num
    · by_cases h2 : pos j = U
      · rw [if_pos (by omega), if_neg h1, if_pos h2]; norm_num
      · rw [if_neg (by omega), if_neg h1, if_neg h2]; norm_num
  rw [Finset.prod_congr rfl hfact, Finset.prod_mul_distrib]
  congr 1
  have hcard : (B.filter (fun j => pos j = U)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    apply hinj ha.1 hb.1
    rw [ha.2, hb.2]
  have hprod : (∏ j ∈ B, (if pos j = U then (-1 : ZMod 31) else 1))
      = (-1 : ZMod 31) ^ (B.filter (fun j => pos j = U)).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not B (fun j => pos j = U)]
    have h1 : (∏ j ∈ B.filter (fun j => pos j = U),
        (if pos j = U then (-1 : ZMod 31) else 1))
        = ∏ _j ∈ B.filter (fun j => pos j = U), (-1 : ZMod 31) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [Finset.mem_filter] at hj
      rw [if_pos hj.2]
    have h2 : (∏ j ∈ B.filter (fun j => ¬pos j = U),
        (if pos j = U then (-1 : ZMod 31) else 1)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp only [Finset.mem_filter] at hj
      rw [if_neg hj.2]
    rw [h1, h2, mul_one, Finset.prod_const]
  rw [hprod]
  by_cases hU : U ∈ B.image pos
  · rw [if_pos hU]
    have hcard1 : (B.filter (fun j => pos j = U)).card = 1 := by
      obtain ⟨j0, hj0, hpos⟩ := Finset.mem_image.mp hU
      have hfilter : B.filter (fun j => pos j = U) = {j0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro ⟨hxB, hxpos⟩
          apply hinj hxB hj0
          rw [hxpos, hpos]
        · intro hx
          rw [hx]
          exact ⟨hj0, hpos⟩
      rw [hfilter, Finset.card_singleton]
    rw [hcard1, pow_one]
  · rw [if_neg hU]
    have hempty : B.filter (fun j => pos j = U) = ∅ := by
      rw [Finset.filter_false_of_mem]
      intro j hjB hjpos
      exact hU (Finset.mem_image.mpr ⟨j, hjB, hjpos⟩)
    rw [hempty, Finset.card_empty, pow_zero]

/-- Summation-by-parts telescope over a threshold sign. -/
theorem telescope_sum_aux {es : List ℕ} {a : ℕ} {B : Finset ℕ} {pos : ℕ → ℕ}
    (hbound : weights es + a + 1 ≤ 30)
    (hinj : Set.InjOn pos B) :
    ∀ U : ℕ, U ≤ es.length →
      (a + 1 : ZMod 31)
          * (∑ k ∈ Finset.range (U + 1),
              threshSign B pos k * simplexValFrom 0 (es.insertIdx k a))
        = threshSign B pos U * phiVal 0 es a U
          + ∑ j ∈ B.filter (fun j => pos j < U),
              2 * threshSign B pos (pos j) * phiVal 0 es a (pos j) := by
  intro U hU
  induction U with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    have hterm0 : simplexValFrom 0 (es.insertIdx 0 a)
        = invTab (a + 1) * phiVal 0 es a 0 := by
      rw [phiVal_zero, List.insertIdx_zero, simplexValFrom_cons, Nat.zero_add]
    have ha1 : a + 1 ≤ 30 := by
      have : weights es ≥ 0 := Nat.zero_le _
      omega
    have hmul := mul_invTab (s := a + 1) (by omega) ha1
    rw [hterm0]
    have hfilter : B.filter (fun j => pos j < 0) = ∅ := by
      rw [Finset.filter_false_of_mem]
      intro j _ hj
      omega
    rw [hfilter, Finset.sum_empty, add_zero]
    calc (a + 1 : ZMod 31) * (threshSign B pos 0 * (invTab (a + 1) * phiVal 0 es a 0))
        = threshSign B pos 0 * (((a + 1 : ℕ) : ZMod 31) * invTab (a + 1))
          * phiVal 0 es a 0 := by push_cast; ring
      _ = threshSign B pos 0 * phiVal 0 es a 0 := by rw [hmul]; ring
  | succ U ih =>
    have hU' : U ≤ es.length := by omega
    have ih' := ih hU'
    have hUlt : U < es.length := by omega
    rw [Finset.sum_range_succ]
    have hstep : (a + 1 : ZMod 31) * simplexValFrom 0 (es.insertIdx (U + 1) a)
        = phiVal 0 es a (U + 1) - phiVal 0 es a U := by
      have h := phiVal_step (acc := 0) (es := es) (e := a) (j := U) hUlt (by omega)
      simpa using h
    have hsg := threshSign_succ (B := B) (pos := pos) (U := U) hinj
    -- The filter grows exactly by the elements with `pos j = U`.
    have hgrow : (∑ j ∈ B.filter (fun j => pos j < U + 1),
            2 * threshSign B pos (pos j) * phiVal 0 es a (pos j))
        = (∑ j ∈ B.filter (fun j => pos j < U),
            2 * threshSign B pos (pos j) * phiVal 0 es a (pos j))
          + (if U ∈ B.image pos then
              2 * threshSign B pos U * phiVal 0 es a U else 0) := by
      have hsub : B.filter (fun j => pos j < U) ⊆ B.filter (fun j => pos j < U + 1) := by
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, by omega⟩
      have hdiff : B.filter (fun j => pos j < U + 1)
          = (B.filter (fun j => pos j < U)) ∪ (B.filter (fun j => pos j = U)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · intro ⟨hxB, hxlt⟩
          by_cases h : pos x < U
          · exact Or.inl ⟨hxB, h⟩
          · exact Or.inr ⟨hxB, by omega⟩
        · intro h
          rcases h with ⟨hxB, h1⟩ | ⟨hxB, h1⟩
          · exact ⟨hxB, by omega⟩
          · exact ⟨hxB, by omega⟩
      have hdisj : Disjoint (B.filter (fun j => pos j < U))
          (B.filter (fun j => pos j = U)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2
        omega
      rw [hdiff, Finset.sum_union hdisj]
      congr 1
      by_cases hU2 : U ∈ B.image pos
      · rw [if_pos hU2]
        obtain ⟨j0, hj0, hpos0⟩ := Finset.mem_image.mp hU2
        have hfilter : B.filter (fun j => pos j = U) = {j0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ⟨hxB, hxpos⟩
            apply hinj hxB hj0
            rw [hxpos, hpos0]
          · intro hx
            rw [hx]
            exact ⟨hj0, hpos0⟩
        rw [hfilter, Finset.sum_singleton, hpos0]
      · rw [if_neg hU2]
        have hempty : B.filter (fun j => pos j = U) = ∅ := by
          rw [Finset.filter_false_of_mem]
          intro j hjB hjpos
          exact hU2 (Finset.mem_image.mpr ⟨j, hjB, hjpos⟩)
        rw [hempty, Finset.sum_empty]
    rw [hgrow, mul_add]
    have e1 : (a + 1 : ZMod 31)
          * (threshSign B pos (U + 1) * simplexValFrom 0 (es.insertIdx (U + 1) a))
        = threshSign B pos (U + 1) * (phiVal 0 es a (U + 1) - phiVal 0 es a U) := by
      calc (a + 1 : ZMod 31)
            * (threshSign B pos (U + 1) * simplexValFrom 0 (es.insertIdx (U + 1) a))
          = threshSign B pos (U + 1)
            * ((a + 1 : ZMod 31) * simplexValFrom 0 (es.insertIdx (U + 1) a)) := by ring
        _ = threshSign B pos (U + 1) * (phiVal 0 es a (U + 1) - phiVal 0 es a U) := by
            rw [hstep]
    rw [e1, ih', hsg]
    by_cases hU2 : U ∈ B.image pos
    · rw [if_pos hU2, if_pos hU2]
      ring
    · rw [if_neg hU2, if_neg hU2]
      ring

/-- The full telescope identity at `U = es.length`. -/
theorem telescope_sum {es : List ℕ} {a : ℕ} {B : Finset ℕ} {pos : ℕ → ℕ}
    (hbound : weights es + a + 1 ≤ 30)
    (hinj : Set.InjOn pos B)
    (hpos : ∀ j ∈ B, pos j < es.length) :
    (a + 1 : ZMod 31)
        * (∑ k ∈ Finset.range (es.length + 1),
            threshSign B pos k * simplexValFrom 0 (es.insertIdx k a))
      = (∑ j ∈ B, 2 * threshSign B pos (pos j) * phiVal 0 es a (pos j))
        + (-1 : ZMod 31) ^ B.card * simplexValFrom 0 es := by
  have h := telescope_sum_aux (es := es) (a := a) (B := B) (pos := pos) hbound hinj
    es.length le_rfl
  rw [phiVal_length] at h
  have hfilter : B.filter (fun j => pos j < es.length) = B := by
    rw [Finset.filter_true_of_mem]
    intro j hj
    exact hpos j hj
  rw [hfilter] at h
  have hsg : threshSign B pos es.length = (-1 : ZMod 31) ^ B.card := by
    unfold threshSign
    rw [← Finset.prod_const (-1 : ZMod 31)]
    apply Finset.prod_congr rfl
    intro j hj
    rw [if_pos (hpos j hj)]
  rw [hsg] at h
  exact h.trans (add_comm _ _)

end FindStat494
