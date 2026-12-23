import Proofs.LehmerEdge_Formula

/-!
An integer version of the window sum that the kernel can evaluate.

The numbers `G t N b` for fixed `t` and `N` form a row; consecutive rows are
related by an addition of neighbours. `edgeZ` evaluates the window sum from two
rows for each `t`, with the common factorials removed.
-/

namespace LehmerHomomesy

open Finset

def sgt (t : ℕ) : ℤ := if t % 2 = 0 then 1 else -1

theorem sgt_eq (t : ℕ) : sgt t = (-1) ^ t := by
  unfold sgt
  split_ifs with h
  · rw [(Nat.even_iff.2 h).neg_one_pow]
  · rw [(Nat.odd_iff.2 (by omega)).neg_one_pow]

/-- `(t + 1) (t + 2) ⋯ (t + N)`. -/
def asc (t : ℕ) : ℕ → ℕ
  | 0 => 1
  | N + 1 => asc t N * (t + N + 1)

theorem asc_shift (t N : ℕ) : asc t (N + 1) = (t + 1) * asc (t + 1) N := by
  induction N with
  | zero => simp [asc]
  | succ N ih => rw [asc, ih, asc]; ring

theorem GA_eq (t : ℕ) : ∀ N, (N.factorial : ℤ) * GA t N = t.factorial * asc t N := by
  induction t with
  | zero =>
    intro N
    have : asc 0 N = N.factorial := by
      induction N with
      | zero => rfl
      | succ N ih => rw [asc, ih, Nat.factorial_succ]; ring
    simp [GA, this]
  | succ t ih =>
    intro N
    have h := ih (N + 1)
    rw [asc_shift, Nat.factorial_succ] at h
    rw [GA, Nat.factorial_succ t]
    push_cast at h ⊢
    linear_combination h

/-- Next row: neighbours are added, and the last entry is prescribed. -/
def rowStep (c last : ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => [last]
  | prev, x :: xs => c * (x + prev) :: rowStep c last x xs

theorem rowStep_length (c last : ℤ) : ∀ (xs : List ℤ) (prev : ℤ),
    (rowStep c last prev xs).length = xs.length + 1
  | [], _ => rfl
  | x :: xs, prev => by rw [rowStep, List.length_cons, rowStep_length c last xs, List.length_cons]

theorem rowStep_last (c last : ℤ) : ∀ (xs : List ℤ) (prev : ℤ),
    (rowStep c last prev xs).getD xs.length 0 = last
  | [], _ => rfl
  | x :: xs, prev => by
    rw [rowStep, List.length_cons, List.getD_cons_succ]
    exact rowStep_last c last xs x

theorem rowStep_getD (c last : ℤ) : ∀ (xs : List ℤ) (prev : ℤ) (i : ℕ), i < xs.length →
    (rowStep c last prev xs).getD i 0 =
      c * (xs.getD i 0 + if i = 0 then prev else xs.getD (i - 1) 0)
  | [], _, i, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, prev, 0, _ => rfl
  | x :: xs, prev, i + 1, h => by
    rw [rowStep, List.getD_cons_succ, List.getD_cons_succ,
      rowStep_getD c last xs x i (Nat.lt_of_succ_lt_succ h), if_neg (Nat.succ_ne_zero i),
      Nat.add_sub_cancel]
    cases i with
    | zero => rfl
    | succ i => rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, List.getD_cons_succ]

/-- The row `N! 2^N G t N b / t!`, `b ≤ N`. -/
def rowQ (t : ℕ) : ℕ → List ℤ
  | 0 => [sgt t]
  | N + 1 => rowStep ((N + 1 : ℕ) : ℤ) (sgt t * ((2 ^ (N + 1) * asc t (N + 1) : ℕ) : ℤ))
      ((2 ^ N * asc t N : ℕ) : ℤ) (rowQ t N)

theorem rowQ_length (t : ℕ) : ∀ N, (rowQ t N).length = N + 1
  | 0 => rfl
  | N + 1 => by rw [rowQ, rowStep_length, rowQ_length t N]

theorem rowQ_spec (t : ℕ) : ∀ N b, b ≤ N →
    ((N.factorial * 2 ^ N : ℕ) : ℤ) * G t N b = t.factorial * (rowQ t N).getD b 0 := by
  intro N
  induction N with
  | zero =>
    intro b hb
    obtain rfl : b = 0 := by omega
    have h := GA_eq t 0
    rw [G_self]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, asc, mul_one] at h
    simp [rowQ, sgt_eq, h, mul_comm]
  | succ N ih =>
    intro b hb
    have hA := GA_eq t N
    have hl := rowQ_length t N
    rcases Nat.lt_or_ge b (N + 1) with h | h
    · rw [rowQ, rowStep_getD _ _ _ _ _ (by rw [hl]; exact h)]
      have h1 := ih b (by omega)
      cases b with
      | zero =>
        have h2 := two_G_zero t N
        rw [if_pos rfl, Nat.factorial_succ, pow_succ]
        push_cast at h1 ⊢
        linear_combination (N + 1 : ℤ) * h1 + (N + 1 : ℤ) * 2 ^ N * hA +
          (N + 1 : ℤ) * N.factorial * 2 ^ N * h2
      | succ b =>
        have h2 := two_G_succ t N b
        have h3 := ih b (by omega)
        rw [if_neg (Nat.succ_ne_zero b), Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
        push_cast at h1 h3 ⊢
        linear_combination (N + 1 : ℤ) * h1 + (N + 1 : ℤ) * h3 +
          (N + 1 : ℤ) * N.factorial * 2 ^ N * h2
    · obtain rfl : b = N + 1 := by omega
      have h1 := GA_eq t (N + 1)
      have hlast : (rowQ t (N + 1)).getD (N + 1) 0 =
          sgt t * ((2 ^ (N + 1) * asc t (N + 1) : ℕ) : ℤ) := by
        have h := rowStep_last ((N + 1 : ℕ) : ℤ) (sgt t * ((2 ^ (N + 1) * asc t (N + 1) : ℕ) : ℤ))
          (rowQ t N) ((2 ^ N * asc t N : ℕ) : ℤ)
        rw [hl] at h
        exact h
      rw [hlast, G_self, sgt_eq]
      push_cast at h1 ⊢
      linear_combination (-1 : ℤ) ^ t * 2 ^ (N + 1) * h1

/-! ### Values of single letters -/

theorem sum_range_three {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) (α β γ : ℤ) :
    ∑ i ∈ range N, (if i < a then α else if i < b then β else γ) =
      a * α + (b - a) * β + (N - b) * γ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [sum_range_add, sum_range_add, sum_congr rfl fun i hi => if_pos (mem_range.1 hi),
    sum_congr rfl fun i hi => (if_neg (by omega : ¬ a + i < a)).trans
      (if_pos (by have := mem_range.1 hi; omega)),
    sum_congr rfl fun i _ => (if_neg (by omega : ¬ a + c + i < a)).trans
      (if_neg (by omega : ¬ a + c + i < a + c))]
  simp

theorem val1_eq {t k x u : ℕ} (hx : x < k) (hu : u < k) :
    val1 t k x u = if x < u then (x + 1 : ℤ) * G t (k + 1) (x + 1) +
        (k - 2 * u + x : ℤ) * G t (k + 1) x
      else (2 * u + 1 - x : ℤ) * G t (k + 1) (x + 1) + (k - x : ℤ) * G t (k + 1) x := by
  unfold val1
  split_ifs with h
  · have e : ∀ i ∈ range (k + 1), sg (i ≤ u) * (sg (i ≤ x) *
        G t (k + 1) (if i ≤ x then x + 1 else x)) =
        if i < x + 1 then G t (k + 1) (x + 1) else if i < u + 1 then -G t (k + 1) x
          else G t (k + 1) x := by
      intro i _
      by_cases h1 : i ≤ x
      · rw [sg_pos h1, sg_pos (by omega : i ≤ u), if_pos h1, if_pos (by omega)]; ring
      · by_cases h2 : i ≤ u
        · rw [sg_neg h1, sg_pos h2, if_neg h1, if_neg (by omega), if_pos (by omega)]; ring
        · rw [sg_neg h1, sg_neg h2, if_neg h1, if_neg (by omega), if_neg (by omega)]; ring
    rw [sum_congr rfl e, sum_range_three (by omega) (by omega)]
    push_cast; ring
  · have e : ∀ i ∈ range (k + 1), sg (i ≤ u) * (sg (i ≤ x) *
        G t (k + 1) (if i ≤ x then x + 1 else x)) =
        if i < u + 1 then G t (k + 1) (x + 1) else if i < x + 1 then -G t (k + 1) (x + 1)
          else G t (k + 1) x := by
      intro i _
      by_cases h1 : i ≤ u
      · rw [sg_pos h1, sg_pos (by omega : i ≤ x), if_pos (by omega : i ≤ x), if_pos (by omega)]
        ring
      · by_cases h2 : i ≤ x
        · rw [sg_neg h1, sg_pos h2, if_pos h2, if_neg (by omega), if_pos (by omega)]; ring
        · rw [sg_neg h1, sg_neg h2, if_neg h2, if_neg (by omega), if_neg (by omega)]; ring
    rw [sum_congr rfl e, sum_range_three (by omega) (by omega)]
    push_cast; ring

/-- Scaled value of the letter `x`, from the rows `k` and `k + 1`. -/
def VZ (k : ℕ) (e : ℤ) (u w : ℕ) (R0 R1 : List ℤ) (x : ℕ) : ℤ :=
  if w = 0 then ((2 * (k + 1) : ℕ) : ℤ) * e * R0.getD x 0
  else if x < u then ((x + 1 : ℕ) : ℤ) * R1.getD (x + 1) 0 +
      (((k + x : ℕ) : ℤ) - ((2 * u : ℕ) : ℤ)) * R1.getD x 0
    else (((2 * u + 1 : ℕ) : ℤ) - (x : ℤ)) * R1.getD (x + 1) 0 + ((k - x : ℕ) : ℤ) * R1.getD x 0

theorem VZ_spec {k : ℕ} (e : ℤ) {u x : ℕ} (hu : u < k) (hx : x < k) (w t : ℕ) :
    (((k + 1).factorial * 2 ^ (k + 1) : ℕ) : ℤ) * valW k e u w t x =
      t.factorial * VZ k e u w (rowQ t k) (rowQ t (k + 1)) x := by
  unfold valW VZ
  split_ifs with hw h
  · have h1 := rowQ_spec t k x hx.le
    rw [Nat.factorial_succ, pow_succ]
    push_cast at h1 ⊢
    linear_combination 2 * (k + 1 : ℤ) * e * h1
  · have h1 := rowQ_spec t (k + 1) (x + 1) (by omega)
    have h2 := rowQ_spec t (k + 1) x (by omega)
    rw [val1_eq hx hu, if_pos h]
    push_cast at h1 h2 ⊢
    linear_combination (x + 1 : ℤ) * h1 + (k - 2 * u + x : ℤ) * h2
  · have h1 := rowQ_spec t (k + 1) (x + 1) (by omega)
    have h2 := rowQ_spec t (k + 1) x (by omega)
    rw [val1_eq hx hu, if_neg h]
    push_cast [Nat.cast_sub hx.le] at h1 h2 ⊢
    linear_combination (2 * u + 1 - x : ℤ) * h1 + (k - x : ℤ) * h2

/-! ### Counts -/

/-- `comps` without recursion in both arguments. -/
def compsC : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | z + 1, m => (m + z).descFactorial z / z.factorial

theorem compsC_eq (z m : ℕ) : compsC z m = comps z m := by
  cases z with
  | zero => rfl
  | succ z => exact (Nat.choose_eq_descFactorial_div_factorial _ _).symm

def KfC (z E y : ℕ) : ℕ := if y ≤ E then compsC z (E - y) else 0

theorem KfC_eq (z E y : ℕ) : KfC z E y = Kf z E y := by unfold KfC Kf; rw [compsC_eq]

/-- Free gaps among the first `a` entries of a list of mask bits. -/
def zb : List Bool → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | b :: bs, a + 1 => zb bs a + if b then 0 else 1

theorem zb_eq : ∀ (bs : List Bool) (m : ℕ → Bool) (a : ℕ), a ≤ bs.length →
    (∀ i < bs.length, bs.getD i false = m i) → zb bs a = zc m a
  | _, _, 0, _, _ => by simp [zb, zc]
  | [], _, a + 1, h, _ => absurd h (by simp)
  | b :: bs, m, a + 1, h, hb => by
    have h0 : b = m 0 := hb 0 (by simp)
    rw [zb, zc_succ', zb_eq bs (fun i => m (i + 1)) a (by simpa using h) fun i hi => by
      have := hb (i + 1) (by simpa using hi)
      rwa [List.getD_cons_succ] at this, h0]

theorem zc_tail (m : ℕ → Bool) {a K : ℕ} (h : a ≤ K) :
    zc (fun i => m (i + a)) (K - a) = zc m K - zc m a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold zc
  rw [Nat.add_sub_cancel_left, sum_range_add, Nat.add_sub_cancel_left]
  exact sum_congr rfl fun i _ => by rw [add_comm]

def cntUC (bs : List Bool) (Z K M p a : ℕ) : ℕ :=
  if a < K then compsC (zb bs a + 1) (p - a) * KfC (Z - zb bs a) (M + a) p else 0

def cntFC (bs : List Bool) (Z M p : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => if bs.getD a false then 0 else
      compsC (zb bs a + 2) (p - 1 - a) * KfC (Z - zb bs (a + 1) + 1) (M + a) p

/-! ### The window sum in integers -/

def sumLt : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumLt n f + f n

theorem sumLt_eq (n : ℕ) (f : ℕ → ℤ) : sumLt n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumLt, sum_range_succ, ih]

/-- Computable form of `fv`. -/
def fvC (vs : List ℕ) : ℕ → ℕ → ℤ
  | 0, x => sgt x
  | a + 1, x => if vs.getD a 0 < x then -fvC vs a x else fvC vs a x

theorem fvC_eq {vs : List ℕ} {v : ℕ → ℕ} : ∀ {a : ℕ} (x : ℕ), (∀ i < a, vs.getD i 0 = v i) →
    fvC vs a x = fv v a x
  | 0, x, _ => by simp [fvC, fv, sgt_eq]
  | a + 1, x, h => by
    have h1 := fvC_eq (a := a) x fun i hi => h i (by omega)
    unfold fv at h1 ⊢
    rw [fvC, h1, prod_range_succ, h a (Nat.lt_succ_self a)]
    split_ifs with hh
    · rw [sg_pos hh]; ring
    · rw [sg_neg hh]; ring

/-- The part of the sum with final gap `w` and `a` letters left of the window. -/
def termZ (k p D M : ℕ) (bs : List Bool) (Z : ℕ) (e : ℤ) (u : ℕ) (vs : List ℕ) (w a : ℕ) : ℤ :=
  ((p + D).descFactorial (p - a) : ℕ) *
    (((cntUC bs Z (k - 2) (M - w) p a *
        (a + D - k - w).descFactorial (a + D - k - w - (D - k - 2)) : ℕ) : ℤ) *
      (fvC vs a (vs.getD a 0) *
        VZ k e u w (rowQ (a + D - k - w) k) (rowQ (a + D - k - w) (k + 1)) (vs.getD a 0)) +
    ((cntFC bs Z (M - w) p a *
        (a + D - k - 1 - w).descFactorial (a + D - k - 1 - w - (D - k - 2)) : ℕ) : ℤ) *
      sumLt a fun i => fvC vs a (vs.getD i 0) *
        VZ k e u w (rowQ (a + D - k - 1 - w) k) (rowQ (a + D - k - 1 - w) (k + 1)) (vs.getD i 0))

/-- The window sum with all factorials cleared. -/
def edgeZ (k p D M : ℕ) (bs : List Bool) (Z : ℕ) (y : Bool) (e : ℤ) (u : ℕ) (vs : List ℕ) : ℤ :=
  sumLt (if y then 2 else 1) fun w => sumLt (p + 1) fun a => termZ k p D M bs Z e u vs w a

theorem fact_ratio {t τ : ℕ} (h : τ ≤ t) :
    (t.factorial : ℤ) = τ.factorial * (t.descFactorial (t - τ) : ℕ) := by
  have := Nat.factorial_mul_descFactorial (Nat.sub_le t τ)
  rw [Nat.sub_sub_self h] at this
  exact_mod_cast this.symm

/-- `edgeZ` vanishes for a homomesic pattern. -/
theorem edgeZ_eq_zero {n K D p M : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hK : 2 ≤ K)
    (hnp : n = p + D) (hnM : n = K + 2 + M) (hM : 1 ≤ M) (hpK : p ≤ K)
    (pat : Equiv.Perm (Fin (K + 2))) (adj : Fin (K + 2 - 1) → Bool)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)))
    (bs : List Bool) (vs : List ℕ) (hbl : bs.length = p) (hbs : ∀ i < p, bs.getD i false = maskOf adj i)
    (hvs : ∀ i ≤ p, vs.getD i 0 = letter pat i) :
    edgeZ (K + 2) p D M bs (zc (maskOf adj) K) (maskOf adj K)
      (sg (letter pat (K + 1) < letter pat K)) (letter pat (K + 1)) vs = 0 := by
  have h0 := edge_formula hD hD4 hK hnp hnM hM hpK pat adj hhom
  set e := sg (letter pat (K + 1) < letter pat K)
  set u := letter pat (K + 1) with hu
  have hltk : ∀ i, i < K + 2 → letter pat i < K + 2 := fun i hi => by
    rw [letter_eq pat hi]; exact (pat _).2
  have hzb : ∀ a ≤ p, zb bs a = zc (maskOf adj) a := fun a ha =>
    zb_eq bs _ a (by omega) fun i hi => hbs i (by omega)
  set τ := D - (K + 2) - 2 with hτ
  have hterm : ∀ w ≤ 1, ∀ a ≤ p,
      (((K + 2 + 1).factorial * 2 ^ (K + 2 + 1) : ℕ) : ℚ) * (n.factorial : ℚ) *
      ((cntU (maskOf adj) K (M - w) p a : ℚ) *
          ((fv (letter pat) a (letter pat a) * valW (K + 2) e u w (a + D - (K + 2) - w)
            (letter pat a) : ℤ) : ℚ) / ((a + D).factorial : ℚ) +
        (cntF (maskOf adj) K (M - w) p a : ℚ) *
          ((∑ i ∈ range a, fv (letter pat) a (letter pat i) *
            valW (K + 2) e u w (a + D - (K + 2) - 1 - w) (letter pat i) : ℤ) : ℚ) /
              ((a + D).factorial : ℚ)) =
      (τ.factorial : ℚ) * ((termZ (K + 2) p D M bs (zc (maskOf adj) K) e u vs w a : ℤ) : ℚ) := by
    intro w hw1 a ha
    have hU : cntUC bs (zc (maskOf adj) K) K (M - w) p a = cntU (maskOf adj) K (M - w) p a := by
      unfold cntUC cntU
      split_ifs with h
      · rw [compsC_eq, KfC_eq, hzb a ha, zc_tail _ h.le]
      · rfl
    have hF : cntFC bs (zc (maskOf adj) K) (M - w) p a = cntF (maskOf adj) K (M - w) p a := by
      cases a with
      | zero => rfl
      | succ a =>
        simp only [cntFC, cntF]
        rw [hbs a (by omega), compsC_eq, KfC_eq, hzb a (by omega), hzb (a + 1) ha,
          zc_tail _ (show a + 1 ≤ K by omega)]
    have hdesc : (n.factorial : ℚ) / ((a + D).factorial : ℚ) =
        (((p + D).descFactorial (p - a) : ℕ) : ℚ) := by
      have h1 := Nat.factorial_mul_descFactorial (show p - a ≤ p + D by omega)
      rw [show p + D - (p - a) = a + D by omega] at h1
      rw [div_eq_iff (by exact_mod_cast (Nat.factorial_pos _).ne'), hnp, ← h1]
      push_cast; ring
    have hv : ∀ x < K + 2, ∀ t, τ ≤ t →
        (((K + 2 + 1).factorial * 2 ^ (K + 2 + 1) : ℕ) : ℤ) * valW (K + 2) e u w t x =
          τ.factorial * ((t.descFactorial (t - τ) : ℕ) *
            VZ (K + 2) e u w (rowQ t (K + 2)) (rowQ t (K + 2 + 1)) x) := by
      intro x hx t ht
      rw [VZ_spec e (hltk _ (by omega)) hx, fact_ratio ht, mul_assoc]
    have h1 := hv _ (hltk a (by omega)) (a + D - (K + 2) - w)
    have h2 := fun i (hi : i ∈ range a) => hv _ (hltk i (by have := mem_range.1 hi; omega))
      (a + D - (K + 2) - 1 - w)
    have hfv : ∀ x, fvC vs a x = fv (letter pat) a x := fun x =>
      fvC_eq x fun i hi => hvs i (by omega)
    have hint : (((K + 2 + 1).factorial * 2 ^ (K + 2 + 1) : ℕ) : ℤ) *
        ((p + D).descFactorial (p - a) : ℕ) *
        ((cntU (maskOf adj) K (M - w) p a : ℤ) *
          (fv (letter pat) a (letter pat a) * valW (K + 2) e u w (a + D - (K + 2) - w)
            (letter pat a)) +
        (cntF (maskOf adj) K (M - w) p a : ℤ) *
          ∑ i ∈ range a, fv (letter pat) a (letter pat i) *
            valW (K + 2) e u w (a + D - (K + 2) - 1 - w) (letter pat i)) =
        τ.factorial * termZ (K + 2) p D M bs (zc (maskOf adj) K) e u vs w a := by
      have hsum : (((K + 2 + 1).factorial * 2 ^ (K + 2 + 1) : ℕ) : ℤ) *
          ∑ i ∈ range a, fv (letter pat) a (letter pat i) *
            valW (K + 2) e u w (a + D - (K + 2) - 1 - w) (letter pat i) =
          τ.factorial * (((a + D - (K + 2) - 1 - w).descFactorial
              (a + D - (K + 2) - 1 - w - τ) : ℕ) *
            ∑ i ∈ range a, fv (letter pat) a (letter pat i) *
              VZ (K + 2) e u w (rowQ (a + D - (K + 2) - 1 - w) (K + 2))
                (rowQ (a + D - (K + 2) - 1 - w) (K + 2 + 1)) (letter pat i)) := by
        simp only [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        linear_combination (fv (letter pat) a (letter pat i)) * h2 i hi (by omega)
      have hs2 : (sumLt a fun i => fvC vs a (vs.getD i 0) *
          VZ (K + 2) e u w (rowQ (a + D - (K + 2) - 1 - w) (K + 2))
            (rowQ (a + D - (K + 2) - 1 - w) (K + 2 + 1)) (vs.getD i 0)) =
          ∑ i ∈ range a, fv (letter pat) a (letter pat i) *
              VZ (K + 2) e u w (rowQ (a + D - (K + 2) - 1 - w) (K + 2))
                (rowQ (a + D - (K + 2) - 1 - w) (K + 2 + 1)) (letter pat i) := by
        rw [sumLt_eq]
        refine sum_congr rfl fun i hi => ?_
        rw [hvs i (by have := mem_range.1 hi; omega), hfv]
      unfold termZ
      rw [hs2, hfv, hvs a ha, show K + 2 - 2 = K by omega, hU, hF, ← hτ]
      push_cast at h1 hsum ⊢
      linear_combination ((p + D).descFactorial (p - a) : ℤ) *
        ((cntU (maskOf adj) K (M - w) p a : ℤ) * fv (letter pat) a (letter pat a)) *
          h1 (by omega) +
        ((p + D).descFactorial (p - a) : ℤ) * (cntF (maskOf adj) K (M - w) p a : ℤ) * hsum
    have hq := congrArg (Int.cast : ℤ → ℚ) hint
    rw [Int.cast_mul (τ.factorial : ℤ), Int.cast_natCast] at hq
    rw [← hq]
    push_cast at hdesc ⊢
    rw [← hdesc]
    ring
  have hall : (τ.factorial : ℚ) * ((edgeZ (K + 2) p D M bs (zc (maskOf adj) K) (maskOf adj K) e u vs :
      ℤ) : ℚ) = 0 := by
    unfold edgeZ
    simp only [sumLt_eq, Int.cast_sum, mul_sum]
    rw [← mul_zero ((((K + 2 + 1).factorial * 2 ^ (K + 2 + 1) : ℕ) : ℚ) * (n.factorial : ℚ)), ← h0,
      mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have hw1 : w ≤ 1 := by rw [mem_range] at hw; split_ifs at hw <;> omega
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [← hterm w hw1 a (Nat.lt_succ_iff.1 (mem_range.1 ha))]
  have hτ0 : (τ.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos τ).ne'
  exact_mod_cast (mul_eq_zero.1 hall).resolve_left hτ0

end LehmerHomomesy
