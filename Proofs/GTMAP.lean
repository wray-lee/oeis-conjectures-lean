import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Lean 4 formalization of the generalized Thue-Morse monochromatic arithmetic
progression conjecture of Aedo, Grimm, Manibo, Nagai, and Staynova
(J. Combin. Theory Ser. A 203 (2024), 105831, arXiv:2302.12908, Section 3.4.1,
conjecture following Proposition 30): for every integer L >= 2, every n >= 1,
and every fixed point of the length-L cyclic generalized Thue-Morse substitution,
the maximum length of a monochromatic arithmetic progression of difference
L^n - 1 is L^n + 2*L if L | n and L^n otherwise.
-/

namespace GTMAP

/-- Sum of base-L digits of x (returns 0 if L <= 1). -/
def digitSum (L : ℕ) (x : ℕ) : ℕ :=
  if h : 2 ≤ L then
    if x = 0 then 0 else x % L + digitSum L (x / L)
  else 0
termination_by x
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹x ≠ 0›) (by omega)

/-- The fixed point starting with letter `a % L` of the length-L cyclic
generalized Thue-Morse substitution `u ↦ (u+0)(u+1)...(u+L-1) (mod L)`. -/
def gtmFixed (L a i : ℕ) : ℕ := (a + digitSum L i) % L

/-- Predicate that `w` is a fixed point of the length-L cyclic generalized
Thue-Morse substitution starting at letter `a % L`. -/
def IsGTMFixedPoint (L a : ℕ) (w : ℕ → ℕ) : Prop :=
  w 0 = a % L ∧ ∀ i r : ℕ, r < L → w (i * L + r) = (w i + r) % L

/-- Predicate that `(c, c + d, ..., c + (k - 1) * d)` is monochromatic in `w`. -/
def MonoAP (w : ℕ → ℕ) (c d k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → w (c + j * d) = w c

/-- The conjectured exact maximum length A(L^n - 1) from Proposition 30 of
Aedo et al. (2024). -/
def maxAPLen (L n : ℕ) : ℕ :=
  if L ∣ n then L ^ n + 2 * L else L ^ n

variable {L n x y : ℕ}

private theorem z (L : ℕ) : digitSum L 0 = 0 := by rw [digitSum]; simp

private theorem digit (hL : 2 ≤ L) (x : ℕ) {r : ℕ} (hr : r < L) :
    digitSum L (x * L + r) = digitSum L x + r := by
  have hp : 0 < L := by omega
  have hd : (x * L + r) / L = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, zero_add]
  have hm : (x * L + r) % L = r := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [digitSum, dif_pos hL]
  split
  · rename_i e; rw [e, Nat.zero_div] at hd; rw [e, Nat.zero_mod] at hm
    rw [← hd, ← hm, z, zero_add]
  · rw [hd, hm, add_comm]

private theorem small (hL : 2 ≤ L) (hx : x < L) : digitSum L x = x := by
  simpa [z] using digit hL 0 hx

private theorem block (hL : 2 ≤ L) (x : ℕ) (hy : y < L ^ n) :
    digitSum L (x * L ^ n + y) = digitSum L x + digitSum L y := by
  induction n generalizing y with
  | zero => have : y = 0 := by simpa using hy
            simp [this, z]
  | succ n ih =>
    rw [pow_succ] at hy ⊢
    have hp : 0 < L := by omega
    have hr := Nat.mod_lt y hp
    have he : y / L * L + y % L = y := Nat.div_add_mod' y L
    rw [show x * (L ^ n * L) + y = (x * L ^ n + y / L) * L + y % L by
          rw [add_mul, add_assoc, he, mul_assoc], digit hL _ hr,
        ih ((Nat.div_lt_iff_lt_mul hp).mpr hy), add_assoc]
    exact congrArg (digitSum L x + ·) ((digit hL (y / L) hr).symm.trans (congrArg _ he))

private theorem comp (hL : 2 ≤ L) (n : ℕ) (he : x + y + 1 = L ^ n) :
    digitSum L x + digitSum L y = n * (L - 1) := by
  induction n generalizing x y with
  | zero => rw [pow_zero] at he; simp [show x = 0 by omega, show y = 0 by omega, z]
  | succ n ih =>
    have hp : 0 < L := by omega
    have ex := Nat.div_add_mod' x L
    have ey := Nat.div_add_mod' y L
    have hx := Nat.mod_lt x hp
    have hy := Nat.mod_lt y hp
    rw [pow_succ] at he
    have eq : x / L + y / L + 1 = L ^ n := by
      rcases lt_trichotomy (x / L + y / L + 1) (L ^ n) with h|h|h
      · have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one, add_mul, one_mul] at this; omega
      · exact h
      · have := Nat.mul_le_mul_right L (show L ^ n ≤ x / L + y / L by omega); rw [add_mul] at this; omega
    have e := congrArg (· * L) eq
    simp only [add_mul, one_mul] at e
    have i := ih eq
    rw [← ex, ← ey, digit hL _ hx, digit hL _ hy, add_mul, one_mul]
    omega

/-- `gtmFixed L a` is the unique fixed point of the substitution starting at `a % L`. -/
theorem gtmFixed_isFixedPoint (L a : ℕ) (hL : 2 ≤ L) :
    IsGTMFixedPoint L a (gtmFixed L a) := by
  refine ⟨by simp [gtmFixed, z], ?_⟩
  intro i r hr
  simp only [gtmFixed, digit hL i hr, ← add_assoc, Nat.mod_add_mod]

theorem isGTMFixedPoint_eq (L a : ℕ) (hL : 2 ≤ L) (w : ℕ → ℕ)
    (hw : IsGTMFixedPoint L a w) : ∀ i, w i = gtmFixed L a i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hg := gtmFixed_isFixedPoint L a hL
    by_cases hi : i = 0
    · rw [hi, hw.1, hg.1]
    have hr := Nat.mod_lt i (show 0 < L by omega)
    exact (congrArg w (Nat.div_add_mod' i L).symm).trans ((hw.2 _ _ hr).trans
      ((congrArg (fun u => (u + i % L) % L) (ih _ (Nat.div_lt_self (by omega) hL))).trans
      ((hg.2 _ _ hr).symm.trans (congrArg _ (Nat.div_add_mod' i L)))))

private theorem big (hL : 2 ≤ L) (hn : 1 ≤ n) (hd : L ∣ n) : L < L ^ n := by
  have h := Nat.le_of_dvd hn hd
  exact lt_of_lt_of_le (by rw [pow_two]; nlinarith : L < L ^ 2)
    (Nat.pow_le_pow_right (by omega) (by omega))

private theorem top (hL : 2 ≤ L) (n : ℕ) : digitSum L (L ^ n - 1) = n * (L - 1) := by
  have hp : 0 < L ^ n := Nat.pow_pos (by omega)
  simpa [z] using comp (x := L ^ n - 1) (y := 0) hL n (by omega)

private theorem middle (hL : 2 ≤ L) (t j : ℕ) (hj : j < L ^ n) :
    digitSum L (t * L ^ n * L ^ n + (j + 1) * (L ^ n - 1)) = digitSum L t + n * (L - 1) := by
  have he : (j + 1) * (L ^ n - 1) = j * L ^ n + (L ^ n - 1 - j) := by
    rw [Nat.mul_sub, add_mul, one_mul, mul_one]; omega
  rw [he, ← add_assoc, ← add_mul, block hL _ (by omega : L ^ n - 1 - j < L ^ n),
      block hL _ hj, add_assoc, comp hL n (by omega)]

private theorem shift (hL : 2 ≤ L) (x n : ℕ) : digitSum L (x * L ^ n) = digitSum L x := by
  simpa [z] using block hL x (y := 0) (n := n) (Nat.pow_pos (by omega))

private theorem wings (hL : 2 ≤ L) (hq : L < L ^ n) (u : ℕ) (hu : 1 ≤ u) (hl : u < L) :
    digitSum L (L ^ n - u) + u = n * (L - 1) + 1 := by
  have e := comp (x := L ^ n - u) (y := u - 1) hL n (by omega)
  rw [small hL (by omega : u - 1 < L)] at e; omega

private theorem attain (hL : 2 ≤ L) (hq : L < L ^ n) (hd : L ∣ n) :
    ∃ c, ∀ j < L ^ n + 2 * L, L ∣ digitSum L (c + j * (L ^ n - 1)) := by
  let Q := L ^ n
  let t := L ^ L - 1
  have ht : 1 ≤ t := by
    have := big hL (show 1 ≤ L by omega) (dvd_refl L); unfold t; omega
  have et : digitSum L t = L * (L - 1) := top hL L
  have ep : t + 1 = L ^ L := by unfold t at *; omega
  have em : digitSum L (t - 1) + 1 = L * (L - 1) := by
    have e := comp (x := t - 1) (y := 1) hL L (by omega)
    rwa [small hL (by omega : 1 < L)] at e
  have eq : L < Q := hq
  have base : (L - 1) * (Q - 1) ≤ t * Q * Q := by
    have a : Q ≤ t * Q := by nlinarith
    exact Nat.mul_le_mul (by omega) (by omega)
  let c := t * Q * Q - (L - 1) * (Q - 1)
  have ec : c + (L - 1) * (Q - 1) = t * Q * Q := Nat.sub_add_cancel base
  have dv : L ∣ L * (L - 1) + n * (L - 1) := Nat.dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)
  refine ⟨c, ?_⟩
  intro j hj
  change j < Q + 2 * L at hj
  change L ∣ digitSum L (c + j * (Q - 1))
  rcases lt_trichotomy j (L - 1) with hj'|hj'|hj'
  · let u := L - 1 - j
    have hu : 1 ≤ u := by unfold u; omega
    have hl : u < L := by unfold u; omega
    have e : c + j * (Q - 1) = ((t - 1) * Q + (Q - u)) * Q + u := by
      have b := congrArg (· * (Q - 1)) (show j + u = L - 1 by unfold u; omega)
      rw [add_mul, Nat.mul_sub u, mul_one] at b
      have f := congrArg (· * Q) (show (t - 1) * Q + (Q - u) + u = t * Q by
        rw [add_assoc, Nat.sub_add_cancel (by omega : u ≤ Q), ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht])
      rw [add_mul] at f
      have : u ≤ u * Q := by nlinarith
      omega
    rw [e, block hL _ (by omega : u < L ^ n), block hL _ (by omega : Q - u < L ^ n), small hL hl]
    have w := wings hL hq u hu hl
    convert dv using 1; unfold Q; omega
  · rw [hj', ec, shift hL, shift hL, et]; exact dvd_mul_right _ _
  · by_cases h : j < L + Q
    · let i := j - L
      rw [show j = L - 1 + (i + 1) by unfold i; omega, add_mul, ← add_assoc, ec,
          middle hL t i (by unfold i Q at *; omega), et]
      exact dv
    · let u := j - (L + Q)
      have hu : u < L := by unfold u; omega
      have e : c + j * (Q - 1) = t * Q * Q + (Q + 1 + u) * (Q - 1) := by
        rw [show j = L - 1 + (Q + 1 + u) by unfold u; omega, add_mul, ← add_assoc, ec]
      rw [e]
      by_cases hz : u = 0
      · rw [hz, add_zero, show t * Q * Q + (Q + 1) * (Q - 1) = ((t + 1) * Q - 1) * Q + (Q - 1) by
              rw [Nat.mul_sub, mul_one, Nat.sub_mul ((t + 1) * Q) 1, one_mul, add_mul, one_mul, add_mul, one_mul, add_mul]
              have hqq : 1 ≤ Q * Q := by nlinarith
              have hq0 : 1 ≤ Q := by omega
              have r := Nat.sub_add_cancel (show Q + 1 ≤ Q * Q + Q by omega)
              have v := Nat.sub_add_cancel hq0
              have w := Nat.sub_add_cancel (show Q ≤ t * Q * Q + Q * Q by nlinarith)
              omega]
        rw [block hL _ (by omega : Q - 1 < L ^ n), ep, ← pow_add, top hL, top hL]
        exact Nat.dvd_add (dvd_mul_of_dvd_left (Nat.dvd_add (dvd_refl L) hd) _) (dvd_mul_of_dvd_left hd _)
      · have f : t * Q * Q + (Q + 1 + u) * (Q - 1) = ((t + 1) * Q + (u - 1)) * Q + (Q - 1 - u) := by
          rw [Nat.mul_sub, mul_one, add_mul, add_mul, one_mul, add_mul, add_mul, add_mul, one_mul, Nat.sub_mul u, one_mul]
          have : Q ≤ u * Q := by
            have : 1 ≤ u := by omega
            nlinarith
          omega
        rw [f, block hL _ (by omega : Q - 1 - u < L ^ n), block hL _ (by omega : u - 1 < L ^ n),
            ep, show digitSum L (L ^ L) = 1 by simpa [small hL (by omega : 1 < L)] using shift hL 1 L,
            small hL (by omega : u - 1 < L)]
        have b := comp (x := u) (y := Q - 1 - u) hL n (by omega)
        rw [small hL hu] at b
        rw [show 1 + (u - 1) = u by omega, b]; exact dvd_mul_of_dvd_left hd _

/-- Lower bound (attainment): there exists a monochromatic arithmetic progression
of difference `L^n - 1` and length `maxAPLen L n` in every fixed point. -/
theorem gtm_ap_lower (L n a : ℕ) (hL : 2 ≤ L) (hn : 1 ≤ n) :
    ∃ c : ℕ, MonoAP (gtmFixed L a) c (L ^ n - 1) (maxAPLen L n) := by
  unfold maxAPLen
  split
  · rename_i hd
    obtain ⟨c,hc⟩ := attain hL (big hL hn hd) hd
    refine ⟨c, fun j hj => ?_⟩
    have h0 := hc 0 (by omega)
    simp only [zero_mul, add_zero] at h0
    exact ((hc j hj).modEq_zero_nat.trans h0.modEq_zero_nat.symm).add_left a
  · refine ⟨L ^ n - 1, fun j hj => ?_⟩
    have e := middle hL 0 j hj
    simp only [zero_mul, zero_add, z, add_mul, one_mul] at e
    rw [add_comm (j * _) _] at e
    unfold gtmFixed; rw [e, top hL]

private theorem inc (hL : 2 ≤ L) (hx : x % L ≠ L - 1) :
    digitSum L (x + 1) = digitSum L x + 1 := by
  have hr := Nat.mod_lt x (show 0 < L by omega)
  have he := Nat.div_add_mod' x L
  rw [← he, add_assoc, digit hL _ (by omega : x % L + 1 < L), digit hL _ hr, add_assoc]

private theorem force (hL : 2 ≤ L) (hy : y + 1 < L ^ n)
    (hc : digitSum L y + 1 = digitSum L (y + 1) + (L - 1))
    (he : digitSum L (x * L ^ n + (y + 1) + (L ^ n - 1)) ≡
          digitSum L (x * L ^ n + (y + 1)) [MOD L]) : x % L = L - 1 := by
  by_contra b
  rw [show x * L ^ n + (y + 1) + (L ^ n - 1) = (x + 1) * L ^ n + y by rw [add_mul, one_mul]; omega,
      block hL _ (by omega : y < L ^ n), block hL _ hy, inc hL b, add_assoc, add_comm 1, hc, ← add_assoc] at he
  have e := Nat.ModEq.add_left_cancel' (digitSum L x + digitSum L (y + 1))
    (show _ ≡ digitSum L x + digitSum L (y + 1) + 0 [MOD L] from he)
  change (L - 1) % L = 0 % L at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at e; omega

private theorem carry (hL : 2 ≤ L) (hx : x % L ≠ L - 1) :
    digitSum L (x * L + (L - 1)) + 1 = digitSum L (x * L + (L - 1) + 1) + (L - 1) := by
  rw [show x * L + (L - 1) + 1 = (x + 1) * L by rw [add_mul, one_mul]; omega,
      digit hL _ (by omega : L - 1 < L), show digitSum L ((x + 1) * L) = digitSum L (x + 1) by
        simpa using digit hL (x + 1) (show 0 < L by omega), inc hL hx]; omega

private theorem carryQ (hL : 2 ≤ L) (hn : 2 ≤ n) :
    digitSum L (L ^ n - L - 1) + 1 = digitSum L (L ^ n - L - 1 + 1) + (L - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let t := L ^ m
  have hp : 1 ≤ t := Nat.pow_pos (by omega)
  have e : L ^ (2 + m) = t * L * L := by unfold t; rw [pow_add]; ring
  have f : t * L - 2 = (t - 1) * L + (L - 2) := by rw [Nat.sub_mul, one_mul]; have : L ≤ t * L := by nlinarith
                                                   omega
  have r : (t * L - 2) % L ≠ L - 1 := by
    rw [f, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  rw [e, show t * L * L - L - 1 = (t * L - 2) * L + (L - 1) by
    rw [Nat.sub_mul]; have : 2 * L ≤ t * L * L := Nat.mul_le_mul_right L (by nlinarith); omega]
  exact carry hL r

private theorem barrier (hL : 2 ≤ L) (hn : 2 ≤ n) (hq : L < L ^ n)
    {c k j b : ℕ} (hs : ∀ i, i + 1 < k → digitSum L (c + i * (L ^ n - 1) + (L ^ n - 1)) ≡
      digitSum L (c + i * (L ^ n - 1)) [MOD L]) (e : c + j * (L ^ n - 1) = b * L ^ n)
    (hj : L ≤ j) : k ≤ j + L + 1 := by
  by_contra! hk
  let Q := L ^ n
  have hq' : L < Q := hq
  change c + j * (Q - 1) = b * Q at e
  have a := hs (j - L) (by omega)
  have d := hs (j + L) hk
  have f := congrArg (· * (Q - 1)) (Nat.sub_add_cancel hj)
  rw [add_mul, Nat.mul_sub L, mul_one] at f
  have bl : L ≤ b := by
    by_contra! u
    have v := Nat.mul_le_mul_right Q (show b + 1 ≤ L by omega)
    rw [add_mul, one_mul] at v; omega
  have ea : c + (j - L) * (Q - 1) = (b - L) * Q + (L - 1 + 1) := by
    rw [Nat.sub_mul b]
    have vv := Nat.sub_add_cancel (Nat.mul_le_mul_right Q bl)
    have ww := Nat.sub_add_cancel (Nat.le_mul_of_pos_right L (show 0 < Q by omega))
    omega
  have ed : c + (j + L) * (Q - 1) = (b + L - 1) * Q + (Q - L - 1 + 1) := by
    rw [add_mul, Nat.mul_sub L, mul_one, Nat.sub_mul (b + L), one_mul, add_mul]
    have := Nat.le_mul_of_pos_left Q (show 0 < L by omega)
    omega
  rw [ea] at a
  rw [ed] at d
  have ca := carry (x := 0) hL (by rw [Nat.zero_mod]; omega)
  simp only [zero_mul, zero_add] at ca
  have ra := force hL (n := n) (by omega : L - 1 + 1 < L ^ n) ca a
  have rd := force hL (n := n) (by omega : L ^ n - L - 1 + 1 < L ^ n) (carryQ hL hn) d
  have v := congrArg (· % L) (show b + L - 1 + 1 = b - L + L + L by omega)
  rw [Nat.add_mod _ 1, rd, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.sub_add_cancel (by omega : 1 ≤ L),
      Nat.mod_self, Nat.add_mod_right, Nat.add_mod_right, ra] at v
  omega

/-- Upper bound: no monochromatic arithmetic progression of difference `L^n - 1`
in any fixed point has length exceeding `maxAPLen L n`. -/
theorem gtm_ap_upper (L n a : ℕ) (hL : 2 ≤ L) (hn : 1 ≤ n)
    (c k : ℕ) (h : MonoAP (gtmFixed L a) c (L ^ n - 1) k) :
    k ≤ maxAPLen L n := by
  have hp : 0 < L ^ n := Nat.pow_pos (by omega)
  have hs : ∀ i, i + 1 < k → digitSum L (c + i * (L ^ n - 1) + (L ^ n - 1)) ≡
      digitSum L (c + i * (L ^ n - 1)) [MOD L] := by
    intro i hi
    have e := (h _ hi).trans (h i (by omega)).symm
    rw [add_mul, one_mul, ← add_assoc] at e
    exact Nat.ModEq.add_left_cancel' a e
  let j := c % L ^ n
  let b := c / L ^ n + j
  have hj : j < L ^ n := Nat.mod_lt c hp
  have e : c + j * (L ^ n - 1) = b * L ^ n := by
    have u : c / L ^ n * L ^ n + j = c := Nat.div_add_mod' _ _
    unfold b; rw [add_mul, Nat.mul_sub, mul_one]
    have : j ≤ j * L ^ n := Nat.le_mul_of_pos_right j hp
    omega
  unfold maxAPLen
  split
  · rename_i hd
    have hq := big hL hn hd
    have hn2 := le_trans hL (Nat.le_of_dvd hn hd)
    by_cases u : L ≤ j
    · have := barrier hL hn2 hq hs e u; omega
    · have e' : c + (j + L ^ n) * (L ^ n - 1) = (b + (L ^ n - 1)) * L ^ n := by
        rw [add_mul, ← add_assoc, e, add_mul b, mul_comm (L ^ n)]
      have bound := barrier hL hn2 hq hs e' (le_trans hq.le (Nat.le_add_left _ _))
      have ub : j + 1 ≤ L := by omega
      exact le_trans bound (by omega)
  · rename_i hd
    by_contra! hk
    have a' := hs j (by omega)
    rw [e, block hL _ (by omega : L ^ n - 1 < L ^ n), shift hL, top hL] at a'
    have r := Nat.ModEq.add_left_cancel' (digitSum L b)
      (show _ ≡ digitSum L b + 0 [MOD L] from a')
    have s := r.add (Nat.ModEq.refl n)
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ L), zero_add] at s
    exact hd (Nat.modEq_zero_iff_dvd.mp (s.symm.trans (dvd_mul_left L n).modEq_zero_nat))

/-- Main theorem: for every integer L >= 2, every n >= 1, and every fixed point `w`
of the generalized Thue-Morse substitution over L letters, the maximum length
of a monochromatic arithmetic progression of difference `L^n - 1` is exactly
`L^n + 2*L` when `L ∣ n` and `L^n` otherwise. -/
theorem gtm_ap_exact (L n a : ℕ) (hL : 2 ≤ L) (hn : 1 ≤ n)
    (w : ℕ → ℕ) (hw : IsGTMFixedPoint L a w) :
    (∃ c : ℕ, MonoAP w c (L ^ n - 1) (maxAPLen L n)) ∧
    (∀ c k : ℕ, MonoAP w c (L ^ n - 1) k → k ≤ maxAPLen L n) := by
  rw [funext (isGTMFixedPoint_eq L a hL w hw)]
  exact ⟨gtm_ap_lower L n a hL hn, gtm_ap_upper L n a hL hn⟩

end GTMAP
