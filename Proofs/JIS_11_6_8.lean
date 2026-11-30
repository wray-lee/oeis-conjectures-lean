import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum.Prime

/-!
# JIS 11.6.8: the final conjecture on `η(b, k)` for square-free `b` is false

Source: A. M. Oller-Marcén, J. M. Grau, "On the base-`b` expansion of the number of trailing
zeros of `b^k!`", J. Integer Seq. 14 (2011), Article 11.6.8.

Definitions (source): `Z_b(n)` is the number of trailing zeros of `n!` in base `b`, i.e. the
largest `e` with `b^e ∣ n!` (`multiplicity b n!`); `ϑ(b) = lim_{n→∞} Z_b(n)/n`;
`α(b,k) = ⌊ϑ(b) b^k⌋ - Z_b(b^k)` and `η(b,k) = ⌊log_b α(b,k) + 1⌋`. The source fixes the
convention that when `ϑ(b)` has a finite base-`b` expansion, `⌊ϑ(b) b^k⌋` "is to be interpreted
as `ϑ(b) b^k - 1`" (the floor of the non-terminating expansion); for positive `x` this is
`⌈x⌉ - 1` in all cases.

Conjecture (source, last section): "If `b` is a square-free integer, then
`η(b,k) ≤ ⌊log_b k + 1⌋`."

`Conjecture` states this with `ϑ(b)` given as any real limit of `Z_b(n)/n`, for `b ≥ 2`,
`k ≥ 1` and `α > 0` (extra hypotheses only weaken it). `ConjectureFloor` is the same with the
plain floor `⌊ϑ(b) b^k⌋`. Both are refuted by `b = 2310 = 2·3·5·7·11`, `k = 2309`:
`ϑ(2310) = 1/10`, `Z_2310(2310^2309) = (2310^2309 - 25700)/10` (the base-11 digit sum of
`2310^2309` is `25700`), so `α = 2569` (`2570` with the plain floor), `η = 2`, while
`⌊log_2310 2309 + 1⌋ = 1`.
-/

open Filter Topology

namespace JIS1168

/-- `Z_b(n)`: the number of trailing zeros of `n!` in base `b`. -/
noncomputable def Z (b n : ℕ) : ℕ := multiplicity b n.factorial

/-- `α(b,k)` with the source's convention for `⌊ϑ(b) b^k⌋`. -/
noncomputable def alpha (θ : ℝ) (b k : ℕ) : ℤ := (⌈θ * (b : ℝ) ^ k⌉ - 1) - Z b (b ^ k)

/-- `α(b,k)` with the plain floor. -/
noncomputable def alphaF (θ : ℝ) (b k : ℕ) : ℤ := ⌊θ * (b : ℝ) ^ k⌋ - Z b (b ^ k)

noncomputable def eta (a : ℤ) (b : ℕ) : ℤ := ⌊Real.logb b a + 1⌋

def Conjecture : Prop :=
  ∀ b : ℕ, 2 ≤ b → Squarefree b → ∀ θ : ℝ,
    Tendsto (fun n : ℕ => (Z b n : ℝ) / n) atTop (𝓝 θ) →
    ∀ k : ℕ, 1 ≤ k → 0 < alpha θ b k → eta (alpha θ b k) b ≤ ⌊Real.logb b k + 1⌋

def ConjectureFloor : Prop :=
  ∀ b : ℕ, 2 ≤ b → Squarefree b → ∀ θ : ℝ,
    Tendsto (fun n : ℕ => (Z b n : ℝ) / n) atTop (𝓝 θ) →
    ∀ k : ℕ, 1 ≤ k → 0 < alphaF θ b k → eta (alphaF θ b k) b ≤ ⌊Real.logb b k + 1⌋

theorem sq2310 : Squarefree (2310 : ℕ) := by
  have p : ∀ q, Nat.Prime q → Squarefree q := fun q hq => hq.prime.squarefree
  rw [show (2310 : ℕ) = 2 * 3 * 5 * 7 * 11 by norm_num, Nat.squarefree_mul (by decide +kernel),
    Nat.squarefree_mul (by decide +kernel), Nat.squarefree_mul (by decide +kernel),
    Nat.squarefree_mul (by decide +kernel)]
  exact ⟨⟨⟨⟨p 2 (by norm_num), p 3 (by norm_num)⟩, p 5 (by norm_num)⟩, p 7 (by norm_num)⟩,
    p 11 (by norm_num)⟩

/-- Legendre's sums decrease in the prime: `v_p(n!) ≥ v_11(n!)` for `p ≤ 11`. -/
theorem dvd_of_eleven {p n e : ℕ} (hp : p.Prime) (hp11 : p ≤ 11) (h : 11 ^ e ∣ n.factorial) :
    p ^ e ∣ n.factorial := by
  have h11 : Nat.Prime 11 := by norm_num
  have hb : ∀ q, q.Prime → Nat.log q n < n + 1 := fun q hq =>
    Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero n)
      ((Nat.lt_pow_self hq.one_lt).trans_le (Nat.pow_le_pow_right hq.pos (Nat.le_succ n)))
  rw [h11.pow_dvd_factorial_iff (hb 11 h11)] at h
  rw [hp.pow_dvd_factorial_iff (hb p hp)]
  exact h.trans (Finset.sum_le_sum fun i _ =>
    Nat.div_le_div_left (Nat.pow_le_pow_left hp11 i) (Nat.pow_pos hp.pos))

/-- For `b = 2310` the trailing zeros are governed by the prime `11`. -/
theorem Z2310 (n : ℕ) : Z 2310 n = multiplicity 11 n.factorial := by
  set v := multiplicity 11 n.factorial
  have hf : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have h11 : 11 ^ v ∣ n.factorial := pow_multiplicity_dvd 11 n.factorial
  have hn11 : ¬ 11 ^ (v + 1) ∣ n.factorial := by
    rw [Nat.pow_dvd_iff_le_multiplicity (by norm_num) hf]; omega
  have d : ∀ q, q.Prime → q ≤ 11 → q ^ v ∣ n.factorial := fun q hq hq11 =>
    dvd_of_eleven hq hq11 h11
  have step : ∀ a q, Nat.Coprime a q → a ^ v ∣ n.factorial → q ^ v ∣ n.factorial →
      (a * q) ^ v ∣ n.factorial := fun a q hc ha hq => by
    rw [mul_pow]; exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow v v hc) ha hq
  unfold Z
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [show (2310 : ℕ) = 2 * 3 * 5 * 7 * 11 by norm_num]
    have d2 := d 2 (by norm_num) (by norm_num)
    have d3 := d 3 (by norm_num) (by norm_num)
    have d5 := d 5 (by norm_num) (by norm_num)
    have d7 := d 7 (by norm_num) (by norm_num)
    exact step _ _ (by decide +kernel) (step _ _ (by decide +kernel) (step _ _ (by decide +kernel)
      (step _ _ (by decide +kernel) d2 d3) d5) d7) h11
  · intro h; exact hn11 ((pow_dvd_pow_of_dvd (by norm_num : 11 ∣ 2310) _).trans h)

/-- Legendre: `Z_2310(n) = (n - s_11(n)) / 10`. -/
theorem Z_real (n : ℕ) : (Z 2310 n : ℝ) = ((n : ℝ) - (Nat.digits 11 n).sum) / 10 := by
  have h := (show Nat.Prime 11 by norm_num).sub_one_mul_multiplicity_factorial (n := n)
  have hle := Nat.digit_sum_le 11 n
  rw [Z2310]
  have e : ((10 * multiplicity 11 n.factorial : ℕ) : ℝ) =
      ((n - (Nat.digits 11 n).sum : ℕ) : ℝ) := by
    rw [← h]
  rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_ofNat] at e
  linarith

theorem digits_sum_bound (n : ℕ) (hn : n ≠ 0) :
    ((Nat.digits 11 n).sum : ℝ) ≤ 10 * (1 + Real.log n / Real.log 11) := by
  have hs : (Nat.digits 11 n).sum ≤ (Nat.digits 11 n).length * 10 := by
    have := List.sum_le_length_nsmul (Nat.digits 11 n) 10
      (fun x hx => Nat.le_of_lt_succ (Nat.digits_lt_base (by norm_num) hx))
    simpa using this
  have hl := Nat.base_pow_length_digits_le 11 n (by norm_num) hn
  set L := (Nat.digits 11 n).length
  have h11 : 0 < Real.log 11 := Real.log_pos (by norm_num)
  have hlog : (L : ℝ) * Real.log 11 ≤ Real.log 11 + Real.log n := by
    rw [← Real.log_pow, ← Real.log_mul (by norm_num) (by exact_mod_cast hn)]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hl
  have hL : (L : ℝ) ≤ 1 + Real.log n / Real.log 11 := by
    rw [← sub_le_iff_le_add', le_div_iff₀ h11]; linarith
  calc ((Nat.digits 11 n).sum : ℝ) ≤ ((L * 10 : ℕ) : ℝ) := by exact_mod_cast hs
    _ = 10 * L := by push_cast; ring
    _ ≤ _ := by linarith

/-- `ϑ(2310) = 1/10`, as the limit in the source's definition. -/
theorem tendsto_Z : Tendsto (fun n : ℕ => (Z 2310 n : ℝ) / n) atTop (𝓝 (1 / 10)) := by
  have e : ∀ n : ℕ, n ≠ 0 → (Z 2310 n : ℝ) / n = 1 / 10 - ((Nat.digits 11 n).sum / 10) / n := by
    intro n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [Z_real]; field_simp
  have upper : ∀ᶠ n : ℕ in atTop, (Z 2310 n : ℝ) / n ≤ 1 / 10 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [e n (by omega)]
    exact sub_le_self _ (by positivity)
  have lower : ∀ᶠ n : ℕ in atTop,
      1 / 10 - (1 + Real.log n / Real.log 11) / n ≤ (Z 2310 n : ℝ) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [e n (by omega)]
    have hb := digits_sum_bound n (by omega)
    gcongr
    linarith
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => (1 + Real.log x / Real.log 11) / x) atTop (𝓝 0) := by
    have : (fun x : ℝ => (1 + Real.log x / Real.log 11) / x) =
        fun x => x⁻¹ + (Real.log 11)⁻¹ * (Real.log x / x) := by
      funext x; simp only [div_eq_mul_inv]; ring
    rw [this]; simpa using tendsto_inv_atTop_zero.add (h1.const_mul (Real.log 11)⁻¹)
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / 10 - (1 + Real.log n / Real.log 11) / n)
      atTop (𝓝 (1 / 10)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / 10)).sub (h2.comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds lower upper

/-! ## The kernel computation -/

/-- Digit sum with fuel (structural recursion, evaluated by the kernel). -/
def dsum (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % b + dsum b f (n / b)

theorem dsum_eq (b : ℕ) (hb : 1 < b) : ∀ f n, n < b ^ f → dsum b f n = (Nat.digits b n).sum
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this; simp [dsum]
  | f + 1, n, h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dsum]
    · rw [Nat.digits_def' hb hn, List.sum_cons, dsum]
      simp only [Nat.pos_iff_ne_zero.mp hn, ↓reduceIte]
      rw [dsum_eq b hb f (n / b) ?_]
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact h

def N : ℕ := 2310 ^ 2309

theorem s11 : (Nat.digits 11 N).sum = 25700 := by
  rw [← dsum_eq 11 (by norm_num) 7500 N (by decide +kernel)]
  decide +kernel

theorem mult_val : 10 * multiplicity 11 N.factorial = N - 25700 := by
  have h := (show Nat.Prime 11 by norm_num).sub_one_mul_multiplicity_factorial (n := N)
  rw [s11] at h
  exact h

theorem theta_pow : (1 / 10 : ℝ) * ((2310 : ℕ) : ℝ) ^ 2309 = ((N / 10 : ℕ) : ℝ) := by
  obtain ⟨M, hM⟩ : ∃ M, N = 10 * M := ⟨N / 10, by have : N % 10 = 0 := by decide +kernel
                                                  omega⟩
  rw [← Nat.cast_pow, show (2310 : ℕ) ^ 2309 = N from rfl, hM]
  push_cast
  rw [Nat.mul_div_cancel_left M (by norm_num)]
  ring

theorem alpha_val : alpha (1 / 10) 2310 2309 = 2569 := by
  have hv := mult_val
  have h25 : 25700 ≤ N := by decide +kernel
  have h10 : N % 10 = 0 := by decide +kernel
  unfold alpha
  rw [theta_pow, Int.ceil_natCast, Z2310, show (2310 : ℕ) ^ 2309 = N from rfl]
  omega

theorem alphaF_val : alphaF (1 / 10) 2310 2309 = 2570 := by
  have hv := mult_val
  have h25 : 25700 ≤ N := by decide +kernel
  have h10 : N % 10 = 0 := by decide +kernel
  unfold alphaF
  rw [theta_pow, Int.floor_natCast, Z2310, show (2310 : ℕ) ^ 2309 = N from rfl]
  omega

theorem eta_eq (a : ℕ) (hb : (2310 : ℕ) ≤ a) (ha : a < 2310 ^ 2) : eta a 2310 = 2 := by
  unfold eta
  rw [Int.cast_natCast, Int.floor_add_one, Real.floor_logb_natCast (by positivity),
    Int.log_natCast, Nat.log_eq_of_pow_le_of_lt_pow (m := 1) (by simpa using hb) ha]
  rfl

theorem rhs_val : ⌊Real.logb ((2310 : ℕ) : ℝ) ((2309 : ℕ) : ℝ) + 1⌋ = 1 := by
  rw [Int.floor_add_one, Real.floor_logb_natCast (by positivity), Int.log_natCast,
    Nat.log_of_lt (by norm_num)]
  rfl

theorem not_conjecture : ¬ Conjecture := by
  intro h
  have := h 2310 (by norm_num) sq2310 (1 / 10) tendsto_Z 2309 (by norm_num)
    (by rw [alpha_val]; norm_num)
  rw [alpha_val, show (2569 : ℤ) = ((2569 : ℕ) : ℤ) from rfl,
    eta_eq 2569 (by norm_num) (by norm_num), rhs_val] at this
  omega

theorem not_conjectureFloor : ¬ ConjectureFloor := by
  intro h
  have := h 2310 (by norm_num) sq2310 (1 / 10) tendsto_Z 2309 (by norm_num)
    (by rw [alphaF_val]; norm_num)
  rw [alphaF_val, show (2570 : ℤ) = ((2570 : ℕ) : ℤ) from rfl,
    eta_eq 2570 (by norm_num) (by norm_num), rhs_val] at this
  omega

end JIS1168

#print axioms JIS1168.not_conjecture
#print axioms JIS1168.not_conjectureFloor
