import Proofs.EJC_28_3_P12_Long_M5a

/-!
# EJC 28(3) P3.12 长文 B：约化右同余（M5-proof.md §3）

一般参数：`b = Q * qs`、`m = k * qs`（`qs ≥ 2`、`Q ≥ 2`、`k > 0`）、`c < b`、`c ≠ 0`、`2 ≤ M`、
`r < m`。`qs` 扮演 M5 的 `q^s`、M3 的 `q`；`Q` 扮演 M5 的 `q^(p-s)`、M3 的 `q`。

约化状态（定理 3.3）：
`(β, u, t, x) = (N % m % k, [α = c/Q], [α = r/k], χ(N/m))`，其中 `α = (N % m)/k`。

本文件：
* `chi_digit_eq`：单数字 `κ < b` 的 `χ` 等于 `[κ = c]`；
* `mix_digit`：`g < Q`、`c < Q*qs` 时 `[α*Q + g = c] = [α = c/Q] * [g = c%Q]`；
* `step_split`：`(N*b+d) % m` 与 `(N*b+d) / m` 的分解式；
* `rstate_step`：约化状态的单步右同余；
* `rstate_word`：任意词下的右同余（对词长归纳）；
* `inT_iff_rstate` / `qT_eq_of_rstate`：左商只依赖约化状态。
-/

namespace EJC28P12

/-! ### 单数字的 `χ` -/

/-- `κ < b` 时 `χ(κ) = [κ = c]`。 -/
lemma chi_digit_eq (b c M κ : ℕ) (hc0 : 0 < c) (hM : 2 ≤ M) (hκ : κ < b) :
    chi b c M κ = if κ = c then 1 else 0 := by
  rw [chi_def]
  rcases Nat.eq_zero_or_pos κ with h | h
  · rw [h, Nat.digits_zero]
    simp [show (0 : ℕ) ≠ c from by omega]
  · rw [Nat.digits_of_lt b κ (by omega) hκ, List.count_singleton]
    by_cases heq : κ = c
    · rw [if_pos (beq_iff_eq.mpr heq), if_pos heq]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg (mt beq_iff_eq.mp heq), if_neg heq]
      exact Nat.zero_mod M

/-! ### 进位分解 -/

/-- `g < Q`、`c < Q*qs` 时 `[α*Q + g = c] = [α = c/Q] * [g = c%Q]`。 -/
lemma mix_digit (Q qs c α g : ℕ) (hQ : 0 < Q) (hg : g < Q) (hc : c < Q * qs) :
    (if α * Q + g = c then 1 else 0) =
      (if α = c / Q then 1 else 0) * (if g = c % Q then 1 else 0) := by
  have hcQ : c % Q < Q := Nat.mod_lt _ hQ
  by_cases hg' : g = c % Q
  · by_cases ha' : α = c / Q
    · have hce : α * Q + g = c := by
        rw [hg', ha', Nat.mul_comm (c / Q) Q]
        exact Nat.div_add_mod c Q
      rw [if_pos hce, if_pos hg', if_pos ha', mul_one]
    · have hce : α * Q + g ≠ c := by
        intro hh
        have h1 : (α * Q + g) / Q = α + g / Q := by
          rw [Nat.mul_comm α Q, Nat.mul_add_div hQ, Nat.div_eq_of_lt hg, add_zero]
        have hdiv : (α * Q + g) / Q = c / Q := by rw [hh]
        rw [h1] at hdiv
        have : g / Q = 0 := Nat.div_eq_of_lt hg
        omega
      rw [if_neg hce, if_pos hg', if_neg ha', zero_mul]
  · have hce : α * Q + g ≠ c := by
      intro hh
      have hmod : (α * Q + g) % Q = g := by
        rw [Nat.mul_comm α Q, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
      exact hg' (by rw [← hh, hmod])
    rw [if_neg hce, if_neg hg', mul_zero]

section

variable {b m Q qs k c M : ℕ}

/-! ### `(N*b+d)` 的低位与高位分解 -/

lemma step_split (hb : b = Q * qs) (hm : m = k * qs) (hk : 0 < k) (hQ : 2 ≤ Q)
    (hqs : 2 ≤ qs) (d : ℕ) (hd : d < b) (N : ℕ) :
    (N * b + d) % m = (((N % m) % k) * b + d) % m ∧
      (N * b + d) / m = (N / m) * b + ((N % m) / k) * Q +
        (((N % m) % k) * b + d) / m := by
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos hk (by omega)
  have hkb : k * b = Q * m := by rw [hb, hm]; ring
  have hsplit : N % m * b + d =
      m * ((N % m / k) * Q) + ((N % m % k) * b + d) := by
    have hk' : k * (N % m / k) + N % m % k = N % m := Nat.div_add_mod (N % m) k
    calc N % m * b + d = (k * (N % m / k) + N % m % k) * b + d := by rw [hk']
      _ = (N % m / k) * (k * b) + (N % m % k * b + d) := by ring
      _ = (N % m / k) * (m * Q) + (N % m % k * b + d) := by rw [hkb, mul_comm Q m]
      _ = m * (N % m / k * Q) + (N % m % k * b + d) := by ring
  have hN : N * b + d = m * (N / m * b + N % m / k * Q) + (N % m % k * b + d) := by
    have hN0 : N * b + d = m * (N / m * b) + (N % m * b + d) := by
      conv_lhs => rw [← Nat.div_add_mod N m]
      ring
    rw [hN0, hsplit]
    ring
  constructor
  · rw [hN, Nat.mul_add_mod]
  · rw [hN, Nat.mul_add_div hm0]

/-- 单步：`(N*b+d)` 的 `(β, u)` 与 `χ` 只依赖 `N` 的 `(a, χ)`（`a = N % m`）。 -/
lemma step_det (hb : b = Q * qs) (hm : m = k * qs) (hk : 0 < k) (hQ : 2 ≤ Q)
    (hqs : 2 ≤ qs) (hc0 : 0 < c) (hc : c < Q * qs) (hM : 2 ≤ M) (d : ℕ) (hd : d < b)
    (N N' : ℕ) (ha : N % m = N' % m) (hχ : chi b c M (N / m) = chi b c M (N' / m)) :
    (N * b + d) % m % k = (N' * b + d) % m % k ∧
      ((N * b + d) % m / k = c / Q ↔ (N' * b + d) % m / k = c / Q) ∧
      chi b c M ((N * b + d) / m) = chi b c M ((N' * b + d) / m) := by
  obtain ⟨hl1, hh1⟩ := step_split hb hm hk hQ hqs d hd N
  obtain ⟨hl2, hh2⟩ := step_split hb hm hk hQ hqs d hd N'
  have hmm : N % m % k = N' % m % k := by rw [ha]
  rw [hl1, hl2, hmm]
  refine ⟨rfl, ?_, ?_⟩
  · exact Iff.rfl
  · -- `χ` 的块可加：`χ((N/m)*b + g) = χ(N/m) + χ(g)`，`g = ((N%m)%k*b+d)/m < b`
    have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos hk (by omega)
    have hb2 : 2 ≤ b := by rw [hb]; nlinarith
    have hg : (N % m / k * Q + ((N % m % k) * b + d) / m) < b := by
      have h1 : N % m / k < qs := by
        have : N % m < k * qs := by rw [← hm]; exact Nat.mod_lt _ hm0
        exact Nat.div_lt_of_lt_mul this
      have h2 : (N % m % k * b + d) / m < Q := by
        rw [Nat.div_lt_iff_lt_mul hm0]
        have hkb : k * b = m * Q := by rw [hb, hm]; ring
        have hlt1 : N % m % k * b + d < (N % m % k + 1) * b := by
          have : d < b := hd
          linarith
        have hle : (N % m % k + 1) * b ≤ k * b := Nat.mul_le_mul_right b (Nat.mod_lt _ hk)
        linarith
      have hle1 : N % m / k ≤ qs - 1 := by omega
      have hle2 : ((N % m % k) * b + d) / m ≤ Q - 1 := by omega
      have hmul : (N % m / k) * Q ≤ (qs - 1) * Q := Nat.mul_le_mul_right Q hle1
      have hqs1 : (qs - 1) * Q + (Q - 1) = qs * Q - 1 := by
        have : (qs - 1) * Q + Q = qs * Q := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      calc N % m / k * Q + ((N % m % k) * b + d) / m ≤ (qs - 1) * Q + (Q - 1) := by omega
        _ = qs * Q - 1 := hqs1
        _ < qs * Q := by omega
        _ = b := by rw [hb, mul_comm]
    have hg1 : (N % m / k * Q + ((N % m % k) * b + d) / m) < b ^ 1 := by rw [pow_one]; exact hg
    have e1 : chi b c M ((N / m) * b + (N % m / k * Q + (((N % m) % k) * b + d) / m)) =
        (chi b c M (N / m) + chi b c M (N % m / k * Q + ((((N % m) % k) * b + d) / m))) % M := by
      have e := chi_add b c M (N / m) (N % m / k * Q + (((N % m % k) * b + d) / m)) 1 hb2 (by omega) hg1
      rw [pow_one] at e
      exact e
    have hg1' : (N' % m / k * Q + ((N' % m % k) * b + d) / m) < b ^ 1 := by
      have : N' % m = N % m := ha.symm
      rw [this]
      exact hg1
    have e2 : chi b c M ((N' / m) * b + (N' % m / k * Q + (((N' % m % k) * b + d) / m))) =
        (chi b c M (N' / m) + chi b c M (N' % m / k * Q + ((((N' % m % k) * b + d) / m)))) % M := by
      have e := chi_add b c M (N' / m) (N' % m / k * Q + (((N' % m % k) * b + d) / m)) 1 hb2 (by omega) hg1'
      rw [pow_one] at e
      exact e
    have hmid : N % m / k * Q + (((N % m % k) * b + d) / m) =
        N' % m / k * Q + (((N' % m % k) * b + d) / m) := by rw [ha]
    rw [hh1, hh2, show N / m * b + N % m / k * Q + (N % m % k * b + d) / m =
        N / m * b + (N % m / k * Q + (N % m % k * b + d) / m) by ring,
      show N' / m * b + N' % m / k * Q + (N' % m % k * b + d) / m =
        N' / m * b + (N' % m / k * Q + (N' % m % k * b + d) / m) by ring,
      e1, e2, hχ, hmid]

/-- 约化状态：`(N % m, χ(N / m))`。 -/
def rstate (b c M m : ℕ) (N : ℕ) : ℕ × ℕ := (N % m, chi b c M (N / m))

/-- 词演化下的等价：若两前缀有相同约化状态，则在任意词接尾后仍同约化状态。 -/
lemma rstate_word (hb : b = Q * qs) (hm : m = k * qs) (hk : 0 < k) (hQ : 2 ≤ Q)
    (hqs : 2 ≤ qs) (hc0 : 0 < c) (hc : c < Q * qs) (hM : 2 ≤ M) (w : List (Fin b))
    (N N' : ℕ) (h : rstate b c M m N = rstate b c M m N') :
    rstate b c M m (N * b ^ w.length + val b w) =
      rstate b c M m (N' * b ^ w.length + val b w) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, pow_zero, mul_one, val_nil, add_zero]
    exact h
  | append_singleton v d ih =>
    rw [List.length_append, List.length_singleton, pow_succ, val_append_singleton]
    rw [show N * (b ^ v.length * b) + (val b v * b + d.val) =
        (N * b ^ v.length + val b v) * b + d.val by ring]
    rw [show N' * (b ^ v.length * b) + (val b v * b + d.val) =
        (N' * b ^ v.length + val b v) * b + d.val by ring]
    have hstate : rstate b c M m (N * b ^ v.length + val b v) =
        rstate b c M m (N' * b ^ v.length + val b v) := ih
    unfold rstate at hstate ⊢
    injection hstate with ha hchi
    obtain ⟨hl1, hh1⟩ := step_split hb hm hk hQ hqs d.val d.isLt (N * b ^ v.length + val b v)
    obtain ⟨hl2, hh2⟩ := step_split hb hm hk hQ hqs d.val d.isLt (N' * b ^ v.length + val b v)
    obtain ⟨_, _, hstep_chi⟩ := step_det hb hm hk hQ hqs hc0 hc hM d.val d.isLt
      (N * b ^ v.length + val b v) (N' * b ^ v.length + val b v) ha hchi
    have hmod_eq : ((N * b ^ v.length + val b v) * b + d.val) % m =
        ((N' * b ^ v.length + val b v) * b + d.val) % m := by
      rw [hl1, hl2, show (N * b ^ v.length + val b v) % m % k =
        (N' * b ^ v.length + val b v) % m % k by rw [ha]]
    exact Prod.ext hmod_eq hstep_chi

/-- 若两前缀有相同约化状态，则它们的左商相同。 -/
lemma qT_eq_of_rstate (hb : b = Q * qs) (hm : m = k * qs) (hk : 0 < k) (hQ : 2 ≤ Q)
    (hqs : 2 ≤ qs) (hc0 : 0 < c) (hc : c < Q * qs) (hM : 2 ≤ M) (r R : ℕ)
    (N N' : ℕ) (h : rstate b c M m N = rstate b c M m N') :
    qT b c M R m r N = qT b c M R m r N' := by
  ext w
  have hst := rstate_word hb hm hk hQ hqs hc0 hc hM w N N' h
  unfold rstate at hst
  injection hst with h1 h2
  show inT b c M R m r (N * b ^ w.length + val b w) ↔
    inT b c M R m r (N' * b ^ w.length + val b w)
  unfold inT
  rw [h1, h2]

/-- 约化 4-元组状态：`(β, s, t, x) = (N % m % k, [α = c / Q], [α = r / k], χ(N / m))`。 -/
def rstate4 (b c M m Q k r : ℕ) (N : ℕ) : ℕ × Bool × Bool × ℕ :=
  (N % m % k, decide (N % m / k = c / Q), decide (N % m / k = r / k), chi b c M (N / m))

/-- 若 `N % m = N' % m` 且 `χ(N/m) = χ(N'/m)`，则它们的 `rstate4` 显然相同。 -/
lemma rstate4_eq_of_rstate (b c M m Q k r : ℕ) (N N' : ℕ)
    (h : rstate b c M m N = rstate b c M m N') :
    rstate4 b c M m Q k r N = rstate4 b c M m Q k r N' := by
  unfold rstate at h
  injection h with h1 h2
  unfold rstate4
  rw [h1, h2]

end

end EJC28P12
