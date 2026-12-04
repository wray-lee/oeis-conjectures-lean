import Proofs.EJC_28_3_P12_Long_M5b

/-!
# EJC 28(3) P3.12 长文 B：键与左商（M5-proof.md §4.5–4.6 的数值版）

一般参数同 `Long_M5b`：`b = Q * qs`、`m = k * qs`。

本文件不走纸面稿的约化自动机 + Lemma D 路线，而直接在前缀值 `N` 上工作：
* 键 `Kn N = Kf (N % m) (χ(N / m))`（层 `β`、`s` 或合并后的 `y`、接受位）；
* `qT_eq_iff_Kn`：`qT N = qT N' ↔ Kn N = Kn N'`。
  - `←`（上界，引理 4.13）：同键则读任一位后约化状态相同，用 `qT_eq_of_rstate`；
  - `→`（下界，定理 4.18）：跨层用 `exists_suffix` 给的接受后缀与 `gcd(k, b) = 1`
    （`mod_k_eq_of_qT_eq`），同层读一位后用 `χ` 差（`chi_eq_of_qT_eq`）；
* `sc_eq_card_Kn`：`sc = |range Kn|`。
-/

namespace EJC28P12

/-! ### 左商的单步分解 -/

lemma val_cons (b : ℕ) (d : Fin b) (w : List (Fin b)) :
    val b (d :: w) = d.val * b ^ w.length + val b w := by
  have h := val_append b [d] w
  rw [val_singleton_eq] at h
  simpa using h

lemma mem_qT_cons (b c M R m r N : ℕ) (d : Fin b) (w : List (Fin b)) :
    d :: w ∈ qT b c M R m r N ↔ w ∈ qT b c M R m r (N * b + d.val) := by
  show inT b c M R m r (N * b ^ (d :: w).length + val b (d :: w)) ↔
    inT b c M R m r ((N * b + d.val) * b ^ w.length + val b w)
  rw [val_cons, List.length_cons, pow_succ]
  have e : N * (b ^ w.length * b) + (d.val * b ^ w.length + val b w) =
      (N * b + d.val) * b ^ w.length + val b w := by ring
  rw [e]

lemma qT_eq_of_step (b c M R m r N N' : ℕ)
    (h0 : inT b c M R m r N ↔ inT b c M R m r N')
    (h1 : ∀ d : Fin b, qT b c M R m r (N * b + d.val) = qT b c M R m r (N' * b + d.val)) :
    qT b c M R m r N = qT b c M R m r N' := by
  ext w
  cases w with
  | nil => rw [qT_nil, qT_nil]; exact h0
  | cons d w => rw [mem_qT_cons, mem_qT_cons, h1 d]

lemma qT_step_eq (b c M R m r N N' : ℕ) (h : qT b c M R m r N = qT b c M R m r N') (d : Fin b) :
    qT b c M R m r (N * b + d.val) = qT b c M R m r (N' * b + d.val) := by
  ext w
  rw [← mem_qT_cons, ← mem_qT_cons, h]

lemma inT_iff_of_qT_eq (b c M R m r N N' : ℕ) (h : qT b c M R m r N = qT b c M R m r N') :
    inT b c M R m r N ↔ inT b c M R m r N' := by
  rw [← qT_nil, ← qT_nil, h]

/-! ### 接受后缀 -/

lemma mem_qT_word (b c M R m r N s u : ℕ) (hb : 2 ≤ b) (hu : u < b ^ s) :
    wordOfLen hb s u ∈ qT b c M R m r N ↔ inT b c M R m r (N * b ^ s + u) := by
  show inT b c M R m r (N * b ^ (wordOfLen hb s u).length + val b (wordOfLen hb s u)) ↔ _
  rw [wordOfLen_length hb hu, val_wordOfLen]

lemma inT_long (b c M R m r N s u : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hm : 0 < m) (hu : u < b ^ s) :
    inT b c M R m r (N * b ^ s + u) ↔
      ((N % m) * b ^ s + u) % m = r ∧
        (chi b c M (N / m) + chi b c M (((N % m) * b ^ s + u) / m)) % M = R := by
  have h := long_iff b c M R m 0 r N s u hb hc hm (Nat.zero_le s) hu
  simp only [pow_zero, mul_one] at h
  exact h

/-- 同余数、同左商 ⇒ 同 `χ`（引理 4.16 的数值版）。 -/
lemma chi_eq_of_qT_eq (b c M R m r N N' : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b)
    (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m) (ha : N % m = N' % m)
    (hq : qT b c M R m r N = qT b c M R m r N') :
    chi b c M (N / m) = chi b c M (N' / m) := by
  have hc : c ≠ 0 := by omega
  obtain ⟨s, u, hu, hmod, hacc, -⟩ := exists_suffix b c M R m r (N % m) (chi b c M (N / m))
    hb hc hcb hM hR hm hr (Nat.mod_lt _ hm) (chi_lt b c M (by omega) _)
  have h1 : wordOfLen hb s u ∈ qT b c M R m r N := by
    rw [mem_qT_word b c M R m r N s u hb hu, inT_long b c M R m r N s u hb hc hm hu]
    exact ⟨hmod, hacc⟩
  rw [hq, mem_qT_word b c M R m r N' s u hb hu, inT_long b c M R m r N' s u hb hc hm hu,
    ← ha] at h1
  obtain ⟨-, h2⟩ := h1
  have h3 : (chi b c M (N / m) + chi b c M ((N % m * b ^ s + u) / m)) % M =
      (chi b c M (N' / m) + chi b c M ((N % m * b ^ s + u) / m)) % M := by rw [hacc, h2]
  have h4 := Nat.ModEq.add_right_cancel' _ h3
  unfold Nat.ModEq at h4
  rwa [Nat.mod_eq_of_lt (chi_lt b c M (by omega) _),
    Nat.mod_eq_of_lt (chi_lt b c M (by omega) _)] at h4

/-- 同左商 ⇒ 同层（引理 4.17 的数值版；用 `gcd(k, b) = 1`）。 -/
lemma mod_k_eq_of_qT_eq (b c M R m k r N N' : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b)
    (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m) (hkm : k ∣ m)
    (hkb : Nat.Coprime k b) (hq : qT b c M R m r N = qT b c M R m r N') :
    N % m % k = N' % m % k := by
  have hc : c ≠ 0 := by omega
  obtain ⟨s, u, hu, hmod, hacc, -⟩ := exists_suffix b c M R m r (N % m) (chi b c M (N / m))
    hb hc hcb hM hR hm hr (Nat.mod_lt _ hm) (chi_lt b c M (by omega) _)
  have h1 : wordOfLen hb s u ∈ qT b c M R m r N := by
    rw [mem_qT_word b c M R m r N s u hb hu, inT_long b c M R m r N s u hb hc hm hu]
    exact ⟨hmod, hacc⟩
  rw [hq, mem_qT_word b c M R m r N' s u hb hu, inT_long b c M R m r N' s u hb hc hm hu] at h1
  obtain ⟨h2, -⟩ := h1
  have e1 := Nat.mod_mod_of_dvd (N % m * b ^ s + u) hkm
  have e2 := Nat.mod_mod_of_dvd (N' % m * b ^ s + u) hkm
  rw [hmod] at e1
  rw [h2] at e2
  have h3 : N % m * b ^ s + u ≡ N' % m * b ^ s + u [MOD k] := e1.symm.trans e2
  have h4 := Nat.ModEq.add_right_cancel' u h3
  exact Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.pow_right s hkb) h4

/-! ### 单步的 `χ` 增量 -/

/-- 进位 `g_β(d) = ⌊(β b + d) / m⌋`。 -/
def gd (b m β d : ℕ) : ℕ := (β * b + d) / m

section

variable {b m Q qs k c M : ℕ}

lemma gd_lt (hb : b = Q * qs) (hm : m = k * qs) (hqs : 2 ≤ qs) (β d : ℕ) (hβ : β < k)
    (hd : d < b) : gd b m β d < Q := by
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos (by omega) (by omega)
  unfold gd
  rw [Nat.div_lt_iff_lt_mul hm0]
  have hkb : k * b = m * Q := by rw [hb, hm]; ring
  have h1 : β * b + d < k * b := by
    have := Nat.mul_le_mul_right b (show β + 1 ≤ k from hβ)
    rw [Nat.add_mul, one_mul] at this
    omega
  calc β * b + d < k * b := h1
    _ = Q * m := by rw [hkb, mul_comm]

lemma step_chi (hb : b = Q * qs) (hm : m = k * qs) (hk : 0 < k) (hQ : 2 ≤ Q)
    (hqs : 2 ≤ qs) (hc0 : 0 < c) (hc : c < Q * qs) (hM : 2 ≤ M) (d : ℕ) (hd : d < b) (N : ℕ) :
    chi b c M ((N * b + d) / m) =
      (chi b c M (N / m) +
        if N % m / k = c / Q ∧ gd b m (N % m % k) d = c % Q then 1 else 0) % M := by
  obtain ⟨-, hh⟩ := step_split hb hm hk hQ hqs d hd N
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos hk (by omega)
  have hb2 : 2 ≤ b := by rw [hb]; nlinarith
  have hα : N % m / k < qs :=
    Nat.div_lt_of_lt_mul (by rw [← hm]; exact Nat.mod_lt _ hm0)
  have hg : gd b m (N % m % k) d < Q := gd_lt hb hm hqs _ d (Nat.mod_lt _ hk) hd
  unfold gd at hg ⊢
  have hκ : N % m / k * Q + (N % m % k * b + d) / m < b := by
    have h1 := Nat.mul_le_mul_right Q (show N % m / k + 1 ≤ qs from hα)
    rw [Nat.add_mul, one_mul] at h1
    have hb' : b = qs * Q := by rw [hb, mul_comm]
    omega
  rw [hh, show N / m * b + N % m / k * Q + (N % m % k * b + d) / m =
      N / m * b ^ 1 + (N % m / k * Q + (N % m % k * b + d) / m) by ring,
    chi_add b c M _ _ 1 hb2 (by omega) (by rw [pow_one]; exact hκ),
    chi_digit_eq b c M _ hc0 hM hκ, mix_digit Q qs c _ _ (by omega) hg hc]
  by_cases h1 : N % m / k = c / Q <;> by_cases h2 : (N % m % k * b + d) / m = c % Q <;>
    simp [h1, h2]

end

/-! ### 键 -/

/-- 第 `β` 层属于 `D`（语义版，即引理 2.2(b)）：`g_β` 取到 `c0` 且不是常值。 -/
def inD (b m Q c β : ℕ) : Prop :=
  (∃ d < b, gd b m β d = c % Q) ∧ ∃ d < b, gd b m β d ≠ c % Q

/-- `g_β ≡ c0`（纸面稿的 `δ_β = 1`）。 -/
def allc0 (b m Q c β : ℕ) : Prop := ∀ d < b, gd b m β d = c % Q

lemma not_inD_cases {b m Q c β : ℕ} (h : ¬ inD b m Q c β) :
    (∀ d < b, gd b m β d ≠ c % Q) ∨ allc0 b m Q c β := by
  by_cases h1 : allc0 b m Q c β
  · exact Or.inr h1
  · left
    intro d hd heq
    apply h
    refine ⟨⟨d, hd, heq⟩, ?_⟩
    by_contra h2
    apply h1
    intro d' hd'
    by_contra h3
    exact h2 ⟨d', hd', h3⟩

open Classical in
/-- 余数 `a`、`χ = x` 的键（定义 4.12；接受位对所有层统一记录，非 `β_r` 层恒为假）。 -/
noncomputable def Kf (b m Q k c M R r a x : ℕ) : ℕ × Bool × ℕ × Bool :=
  if inD b m Q c (a % k) then (a % k, decide (a / k = c / Q), x, decide (a = r ∧ x = R))
  else (a % k, false,
    (if allc0 b m Q c (a % k) ∧ a / k = c / Q then (x + 1) % M else x),
    decide (a = r ∧ x = R))

/-- 前缀值 `N` 的键。 -/
noncomputable def Kn (b m Q k c M R r N : ℕ) : ℕ × Bool × ℕ × Bool :=
  Kf b m Q k c M R r (N % m) (chi b c M (N / m))

lemma Kf_fst (b m Q k c M R r a x : ℕ) : (Kf b m Q k c M R r a x).1 = a % k := by
  unfold Kf; split_ifs <;> rfl

lemma succ_mod_ne (M x : ℕ) (hM : 2 ≤ M) : (x + 1) % M ≠ (x + 0) % M := by
  intro h
  have h2 := Nat.ModEq.add_left_cancel' x h
  unfold Nat.ModEq at h2
  rw [Nat.mod_eq_of_lt (by omega : 1 < M), Nat.zero_mod] at h2
  omega

section

variable {b m Q qs k c M : ℕ}

/-- 键划分 = 左商划分（引理 4.13 + 定理 4.18）。 -/
theorem qT_eq_iff_Kn (hb : b = Q * qs) (hm : m = k * qs) (hk : 0 < k) (hQ : 2 ≤ Q)
    (hqs : 2 ≤ qs) (hc0 : 0 < c) (hc : c < Q * qs) (hM : 2 ≤ M) (R r : ℕ) (hR : R < M)
    (hr : r < m) (hkb : Nat.Coprime k b) (N N' : ℕ) :
    qT b c M R m r N = qT b c M R m r N' ↔
      Kn b m Q k c M R r N = Kn b m Q k c M R r N' := by
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos hk (by omega)
  have hb2 : 2 ≤ b := by rw [hb]; nlinarith
  have hcb : c < b := by rw [hb]; exact hc
  have hkm : k ∣ m := by rw [hm]; exact Dvd.intro qs rfl
  have hxM : ∀ n, chi b c M n < M := fun n => chi_lt b c M (by omega) n
  have hres : ∀ n d, d < b → (n * b + d) % m = (n % m % k * b + d) % m :=
    fun n d hd => (step_split hb hm hk hQ hqs d hd n).1
  constructor
  · intro hq
    have hβ := mod_k_eq_of_qT_eq b c M R m k r N N' hb2 hc0 hcb hM hR hm0 hr hkm hkb hq
    have hacc := inT_iff_of_qT_eq b c M R m r N N' hq
    unfold inT at hacc
    have hstep : ∀ d, d < b →
        (chi b c M (N / m) +
          if N % m / k = c / Q ∧ gd b m (N % m % k) d = c % Q then 1 else 0) % M =
        (chi b c M (N' / m) +
          if N' % m / k = c / Q ∧ gd b m (N % m % k) d = c % Q then 1 else 0) % M := by
      intro d hd
      have h1 := chi_eq_of_qT_eq b c M R m r (N * b + d) (N' * b + d) hb2 hc0 hcb hM hR hm0 hr
        (by rw [hres N d hd, hres N' d hd, hβ]) (qT_step_eq b c M R m r N N' hq ⟨d, hd⟩)
      rw [step_chi hb hm hk hQ hqs hc0 hc hM d hd N,
        step_chi hb hm hk hQ hqs hc0 hc hM d hd N', ← hβ] at h1
      exact h1
    unfold Kn Kf
    rw [← hβ]
    by_cases hD : inD b m Q c (N % m % k)
    · rw [if_pos hD, if_pos hD]
      obtain ⟨⟨d1, hd1, hg1⟩, ⟨d2, hd2, hg2⟩⟩ := hD
      have hx : chi b c M (N / m) = chi b c M (N' / m) := by
        have h := hstep d2 hd2
        rw [if_neg (fun h => hg2 h.2), if_neg (fun h => hg2 h.2), add_zero, add_zero,
          Nat.mod_eq_of_lt (hxM _), Nat.mod_eq_of_lt (hxM _)] at h
        exact h
      have hs : (N % m / k = c / Q ↔ N' % m / k = c / Q) := by
        have h := hstep d1 hd1
        by_cases h1 : N % m / k = c / Q <;> by_cases h2 : N' % m / k = c / Q
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · rw [if_pos ⟨h1, hg1⟩, if_neg (fun h => h2 h.1), hx] at h
          exact absurd h (succ_mod_ne M _ hM)
        · rw [if_neg (fun h => h1 h.1), if_pos ⟨h2, hg1⟩, hx] at h
          exact absurd h.symm (succ_mod_ne M _ hM)
        · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨rfl, decide_eq_decide.mpr hs, hx, decide_eq_decide.mpr hacc⟩
    · rw [if_neg hD, if_neg hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      refine ⟨rfl, rfl, ?_, decide_eq_decide.mpr hacc⟩
      rcases not_inD_cases hD with hno | hall
      · have hnall : ¬ allc0 b m Q c (N % m % k) :=
          fun h => hno 0 (by omega) (h 0 (by omega))
        rw [if_neg (fun h => hnall h.1), if_neg (fun h => hnall h.1)]
        have h := hstep 0 (by omega)
        rw [if_neg (fun h => hno 0 (by omega) h.2), if_neg (fun h => hno 0 (by omega) h.2),
          add_zero, add_zero, Nat.mod_eq_of_lt (hxM _), Nat.mod_eq_of_lt (hxM _)] at h
        exact h
      · have h := hstep 0 (by omega)
        have hg0 : gd b m (N % m % k) 0 = c % Q := hall 0 (by omega)
        by_cases h1 : N % m / k = c / Q <;> by_cases h2 : N' % m / k = c / Q
        · rw [if_pos ⟨hall, h1⟩, if_pos ⟨hall, h2⟩]
          rw [if_pos ⟨h1, hg0⟩, if_pos ⟨h2, hg0⟩] at h
          exact h
        · rw [if_pos ⟨hall, h1⟩, if_neg (fun h => h2 h.2)]
          rw [if_pos ⟨h1, hg0⟩, if_neg (fun h => h2 h.1), add_zero,
            Nat.mod_eq_of_lt (hxM (N' / m))] at h
          exact h
        · rw [if_neg (fun h => h1 h.2), if_pos ⟨hall, h2⟩]
          rw [if_neg (fun h => h1 h.1), if_pos ⟨h2, hg0⟩, add_zero,
            Nat.mod_eq_of_lt (hxM (N / m))] at h
          exact h
        · rw [if_neg (fun h => h1 h.2), if_neg (fun h => h2 h.2)]
          rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1), add_zero, add_zero,
            Nat.mod_eq_of_lt (hxM _), Nat.mod_eq_of_lt (hxM _)] at h
          exact h
  · intro hK
    have hβ : N % m % k = N' % m % k := by
      have := congrArg Prod.fst hK
      unfold Kn at this
      rwa [Kf_fst, Kf_fst] at this
    unfold Kn Kf at hK
    rw [← hβ] at hK
    apply qT_eq_of_step
    · unfold inT
      by_cases hD : inD b m Q c (N % m % k)
      · rw [if_pos hD, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hK
        exact decide_eq_decide.mp hK.2.2.2
      · rw [if_neg hD, if_neg hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hK
        exact decide_eq_decide.mp hK.2.2.2
    · intro d
      apply qT_eq_of_rstate hb hm hk hQ hqs hc0 hc hM r R
      unfold rstate
      refine Prod.ext ?_ ?_
      · show (N * b + d.val) % m = (N' * b + d.val) % m
        rw [hres N d.val d.isLt, hres N' d.val d.isLt, hβ]
      · show chi b c M ((N * b + d.val) / m) = chi b c M ((N' * b + d.val) / m)
        rw [step_chi hb hm hk hQ hqs hc0 hc hM d.val d.isLt N,
          step_chi hb hm hk hQ hqs hc0 hc hM d.val d.isLt N', ← hβ]
        by_cases hD : inD b m Q c (N % m % k)
        · rw [if_pos hD, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hK
          obtain ⟨-, hs, hx, -⟩ := hK
          have hs' := decide_eq_decide.mp hs
          rw [hx]
          by_cases h1 : N % m / k = c / Q
          · have h2 := hs'.mp h1
            by_cases hg : gd b m (N % m % k) d.val = c % Q
            · rw [if_pos ⟨h1, hg⟩, if_pos ⟨h2, hg⟩]
            · rw [if_neg (fun h => hg h.2), if_neg (fun h => hg h.2)]
          · have h2 : ¬ N' % m / k = c / Q := fun h => h1 (hs'.mpr h)
            rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1)]
        · rw [if_neg hD, if_neg hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hK
          obtain ⟨-, -, hy, -⟩ := hK
          rcases not_inD_cases hD with hno | hall
          · rw [if_neg (fun h => hno d.val d.isLt h.2), if_neg (fun h => hno d.val d.isLt h.2)]
            have hnall : ¬ allc0 b m Q c (N % m % k) :=
              fun h => hno 0 (by omega) (h 0 (by omega))
            rw [if_neg (fun h => hnall h.1), if_neg (fun h => hnall h.1)] at hy
            rw [hy]
          · have hgd : gd b m (N % m % k) d.val = c % Q := hall d.val d.isLt
            by_cases h1 : N % m / k = c / Q <;> by_cases h2 : N' % m / k = c / Q
            · rw [if_pos ⟨hall, h1⟩, if_pos ⟨hall, h2⟩] at hy
              rw [if_pos ⟨h1, hgd⟩, if_pos ⟨h2, hgd⟩]
              exact hy
            · rw [if_pos ⟨hall, h1⟩, if_neg (fun h => h2 h.2)] at hy
              rw [if_pos ⟨h1, hgd⟩, if_neg (fun h => h2 h.1), add_zero,
                Nat.mod_eq_of_lt (hxM (N' / m))]
              exact hy
            · rw [if_neg (fun h => h1 h.2), if_pos ⟨hall, h2⟩] at hy
              rw [if_neg (fun h => h1 h.1), if_pos ⟨h2, hgd⟩, add_zero,
                Nat.mod_eq_of_lt (hxM (N / m))]
              exact hy
            · rw [if_neg (fun h => h1 h.2), if_neg (fun h => h2 h.2)] at hy
              rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1), hy]

end

lemma card_range_eq_of_ker {α β γ : Type*} (f : α → β) (g : α → γ)
    (h : ∀ a a', f a = f a' ↔ g a = g a') :
    Nat.card (Set.range f) = Nat.card (Set.range g) := by
  have hk : Setoid.ker f = Setoid.ker g := Setoid.ext fun a a' => h a a'
  rw [← Nat.card_congr (Setoid.quotientKerEquivRange f),
    ← Nat.card_congr (Setoid.quotientKerEquivRange g), hk]

section

variable {b m Q qs k c M : ℕ}

/-- `sc = |range Kn|`。 -/
theorem sc_eq_card_Kn (hb : b = Q * qs) (hm : m = k * qs) (hk : 0 < k) (hQ : 2 ≤ Q)
    (hqs : 2 ≤ qs) (hc0 : 0 < c) (hc : c < Q * qs) (hM : 2 ≤ M) (R r : ℕ) (hR : R < M)
    (hr : r < m) (hkb : Nat.Coprime k b) :
    sc (L b c M R m r) = Nat.card (Set.range (Kn b m Q k c M R r)) := by
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos hk (by omega)
  have hb2 : 2 ≤ b := by rw [hb]; nlinarith
  rw [sc_eq_card_qT b c M R m r hb2 hm0 hr]
  exact card_range_eq_of_ker _ _ (qT_eq_iff_Kn hb hm hk hQ hqs hc0 hc hM R r hR hr hkb)

end

end EJC28P12
