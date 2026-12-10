import Proofs.EJC_28_3_P12_Long_M2

/-!
# r27 M6a: c = 0 基础件（M6_y1、piZ 判据、成员坐标、witness）

纸面 `release/papers/ejc-28-3-p12-long/paper.tex` 第 10 节。
`piZ`、`clsZ`、`M6_y1` 逐字照冻结件 `.scratch/r27-zero/M6-stmt-frozen.lean`；
`M6` 在 M6 模块。
-/

namespace EJC28P12

/-- 纸面 `π_k(N) = (N mod k, [N < k], χ(⌊N/k⌋))`。 -/
def piZ (b M k N : ℕ) : ℕ × Bool × ℕ :=
  (N % k, decide (N < k), chi b 0 M (N / k))

/-- 纸面 `C_T(N)`：与前缀值 `N` 在 `T` 下左商相同的全部前缀值所到达的三元组集合
（纸面 L2050："the set of reachable prefix triples" of that class）。 -/
def clsZ (b M R m r N : ℕ) : Set (ℕ × Bool × ℕ) :=
  {τ | ∃ N', piZ b M m N' = τ ∧ qT b 0 M R m r N' = qT b 0 M R m r N}

/-! ### digits 计数（c = 0） -/

/-- 零计数（非取模）沿尾接相加。 -/
lemma count0_append_digits (b u a : ℕ) (hb : 2 ≤ b) (ha : 0 < a) :
    (Nat.digits b (u + b ^ (Nat.digits b u).length * a)).count 0 =
      (Nat.digits b u).count 0 + (Nat.digits b a).count 0 := by
  have h := Nat.digits_append_digits (b := b) (n := u) (m := a) (show 0 < b by omega)
  rw [← h, List.count_append]

/-- 尾接单数字：`u * b + a`，`a < b`、`a ≠ 0` 时 `Nat.digits b u ++ [a]`。 -/
lemma digits_mul_base_add (b u a : ℕ) (hb : 2 ≤ b) (ha0 : a ≠ 0) (hab : a < b) :
    Nat.digits b (u * b + a) = a :: Nat.digits b u := by
  have hb0 : 0 < b := by omega
  have hpos : 0 < u * b + a := by omega
  rw [Nat.digits_def' (show 1 < b by omega) hpos]
  have hdiv : (u * b + a) / b = u := by
    rw [Nat.mul_comm u b, Nat.mul_add_div hb0, Nat.div_eq_of_lt hab, add_zero]
  have hmod : (u * b + a) % b = a := by
    rw [show u * b + a = a + b * u by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hab]
  rw [hdiv, hmod]

/-- `χ(b^t) = t % M`。 -/
lemma chi_pow_digit (b M t : ℕ) (hb : 2 ≤ b) :
    chi b 0 M (b ^ t) = t % M := by
  have hd : Nat.digits b (b ^ t) = List.replicate t 0 ++ [1] := by
    have h := Nat.digits_base_pow_mul (b := b) (k := t) (m := 1) (by omega) (by norm_num)
    rw [Nat.digits_of_lt b 1 (by norm_num) (by omega)] at h
    rw [← h]
    ring_nf
  rw [chi_def, hd, List.count_append, List.count_replicate]
  simp [List.count_singleton']

/-- `y ≥ 1` 时 `χ(b^l * y) = (χ(y) + l) % M`。 -/
lemma chi_mul_pow_zero (b M l y : ℕ) (hb : 2 ≤ b) (hy : 0 < y) :
    chi b 0 M (b ^ l * y) = (chi b 0 M y + l) % M := by
  rw [chi_def, chi_def, Nat.digits_base_pow_mul (by omega) hy,
    List.count_append, List.count_replicate]
  rw [show (if (0 == 0) = true then l else 0) = l from rfl]
  simp only [Nat.add_mod, Nat.mod_mod]
  rw [Nat.add_comm]

/-- `χ(u * b + a) = (χ(u) + (if a = 0 then 1 else 0)) % M`（`a < b`）。 -/
lemma chi_mul_base_add (b M u a : ℕ) (hb : 2 ≤ b) (hab : a < b) (hu : u ≠ 0) :
    chi b 0 M (u * b + a) = (chi b 0 M u + (if a = 0 then 1 else 0)) % M := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have h : u * b + 0 = b ^ 1 * u := by ring
    rw [h, chi_mul_pow_zero b M 1 u hb (Nat.pos_of_ne_zero hu)]
    simp
  · rw [chi_def, chi_def, digits_mul_base_add b u a hb (by omega) hab,
      List.count_cons, show (a == 0) = false from by simp [show a ≠ 0 by omega],
      if_neg (show ¬ a = 0 by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mod_mod]

/-- `χ(u + b^len(u) * a)` 的取模版，`a ≥ 1`。 -/
lemma chi_append_zero (b M u a : ℕ) (hb : 2 ≤ b) (ha : 0 < a) :
    chi b 0 M (u + b ^ (Nat.digits b u).length * a) =
      (chi b 0 M u + chi b 0 M a) % M := by
  rw [chi_def, chi_def, chi_def, count0_append_digits b u a hb ha, Nat.add_mod]

/-- c=0 版 block 计数：`a ≥ 1`、`u < b^s` 时
`chi (a * b^s + u) = (chi a + chi u + (s - len u)) % M`。 -/
lemma chi_block_zero (b M a u s : ℕ) (hb : 2 ≤ b) (ha : 0 < a) (hu : u < b ^ s) :
    chi b 0 M (a * b ^ s + u) =
      (chi b 0 M a + chi b 0 M u + (s - (Nat.digits b u).length)) % M := by
  have hb1 : 1 < b := by omega
  have hlen : (Nat.digits b u).length ≤ s :=
    (Nat.digits_length_le_iff hb1 u).mpr hu
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · have h := Nat.digits_base_pow_mul (b := b) (k := s) (m := a) hb1 ha
    rw [show a * b ^ s + 0 = b ^ s * a by ring, chi_def, chi_def, chi_def, h,
      List.count_append, List.count_replicate, Nat.digits_zero, List.count_nil]
    simp only [List.count_replicate_self, Nat.digits_zero, List.length_nil, Nat.sub_zero,
      Nat.zero_mod]
    rw [show (if (0 == 0) = true then s else 0) = s from rfl]
    simp only [Nat.zero_mod, Nat.add_zero, Nat.add_mod, Nat.mod_mod]
    rw [Nat.add_comm]
  · have hd := Nat.digits_append_zeroes_append_digits (b := b)
      (k := s - (Nat.digits b u).length) (m := a) (n := u) hb1 ha
    rw [show (Nat.digits b u).length + (s - (Nat.digits b u).length) = s by omega] at hd
    rw [show a * b ^ s + u = u + b ^ s * a by ring, chi_def, chi_def, chi_def, ← hd,
      List.count_append, List.count_append, List.count_replicate, Nat.add_mod, Nat.add_mod]
    rw [show (if (0 == 0) = true then s - (Nat.digits b u).length else 0) =
        s - (Nat.digits b u).length from rfl]
    have hL : ((List.count 0 (Nat.digits b u) + (s - (Nat.digits b u).length)) % M % M +
        List.count 0 (Nat.digits b a) % M % M) % M =
        (List.count 0 (Nat.digits b u) + (s - (Nat.digits b u).length) +
          List.count 0 (Nat.digits b a)) % M := by
      simp only [Nat.mod_mod, ← Nat.add_mod]
    rw [hL]
    have eR : (List.count 0 (Nat.digits b a) % M + List.count 0 (Nat.digits b u) % M +
        (s - (Nat.digits b u).length)) % M =
        (List.count 0 (Nat.digits b a) + List.count 0 (Nat.digits b u) +
          (s - (Nat.digits b u).length)) % M := by
      conv_lhs => rw [← Nat.mod_add_div (s - (Nat.digits b u).length) M]
      rw [show List.count 0 (Nat.digits b a) % M + List.count 0 (Nat.digits b u) % M +
            ((s - (Nat.digits b u).length) % M + M * ((s - (Nat.digits b u).length) / M)) =
          (List.count 0 (Nat.digits b a) % M + List.count 0 (Nat.digits b u) % M +
            (s - (Nat.digits b u).length) % M) +
            M * ((s - (Nat.digits b u).length) / M) by ring,
        Nat.add_mul_mod_self_left]
      have e1 : (List.count 0 (Nat.digits b a) % M + List.count 0 (Nat.digits b u) % M) % M =
          (List.count 0 (Nat.digits b a) + List.count 0 (Nat.digits b u)) % M :=
        (Nat.add_mod _ _ _).symm
      have e2 : ((List.count 0 (Nat.digits b a) + List.count 0 (Nat.digits b u)) % M +
          (s - (Nat.digits b u).length) % M) % M =
          (List.count 0 (Nat.digits b a) + List.count 0 (Nat.digits b u) +
            (s - (Nat.digits b u).length)) % M :=
        (Nat.add_mod _ _ _).symm
      rw [show List.count 0 (Nat.digits b a) % M + List.count 0 (Nat.digits b u) % M +
            (s - (Nat.digits b u).length) % M =
          (List.count 0 (Nat.digits b a) % M + List.count 0 (Nat.digits b u) % M) +
            (s - (Nat.digits b u).length) % M from rfl,
        Nat.add_mod (List.count 0 (Nat.digits b a) % M + List.count 0 (Nat.digits b u) % M)
          ((s - (Nat.digits b u).length) % M) M, Nat.mod_mod, e1, ← Nat.add_mod]
    rw [eR]
    congr 1
    ring

/-- `r' = b*r + d0 < m*b`。 -/
lemma rp_lt (b m r d0 : ℕ) (hr : r < m) (hd0 : d0 < b) : b * r + d0 < m * b := by
  calc b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 (b * r)
    _ = (r + 1) * b := by ring
    _ ≤ m * b := Nat.mul_le_mul_right b (by omega)

/-- `q0 = r'/m < b`。 -/
lemma q0_lt (b m r d0 : ℕ) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    (b * r + d0) / m < b := by
  apply (Nat.div_lt_iff_lt_mul hm).2
  calc b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 (b * r)
    _ = b * (r + 1) := by ring
    _ ≤ b * m := Nat.mul_le_mul_left b (by omega)

/-- `χ(q0) = if q0 = 0 then 0 else 0`：`q0 < b` 时 `χ(q0) = 0`。 -/
lemma chi_q0 (b M q0 : ℕ) (hb : 2 ≤ b) (hq : q0 < b) :
    chi b 0 M q0 = 0 := by
  rcases Nat.eq_zero_or_pos q0 with rfl | h0
  · exact chi_zero b 0 M
  · rw [chi_def, Nat.digits_of_lt b q0 (by omega) hq,
      List.count_singleton', if_neg (show q0 ≠ 0 by omega), Nat.zero_mod]

/-- `nil` 尾接数字 1 的 χ：`χ(b^t * b + τ) = (t + [τ=0]) % M`（`τ < b`）。 -/
lemma chi_pow_mul_add (b M t τ : ℕ) (hb : 2 ≤ b) (hτ : τ < b) :
    chi b 0 M (b ^ t * b + τ) = (t + (if τ = 0 then 1 else 0)) % M := by
  rw [chi_mul_base_add b M (b ^ t) τ hb hτ (pow_ne_zero t (by omega)),
    chi_pow_digit b M t hb,
    show ((t + (if τ = 0 then 1 else 0)) % M) =
      (((t % M) + ((if τ = 0 then 1 else 0) % M)) % M) from Nat.add_mod t _ M,
    Nat.add_mod (t % M) (if τ = 0 then 1 else 0) M, Nat.mod_mod]

/-! ### M6_y1 -/

/-- `y1 = b^R` 满足纸面对 `y1` 的要求（`y1 ≥ 1`、`χ(y1) = R`），使主定理的全称量词非空洞。 -/
theorem M6_y1 (b M R : ℕ) (hb : 2 ≤ b) (hR : R < M) :
    0 < b ^ R ∧ chi b 0 M (b ^ R) = R := by
  exact ⟨pow_pos (by omega) R, by rw [chi_pow_digit b M R hb, Nat.mod_eq_of_lt hR]⟩

/-! ### A 判据：同 piZ ⇒ 同 qT -/


/-- `T'` 成员的 `piZ` 坐标（纸面 L2039/L2047 的坐标计算）：
`N / (m*b) ≥ 1` 时为 `((r')%m, false, (R + [q0=0]) % M)`；
`N = r'` 时 `R = 0` 且坐标为 `(r'%m, decide (r'<m), 0)`。 -/
lemma piZ_inT_mem (b M R m r d0 N : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (hN : inT b 0 M R (m * b) (b * r + d0) N) :
    (piZ b M m N = ((b * r + d0) % m, false,
        (R + (if (b * r + d0) / m = 0 then 1 else 0)) % M) ∧ 0 < N / (m * b)) ∨
      (R = 0 ∧ N = b * r + d0 ∧
        piZ b M m N = ((b * r + d0) % m, decide (b * r + d0 < m), 0)) := by
  have hNmem := hN
  obtain ⟨hmod, hchi⟩ := hN
  have hrp : b * r + d0 < m * b := rp_lt b m r d0 hr hd0
  have hq0lt : (b * r + d0) / m < b := q0_lt b m r d0 hm hr hd0
  rcases Nat.eq_zero_or_pos (N / (m * b)) with h0 | hpos
  · have hch0 : chi b 0 M (N / (m * b)) = 0 := by rw [h0]; exact chi_zero b 0 M
    rw [hch0] at hchi
    have hNeq : N = b * r + d0 := by
      have h := Nat.div_add_mod N (m * b)
      rw [h0, hmod] at h
      omega
    refine Or.inr ⟨hchi.symm, hNeq, ?_⟩
    subst hNeq
    have hpi : piZ b M m (b * r + d0) =
        ((b * r + d0) % m, decide (b * r + d0 < m),
          chi b 0 M ((b * r + d0) / m)) := rfl
    rw [hpi, chi_q0 b M ((b * r + d0) / m) hb hq0lt]
  · refine Or.inl ⟨?_, hpos⟩
    have hmodm : N % m = (b * r + d0) % m :=
      mem_prefix_mod b 0 M R m r d0 N hm hNmem
    have hNge : ¬ N < m := by
      have h1 : m * b * 1 ≤ m * b * (N / (m * b)) := Nat.mul_le_mul_left _ hpos
      have h2 : m ≤ m * b := Nat.le_mul_of_pos_right m (by omega)
      have h3 := Nat.div_add_mod N (m * b)
      omega
    have hchim : chi b 0 M (N / m) =
        (R + (if (b * r + d0) / m = 0 then 1 else 0)) % M := by
      rw [mem_prefix_div b 0 M R m r d0 N hm hNmem,
        show b * (N / (m * b)) + (b * r + d0) / m =
          (N / (m * b)) * b + (b * r + d0) / m by ring,
        chi_mul_base_add b M (N / (m * b)) ((b * r + d0) / m) hb hq0lt (by omega), hchi]
    have hpi : piZ b M m N = (N % m, decide (N < m), chi b 0 M (N / m)) := rfl
    rw [hpi, hmodm, show decide (N < m) = false from by simp [hNge], hchim]

/-! ### A 判据：同 piZ ⇒ 同 qT -/

/-- 同 `piZ` 三元组 ⇒ 同左商（纸面 L2015–2020）。 -/
lemma qT_eq_of_piZ_eq (b M R k r0 N N' : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hr0 : r0 < k)
    (h : piZ b M k N = piZ b M k N') :
    qT b 0 M R k r0 N = qT b 0 M R k r0 N' := by
  have hm1 : N % k = N' % k := congrArg Prod.fst h
  have hm2 : decide (N < k) = decide (N' < k) := congrArg (fun p => p.2.1) h
  have hm3 : chi b 0 M (N / k) = chi b 0 M (N' / k) := congrArg (fun p => p.2.2) h
  have hltiff : (N < k) ↔ (N' < k) := by
    constructor
    · intro hNk
      by_contra hcon
      have e1 : decide (N < k) = true := by simp [hNk]
      have e2 : decide (N' < k) = false := by simp [hcon]
      rw [e1, e2] at hm2
      exact Bool.noConfusion hm2
    · intro hN'k
      by_contra hcon
      have e1 : decide (N < k) = false := by simp [hcon]
      have e2 : decide (N' < k) = true := by simp [hN'k]
      rw [e1, e2] at hm2
      exact Bool.noConfusion hm2
  ext w
  change inT b 0 M R k r0 (N * b ^ w.length + val b w) ↔
    inT b 0 M R k r0 (N' * b ^ w.length + val b w)
  have key : N' % k = N % k → (N' < k ↔ N < k) →
      chi b 0 M (N' / k) = chi b 0 M (N / k) →
      (inT b 0 M R k r0 (N' * b ^ w.length + val b w) ↔
        inT b 0 M R k r0 (N * b ^ w.length + val b w)) := by
    intro hmX hltX hchiX
    obtain ⟨e1X, e2X⟩ := split_mod_div N' k (b ^ w.length) (val b w) hk
    obtain ⟨e1N, e2N⟩ := split_mod_div N k (b ^ w.length) (val b w) hk
    have hmodeq : (N' * b ^ w.length + val b w) % k =
        (N * b ^ w.length + val b w) % k := by
      rw [e1X, e1N, hmX]
    have hu : val b w < b ^ w.length := val_lt_base_pow_length hb w
    have hj : N' % k < k := Nat.mod_lt _ hk
    have h1 : (N' % k + 1) * b ^ w.length ≤ k * b ^ w.length :=
      Nat.mul_le_mul_right _ (show N' % k + 1 ≤ k by omega)
    have h2 : (N' % k + 1) * b ^ w.length = N' % k * b ^ w.length + b ^ w.length := by
      ring
    have hXlt : (N' % k) * b ^ w.length + val b w < k * b ^ w.length := by omega
    have hAlt : ((N' % k) * b ^ w.length + val b w) / k < b ^ w.length :=
      (Nat.div_lt_iff_lt_mul hk).2 (by
        have e : k * b ^ w.length = b ^ w.length * k := Nat.mul_comm _ _
        rwa [e] at hXlt)
    have hchieq : chi b 0 M ((N' * b ^ w.length + val b w) / k) =
        chi b 0 M ((N * b ^ w.length + val b w) / k) := by
      rw [e2X, e2N, hmX]
      by_cases hX0 : N' / k = 0
      · have hXlt2 : N' < k := by
          have hd := Nat.div_add_mod N' k
          rw [hX0] at hd
          omega
        have hNk : N < k := hltX.mp hXlt2
        have hN0 : N / k = 0 := Nat.div_eq_of_lt hNk
        rw [hX0, hN0]
      · have hXpos : 0 < N' / k := Nat.pos_of_ne_zero hX0
        have hNge : k ≤ N := by
          by_contra hc
          push_neg at hc
          exact hX0 (Nat.div_eq_of_lt (hltX.mpr hc))
        have hNpos : 0 < N / k := by
          rcases Nat.eq_zero_or_pos (N / k) with hz | hp
          · exfalso
            have hd := Nat.div_add_mod N k
            rw [hz] at hd
            have hjN := Nat.mod_lt N hk
            omega
          · exact hp
        rw [chi_block_zero b M (N' / k) (((N % k) * b ^ w.length + val b w) / k) w.length hb hXpos
            (by rwa [hmX] at hAlt),
          chi_block_zero b M (N / k) (((N % k) * b ^ w.length + val b w) / k) w.length hb hNpos
            (by rwa [hmX] at hAlt),
          hchiX]
    unfold inT
    rw [hmodeq, hchieq]
  exact (key hm1.symm hltiff.symm hm3.symm).symm

/-! ### B：成员坐标 -/

/-- `r' ∈ T' ↔ R = 0`（纸面 lem:member(1) 第一断言）。 -/
lemma inT_rp_iff (b M R m r d0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    inT b 0 M R (m * b) (b * r + d0) (b * r + d0) ↔ R = 0 := by
  have hrp : b * r + d0 < m * b := rp_lt b m r d0 hr hd0
  unfold inT
  rw [Nat.mod_eq_of_lt hrp, Nat.div_eq_of_lt hrp, chi_zero]
  exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩

/-- `r' + m*b*y ∈ T'` 且坐标为 `(s0, 0, xB)`（纸面 lem:member(2)）。 -/
lemma mem_rp_add_mul (b M R m r d0 y : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) (hy0 : 0 < y) (hy : chi b 0 M y = R) :
    inT b 0 M R (m * b) (b * r + d0) (b * r + d0 + m * b * y) ∧
      piZ b M m (b * r + d0 + m * b * y) =
        ((b * r + d0) % m, false,
          (R + (if (b * r + d0) / m = 0 then 1 else 0)) % M) := by
  have hrp : b * r + d0 < m * b := rp_lt b m r d0 hr hd0
  have hq0lt : (b * r + d0) / m < b := q0_lt b m r d0 hm hr hd0
  have hmul : 0 < m * b := Nat.mul_pos hm (by omega)
  have hNsmod : (b * r + d0 + m * b * y) % m = (b * r + d0) % m := by
    rw [show b * r + d0 + m * b * y = m * (b * y) + (b * r + d0) by ring,
      Nat.mul_add_mod]
  have hNsdiv : (b * r + d0 + m * b * y) / m = b * y + (b * r + d0) / m := by
    have hdecomp : b * r + d0 + m * b * y =
        m * (b * y + (b * r + d0) / m) + (b * r + d0) % m := by
      calc b * r + d0 + m * b * y = (b * r + d0) + m * (b * y) := by ring
        _ = (m * ((b * r + d0) / m) + (b * r + d0) % m) + m * (b * y) := by
          rw [Nat.div_add_mod]
        _ = _ := by ring
    rw [hdecomp, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), add_zero]
  have hchimem : chi b 0 M (b * y + (b * r + d0) / m) =
      (R + (if (b * r + d0) / m = 0 then 1 else 0)) % M := by
    rw [show b * y + (b * r + d0) / m = y * b + (b * r + d0) / m by ring,
      chi_mul_base_add b M y ((b * r + d0) / m) hb hq0lt (by omega), hy]
  have hdivmb : (b * r + d0 + m * b * y) / (m * b) = y := by
    rw [Nat.add_comm (b * r + d0) (m * b * y), Nat.mul_add_div hmul,
      Nat.div_eq_of_lt hrp, add_zero]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Nat.add_comm (b * r + d0) (m * b * y), Nat.mul_add_mod,
      Nat.mod_eq_of_lt hrp]
  · rw [hdivmb, hy]
  · have hNge : ¬ (b * r + d0 + m * b * y) < m := by
      have h1 : m * b ≤ m * b * y := Nat.le_mul_of_pos_right _ hy0
      have h2 : m ≤ m * b := Nat.le_mul_of_pos_right m (by omega)
      omega
    have hpi : piZ b M m (b * r + d0 + m * b * y) =
        ((b * r + d0 + m * b * y) % m, decide (b * r + d0 + m * b * y < m),
          chi b 0 M ((b * r + d0 + m * b * y) / m)) := rfl
    rw [hpi, hNsmod, show decide (b * r + d0 + m * b * y < m) = false from by
      simp [hNge], hNsdiv, hchimem]

/-! ### D：分裂 witness -/

/-- 存在 `N ≥ m` 与成员坐标相同却不在 `T'` 中（纸面 lem:witness）。 -/
lemma exists_witness (b M R m r d0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    ∃ N, m ≤ N ∧
      piZ b M m N = ((b * r + d0) % m, false,
        (R + (if (b * r + d0) / m = 0 then 1 else 0)) % M) ∧
      ¬ inT b 0 M R (m * b) (b * r + d0) N := by
  have hq0lt : (b * r + d0) / m < b := q0_lt b m r d0 hm hr hd0
  set q0 := (b * r + d0) / m with hq0def
  set s0 := (b * r + d0) % m with hs0def
  set xB := (R + (if q0 = 0 then 1 else 0)) % M with hxBdef
  have hs0lt : s0 < m := Nat.mod_lt _ hm
  have hxBlt : xB < M := Nat.mod_lt _ (by omega)
  obtain ⟨Y, hYchiM, hYmod, hYpos⟩ :
      ∃ Y, chi b 0 M Y = xB ∧ Y % b ≠ q0 ∧ 0 < Y := by
    by_cases hcase : ∃ τ : ℕ, 1 ≤ τ ∧ τ < b ∧ τ ≠ q0 % b
    · obtain ⟨τ, hτ1, hτb, hτne⟩ := hcase
      refine ⟨b ^ xB * b + τ, ?_, ?_, Nat.add_pos_left
        (Nat.mul_pos (pow_pos (by omega) xB) (by omega)) τ⟩
      · have h := chi_pow_mul_add b M xB τ hb hτb
        rw [if_neg (show ¬ τ = 0 by omega)] at h
        rw [h, Nat.add_zero, Nat.mod_eq_of_lt hxBlt]
      · rw [show b ^ xB * b + τ = τ + b ^ xB * b by ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hτb]
        rwa [Nat.mod_eq_of_lt hq0lt] at hτne
    · push_neg at hcase
      have hb2 : b = 2 := by
        by_contra hbne
        have h1 : (1 : ℕ) = q0 % b := hcase 1 le_rfl (by omega)
        have h2 : (2 : ℕ) = q0 % b := hcase 2 (by omega) (by omega)
        omega
      have hq0odd : q0 % b = 1 := (hcase 1 le_rfl (by omega)).symm
      have hq0ne : q0 ≠ 0 := by
        intro hq
        rw [hq] at hq0odd
        simp at hq0odd
      refine ⟨b ^ ((xB + M - 1) % M) * b, ?_, ?_,
        Nat.mul_pos (pow_pos (by omega) _) (by omega)⟩
      · have h := chi_mul_pow_zero b M 1 (b ^ ((xB + M - 1) % M)) hb
          (pow_pos (by omega) _)
        rw [show b ^ ((xB + M - 1) % M) * b = b ^ 1 * b ^ ((xB + M - 1) % M) by ring,
          h, chi_pow_digit b M _ hb]
        rcases Nat.eq_zero_or_pos xB with hx0 | hxpos
        · rw [hx0, show 0 + M - 1 = M - 1 by omega,
            Nat.mod_eq_of_lt (by omega : M - 1 < M),
            show ((M - 1) % M + 1) % M = 0 by
              rw [Nat.mod_eq_of_lt (by omega : M - 1 < M),
                show M - 1 + 1 = M by omega, Nat.mod_self]]
        · have he : (xB + M - 1) % M = xB - 1 := by
            rw [show xB + M - 1 = (xB - 1) + M by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [he, Nat.mod_eq_of_lt (by omega : xB - 1 < M),
            show (xB - 1 + 1) % M = xB by
              rw [show xB - 1 + 1 = xB by omega, Nat.mod_eq_of_lt hxBlt]]
      · rw [show b ^ ((xB + M - 1) % M) * b % b = 0 from
          Nat.mod_eq_zero_of_dvd (dvd_mul_left b _)]
        exact Ne.symm hq0ne
  refine ⟨m * Y + s0, ?_, ?_, ?_⟩
  · have h1 : m * 1 ≤ m * Y := Nat.mul_le_mul_left m hYpos
    omega
  · have hmodN : (m * Y + s0) % m = s0 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs0lt]
    have hdivN : (m * Y + s0) / m = Y := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hs0lt, add_zero]
    have hNge : ¬ (m * Y + s0) < m := by
      have h1 : m * 1 ≤ m * Y := Nat.mul_le_mul_left m hYpos
      omega
    have hpi : piZ b M m (m * Y + s0) =
        ((m * Y + s0) % m, decide (m * Y + s0 < m),
          chi b 0 M ((m * Y + s0) / m)) := rfl
    rw [hpi, hmodN, show decide (m * Y + s0 < m) = false from by simp [hNge],
      hdivN, hYchiM]
  · intro hmem
    obtain ⟨hmodx, -⟩ := hmem
    rw [mod_mul_add m Y s0 b (by omega) hs0lt] at hmodx
    have hr'decomp : b * r + d0 = m * q0 + s0 := by
      rw [hs0def, hq0def] at *
      exact (Nat.div_add_mod (b * r + d0) m).symm
    rw [hr'decomp] at hmodx
    have hYY : Y % b = q0 := Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hmodx)
    exact hYmod hYY

end EJC28P12
