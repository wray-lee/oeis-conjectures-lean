import Proofs.EJC_28_3_P12_Long_M7a

/-!
# r29 M7b：`m = b^j`、`R = 0` 的左商计算与乘底增量

纸面见 `.scratch/r29-c0power/proof.md` 定理 A 的 (a)–(e)。
冻结陈述 `delta_pow` 在 `EJC_28_3_P12_Long_M7` 中由本文件的 `delta_pow_aux` 给出。
-/

namespace EJC28P12

/-! ### 后缀计算 -/

/-- 前缀 `y * b^j + rp`、后缀 `(ℓ, e)`：余数与商的拆分。 -/
lemma inT_shift_pow {b M j r rp y ℓ e : ℕ} (hb : 2 ≤ b) :
    inT b 0 M 0 (b ^ j) r ((y * b ^ j + rp) * b ^ ℓ + e) ↔
      ((rp * b ^ ℓ + e) % b ^ j = r ∧
        chi b 0 M (y * b ^ ℓ + (rp * b ^ ℓ + e) / b ^ j) = 0) := by
  have hpos : 0 < b ^ j := pow_pos (by omega) j
  have e1 : (y * b ^ j + rp) * b ^ ℓ + e = (rp * b ^ ℓ + e) + (y * b ^ ℓ) * b ^ j := by ring
  change ((y * b ^ j + rp) * b ^ ℓ + e) % b ^ j = r ∧
      chi b 0 M (((y * b ^ j + rp) * b ^ ℓ + e) / b ^ j) = 0 ↔ _
  rw [e1, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hpos,
    Nat.add_comm ((rp * b ^ ℓ + e) / b ^ j)]

/-- 商 `q_A = (rp b^ℓ + e) / b^j < b^ℓ`。 -/
lemma qA_lt {b j rp ℓ e : ℕ} (hb : 2 ≤ b) (hrp : rp < b ^ j) (he : e < b ^ ℓ) :
    (rp * b ^ ℓ + e) / b ^ j < b ^ ℓ := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) j)]
  calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
    _ = (rp + 1) * b ^ ℓ := by ring
    _ ≤ b ^ j * b ^ ℓ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hrp)
    _ = b ^ ℓ * b ^ j := by ring

/-- `n_A = rp b^ℓ + e` 恰有 `L + ℓ` 位，故 `len(q_A) = L + ℓ - j`（`j ≤ L + ℓ`）。 -/
lemma len_qA {b j rp ℓ e : ℕ} (hb : 2 ≤ b) (hrp0 : 0 < rp) (he : e < b ^ ℓ)
    (hjL : j ≤ (Nat.digits b rp).length + ℓ) :
    (Nat.digits b ((rp * b ^ ℓ + e) / b ^ j)).length =
      (Nat.digits b rp).length + ℓ - j := by
  have hb1 : 1 < b := by omega
  have hpos : 0 < b ^ j := pow_pos (by omega) j
  have hL1 : 1 ≤ (Nat.digits b rp).length := len_pos hb hrp0
  have hup : rp * b ^ ℓ + e < b ^ ((Nat.digits b rp).length + ℓ) := by
    calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
      _ = (rp + 1) * b ^ ℓ := by ring
      _ ≤ b ^ (Nat.digits b rp).length * b ^ ℓ :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (lt_pow_len hb rp))
      _ = b ^ ((Nat.digits b rp).length + ℓ) := by rw [pow_add]
  have hlo : b ^ ((Nat.digits b rp).length + ℓ - 1) ≤ rp * b ^ ℓ + e := by
    calc b ^ ((Nat.digits b rp).length + ℓ - 1)
        = b ^ ((Nat.digits b rp).length - 1) * b ^ ℓ := by
          rw [← pow_add]; congr 1; omega
      _ ≤ rp * b ^ ℓ := Nat.mul_le_mul_right _ (pow_len_pred_le hb hrp0)
      _ ≤ rp * b ^ ℓ + e := Nat.le_add_right _ _
  apply le_antisymm
  · rw [Nat.digits_length_le_iff hb1, Nat.div_lt_iff_lt_mul hpos, ← pow_add,
      show (Nat.digits b rp).length + ℓ - j + j = (Nat.digits b rp).length + ℓ by omega]
    exact hup
  · rcases Nat.eq_zero_or_pos ((Nat.digits b rp).length + ℓ - j) with h0 | h0
    · rw [h0]
      exact Nat.zero_le _
    · have h1 : (Nat.digits b rp).length + ℓ - j - 1 <
          (Nat.digits b ((rp * b ^ ℓ + e) / b ^ j)).length := by
        rw [Nat.lt_digits_length_iff hb1, Nat.le_div_iff_mul_le hpos, ← pow_add,
          show (Nat.digits b rp).length + ℓ - j - 1 + j =
            (Nat.digits b rp).length + ℓ - 1 by omega]
        exact hlo
      omega

lemma lt_bmul_add {b r d0 : ℕ} (hb : 2 ≤ b) (h : 0 < b * r + d0) : r < b * r + d0 := by
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    simpa using h
  · have : 2 * r ≤ b * r := Nat.mul_le_mul_right r hb
    omega

/-- 定理 A (a)(b)：`y ≥ 1` 时前缀 `y b^j + rp` 的成员性；余数为 `r` 时 `ℓ - len(q_A) = j - L`。 -/
lemma inT_shift_pos {b M j r rp y ℓ e : ℕ} (hb : 2 ≤ b) (hrp0 : 0 < rp) (hrp : rp < b ^ j)
    (hrr : r < rp) (hy : 0 < y) (he : e < b ^ ℓ) :
    inT b 0 M 0 (b ^ j) r ((y * b ^ j + rp) * b ^ ℓ + e) ↔
      ((rp * b ^ ℓ + e) % b ^ j = r ∧
        (chi b 0 M y + chi b 0 M ((rp * b ^ ℓ + e) / b ^ j) +
          (j - (Nat.digits b rp).length)) % M = 0) := by
  rw [inT_shift_pow hb]
  refine and_congr_right (fun hP => ?_)
  have hLj : (Nat.digits b rp).length ≤ j := len_le_of_lt_pow hb hrp
  have hjL : j ≤ (Nat.digits b rp).length + ℓ := by
    by_contra hlt
    push_neg at hlt
    have hup : rp * b ^ ℓ + e < b ^ j := by
      calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
        _ = (rp + 1) * b ^ ℓ := by ring
        _ ≤ b ^ (Nat.digits b rp).length * b ^ ℓ :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (lt_pow_len hb rp))
        _ = b ^ ((Nat.digits b rp).length + ℓ) := by rw [pow_add]
        _ ≤ b ^ j := Nat.pow_le_pow_right (by omega) hlt.le
    rw [Nat.mod_eq_of_lt hup] at hP
    have : rp ≤ rp * b ^ ℓ := by
      calc rp = rp * 1 := (Nat.mul_one rp).symm
        _ ≤ rp * b ^ ℓ := Nat.mul_le_mul_left rp (one_le_pow' hb ℓ)
    omega
  rw [chi_block_zero b M y _ ℓ hb hy (qA_lt hb hrp he), len_qA hb hrp0 he hjL,
    show ℓ - ((Nat.digits b rp).length + ℓ - j) = j - (Nat.digits b rp).length by omega]

/-! ### (c)：`C_T(r') = C_T(r' + b^{j+1})` 的判据 -/

lemma qT_rp_eq_iff {b M j r rp : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M) (hrp0 : 0 < rp)
    (hrp : rp < b ^ j) (hrr : r < rp) :
    qT b 0 M 0 (b ^ j) r rp = qT b 0 M 0 (b ^ j) r (rp + b ^ j * b * 1) ↔
      (j - (Nat.digits b rp).length) % M = M - 1 := by
  have hpos : 0 < b ^ j := pow_pos (by omega) j
  have hrj : r < b ^ j := by omega
  rw [show rp + b ^ j * b * 1 = b * b ^ j + rp by ring, qT_eq_iff _ _ _ _ _ _ _ _ hb]
  constructor
  · intro hall
    by_contra hne
    obtain ⟨t, ht⟩ := exists_add_mod_eq M (chi b 0 M rp) 0 (by omega)
    have hrtj : r < b ^ (t + j) :=
      lt_of_lt_of_le hrj (Nat.pow_le_pow_right (by omega) (Nat.le_add_left j t))
    have e2 : rp * b ^ (t + j) + r = r + rp * b ^ t * b ^ j := by rw [pow_add]; ring
    have hs : (rp * b ^ (t + j) + r) % b ^ j = r := by
      rw [e2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrj]
    have hqv : (rp * b ^ (t + j) + r) / b ^ j = rp * b ^ t := by
      rw [e2, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hrj, Nat.zero_add]
    have hc0 : chi b 0 M (rp * b ^ t) = 0 := by
      rw [mul_comm, chi_mul_pow_zero b M t rp hb hrp0, ht]
    have hA : inT b 0 M 0 (b ^ j) r (rp * b ^ (t + j) + r) := by
      change _ ∧ _
      exact ⟨hs, by rw [hqv]; exact hc0⟩
    have h1 := (hall (t + j) r hrtj).mp hA
    rw [inT_shift_pos (M := M) (y := b) hb hrp0 hrp hrr (by omega) hrtj, hqv, hc0,
      chi_base b M hb hM] at h1
    apply hne
    rw [← mod_add_one_eq_zero_iff' M _ hM]
    have h2 := h1.2
    rwa [show 1 + 0 + (j - (Nat.digits b rp).length) =
      j - (Nat.digits b rp).length + 1 by omega] at h2
  · intro hmod ℓ e he
    rw [inT_shift_pos (M := M) (y := b) hb hrp0 hrp hrr (by omega) he, chi_base b M hb hM]
    change ((rp * b ^ ℓ + e) % b ^ j = r ∧ chi b 0 M ((rp * b ^ ℓ + e) / b ^ j) = 0) ↔ _
    refine and_congr_right (fun _ => ?_)
    rw [show ∀ c d : ℕ, 1 + c + d = c + (d + 1) from fun c d => by omega,
      mod_add_of_mod_eq_zero _ _ ((mod_add_one_eq_zero_iff' M _ hM).mpr hmod), chi_mod]

/-! ### (d)：`|C_T(r')| ≥ 2` -/

lemma two_le_card_clsZ_rp {b M j r rp : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M) (hrp0 : 0 < rp)
    (hrp : rp < b ^ j) (hrr : r < rp) :
    2 ≤ Nat.card (clsZ b M 0 (b ^ j) r rp) := by
  have hpos : 0 < b ^ j := pow_pos (by omega) j
  obtain ⟨t, ht⟩ := exists_add_mod_eq M (j - (Nat.digits b rp).length) 0 (by omega)
  have hq : qT b 0 M 0 (b ^ j) r (b ^ t * b ^ j + rp) = qT b 0 M 0 (b ^ j) r rp := by
    rw [qT_eq_iff _ _ _ _ _ _ _ _ hb]
    intro ℓ e he
    rw [inT_shift_pos (M := M) (y := b ^ t) hb hrp0 hrp hrr (pow_pos (by omega) t) he,
      chi_pow_digit b M t hb]
    change _ ↔ ((rp * b ^ ℓ + e) % b ^ j = r ∧ chi b 0 M ((rp * b ^ ℓ + e) / b ^ j) = 0)
    refine and_congr_right (fun _ => ?_)
    have h0 : (t % M + (j - (Nat.digits b rp).length)) % M = 0 := by
      rw [Nat.mod_add_mod, Nat.add_comm]
      exact ht
    rw [show ∀ a c d : ℕ, a + c + d = c + (a + d) from fun a c d => by omega,
      mod_add_of_mod_eq_zero _ _ h0, chi_mod]
  rw [two_le_card_clsZ_iff _ _ _ _ _ _ hpos (by omega)]
  refine ⟨piZ b M (b ^ j) (b ^ t * b ^ j + rp), piZ b M (b ^ j) rp,
    ⟨_, rfl, hq⟩, ⟨_, rfl, rfl⟩, ?_⟩
  intro h
  have h2 : decide (b ^ t * b ^ j + rp < b ^ j) = decide (rp < b ^ j) :=
    congrArg (fun τ : ℕ × Bool × ℕ => τ.2.1) h
  have hge : ¬ (b ^ t * b ^ j + rp < b ^ j) := by
    have : b ^ j ≤ b ^ t * b ^ j := by
      calc b ^ j = 1 * b ^ j := (Nat.one_mul _).symm
        _ ≤ b ^ t * b ^ j := Nat.mul_le_mul_right _ (one_le_pow' hb t)
    omega
  rw [decide_eq_false hge, decide_eq_true hrp] at h2
  exact Bool.false_ne_true h2

/-! ### (e)：`r' = 0` 时 `C_T(0)` 为单点 -/

lemma qT_zero_ne {b M j N : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M) (hN : 0 < N) :
    qT b 0 M 0 (b ^ j) 0 N ≠ qT b 0 M 0 (b ^ j) 0 0 := by
  intro h
  have hpos : 0 < b ^ j := pow_pos (by omega) j
  have hall := (qT_eq_iff _ _ _ _ _ _ _ _ hb).mp h
  obtain ⟨a, ha⟩ := exists_add_mod_eq M (chi b 0 M N) 1 (by omega)
  have h1 := hall (a + j) 0 (pow_pos (by omega) _)
  have hR : inT b 0 M 0 (b ^ j) 0 (0 * b ^ (a + j) + 0) := by
    change _ ∧ _
    simp [chi_zero]
  have hL := h1.mpr hR
  have e2 : N * b ^ (a + j) + 0 = 0 + N * b ^ a * b ^ j := by rw [pow_add]; ring
  rw [e2] at hL
  obtain ⟨-, hc⟩ := hL
  rw [Nat.add_mul_div_right _ _ hpos, Nat.zero_div, Nat.zero_add, mul_comm N (b ^ a),
    chi_mul_pow_zero b M a N hb hN, ha] at hc
  omega

lemma not_two_le_card_clsZ_zero {b M j : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M) :
    ¬ 2 ≤ Nat.card (clsZ b M 0 (b ^ j) 0 0) := by
  have hpos : 0 < b ^ j := pow_pos (by omega) j
  rw [two_le_card_clsZ_iff _ _ _ _ _ _ hpos (by omega)]
  rintro ⟨τ1, τ2, ⟨N1, rfl, h1⟩, ⟨N2, rfl, h2⟩, hne⟩
  have hN1 : N1 = 0 := by
    by_contra h
    exact qT_zero_ne hb hM (Nat.pos_of_ne_zero h) h1
  have hN2 : N2 = 0 := by
    by_contra h
    exact qT_zero_ne hb hM (Nat.pos_of_ne_zero h) h2
  exact hne (by rw [hN1, hN2])

/-! ### 由 `M6` 得到的一步增量 -/

lemma sc_step_one_ne {b M R m r d0 : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) (hR0 : R ≠ 0) :
    sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 1 := by
  obtain ⟨hor, hiff⟩ := M6 b M R m r d0 hb hM hR hm hr hd0
  obtain ⟨hy, hchi⟩ := M6_y1 b M R hb hR
  rcases hor with h1 | h2
  · exact h1
  · exact absurd ((hiff _ hy hchi).mp h2).1 hR0

lemma sc_step_one_zero {b M m r d0 : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (h : ¬ b * r + d0 < m ∨
      qT b 0 M 0 m r (b * r + d0) = qT b 0 M 0 m r (b * r + d0 + m * b * 1) ∨
      ¬ 2 ≤ Nat.card (clsZ b M 0 m r (b * r + d0))) :
    sc (L b 0 M 0 (m * b) (b * r + d0)) = sc (L b 0 M 0 m r) + 1 := by
  obtain ⟨hor, hiff⟩ := M6 b M 0 m r d0 hb hM (by omega) hm hr hd0
  rcases hor with h1 | h2
  · exact h1
  · exfalso
    obtain ⟨-, hlt, hne, hcard⟩ := (hiff 1 one_pos (chi_one b M hb)).mp h2
    rcases h with h | h | h
    · exact h hlt
    · exact hne (clsZ_eq_of_qT_eq b M 0 m r _ _ h)
    · exact h hcard

lemma sc_step_two {b M m r d0 : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) (hlt : b * r + d0 < m)
    (hne : qT b 0 M 0 m r (b * r + d0) ≠ qT b 0 M 0 m r (b * r + d0 + m * b * 1))
    (hcard : 2 ≤ Nat.card (clsZ b M 0 m r (b * r + d0))) :
    sc (L b 0 M 0 (m * b) (b * r + d0)) = sc (L b 0 M 0 m r) + 2 := by
  obtain ⟨-, hiff⟩ := M6 b M 0 m r d0 hb hM (by omega) hm hr hd0
  exact (hiff 1 one_pos (chi_one b M hb)).mpr
    ⟨rfl, hlt, fun h => hne (qT_eq_of_clsZ_eq b M 0 m r _ _ hb hm hr h), hcard⟩

/-- `r' = 0`（任意 `j ≥ 0`）时增量为 1。 -/
lemma sc_step_zero_rp {b M j : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M) :
    sc (L b 0 M 0 (b ^ j * b) (b * 0 + 0)) = sc (L b 0 M 0 (b ^ j) 0) + 1 :=
  sc_step_one_zero hb hM (pow_pos (by omega) j) (pow_pos (by omega) j) (by omega)
    (Or.inr (Or.inr (by simpa using not_two_le_card_clsZ_zero (j := j) hb hM)))

/-- 定理 A（冻结陈述 `delta_pow` 的证明体）。 -/
lemma delta_pow_aux (b M j r d0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hj : 0 < j)
    (hr : r < b ^ j) (hd0 : d0 < b) (hrp : b * r + d0 < b ^ j) :
    sc (L b 0 M 0 (b ^ j * b) (b * r + d0)) =
      sc (L b 0 M 0 (b ^ j) r) +
        (if 0 < b * r + d0 ∧ (j - (Nat.digits b (b * r + d0)).length) % M ≠ M - 1
          then 2 else 1) := by
  have hpos : 0 < b ^ j := pow_pos (by omega) j
  split_ifs with hc
  · obtain ⟨hrp0, hmod⟩ := hc
    have hrr := lt_bmul_add hb hrp0
    exact sc_step_two hb hM hpos hr hd0 hrp
      (fun h => hmod ((qT_rp_eq_iff hb hM hrp0 hrp hrr).mp h))
      (two_le_card_clsZ_rp hb hM hrp0 hrp hrr)
  · by_cases hrp0 : 0 < b * r + d0
    · have hmod : (j - (Nat.digits b (b * r + d0)).length) % M = M - 1 := by
        by_contra h
        exact hc ⟨hrp0, h⟩
      have hrr := lt_bmul_add hb hrp0
      exact sc_step_one_zero hb hM hpos hr hd0
        (Or.inr (Or.inl ((qT_rp_eq_iff hb hM hrp0 hrp hrr).mpr hmod)))
    · have h0 : b * r + d0 = 0 := by omega
      have hr0 : r = 0 := by
        have hbr : b * r = 0 := by omega
        rcases Nat.mul_eq_zero.mp hbr with h | h
        · omega
        · exact h
      have hd00 : d0 = 0 := by omega
      subst hr0
      subst hd00
      exact sc_step_zero_rp hb hM

end EJC28P12
