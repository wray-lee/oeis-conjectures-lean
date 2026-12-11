import Proofs.EJC_28_3_P12_Long_M6c

/-!
# r29 M7a：c = 0 闭式的基础件与 `sc(X_{b,0,M,R}) = M + 1`

纸面见 `.scratch/r29-c0power/proof.md`（引理 0 即 M6a 的 `chi_block_zero`；定理 B 第 1 步）。
冻结陈述 `sc_X_zero_digit` 在 `EJC_28_3_P12_Long_M7` 中由本文件的 `sc_X_aux` 给出。
-/

namespace EJC28P12

/-! ### 长度与取模 -/

lemma len_le_of_lt_pow {b j n : ℕ} (hb : 2 ≤ b) (hn : n < b ^ j) :
    (Nat.digits b n).length ≤ j :=
  (Nat.digits_length_le_iff (by omega) n).mpr hn

lemma lt_pow_len {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : n < b ^ (Nat.digits b n).length :=
  (Nat.digits_length_le_iff (by omega) n).mp le_rfl

lemma len_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) : 0 < (Nat.digits b n).length :=
  (Nat.lt_digits_length_iff (by omega) n).mpr (by rw [pow_zero]; omega)

lemma pow_len_pred_le {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    b ^ ((Nat.digits b n).length - 1) ≤ n := by
  have h := len_pos hb hn
  exact (Nat.lt_digits_length_iff (by omega) n).mp (by omega)

lemma len_succ_of_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    (Nat.digits b n).length = (Nat.digits b (n / b)).length + 1 := by
  rw [Nat.digits_def' (by omega) hn, List.length_cons]

lemma len_one {b : ℕ} (hb : 2 ≤ b) : (Nat.digits b 1).length = 1 := by
  rw [Nat.digits_of_lt b 1 one_ne_zero (by omega)]
  rfl

lemma chi_one (b M : ℕ) (hb : 2 ≤ b) : chi b 0 M 1 = 0 := by
  simpa using chi_pow_digit b M 0 hb

lemma chi_base (b M : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) : chi b 0 M b = 1 := by
  have h := chi_pow_digit b M 1 hb
  rw [pow_one, Nat.mod_eq_of_lt (by omega)] at h
  exact h

lemma one_lt_pow_succ {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : 1 < b ^ (k + 1) := by
  have h : b ^ 1 ≤ b ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at h
  omega

lemma one_le_pow' {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : 1 ≤ b ^ k :=
  Nat.one_le_pow _ _ (by omega)

lemma mod_add_of_mod_eq_zero {M : ℕ} (a K : ℕ) (h : K % M = 0) : (a + K) % M = a % M := by
  rw [Nat.add_mod, h, Nat.add_zero, Nat.mod_mod]

lemma mod_lt_two {M x : ℕ} (hx : x < M + M) :
    (x < M ∧ x % M = x) ∨ (M ≤ x ∧ x % M = x - M) := by
  by_cases h : x < M
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma exists_add_mod_eq (M x T : ℕ) (hT : T < M) : ∃ k, (x + k) % M = T := by
  refine ⟨(M - x % M) + T, ?_⟩
  have hM : 0 < M := by omega
  have hxM : x % M < M := Nat.mod_lt x hM
  have hd := Nat.div_add_mod x M
  have e : x + ((M - x % M) + T) = T + M * (x / M + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hT]

lemma eq_of_add_mod_eq {M a a' k : ℕ} (ha : a < M) (ha' : a' < M)
    (h : (a + k) % M = (a' + k) % M) : a = a' := by
  have hM : 0 < M := by omega
  have hk : k % M < M := Nat.mod_lt k hM
  rw [← Nat.add_mod_mod, ← Nat.add_mod_mod a'] at h
  rcases mod_lt_two (M := M) (x := a + k % M) (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases mod_lt_two (M := M) (x := a' + k % M) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    rw [h1, h2] at h <;> omega

lemma mod_add_one_eq_zero_iff' (M x : ℕ) (hM : 2 ≤ M) :
    (x + 1) % M = 0 ↔ x % M = M - 1 := by
  have hxM : x % M < M := Nat.mod_lt x (by omega)
  rw [← Nat.mod_add_mod]
  rcases mod_lt_two (M := M) (x := x % M + 1) (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rw [h1] <;> omega

lemma dvd_iff_mod {M y : ℕ} : M ∣ y ↔ y % M = 0 :=
  ⟨Nat.mod_eq_zero_of_dvd, Nat.dvd_of_mod_eq_zero⟩

/-! ### 左商按值的判据 -/

lemma mem_qT (b c M R m r N : ℕ) (w : List (Fin b)) :
    w ∈ qT b c M R m r N ↔ inT b c M R m r (N * b ^ w.length + val b w) := Iff.rfl

/-- 左商相等当且仅当对一切长度 `ℓ` 与值 `e < b^ℓ` 的后缀成员性相同。 -/
lemma qT_eq_iff (b c M R m r N N' : ℕ) (hb : 2 ≤ b) :
    qT b c M R m r N = qT b c M R m r N' ↔
      ∀ ℓ e, e < b ^ ℓ →
        (inT b c M R m r (N * b ^ ℓ + e) ↔ inT b c M R m r (N' * b ^ ℓ + e)) := by
  constructor
  · intro h ℓ e he
    have hw := Set.ext_iff.mp h (wordOfLen hb ℓ e)
    rw [mem_qT, mem_qT, wordOfLen_length hb he, val_wordOfLen] at hw
    exact hw
  · intro h
    ext w
    rw [mem_qT, mem_qT]
    exact h w.length (val b w) (val_lt_base_pow_length hb w)

/-! ### `m = 1`：`sc(X) = M + 1` -/

lemma inT_one (b M R n : ℕ) : inT b 0 M R 1 0 n ↔ chi b 0 M n = R := by
  simp only [inT, Nat.mod_one, Nat.div_one, true_and]

lemma qT_one_eq_of_chi_eq (b M R N N' : ℕ) (hb : 2 ≤ b) (hN : 0 < N) (hN' : 0 < N')
    (h : chi b 0 M N = chi b 0 M N') : qT b 0 M R 1 0 N = qT b 0 M R 1 0 N' := by
  rw [qT_eq_iff _ _ _ _ _ _ _ _ hb]
  intro ℓ e he
  rw [inT_one, inT_one, chi_block_zero b M N e ℓ hb hN he,
    chi_block_zero b M N' e ℓ hb hN' he, h]

lemma chi_eq_of_qT_one_eq (b M R N N' : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hN : 0 < N) (hN' : 0 < N') (h : qT b 0 M R 1 0 N = qT b 0 M R 1 0 N') :
    chi b 0 M N = chi b 0 M N' := by
  have hall := (qT_eq_iff _ _ _ _ _ _ _ _ hb).mp h
  obtain ⟨k, hk⟩ := exists_add_mod_eq M (chi b 0 M N) R hR
  have e1 := hall k 0 (pow_pos (by omega) k)
  rw [Nat.add_zero, Nat.add_zero, inT_one, inT_one, mul_comm N, mul_comm N',
    chi_mul_pow_zero b M k N hb hN, chi_mul_pow_zero b M k N' hb hN'] at e1
  have h2 : (chi b 0 M N' + k) % M = R := e1.mp hk
  exact eq_of_add_mod_eq (chi_lt b 0 M (by omega) N) (chi_lt b 0 M (by omega) N')
    (hk.trans h2.symm)

lemma qT_one_zero_ne (b M R N : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hN : 0 < N) :
    qT b 0 M R 1 0 0 ≠ qT b 0 M R 1 0 N := by
  intro h
  have hall := (qT_eq_iff _ _ _ _ _ _ _ _ hb).mp h
  obtain ⟨k, hk⟩ := exists_add_mod_eq M (chi b 0 M N) (if R = 0 then 1 else R)
    (by split_ifs <;> omega)
  have e1 := hall (k + 1) 1 (one_lt_pow_succ hb k)
  rw [inT_one, inT_one, Nat.zero_mul, Nat.zero_add,
    chi_block_zero b M N 1 (k + 1) hb hN (one_lt_pow_succ hb k), chi_one b M hb, len_one hb,
    show k + 1 - 1 = k by omega, Nat.add_zero, hk] at e1
  by_cases hR0 : R = 0
  · rw [if_pos hR0] at e1
    have := e1.mp hR0.symm
    omega
  · rw [if_neg hR0] at e1
    exact hR0 (e1.mpr rfl).symm

/-- `sc_X` 的代表元：`0 ↦ 0`，`a+1 ↦ b^a`。 -/
def repPow (b : ℕ) (i : ℕ) : ℕ := if i = 0 then 0 else b ^ (i - 1)

lemma sc_X_aux (b M R : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) :
    sc (L b 0 M R 1 0) = M + 1 := by
  have hMpos : 0 < M := by omega
  rw [sc_eq_card_qT b 0 M R 1 0 hb one_pos one_pos]
  have hrange : Set.range (qT b 0 M R 1 0) =
      Set.range (fun i : Fin (M + 1) => qT b 0 M R 1 0 (repPow b i.val)) := by
    ext S
    constructor
    · rintro ⟨N, rfl⟩
      rcases Nat.eq_zero_or_pos N with hN | hN
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [repPow, hN]
      · have hc : chi b 0 M N < M := chi_lt b 0 M hMpos N
        refine ⟨⟨chi b 0 M N + 1, by omega⟩, ?_⟩
        show qT b 0 M R 1 0 (repPow b (chi b 0 M N + 1)) = qT b 0 M R 1 0 N
        rw [repPow, if_neg (show chi b 0 M N + 1 ≠ 0 by omega),
          show chi b 0 M N + 1 - 1 = chi b 0 M N by omega]
        apply qT_one_eq_of_chi_eq b M R _ _ hb (pow_pos (by omega) _) hN
        rw [chi_pow_digit b M _ hb, Nat.mod_eq_of_lt hc]
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  have hinj : Function.Injective
      (fun i : Fin (M + 1) => qT b 0 M R 1 0 (repPow b i.val)) := by
    intro i i' h0
    have h : qT b 0 M R 1 0 (repPow b i.val) = qT b 0 M R 1 0 (repPow b i'.val) := h0
    have hi := i.isLt
    have hi' := i'.isLt
    apply Fin.ext
    by_cases h0 : i.val = 0 <;> by_cases h0' : i'.val = 0
    · omega
    · rw [repPow, if_pos h0, repPow, if_neg h0'] at h
      exact absurd h (qT_one_zero_ne b M R _ hb hM hR (pow_pos (by omega) _))
    · rw [repPow, if_neg h0, repPow, if_pos h0'] at h
      exact absurd h.symm (qT_one_zero_ne b M R _ hb hM hR (pow_pos (by omega) _))
    · rw [repPow, if_neg h0, repPow, if_neg h0'] at h
      have hc := chi_eq_of_qT_one_eq b M R _ _ hb hM hR (pow_pos (by omega) _)
        (pow_pos (by omega) _) h
      rw [chi_pow_digit b M _ hb, chi_pow_digit b M _ hb,
        Nat.mod_eq_of_lt (show i.val - 1 < M by omega),
        Nat.mod_eq_of_lt (show i'.val - 1 < M by omega)] at hc
      omega
  rw [hrange, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

end EJC28P12
