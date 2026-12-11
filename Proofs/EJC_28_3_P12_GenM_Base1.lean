import Proofs.EJC_28_3_P12_GenM_BpBridge
import Proofs.EJC_28_3_P12_GenM_G2Aux
import Proofs.EJC_28_3_P12_GenM_G2Aux2
import Proofs.EJC_28_3_P12_Long_M6a
import Proofs.EJC_28_3_P12_Long_M2
import Proofs.EJC_28_3_P12_Long_M7a

/-!
# r30 GenM：底块 §3.1（可达性与主类两两可分）

固定底块模数 `m = k`，`0 ≤ a0 < k`，`T = L b 0 M R k a0`，
三元组 `piZ b M k N = (N % k, N < k, chi (N / k))`（M6a L14）。
证明：proof.md §3.1。共用工具在 `EJC_28_3_P12_GenM_G2Aux`
（`mem_main_iff` / `hit_block_usable` / `mod_ne_of_res_ne` / `piZ_main_rep`）。
-/

namespace EJC28P12

/-- 长度 ℓ 选择：使命中区间长 `b^ℓ/k - 1 > 3 * b^C` 且 `k ≤ b^ℓ`、`C < ℓ`。 -/
lemma exists_large_len (b k C : ℕ) (hb : 2 ≤ b) (hk : 0 < k) :
    ∃ ℓ : ℕ, 3 * b ^ C < b ^ ℓ / k - 1 ∧ k ≤ b ^ ℓ ∧ C < ℓ := by
  have hb0 : 0 < b := by omega
  -- 取 ℓ = C + n，n = k*(3b^C+2)+1：b^n ≥ 2^n > n 保证命中区间足够长
  set n := k * (3 * b ^ C + 2) + 1 with hn
  have hbC : 1 ≤ b ^ C := Nat.one_le_pow C b hb0
  have hkey : k * (3 * b ^ C + 2) ≤ b ^ (C + n) := by
    have hn1 : k * (3 * b ^ C + 2) < n := by omega
    have h2n : (2 : ℕ) ^ n ≤ b ^ n := Nat.pow_le_pow_left hb n
    have hnlt : n < 2 ^ n := Nat.lt_two_pow_self
    have hbn : k * (3 * b ^ C + 2) ≤ b ^ n :=
      (le_of_lt hn1).trans ((le_of_lt hnlt).trans h2n)
    rw [pow_add]
    calc k * (3 * b ^ C + 2) ≤ b ^ n := hbn
      _ = 1 * b ^ n := (Nat.one_mul _).symm
      _ ≤ b ^ C * b ^ n := Nat.mul_le_mul_right _ hbC
  refine ⟨C + n, ?_, ?_, by omega⟩
  · have hdiv : 3 * b ^ C + 2 ≤ b ^ (C + n) / k :=
      (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact hkey)
    omega
  · exact (Nat.le_mul_of_pos_right k (by omega : 0 < 3 * b ^ C + 2)).trans hkey

/-- §3.1 可达性。纸面：proof.md §3.1「可达性」。 -/
lemma bp_piZ_reachable (b M k res x : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hres : res < k) (hx : x < M) :
    (∃ y : ℕ, 0 < y ∧ chi b 0 M y = x ∧ piZ b M k (y * k + res) = (res, false, x)) ∧
      piZ b M k res = (res, true, 0) := by
  refine ⟨⟨b ^ x, pow_pos (by omega) x, ?_, ?_⟩, ?_⟩
  · rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
  · have hmod : (b ^ x * k + res) % k = res := by
      rw [show b ^ x * k + res = k * b ^ x + res by ring, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hres]
    have hdiv : (b ^ x * k + res) / k = b ^ x := by
      rw [show b ^ x * k + res = k * b ^ x + res by ring, Nat.mul_add_div hk,
        Nat.div_eq_of_lt hres, add_zero]
    have hge : ¬ b ^ x * k + res < k := by
      have h1 : k ≤ b ^ x * k := Nat.le_mul_of_pos_left k (pow_pos (by omega) x)
      omega
    unfold piZ
    rw [hmod, hdiv, chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx,
      show decide (b ^ x * k + res < k) = false from by simp [hge]]
  · unfold piZ
    rw [Nat.mod_eq_of_lt hres, show decide (res < k) = true from by simp [hres],
      Nat.div_eq_of_lt hres]
    simp [chi_zero]

/-- §3.1 两两可分。纸面：proof.md §3.1「两两可分」。 -/
lemma bp_main_qT_injective (b M R k a0 res res' x x' : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k)
    (hkb : Nat.Coprime k b) (ha0 : a0 < k)
    (hres : res < k) (hres' : res' < k) (hx : x < M) (hx' : x' < M)
    (hne : (res, x) ≠ (res', x')) :
    ∃ N N' : ℕ, piZ b M k N = (res, false, x) ∧
      piZ b M k N' = (res', false, x') ∧
      qT b 0 M R k a0 N ≠ qT b 0 M R k a0 N' := by
  refine ⟨b ^ x * k + res, b ^ x' * k + res', piZ_main_rep b M k res x hb hk hres hx,
    piZ_main_rep b M k res' x' hb hk hres' hx', ?_⟩
  intro heq
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp heq
  have hb0 : 0 < b := by omega
  obtain ⟨ℓ, e, u, he, hmod, hdiv, hchi_eq⟩ :=
    main_hit_exists b M R k a0 res hb hM hR hk ha0 hres x hx
  have hchi_y : chi b 0 M (b ^ x) = x := by
    rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
  have hchi_y' : chi b 0 M (b ^ x') = x' := by
    rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  have hmem1 : inT b 0 M R k a0 ((b ^ x * k + res) * b ^ ℓ + e) := by
    rw [mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres (pow_pos hb0 x) he]
    refine ⟨hmod, ?_⟩
    rw [hdiv]
    exact hchi_eq
  have hmem2 : inT b 0 M R k a0 ((b ^ x' * k + res') * b ^ ℓ + e) :=
    (hall ℓ e he).mp hmem1
  rw [mem_main_iff b M R k a0 res' (b ^ x') ℓ e hb hk hres' (pow_pos hb0 x') he] at hmem2
  obtain ⟨hmod2, hchi2⟩ := hmem2
  rw [hchi_y'] at hchi2
  rw [hchi_y] at hchi_eq
  rcases eq_or_ne res res' with hrr | hrr
  · -- res = res'：mod 条件相同，chi 条件差 x - x'。
    subst hrr
    have hxx : x ≠ x' := by
      intro hxeq
      apply hne
      rw [hxeq]
    -- S = chi u + d（d = ℓ - len u）。两侧：(x + S) % M = R，(x' + S) % M = R。
    set S := chi b 0 M u + (ℓ - (Nat.digits b u).length) with hSdef
    rw [hdiv] at hchi2
    have h1 : (x + S) % M = R := by
      have h := hchi_eq
      have heq : x + chi b 0 M u + (ℓ - (Nat.digits b u).length) = x + S := by
        rw [hSdef]; ring
      rw [heq] at h
      exact h
    have h2 : (x' + S) % M = R := by
      have h := hchi2
      have heq : x' + chi b 0 M u + (ℓ - (Nat.digits b u).length) = x' + S := by
        rw [hSdef]; ring
      rw [heq] at h
      exact h
    have h3 : (S + x) % M = (S + x') % M := by
      rw [show S + x = x + S by ring, show S + x' = x' + S by ring, h1, h2]
    have hltS : S % M < M := Nat.mod_lt S (by omega)
    have hxlt : x < M := hx
    have hx'lt : x' < M := hx'
    have h4 : (S % M + x) % M = (S % M + x') % M := by
      have hS_eq : S = S % M + M * (S / M) := by
        have h := Nat.div_add_mod S M
        have h2 : M * (S / M) + S % M = S % M + M * (S / M) := by ring
        rw [h2] at h
        exact h.symm
      rw [hS_eq] at h3
      have e1 : (S % M + M * (S / M) + x) % M = (S % M + x) % M := by
        rw [show S % M + M * (S / M) + x = (S % M + x) + M * (S / M) by ring,
          Nat.add_mul_mod_self_left]
      have e2 : (S % M + M * (S / M) + x') % M = (S % M + x') % M := by
        rw [show S % M + M * (S / M) + x' = (S % M + x') + M * (S / M) by ring,
          Nat.add_mul_mod_self_left]
      rw [e1, e2] at h3
      exact h3
    have h5 : x = x' := eq_of_add_mod_eq hxlt hx'lt (by
      rw [show S % M + x = x + S % M by ring, show S % M + x' = x' + S % M by ring] at h4
      exact h4)
    exact hxx h5
  · exact (mod_ne_of_res_ne b k res res' ℓ e a0 hb hk hkb hres hres' hrr ha0 hmod hmod2).elim

/-- §3.1 计数后半。纸面：proof.md §3.1。 -/
lemma bp_piZ_cases (b M k N : ℕ) (hk : 0 < k) (hM : 0 < M) :
    (∃ res x, res < k ∧ x < M ∧ piZ b M k N = (res, false, x)) ∨
      (∃ res, res < k ∧ piZ b M k N = (res, true, 0)) := by
  by_cases hsmall : N < k
  · refine Or.inr ⟨N % k, Nat.mod_lt N hk, ?_⟩
    unfold piZ
    rw [Nat.mod_eq_of_lt hsmall, show decide (N < k) = true from by simp [hsmall],
      Nat.div_eq_of_lt hsmall]
    simp [chi_zero]
  · refine Or.inl ⟨N % k, chi b 0 M (N / k), Nat.mod_lt N hk, chi_lt b 0 M hM _, ?_⟩
    unfold piZ
    rw [show decide (N < k) = false from by simp [hsmall]]

/-- §3.1 计数前半。纸面：proof.md §3.1 断言。 -/
lemma bp_main_count (b M R k a0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b) (ha0 : a0 < k) :
    k * M ≤ Nat.card (Set.range (qT b 0 M R k a0)) := by
  -- 代表元映射 f : Fin k × Fin M → Set.range (qT ...) 单射
  set f : Fin k × Fin M → Set.range (qT b 0 M R k a0) := fun p =>
    ⟨qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val), ⟨b ^ p.2.val * k + p.1.val, rfl⟩⟩ with hfdef
  have hinj : Function.Injective f := by
    intro p p' hpp
    have heq : qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val) =
        qT b 0 M R k a0 (b ^ p'.2.val * k + p'.1.val) := by
      have h := congrArg Subtype.val hpp
      exact h
    by_contra hne
    obtain ⟨N, N', hpi, hpi', hne2⟩ := bp_main_qT_injective b M R k a0
      p.1.val p'.1.val p.2.val p'.2.val hb hM hR hk hkb ha0
      p.1.isLt p'.1.isLt p.2.isLt p'.2.isLt (by
        intro hpair
        apply hne
        have h1 : p.1.val = p'.1.val := congrArg Prod.fst hpair
        have h2 : p.2.val = p'.2.val := congrArg Prod.snd hpair
        exact Prod.ext (Fin.ext h1) (Fin.ext h2))
    have h1 : qT b 0 M R k a0 N = qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val) :=
      qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0 (by rw [hpi, piZ_main_rep b M k p.1.val p.2.val hb hk p.1.isLt p.2.isLt])
    have h2 : qT b 0 M R k a0 N' = qT b 0 M R k a0 (b ^ p'.2.val * k + p'.1.val) :=
      qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0 (by rw [hpi', piZ_main_rep b M k p'.1.val p'.2.val hb hk p'.1.isLt p'.2.isLt])
    exact hne2 (h1.trans (heq.trans h2.symm))
  have hfin : Finite (Set.range (qT b 0 M R k a0)) := by
    have hsub : Set.range (qT b 0 M R k a0) ⊆
        Set.range (fun i : Fin k => qT b 0 M R k a0 i.val) ∪
          Set.range (fun p : Fin k × Fin M => qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) := by
      rintro _ ⟨N, rfl⟩
      rcases bp_piZ_cases b M k N hk (by omega) with ⟨res, x, hres, hx, hpi⟩ | ⟨res, hres, hpi⟩
      · right
        refine ⟨⟨⟨res, hres⟩, ⟨x, hx⟩⟩, ?_⟩
        exact qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0
          (by rw [piZ_main_rep b M k res x hb hk hres hx, hpi])
      · left
        refine ⟨⟨res, hres⟩, ?_⟩
        have hpi2 : piZ b M k res = (res, true, 0) := (bp_piZ_reachable b M k res 0 hb hk hres (by omega)).2
        exact qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0 (by rw [hpi2, hpi])
    exact ((Set.finite_range _).union (Set.finite_range _)).subset hsub
  have : Finite (Set.range (qT b 0 M R k a0)) := hfin
  have hcard : Nat.card (Fin k × Fin M) ≤ Nat.card (Set.range (qT b 0 M R k a0)) :=
    Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

end EJC28P12
