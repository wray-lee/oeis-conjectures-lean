import Proofs.PPGen_Nec
import Proofs.PPGen_Window

/-!
# r26 genstar 阶段 1：算术量 `B_b(m0)`、`K0`、`ℓ*`、`Δ*`（纸面 §9 `prop:genlayers`/`prop:genB` 记号）

纸面定义（paper-v6.tex L1818–1822、L1928–1932）：
`B_b(m0) = ∏_{p ∣ b} p^{v_p(m0)}`，`K0 = m0 / B_b(m0)`，
`ℓ* = min {ℓ ≥ 0 : B ∣ b^ℓ}`，`Δ* = b^{ℓ*} / B`。

Lean 定义与纸面一致的理由：
- `genB b m0 := ∏ p ∈ b.primeFactors, p ^ (m0.factorization p)`，逐字即纸面乘积
  （`necB`，r25 `PPGen_Nec` 已有定义与全部 factorization 引理，本模块只加别名转发）；
- `genK0 b m0 := m0 / genB b m0`，即纸面商；
- `lstar b m0 := Nat.find (∃ ℓ, genB ∣ b^ℓ)`，即纸面 `min`——存在性对一切参数成立
  （`exists_genB_dvd_pow_total`：`b ≤ 1` 或 `m0 = 0` 时 `B = 1`；一般情形取 `ℓ = B`，
  逐素数 `v_p(m0) ≤ B ≤ B * v_p(b)`），故 `Nat.find_spec` 直接给出 `B ∣ b^{ℓ*}`；
- `genDelta b m0 := b^{ℓ*} / B`，且 `B * Δ* = b^{ℓ*}`（`genB_mul_genDelta`）。

加分项：`genHyp_iff_genB_dvd`——纸面 L1824 断言的等价
（`GenHyp m0 b ↔ B_b(m0) ∣ b`，`b ≥ 2`、`m0 ≥ 1`），r25 未形式化，此处补证。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

/-! ## `B_b(m0)` 与 `K0`（转发 r25 `necB`/`necK0`） -/

/-- `B = B_b(m0) = ∏_{p ∣ b} p^{v_p(m0)}`（纸面记号，定义同 `necB`）。 -/
def genB (b m0 : ℕ) : ℕ := necB b m0

/-- `K0 = m0 / B_b(m0)`（纸面真层模数）。 -/
def genK0 (b m0 : ℕ) : ℕ := necK0 b m0

lemma genB_pos (b m0 : ℕ) : 0 < genB b m0 := necB_pos b m0

lemma genB_ne (b m0 : ℕ) : genB b m0 ≠ 0 := necB_ne b m0

lemma genB_dvd {b m0 : ℕ} (hm0 : m0 ≠ 0) (hb0 : b ≠ 0) : genB b m0 ∣ m0 :=
  necB_dvd hm0 hb0

/-- `B` 的 factorization：素数 `q ∣ b` 处为 `v_q(m0)`，否则 0。 -/
lemma genB_factorization_apply {b m0 q : ℕ} (hq : q.Prime) :
    (genB b m0).factorization q =
      if q ∈ b.primeFactors then m0.factorization q else 0 :=
  necB_factorization_apply hq

lemma genK0_pos {b m0 : ℕ} (hm0 : 0 < m0) (hb0 : b ≠ 0) : 0 < genK0 b m0 :=
  Nat.div_pos (Nat.le_of_dvd hm0 (genB_dvd hm0.ne' hb0)) (genB_pos b m0)

lemma m0_eq_genK0_mul_genB {b m0 : ℕ} (hm0 : m0 ≠ 0) (hb0 : b ≠ 0) :
    m0 = genK0 b m0 * genB b m0 :=
  (Nat.div_mul_cancel (genB_dvd hm0 hb0)).symm

/-- 纸面 `gcd(K0, b) = 1`。 -/
lemma coprime_genK0_b {b m0 : ℕ} (hm0 : 0 < m0) (hb0 : b ≠ 0) :
    Nat.Coprime (genK0 b m0) b :=
  coprime_necK0_b hm0 hb0

/-! ## `ℓ*` 与 `Δ*` -/

/-- 存在性：对一切参数都有 `ℓ` 使 `B ∣ b^ℓ`（`b ≤ 1` 或 `m0 = 0` 时 `B = 1`；
一般情形取 `ℓ = B`，逐素数比较指数）。 -/
lemma exists_genB_dvd_pow_total (b m0 : ℕ) : ∃ ℓ, genB b m0 ∣ b ^ ℓ := by
  by_cases hb1 : b ≤ 1
  · have hB : genB b m0 = 1 := by
      interval_cases b <;> simp [genB, necB]
    exact ⟨0, by simp [hB]⟩
  · by_cases hm0z : m0 = 0
    · subst hm0z
      have hB : genB b 0 = 1 := by
        simp [genB, necB]
      exact ⟨0, by simp [hB]⟩
    · have hb2 : 2 ≤ b := by omega
      have hm0 : 0 < m0 := by omega
      refine ⟨genB b m0, ?_⟩
      rw [← Nat.factorization_le_iff_dvd (genB_ne b m0) (pow_ne_zero _ (by omega : b ≠ 0))]
      intro q
      by_cases hq : q.Prime
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          genB_factorization_apply hq]
        by_cases hmem : q ∈ b.primeFactors
        · rw [if_pos hmem]
          have hq1 : 1 ≤ b.factorization q :=
            hq.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.1 hmem).2.1
          have hdvd : q ^ (m0.factorization q) ∣ genB b m0 :=
            (hq.pow_dvd_iff_le_factorization (genB_ne b m0)).2 (by
              rw [genB_factorization_apply hq, if_pos hmem])
          have hle2 : q ^ (m0.factorization q) ≤ genB b m0 :=
            Nat.le_of_dvd (genB_pos b m0) hdvd
          have hlt : m0.factorization q < q ^ (m0.factorization q) :=
            Nat.lt_pow_self hq.one_lt
          have hle : m0.factorization q ≤ genB b m0 := by omega
          calc m0.factorization q ≤ genB b m0 := hle
            _ = genB b m0 * 1 := (mul_one _).symm
            _ ≤ genB b m0 * b.factorization q := Nat.mul_le_mul_left _ hq1
        · rw [if_neg hmem]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
        exact Nat.zero_le _

/-- `ℓ* = min {ℓ ≥ 0 : B ∣ b^ℓ}`（纸面记号）。 -/
noncomputable def lstar (b m0 : ℕ) : ℕ :=
  Nat.find (p := fun ℓ => genB b m0 ∣ b ^ ℓ) (exists_genB_dvd_pow_total b m0)

/-- `B ∣ b^{ℓ*}`：`Nat.find` 的规格。 -/
lemma genB_dvd_pow_lstar (b m0 : ℕ) : genB b m0 ∣ b ^ (lstar b m0) := by
  unfold lstar
  exact Nat.find_spec (exists_genB_dvd_pow_total b m0)

/-- `Δ* = b^{ℓ*} / B`（纸面记号）。 -/
noncomputable def genDelta (b m0 : ℕ) : ℕ := b ^ (lstar b m0) / genB b m0

/-- `B * Δ* = b^{ℓ*}`。 -/
lemma genB_mul_genDelta (b m0 : ℕ) : genB b m0 * genDelta b m0 = b ^ (lstar b m0) :=
  Nat.mul_div_cancel' (genB_dvd_pow_lstar b m0)

/-- `b^{ℓ*} = B * Δ*`。 -/
lemma pow_lstar_eq (b m0 : ℕ) : b ^ (lstar b m0) = genB b m0 * genDelta b m0 :=
  (genB_mul_genDelta b m0).symm

lemma genDelta_pos {b m0 : ℕ} (hb : 0 < b) : 0 < genDelta b m0 :=
  Nat.div_pos (Nat.le_of_dvd (pow_pos hb _) (genB_dvd_pow_lstar b m0)) (genB_pos b m0)

lemma genDelta_dvd_pow (b m0 : ℕ) : genDelta b m0 ∣ b ^ (lstar b m0) :=
  ⟨genB b m0, by rw [mul_comm]; exact (genB_mul_genDelta b m0).symm⟩

/-- `gcd(K0, Δ*) = 1`（`Δ* ∣ b^{ℓ*}` 且 `gcd(K0, b) = 1`）。 -/
lemma coprime_genK0_genDelta {b m0 : ℕ} (hm0 : 0 < m0) (hb : 0 < b) :
    Nat.Coprime (genK0 b m0) (genDelta b m0) :=
  ((coprime_genK0_b hm0 hb.ne').pow_right _).coprime_dvd_right (genDelta_dvd_pow b m0)

lemma coprime_genK0_pow {b m0 ℓ : ℕ} (hm0 : 0 < m0) (hb : 0 < b) :
    Nat.Coprime (genK0 b m0) (b ^ ℓ) :=
  (coprime_genK0_b hm0 hb.ne').pow_right ℓ

/-! ## 加分项：`GenHyp m0 b ↔ B_b(m0) ∣ b`（纸面 L1824） -/

/-- `GenHyp m0 b`（即 `Coprime K1 b`）当且仅当 `B_b(m0) ∣ b`（`b ≥ 2`、`m0 ≥ 1`）。 -/
theorem genHyp_iff_genB_dvd {b m0 : ℕ} (hb : 2 ≤ b) (hm0 : 0 < m0) :
    GenHyp m0 b ↔ genB b m0 ∣ b := by
  have hb0 : b ≠ 0 := by omega
  have hKne : K1 m0 b ≠ 0 := by
    unfold K1
    exact (Nat.div_pos (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m0 b))
      (Nat.gcd_pos_of_pos_left b hm0)).ne'
  constructor
  · intro hcop
    rw [← Nat.factorization_le_iff_dvd (genB_ne b m0) hb0]
    intro q
    by_cases hq : q.Prime
    · rw [genB_factorization_apply hq]
      by_cases hmem : q ∈ b.primeFactors
      · rw [if_pos hmem]
        by_contra hlt
        push_neg at hlt
        have hpos : 0 < (K1 m0 b).factorization q := by
          have h1 : K1 m0 b = m0 / Nat.gcd m0 b := rfl
          rw [h1, Nat.factorization_div (Nat.gcd_dvd_left m0 b),
            Nat.factorization_gcd hm0.ne' hb0]
          rw [Finsupp.tsub_apply, Finsupp.inf_apply, min_eq_right hlt.le]
          omega
        have hqdvdK : q ∣ K1 m0 b := by
          have h := (hq.pow_dvd_iff_le_factorization hKne).2 hpos
          simpa using h
        have hqdvdB : q ∣ b := (Nat.mem_primeFactors.1 hmem).2.1
        have hgcd1 : Nat.gcd (K1 m0 b) b = 1 := hcop
        have hq1 : q ∣ 1 := hgcd1 ▸ Nat.dvd_gcd hqdvdK hqdvdB
        have hq2 := hq.two_le
        have hle := Nat.le_of_dvd (by norm_num) hq1
        omega
      · rw [if_neg hmem]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
      exact Nat.zero_le _
  · intro hdvdB
    apply Nat.coprime_of_dvd'
    intro p hpprime hpK hpb
    have hp : p.Prime := hpprime
    have hpos : 0 < (K1 m0 b).factorization p :=
      hp.factorization_pos_of_dvd hKne hpK
    have hmem : p ∈ b.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpb, hb0⟩
    have hle : m0.factorization p ≤ b.factorization p := by
      have h := (Nat.factorization_le_iff_dvd (genB_ne b m0) hb0).2 hdvdB p
      rwa [genB_factorization_apply hp, if_pos hmem] at h
    have hfact : (K1 m0 b).factorization p = 0 := by
      have h1 : K1 m0 b = m0 / Nat.gcd m0 b := rfl
      rw [h1, Nat.factorization_div (Nat.gcd_dvd_left m0 b),
        Nat.factorization_gcd hm0.ne' hb0]
      rw [Finsupp.tsub_apply, Finsupp.inf_apply, min_eq_left hle, Nat.sub_self]
    exact absurd hfact (ne_of_gt hpos)

#print axioms exists_genB_dvd_pow_total
#print axioms genB_dvd_pow_lstar
#print axioms genHyp_iff_genB_dvd

end PPSpec
