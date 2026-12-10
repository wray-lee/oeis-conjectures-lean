import Proofs.PPGen_Sanity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic

/-!
# r25 genm 阶段 3：必要性（proof.md §2.4 数字和 presenter）

冻结陈述 `sc_gen_necessity`（见 `.scratch/r25-scout/genm/lean/GenM-stmt-frozen.lean`）
逐字成立，证明路线：
- 记 `B = ∏_{p ∣ b} p^{v_p(m0)}`（`necB`）、`K0 = m0 / B`、`u = B / gcd(B, b^2)`、`hv = B / A1`。
  由 `¬ Coprime K1 b` 得到素数 `p ∣ b` 使 `v_p(b) < v_p(m0)`，进而 `m0 ≥ 4`、`b ≥ 6`、`1 ≤ u < hv`。
- 数字和 presenter `δ d = finRotate^{d}` 上：`run q t` 的值坐标为 `(t + q) % (b-1)`；
  presenter 可达且 `beh` 单射（极小）。
- 取 `c1 = 0`、`c2 = u * K0` 与状态 `t1, t2`（由长度 1 后缀禁止集避让选出 `a`，置 `t1 = -a`，
  `t2 = t1 - u*b^2/B`）：长度 `ℓ ≥ 2` 时公共平移使接受性一致，`ℓ ≤ 1` 时两侧皆拒，
  故 `CoordLang (c1,t1) = CoordLang (c2,t2)`；但 GW 层指标 `c % K1` 分别为 `0` 与 `c2 ≠ 0`，
  故 GW 标签键不同。标签核细于左商核且严格更细，基数严格不等，得 `sc < GW`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

/-! ## 算术量：`B_b(m0)`、`K0`、`u`、`hv` -/

/-- `B = ∏_{p ∈ primeFactors b} p^{v_p(m0)}`（纸面 `B_b(m0)`）。 -/
def necB (b m0 : ℕ) : ℕ :=
  ∏ p ∈ b.primeFactors, p ^ (m0.factorization p)

/-- `K0 = m0 / B`（纸面真层模数）。 -/
def necK0 (b m0 : ℕ) : ℕ := m0 / necB b m0

/-- `u = B / gcd(B, b^2)`。 -/
def necU (b m0 : ℕ) : ℕ := necB b m0 / Nat.gcd (necB b m0) (b ^ 2)

/-- `hv = B / A1 = B / gcd(m0, b)`。 -/
def necH (b m0 : ℕ) : ℕ := necB b m0 / A1 m0 b

lemma necB_pos (b m0 : ℕ) : 0 < necB b m0 := by
  unfold necB
  apply Finset.prod_pos
  intro p hpF
  exact pow_pos (Nat.pos_of_ne_zero (Nat.prime_of_mem_primeFactors hpF).ne_zero) _

lemma necB_ne (b m0 : ℕ) : necB b m0 ≠ 0 := (necB_pos b m0).ne'

/-- 素幂的 factorization 在素数处取值。 -/
lemma prime_pow_factorization_apply {p k q : ℕ} (hp : p.Prime) :
    (p ^ k).factorization q = if q = p then k else 0 := by
  rw [Nat.Prime.factorization_pow hp, Finsupp.single_apply]
  by_cases h : q = p
  · simp [h]
  · simp [h, Ne.symm h]

/-- `B` 的 factorization：素数 `q ∣ b` 处为 `v_q(m0)`，否则 0。 -/
lemma necB_factorization_apply {b m0 q : ℕ} (hq : q.Prime) :
    (necB b m0).factorization q =
      if q ∈ b.primeFactors then m0.factorization q else 0 := by
  unfold necB
  rw [Nat.factorization_prod_apply (fun x hx => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors hx).ne_zero)]
  by_cases hqmem : q ∈ b.primeFactors
  · rw [if_pos hqmem]
    rw [Finset.sum_eq_single q]
    · rw [prime_pow_factorization_apply hq, if_pos rfl]
    · intro x _ hxq
      have hxp : x.Prime := Nat.prime_of_mem_primeFactors (by assumption)
      rw [prime_pow_factorization_apply hxp, if_neg (fun h => hxq h.symm)]
    · intro hcon; exact absurd hqmem hcon
  · rw [if_neg hqmem]
    apply Finset.sum_eq_zero
    intro x hx
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    rw [prime_pow_factorization_apply hxp, if_neg]
    rintro rfl
    exact hqmem hx

lemma necB_dvd {b m0 : ℕ} (hm0 : m0 ≠ 0) (hb0 : b ≠ 0) : necB b m0 ∣ m0 := by
  rw [← Nat.factorization_le_iff_dvd (necB_ne b m0) hm0]
  intro q
  by_cases hq : q.Prime
  · rw [necB_factorization_apply hq]
    split <;> [exact le_rfl; exact Nat.zero_le _]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

lemma prime_dvd_of_necB_factorization_pos {b m0 q : ℕ} (hq : q.Prime) (hb0 : b ≠ 0)
    (hpos : 0 < (necB b m0).factorization q) : q ∣ b := by
  rw [necB_factorization_apply hq] at hpos
  by_contra hdvd
  rw [if_neg] at hpos
  · exact absurd hpos (lt_irrefl 0)
  · intro hmem
    exact hdvd (Nat.mem_primeFactors.1 hmem).2.1

lemma b_factorization_eq_zero_of_not_dvd {b q : ℕ} (hq : q.Prime) (hb0 : b ≠ 0)
    (hdvd : ¬ q ∣ b) : b.factorization q = 0 := by
  by_contra hne
  have hmem : q ∈ b.factorization.support := Finsupp.mem_support_iff.2 hne
  rw [Nat.support_factorization] at hmem
  exact hdvd (Nat.mem_primeFactors.1 hmem).2.1

lemma coprime_necK0_b {b m0 : ℕ} (hm0 : 0 < m0) (hb0 : b ≠ 0) :
    Nat.Coprime (necK0 b m0) b := by
  have hBdvd : necB b m0 ∣ m0 := necB_dvd hm0.ne' hb0
  have hKne : necK0 b m0 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hm0 hBdvd) (necB_pos b m0)).ne'
  apply Nat.coprime_of_dvd'
  intro p hpprime hpK hpb
  have hp : p.Prime := hpprime
  have hpos : 0 < (necK0 b m0).factorization p :=
    hp.factorization_pos_of_dvd hKne hpK
  have hmem : p ∈ b.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpb, hb0⟩
  have hfact : (necK0 b m0).factorization p = 0 := by
    unfold necK0
    rw [Nat.factorization_div hBdvd, Finsupp.tsub_apply,
      necB_factorization_apply hp, if_pos hmem, Nat.sub_self]
  exact absurd hfact (ne_of_gt hpos)

lemma coprime_necB_sub_one {b m0 : ℕ} (hb : 2 ≤ b) (hb0 : b ≠ 0) :
    Nat.Coprime (necB b m0) (b - 1) := by
  apply Nat.coprime_of_dvd'
  intro p hpprime hpB hpN
  have hp : p.Prime := hpprime
  have hpos : 0 < (necB b m0).factorization p :=
    hp.factorization_pos_of_dvd (necB_ne b m0) hpB
  have hpb : p ∣ b := prime_dvd_of_necB_factorization_pos hp hb0 hpos
  have h1 : p ∣ b - (b - 1) := Nat.dvd_sub hpb hpN
  rwa [show b - (b - 1) = 1 by omega] at h1

lemma A1_dvd_necB {b m0 : ℕ} (hm0 : m0 ≠ 0) (hb0 : b ≠ 0) :
    A1 m0 b ∣ necB b m0 := by
  have hA1ne : A1 m0 b ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero hm0)).ne'
  rw [← Nat.factorization_le_iff_dvd hA1ne (necB_ne b m0)]
  intro q
  by_cases hq : q.Prime
  · have hgcd : (A1 m0 b).factorization q =
        min (m0.factorization q) (b.factorization q) := by
      unfold A1
      rw [Nat.factorization_gcd hm0 hb0, Finsupp.inf_apply]
    rw [hgcd, necB_factorization_apply hq]
    by_cases hmem : q ∈ b.primeFactors
    · rw [if_pos hmem]
      exact min_le_left _ _
    · rw [if_neg hmem]
      have hdvd : ¬ q ∣ b := fun hd => hmem (Nat.mem_primeFactors.2 ⟨hq, hd, hb0⟩)
      rw [b_factorization_eq_zero_of_not_dvd hq hb0 hdvd, min_zero]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

/-- `¬ Coprime K1 b` 蕴含存在素数 `p ∣ b` 使 `v_p(b) < v_p(m0)`。 -/
lemma exists_prime_factorization_gt {b m0 : ℕ} (hb : 2 ≤ b) (hm0 : 0 < m0)
    (hnot : ¬ Nat.Coprime (K1 m0 b) b) :
    ∃ p, p.Prime ∧ p ∣ b ∧ b.factorization p < m0.factorization p := by
  by_contra hcon
  push_neg at hcon
  apply hnot
  have hKne : K1 m0 b ≠ 0 := by
    unfold K1
    exact (Nat.div_pos (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m0 b))
      (Nat.gcd_pos_of_pos_left b hm0)).ne'
  apply Nat.coprime_of_dvd'
  intro p hpprime hpK hpb
  have hp : p.Prime := hpprime
  have hpos : 0 < (K1 m0 b).factorization p := hp.factorization_pos_of_dvd hKne hpK
  have hle : m0.factorization p ≤ b.factorization p := hcon p hp hpb
  have hfact : (K1 m0 b).factorization p = 0 := by
    have h1 : K1 m0 b = m0 / Nat.gcd m0 b := rfl
    rw [h1, Nat.factorization_div (Nat.gcd_dvd_left m0 b),
      Nat.factorization_gcd hm0.ne' (by omega)]
    rw [Finsupp.tsub_apply, Finsupp.inf_apply]
    rw [min_eq_left hle, Nat.sub_self]
  exact absurd hfact (ne_of_gt hpos)

lemma necU_dvd_necH {b m0 : ℕ} (hm0 : 0 < m0) (hb : 2 ≤ b) :
    necU b m0 ∣ necH b m0 := by
  have hm0' : m0 ≠ 0 := hm0.ne'
  have hb0' : b ≠ 0 := by omega
  have hA1dvdB : A1 m0 b ∣ necB b m0 := A1_dvd_necB hm0' hb0'
  have hUne : necU b m0 ≠ 0 := by
    unfold necU
    exact (Nat.div_pos (Nat.le_of_dvd (necB_pos b m0) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ (necB_pos b m0))).ne'
  have hHne : necH b m0 ≠ 0 := by
    unfold necH
    exact (Nat.div_pos (Nat.le_of_dvd (necB_pos b m0) hA1dvdB)
      (Nat.gcd_pos_of_pos_left b hm0)).ne'
  rw [← Nat.factorization_le_iff_dvd hUne hHne]
  intro q
  by_cases hq : q.Prime
  · have huf : (necU b m0).factorization q =
        (necB b m0).factorization q -
          min ((necB b m0).factorization q) ((b ^ 2).factorization q) := by
      unfold necU
      rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
        Nat.factorization_gcd (necB_ne b m0) (pow_ne_zero 2 hb0')]
      rw [Finsupp.tsub_apply, Finsupp.inf_apply]
    have hbf : (b ^ 2).factorization q = 2 * b.factorization q := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hhf : (necH b m0).factorization q =
        (necB b m0).factorization q -
          min (m0.factorization q) (b.factorization q) := by
      unfold necH
      rw [show A1 m0 b = Nat.gcd m0 b from rfl]
      have hdvd1 : Nat.gcd m0 b ∣ necB b m0 := hA1dvdB
      rw [Nat.factorization_div hdvd1, Nat.factorization_gcd hm0' hb0']
      rw [Finsupp.tsub_apply, Finsupp.inf_apply]
    rw [huf, hhf, hbf, necB_factorization_apply hq]
    by_cases hmem : q ∈ b.primeFactors
    · rw [if_pos hmem]
      omega
    · rw [if_neg hmem]
      have hdvd : ¬ q ∣ b := fun hd => hmem (Nat.mem_primeFactors.2 ⟨hq, hd, hb0'⟩)
      rw [b_factorization_eq_zero_of_not_dvd hq hb0' hdvd]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

/-! ## 数字和 presenter 的计算 -/

lemma digitSumDelta_zero (b : ℕ) : digitSumDelta b 0 = 1 := by
  simp [digitSumDelta, digitSumPres]

lemma finRotate_pow_val {n : ℕ} (hn : 0 < n) :
    ∀ (d : ℕ) (t : Fin n), (((finRotate n) ^ d) t).val = (t.val + d) % n := by
  intro d
  induction d with
  | zero =>
      intro t
      simp [Nat.mod_eq_of_lt t.isLt]
  | succ k ih =>
      intro t
      have hstep : ((finRotate n) ^ (k + 1)) t = finRotate n (((finRotate n) ^ k) t) := by
        rw [pow_succ']
        rfl
      rw [hstep, finRotate_apply]
      haveI : NeZero n := ⟨by omega⟩
      have h1 : ((finRotate n ^ k) t + 1).val = ((t.val + k) % n + 1) % n := by
        rw [Fin.val_add, ih t]
        simp
      rw [h1]
      have h2 : (t.val + (k + 1)) % n = ((t.val + k) % n + 1) % n := by
        rw [show t.val + (k + 1) = (t.val + k) + 1 by ring, Nat.add_mod]
        simp
      exact h2.symm

lemma digitSumDelta_apply_val {b : ℕ} (hb : 2 ≤ b) (d : ℕ) (t : Fin (b - 1)) :
    (digitSumDelta b d t).val = (t.val + d) % (b - 1) := by
  unfold digitSumDelta digitSumPres
  exact finRotate_pow_val (by omega) d t

/-- `run` 在数字和 presenter 上：值坐标为 `(t + q) % (b-1)`（b ≡ 1）。 -/
lemma run_digitSum_val {b : ℕ} (hb : 3 ≤ b) :
    ∀ (n q : ℕ), q < n → ∀ t : Fin (b - 1),
      (run b (digitSumDelta b) q t).val = (t.val + q) % (b - 1) := by
  intro n
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
      intro q hq t
      have hb2 : 2 ≤ b := by omega
      by_cases hqb : q < b
      · rw [run_digit_of_lt hb2 (digitSumDelta_zero b) q hqb t,
          digitSumDelta_apply_val hb2]
      · have hdecomp : q = b * (q / b) + q % b := (Nat.div_add_mod q b).symm
        have hlt : q / b < q := Nat.div_lt_self (by omega) (by omega)
        have hrun : run b (digitSumDelta b) q t =
            digitSumDelta b (q % b) (run b (digitSumDelta b) (q / b) t) := by
          conv_lhs => rw [hdecomp]
          exact run_digit hb2 (digitSumDelta_zero b) (q / b) (q % b)
            (Nat.mod_lt q (by omega)) t
        rw [hrun, digitSumDelta_apply_val hb2, ih (q / b) (by omega) t]
        have hmodeq : (q / b + q % b) ≡ q [MOD b - 1] := by
          have hb1 : b ≡ 1 [MOD b - 1] := by
            show b % (b - 1) = 1 % (b - 1)
            have h1 : b = (b - 1) + 1 := by omega
            nth_rw 1 [h1]
            rw [Nat.add_mod_left]
          have h := (hb1.mul_left (q / b)).add_right (q % b)
          have h3 : (q / b) * b + q % b = q := by
            rw [mul_comm]; exact hdecomp.symm
          rw [h3] at h
          have h4 : q / b * 1 + q % b = q / b + q % b := by ring
          rw [h4] at h
          exact h.symm
        have hsum : ((t.val + q / b) % (b - 1) + q % b) % (b - 1) =
            (t.val + (q / b + q % b)) % (b - 1) := by
          have h1 : ((t.val + q / b) % (b - 1) + q % b) % (b - 1) =
              ((t.val + q / b) + q % b) % (b - 1) := by
            have e1 : (((t.val + q / b) % (b - 1)) % (b - 1) + (q % b) % (b - 1)) % (b - 1) =
                ((t.val + q / b) + q % b) % (b - 1) := by
              rw [Nat.mod_mod, ← Nat.add_mod]
            have e2 : ((t.val + q / b) % (b - 1) + q % b) % (b - 1) =
                (((t.val + q / b) % (b - 1)) % (b - 1) + (q % b) % (b - 1)) % (b - 1) := by
              rw [Nat.add_mod]
            exact e2.trans e1
          rw [h1]
          congr 1
          ring
        rw [hsum]
        have hmod2 : (t.val + (q / b + q % b)) % (b - 1) = (t.val + q) % (b - 1) :=
          Nat.ModEq.add_left t.val hmodeq
        exact hmod2

lemma digitSum_reachable {b : ℕ} (hb : 3 ≤ b) :
    Reachable b (digitSumDelta b) ⟨0, by omega⟩ := by
  intro t
  refine ⟨t.val, ?_⟩
  apply Fin.ext
  have h := run_digitSum_val hb (t.val + 1) t.val (by omega) ⟨0, by omega⟩
  rw [h]
  simp [Nat.mod_eq_of_lt t.isLt]

lemma digitSum_beh_injective {b : ℕ} (hb : 3 ≤ b) :
    Function.Injective (beh b (digitSumDelta b) {⟨0, by omega⟩}) := by
  intro s s' hbeh
  by_contra hne
  have hb2 : 2 ≤ b := by omega
  have hN : 0 < b - 1 := by omega
  have hvalne : s.val ≠ s'.val := fun hv => hne (Fin.ext hv)
  set u := (b - 1 - s.val) % (b - 1) with hudef
  have hrun : ∀ (x : Fin (b - 1)),
      (run b (digitSumDelta b) u x).val = (x.val + u) % (b - 1) :=
    fun x => run_digitSum_val hb (u + 1) u (by omega) x
  have haccs : run b (digitSumDelta b) u s ∈ ({⟨0, by omega⟩} : Set (Fin (b - 1))) := by
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    rw [hrun s]
    have hlt : s.val < b - 1 := s.isLt
    have hN' : 0 < b - 1 := hN
    have hu2 : u = (b - 1 - s.val) % (b - 1) := hudef
    have hu3 : (s.val + u) % (b - 1) = 0 := by
      have hlt' : s.val < b - 1 := hlt
      by_cases hs0 : s.val = 0
      · rw [hu2, hs0]
        simp [Nat.mod_self, Nat.mod_eq_of_lt hN]
      · have h1 : s.val + (b - 1 - s.val) % (b - 1) = b - 1 := by
          have h2 : (b - 1 - s.val) % (b - 1) = b - 1 - s.val := by
            have hlt3 : s.val < b - 1 := hlt
            exact Nat.mod_eq_of_lt (by omega)
          rw [h2]; omega
        rw [hu2, h1, Nat.mod_self]
    exact hu3
  have haccs' : run b (digitSumDelta b) u s' ∈ ({⟨0, by omega⟩} : Set (Fin (b - 1))) :=
    (Set.ext_iff.1 hbeh u).1 haccs
  rw [Set.mem_singleton_iff] at haccs'
  have hv0 : (run b (digitSumDelta b) u s').val = 0 := by
    rw [haccs']
  rw [hrun s'] at hv0
  have hslt : s.val < b - 1 := s.isLt
  have hs'lt : s'.val < b - 1 := s'.isLt
  have hu2 : u = (b - 1 - s.val) % (b - 1) := hudef
  have hu3 : (s.val + u) % (b - 1) = 0 := by
    by_cases hs0 : s.val = 0
    · rw [hu2, hs0]
      simp [Nat.mod_self, Nat.mod_eq_of_lt hN]
    · have h1 : s.val + (b - 1 - s.val) % (b - 1) = b - 1 := by
        have h2 : (b - 1 - s.val) % (b - 1) = b - 1 - s.val := by
          have hlt3 : s.val < b - 1 := hslt
          exact Nat.mod_eq_of_lt (by omega)
        rw [h2]; omega
      rw [hu2, h1, Nat.mod_self]
  have hcontra : s'.val = s.val := by
    have h1 : (s'.val + u) % (b - 1) = 0 := hv0
    have h2 : (s.val + u) % (b - 1) = 0 := hu3
    have hlt1 : s.val < b - 1 := hslt
    have hlt2 : s'.val < b - 1 := hs'lt
    have hult : u < b - 1 := by
      rw [hu2]
      exact Nat.mod_lt _ hN
    have hsum1 : s.val + u = b - 1 ∨ s.val + u = 0 := by
      have hmod : (s.val + u) % (b - 1) = 0 := h2
      have hlt3 : s.val + u < 2 * (b - 1) := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hk' : s.val + u = (b - 1) * k := by rw [hk]
      have hk2 : k ≤ 1 := by nlinarith
      interval_cases k <;> simp_all
    have hsum2 : s'.val + u = b - 1 ∨ s'.val + u = 0 := by
      have hmod : (s'.val + u) % (b - 1) = 0 := h1
      have hlt3 : s'.val + u < 2 * (b - 1) := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hk' : s'.val + u = (b - 1) * k := by rw [hk]
      have hk2 : k ≤ 1 := by nlinarith
      interval_cases k <;> simp_all
    omega
  exact (hvalne hcontra.symm).elim

lemma digitSum_minimal {b : ℕ} (hb : 3 ≤ b) :
    MinimalPresenter b (digitSumDelta b) ⟨0, by omega⟩ {⟨0, by omega⟩} :=
  ⟨digitSum_reachable hb, digitSum_beh_injective hb⟩

/-! ## 坐标标签键与核严格性 -/

/-- 坐标 `(c,t)` 的 GW 标签键（`genLayerKey (sigma N)` 的坐标版）。 -/
noncomputable def necCoordKey (b m0 : ℕ) (hb0 : 0 < b) (hK : 0 < K1 m0 b)
    (δ : ℕ → Equiv.Perm (Fin (b - 1))) (F : Set (Fin (b - 1)))
    (z : Coord (Fin (b - 1)) m0) :
    Σ β : Fin (K1 m0 b),
      (Fin ((genWindow b m0 β.val hb0).U - (genWindow b m0 β.val hb0).L) → Fin (b - 1)) × Bool :=
  ⟨⟨z.1.val % K1 m0 b, Nat.mod_lt _ hK⟩,
    genLayerLabel b m0 (z.1.val % K1 m0 b) 0 (genWindow b m0 (z.1.val % K1 m0 b) hb0)
      δ F (z.1.val / K1 m0 b) z.2⟩

lemma card_range_lt_of_ker_lt {α β γ : Type*} [Finite α] (f : α → β) (g : α → γ)
    (hle : ∀ a a', g a = g a' → f a = f a')
    (hlt : ∃ a a', f a = f a' ∧ g a ≠ g a') :
    Nat.card (Set.range f) < Nat.card (Set.range g) := by
  have hcardf : Nat.card (Set.range f) =
      Nat.card (Quotient (Setoid.ker f)) :=
    (Nat.card_congr (Setoid.quotientKerEquivRange f)).symm
  have hcardg : Nat.card (Set.range g) =
      Nat.card (Quotient (Setoid.ker g)) :=
    (Nat.card_congr (Setoid.quotientKerEquivRange g)).symm
  let φ : Quotient (Setoid.ker g) → Quotient (Setoid.ker f) :=
    Quotient.map id (by
      intro a a' hab
      exact hle a a' hab)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨a, rfl⟩ := Quotient.exists_rep y
    exact ⟨Quotient.mk _ a, rfl⟩
  have hninj : ¬ Function.Injective φ := by
    intro hinj
    obtain ⟨a, a', hf, hg⟩ := hlt
    apply hg
    have hmk : φ (Quotient.mk _ a) = φ (Quotient.mk _ a') := by
      show (Quotient.mk _ (id a) : Quotient (Setoid.ker f)) =
        Quotient.mk _ (id a')
      exact Quotient.eq.2 hf
    have := hinj hmk
    exact Quotient.eq.1 this
  haveI : Fintype (Quotient (Setoid.ker f)) := Fintype.ofFinite _
  haveI : Fintype (Quotient (Setoid.ker g)) := Fintype.ofFinite _
  classical
  have hle2 : Fintype.card (Quotient (Setoid.ker f)) ≤
      Fintype.card (Quotient (Setoid.ker g)) :=
    Fintype.card_le_of_surjective φ hsurj
  have hlt2 : Fintype.card (Quotient (Setoid.ker f)) <
      Fintype.card (Quotient (Setoid.ker g)) := by
    rcases eq_or_lt_of_le hle2 with heq | hlt3
    · exfalso
      apply hninj
      have himage : (Finset.univ : Finset (Quotient (Setoid.ker g))).image φ =
          Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro y
        obtain ⟨x, hx⟩ := hsurj y
        rw [Finset.mem_image]
        exact ⟨x, Finset.mem_univ x, hx⟩
      have hcard : ((Finset.univ : Finset (Quotient (Setoid.ker g))).image φ).card =
          (Finset.univ : Finset (Quotient (Setoid.ker g))).card := by
        rw [himage, Finset.card_univ, Finset.card_univ, heq]
      have hinjOn := (Finset.card_image_iff.1 hcard)
      intro x y hxy
      exact hinjOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
    · exact hlt3
  rw [hcardf, hcardg, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hlt2

/-- 模 `N` 消去：`0 < A < N` 且 `N ∣ (N - A) + E` 时 `A = E % N`（omega 不处理非字面量模数）。 -/
lemma eq_mod_of_sub_add_mod_eq_zero {N A E : ℕ} (hA0 : 0 < A) (hA : A < N)
    (h : (N - A + E) % N = 0) : A = E % N := by
  have hN : 0 < N := by omega
  have hd : N ∣ N - A + E := Nat.dvd_of_mod_eq_zero h
  have hE := Nat.div_add_mod E N
  have hr : E % N < N := Nat.mod_lt E hN
  have hre : N - A + E = N * (E / N) + (N - A + E % N) := by omega
  rw [hre] at hd
  have hd2 : N ∣ N - A + E % N := (Nat.dvd_add_right (Nat.dvd_mul_right N _)).1 hd
  have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd2 (by omega)
  omega

/-- Σ 型第二分量：首分量相等时，标签函数值相等。 -/
lemma sigma_label_eq {ι : Type*} {T : ι → Type*} {A S : Type*} (g : ∀ i, A → S → T i)
    {i i' : ι} (h : i = i') (a a' : A) (s s' : S)
    (hg : (⟨i, g i a s⟩ : Σ j, T j) = ⟨i', g i' a' s'⟩) : g i a s = g i a' s' := by
  subst h
  exact eq_of_heq (Sigma.mk.inj_iff.1 hg).2

/-! ## 必要性主定理 -/

/-- 必要性主陈述：若 `b ≥ 2`、`b ∤ m0` 且 `B_b(m0) ∤ b`（以等价写法
`¬ Nat.Coprime (m0 / Nat.gcd m0 b) b` 表达），则数字和 presenter（`σ = Fin (b-1)`，
`c0 = ⟨0, _⟩`、`F = {⟨0, _⟩}`）在余数 `r0 = 0` 处使 GW 严格高估真值：`sc < GW`。 -/
theorem sc_gen_necessity (b m0 : ℕ)
    (hb : 2 ≤ b) (hm0 : 0 < m0) (hbn0 : ¬ b ∣ m0)
    (hnotgen : ¬ Nat.Coprime (m0 / Nat.gcd m0 b) b) :
    sc (LP b (digitSumDelta b) ⟨0, by omega⟩ {⟨0, by omega⟩} m0 0) <
      genGW b m0 (by omega) (digitSumDelta b) {⟨0, by omega⟩} 0 := by
  classical
  by_cases hb2eq : b = 2
  · subst hb2eq
    exfalso
    apply hnotgen
    have hcop : Nat.Coprime m0 2 :=
      Nat.coprime_comm.1 (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.2 hbn0)
    have hgcd : Nat.gcd m0 2 = 1 := hcop
    rw [hgcd, Nat.div_one]
    exact hcop
  have hb3 : 3 ≤ b := by omega
  have hb0 : 0 < b := by omega
  have hN : 0 < b - 1 := by omega
  -- 算术系
  have hBpos : 0 < necB b m0 := necB_pos b m0
  have hBdvd : necB b m0 ∣ m0 := necB_dvd hm0.ne' (by omega)
  have hK0pos : 0 < necK0 b m0 :=
    Nat.div_pos (Nat.le_of_dvd hm0 hBdvd) hBpos
  have hm0eq : m0 = necK0 b m0 * necB b m0 := (Nat.div_mul_cancel hBdvd).symm
  have hA1pos : 0 < A1 m0 b := Nat.gcd_pos_of_pos_left b hm0
  have hA1dvdB : A1 m0 b ∣ necB b m0 := A1_dvd_necB hm0.ne' (by omega)
  have hA1dvdM : A1 m0 b ∣ m0 := Nat.gcd_dvd_left m0 b
  have hcum1 : m0 = K1 m0 b * A1 m0 b := (Nat.div_mul_cancel hA1dvdM).symm
  have hK1pos : 0 < K1 m0 b :=
    Nat.div_pos (Nat.le_of_dvd hm0 hA1dvdM) hA1pos
  have hb_eqQ : b = Q1 m0 b * A1 m0 b :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_right m0 b)).symm
  obtain ⟨p, hp, hpb, hplt⟩ := exists_prime_factorization_gt hb hm0 hnotgen
  have hpfb : 1 ≤ b.factorization p :=
    hp.factorization_pos_of_dvd (by omega) hpb
  have hm04 : 4 ≤ m0 := by
    have hpr : p.Prime := hp
    have h2dvd : p ^ 2 ∣ m0 :=
      (hpr.pow_dvd_iff_le_factorization hm0.ne').2 (by omega)
    have h2le : p ^ 2 ≤ m0 := Nat.le_of_dvd hm0 h2dvd
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hb6 : 6 ≤ b := by
    by_contra hlt6
    push_neg at hlt6
    interval_cases b
    · -- b = 3
      have hp3 : p = 3 := by
        have h1 : p ∣ 3 := hpb
        rcases (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h1 with h
        exact h
      subst hp3
      have hf3 : Nat.factorization 3 3 = 1 := by
        have hpr3 : (3 : ℕ).Prime := hp
        rw [hpr3.factorization_self]
      have hdvd : 3 ∣ m0 := by
        have hpr3 : (3 : ℕ).Prime := hp
        have h : (3 : ℕ) ^ 1 ∣ m0 := (hpr3.pow_dvd_iff_le_factorization hm0.ne').2 (by omega)
        simpa using h
      exact hbn0 hdvd
    · -- b = 4
      have hp2eq : p = 2 := by
        have h22 : p ∣ 2 ^ 2 := hpb
        have h1 := hp.prime.dvd_of_dvd_pow h22
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h1
      subst hp2eq
      have hf4 : Nat.factorization 4 2 = 2 := by
        have hpr2 : Nat.Prime 2 := Nat.prime_two
        have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [h4, hpr2.factorization_pow]
        simp
      have h8 : (2 : ℕ) ^ 3 ∣ m0 := by
        have hpr2 : Nat.Prime 2 := Nat.prime_two
        exact (hpr2.pow_dvd_iff_le_factorization hm0.ne').2 (by omega)
      exact hbn0 (dvd_trans (by decide) h8)
    · -- b = 5
      have hp5 : p = 5 := by
        have h1 : p ∣ 5 := hpb
        exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h1
      subst hp5
      have hf5 : Nat.factorization 5 5 = 1 := by
        have hpr5 : (5 : ℕ).Prime := hp
        rw [hpr5.factorization_self]
      have hdvd : 5 ∣ m0 := by
        have hpr5 : (5 : ℕ).Prime := hp
        have h : (5 : ℕ) ^ 1 ∣ m0 := (hpr5.pow_dvd_iff_le_factorization hm0.ne').2 (by omega)
        simpa using h
      exact hbn0 hdvd
  -- u 与 hv
  have hupos : 0 < necU b m0 := by
    unfold necU
    exact Nat.div_pos (Nat.le_of_dvd hBpos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hBpos)
  have hhpos : 0 < necH b m0 := by
    unfold necH
    exact Nat.div_pos (Nat.le_of_dvd hBpos hA1dvdB) hA1pos
  have hudvd : necU b m0 ∣ necH b m0 := necU_dvd_necH hm0 hb
  have hult : necU b m0 < necH b m0 := by
    have hle : necU b m0 ≤ necH b m0 := Nat.le_of_dvd hhpos hudvd
    have hne : necU b m0 ≠ necH b m0 := by
      intro heq
      have huf : (necU b m0).factorization p =
          (necB b m0).factorization p -
            min ((necB b m0).factorization p) ((b ^ 2).factorization p) := by
        unfold necU
        rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
          Nat.factorization_gcd (necB_ne b m0) (pow_ne_zero 2 (by omega))]
        rw [Finsupp.tsub_apply, Finsupp.inf_apply]
      have hbf : (b ^ 2).factorization p = 2 * b.factorization p := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hhf : (necH b m0).factorization p =
          (necB b m0).factorization p -
            min (m0.factorization p) (b.factorization p) := by
        unfold necH
        rw [show A1 m0 b = Nat.gcd m0 b from rfl]
        have hdvd1 : Nat.gcd m0 b ∣ necB b m0 := hA1dvdB
        rw [Nat.factorization_div hdvd1, Nat.factorization_gcd hm0.ne' (by omega)]
        rw [Finsupp.tsub_apply, Finsupp.inf_apply]
      have hBfac : (necB b m0).factorization p = m0.factorization p := by
        rw [necB_factorization_apply hp, if_pos (Nat.mem_primeFactors.2 ⟨hp, hpb, by omega⟩)]
      have hfeq : (necU b m0).factorization p = (necH b m0).factorization p := by
        rw [heq]
      rw [huf, hhf, hBfac, hbf] at hfeq
      omega
    omega
  have hBeq : necB b m0 = necH b m0 * A1 m0 b := (Nat.div_mul_cancel hA1dvdB).symm
  have hK1eq : K1 m0 b = necK0 b m0 * necH b m0 := by
    have hnum : m0 = (necK0 b m0 * necH b m0) * A1 m0 b := by
      calc m0 = necK0 b m0 * necB b m0 := hm0eq
        _ = necK0 b m0 * (necH b m0 * A1 m0 b) := by rw [hBeq]
        _ = (necK0 b m0 * necH b m0) * A1 m0 b := by ring
    have h2 : m0 / A1 m0 b = necK0 b m0 * necH b m0 := by
      have h3 : ((necK0 b m0 * necH b m0) * A1 m0 b) / A1 m0 b =
          necK0 b m0 * necH b m0 :=
        Nat.mul_div_cancel _ hA1pos
      rw [← hnum] at h3
      exact h3
    exact h2
  have hc2pos : 0 < necU b m0 * necK0 b m0 := Nat.mul_pos hupos hK0pos
  have hc2lt : necU b m0 * necK0 b m0 < m0 := by
    have huB : necU b m0 < necB b m0 := by
      have hHle : necH b m0 ≤ necB b m0 := by
        unfold necH
        exact Nat.div_le_self _ _
      omega
    calc necU b m0 * necK0 b m0 < necB b m0 * necK0 b m0 :=
          (Nat.mul_lt_mul_right hK0pos).2 huB
      _ = m0 := by rw [mul_comm]; exact hm0eq.symm
  have hc2ltK1 : necU b m0 * necK0 b m0 < K1 m0 b := by
    rw [hK1eq]
    calc necU b m0 * necK0 b m0 < necH b m0 * necK0 b m0 :=
          (Nat.mul_lt_mul_right hK0pos).2 hult
      _ = necK0 b m0 * necH b m0 := mul_comm _ _
  have hineq : ∀ ℓ : ℕ, 2 ≤ ℓ → m0 ∣ (necU b m0 * necK0 b m0) * b ^ ℓ ∧
      (necU b m0 * b ^ ℓ) / necB b m0 = (necU b m0 * b ^ (ℓ)) / necB b m0 ∧
      ((necU b m0 * b ^ ℓ) / necB b m0) % (b - 1) = ((necU b m0 * b ^ 2) / necB b m0) % (b - 1) := by
    intro ℓ hℓ
    have hgcdvd : Nat.gcd (necB b m0) (b ^ 2) ∣ b ^ ℓ := by
      have h1 : b ^ ℓ = b ^ 2 * b ^ (ℓ - 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h1]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    have hBdvdupow : necB b m0 ∣ necU b m0 * b ^ ℓ := by
      have hu_eq : necU b m0 * Nat.gcd (necB b m0) (b ^ 2) = necB b m0 := by
        unfold necU
        exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      rw [← hu_eq]
      exact Nat.mul_dvd_mul_left _ hgcdvd
    have hm0dvd : m0 ∣ (necU b m0 * necK0 b m0) * b ^ ℓ := by
      refine ⟨(necU b m0 * b ^ ℓ) / necB b m0, ?_⟩
      have h1 : necU b m0 * b ^ ℓ = necB b m0 * ((necU b m0 * b ^ ℓ) / necB b m0) :=
        (Nat.mul_div_cancel' hBdvdupow).symm
      have h2 : (necU b m0 * necK0 b m0) * b ^ ℓ =
          (necK0 b m0 * necB b m0) * ((necU b m0 * b ^ ℓ) / necB b m0) := by
        have e1 : (necU b m0 * necK0 b m0) * b ^ ℓ = necK0 b m0 * (necU b m0 * b ^ ℓ) := by ring
        have e2 : necK0 b m0 * (necU b m0 * b ^ ℓ) =
            necK0 b m0 * (necB b m0 * ((necU b m0 * b ^ ℓ) / necB b m0)) := by
          conv_lhs => rw [h1]
        have e3 : necK0 b m0 * (necB b m0 * ((necU b m0 * b ^ ℓ) / necB b m0)) =
            (necK0 b m0 * necB b m0) * ((necU b m0 * b ^ ℓ) / necB b m0) := by ring
        exact e1.trans (e2.trans e3)
      rw [h2, ← hm0eq]
    have hmod : ((necU b m0 * b ^ ℓ) / necB b m0) % (b - 1) =
        ((necU b m0 * b ^ 2) / necB b m0) % (b - 1) := by
      haveI : Fact (1 < b - 1) := ⟨by omega⟩
      have h1 : ∀ k : ℕ, 2 ≤ k →
          ((necB b m0 : ℕ) : ZMod (b - 1)) *
            (((necU b m0 * b ^ k) / necB b m0 : ℕ) : ZMod (b - 1)) =
            (necU b m0 : ZMod (b - 1)) := by
        intro k hk
        have hgcdvdk : Nat.gcd (necB b m0) (b ^ 2) ∣ b ^ k := by
          have hh1 : b ^ k = b ^ 2 * b ^ (k - 2) := by
            rw [← pow_add]; congr 1; omega
          rw [hh1]
          exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
        have hBdvdupowk : necB b m0 ∣ necU b m0 * b ^ k := by
          have hu_eq : necU b m0 * Nat.gcd (necB b m0) (b ^ 2) = necB b m0 := by
            unfold necU
            exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
          rw [← hu_eq]
          exact Nat.mul_dvd_mul_left _ hgcdvdk
        have hnat : necB b m0 * ((necU b m0 * b ^ k) / necB b m0) = necU b m0 * b ^ k :=
          Nat.mul_div_cancel' hBdvdupowk
        have hb1Z : ((b : ℕ) : ZMod (b - 1)) = 1 := by
          have h1 : ((b : ℕ) : ZMod (b - 1)) = (((b - 1) + 1 : ℕ) : ZMod (b - 1)) := by
            congr 1
            omega
          rw [h1, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
        calc ((necB b m0 : ℕ) : ZMod (b - 1)) *
              (((necU b m0 * b ^ k) / necB b m0 : ℕ) : ZMod (b - 1))
            = ((necB b m0 * ((necU b m0 * b ^ k) / necB b m0) : ℕ) : ZMod (b - 1)) := by
              push_cast; ring
          _ = ((necU b m0 * b ^ k : ℕ) : ZMod (b - 1)) := by rw [hnat]
          _ = (necU b m0 : ZMod (b - 1)) * ((b : ℕ) : ZMod (b - 1)) ^ k := by push_cast; ring
          _ = (necU b m0 : ZMod (b - 1)) := by rw [hb1Z]; simp
      have hcopBN : Nat.Coprime (necB b m0) (b - 1) := coprime_necB_sub_one hb (by omega)
      have hcast : (((necU b m0 * b ^ ℓ) / necB b m0 : ℕ) : ZMod (b - 1)) =
          (((necU b m0 * b ^ 2) / necB b m0 : ℕ) : ZMod (b - 1)) := by
        have hUval : ((ZMod.unitOfCoprime (necB b m0) hcopBN : (ZMod (b - 1))ˣ) :
            ZMod (b - 1)) = ((necB b m0 : ℕ) : ZMod (b - 1)) :=
          ZMod.coe_unitOfCoprime (necB b m0) hcopBN
        have hmul1 : ((necB b m0 : ℕ) : ZMod (b - 1)) *
            (((necU b m0 * b ^ ℓ) / necB b m0 : ℕ) : ZMod (b - 1)) =
            ((necB b m0 : ℕ) : ZMod (b - 1)) *
            (((necU b m0 * b ^ 2) / necB b m0 : ℕ) : ZMod (b - 1)) := by
          rw [h1 ℓ hℓ, h1 2 le_rfl]
        have hne : ((necB b m0 : ℕ) : ZMod (b - 1)) ≠ 0 := by
          have hB1 : ¬ (b - 1) ∣ necB b m0 := by
            intro hd
            have hg1 : Nat.gcd (necB b m0) (b - 1) = 1 := hcopBN
            have hgle : Nat.gcd (necB b m0) (b - 1) ≤ b - 1 :=
              Nat.gcd_le_right (n := b - 1) (m := necB b m0) (by omega)
            have hge : (b - 1) ≤ Nat.gcd (necB b m0) (b - 1) :=
              Nat.le_of_dvd (by omega) (Nat.dvd_gcd hd (dvd_refl _))
            omega
          intro hz
          rw [← hUval] at hz
          have hunit : ((ZMod.unitOfCoprime (necB b m0) hcopBN : (ZMod (b - 1))ˣ) :
              ZMod (b - 1)) ≠ 0 :=
            (ZMod.unitOfCoprime (necB b m0) hcopBN).isUnit.ne_zero
          exact hunit hz
        let hU2 : (ZMod (b - 1))ˣ := ZMod.unitOfCoprime (necB b m0) hcopBN
        have hUval2 : ((hU2 : (ZMod (b - 1))ˣ) : ZMod (b - 1)) =
            ((necB b m0 : ℕ) : ZMod (b - 1)) :=
          ZMod.coe_unitOfCoprime (necB b m0) hcopBN
        have hmul2 : ((hU2 : (ZMod (b - 1))ˣ) : ZMod (b - 1)) *
            (((necU b m0 * b ^ ℓ) / necB b m0 : ℕ) : ZMod (b - 1)) =
            ((hU2 : (ZMod (b - 1))ˣ) : ZMod (b - 1)) *
            (((necU b m0 * b ^ 2) / necB b m0 : ℕ) : ZMod (b - 1)) := by
          rw [hUval2]; exact hmul1
        have h3 : ((hU2⁻¹ : (ZMod (b - 1))ˣ) : ZMod (b - 1)) *
            (((hU2 : (ZMod (b - 1))ˣ) : ZMod (b - 1)) *
            (((necU b m0 * b ^ ℓ) / necB b m0 : ℕ) : ZMod (b - 1))) =
            ((hU2⁻¹ : (ZMod (b - 1))ˣ) : ZMod (b - 1)) *
            (((hU2 : (ZMod (b - 1))ˣ) : ZMod (b - 1)) *
            (((necU b m0 * b ^ 2) / necB b m0 : ℕ) : ZMod (b - 1))) := by
          rw [hmul2]
        simp only [← mul_assoc, Units.inv_mul, Units.val_one, one_mul] at h3
        exact h3
      have hmodeq2 : ((necU b m0 * b ^ ℓ) / necB b m0) ≡
          ((necU b m0 * b ^ 2) / necB b m0) [MOD b - 1] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).1 hcast
      exact hmodeq2
    exact ⟨hm0dvd, rfl, hmod⟩
  -- presenter
  set δ := digitSumDelta b with hδdef
  set c0 : Fin (b - 1) := ⟨0, by omega⟩ with hc0def
  set F : Set (Fin (b - 1)) := {⟨0, by omega⟩} with hFdef
  have hδ0 : δ 0 = 1 := digitSumDelta_zero b
  have hmin : MinimalPresenter b δ c0 F := digitSum_minimal hb3
  have hreach : Reachable b δ c0 := hmin.reachable
  -- 禁止集
  set e0v := (m0 - (necU b m0 * necK0 b m0 * b) % m0) % m0 with he0def
  set F1 : Finset (Fin (b - 1)) :=
    ((Finset.range b).filter (fun e => m0 ∣ e)).image
      (fun e => ⟨(e / m0) % (b - 1), Nat.mod_lt _ hN⟩) with hF1def
  set F2 : Finset (Fin (b - 1)) :=
    ((Finset.range b).filter (fun e => m0 ∣ necU b m0 * necK0 b m0 * b + e)).image
      (fun e => ⟨(((necU b m0 * necK0 b m0 * b + e) / m0) +
        ((b - 1) - ((necU b m0 * b ^ 2) / necB b m0) % (b - 1))) % (b - 1),
        Nat.mod_lt _ hN⟩) with hF2def
  have hcardF1 : F1.card ≤ (b - 1) / m0 + 1 := by
    rw [hF1def]
    refine le_trans Finset.card_image_le ?_
    have hcard1 : ((Finset.range b).filter (fun e => m0 ∣ e)).card ≤
        (Finset.range ((b - 1) / m0 + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun e => e / m0)
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter] at he
        have he2 : e < b := Finset.mem_range.1 he.1
        have hle : e / m0 ≤ (b - 1) / m0 := Nat.div_le_div_right (by omega)
        rw [Finset.mem_coe, Finset.mem_range]
        have hlt : e / m0 < (b - 1) / m0 + 1 := by omega
        exact hlt
      · intro e1 he1 e2 he2 hEq
        rw [Finset.mem_coe, Finset.mem_filter] at he1 he2
        have hd1 : m0 ∣ e1 := he1.2
        have hd2 : m0 ∣ e2 := he2.2
        have h1 : m0 * (e1 / m0) = e1 := Nat.mul_div_cancel' hd1
        have h2 : m0 * (e2 / m0) = e2 := Nat.mul_div_cancel' hd2
        have heq : e1 / m0 = e2 / m0 := hEq
        have hm0pos : 0 < m0 := hm0
        have hgoal : e1 = e2 := by
          calc e1 = m0 * (e1 / m0) := (Nat.mul_div_cancel' hd1).symm
            _ = m0 * (e2 / m0) := by rw [heq]
            _ = e2 := Nat.mul_div_cancel' hd2
        exact hgoal
    calc ((Finset.range b).filter (fun e => m0 ∣ e)).card
        ≤ (Finset.range ((b - 1) / m0 + 1)).card := hcard1
      _ = (b - 1) / m0 + 1 := Finset.card_range _
  have he0lt : e0v < m0 := Nat.mod_lt _ hm0
  have he0cong : ∀ e : ℕ, m0 ∣ necU b m0 * necK0 b m0 * b + e → e0v ≤ e ∧ m0 ∣ e - e0v := by
    intro e he
    have hmod0 : (necU b m0 * necK0 b m0 * b + e) % m0 = 0 := Nat.mod_eq_zero_of_dvd he
    have hem : e % m0 = e0v := by
      have hmod0' : (necU b m0 * necK0 b m0 * b + e) % m0 = 0 := hmod0
      rw [he0def]
      have hlt1 : (necU b m0 * necK0 b m0 * b) % m0 < m0 :=
        Nat.mod_lt _ hm0
      have hlt2 : e % m0 < m0 := Nat.mod_lt _ hm0
      rw [Nat.add_mod] at hmod0'
      have h3 : (necU b m0 * necK0 b m0 * b) % m0 + e % m0 = 0 ∨
          (necU b m0 * necK0 b m0 * b) % m0 + e % m0 = m0 := by
        have h4 : ((necU b m0 * necK0 b m0 * b) % m0 + e % m0) % m0 = 0 := hmod0'
        have hlt4 : (necU b m0 * necK0 b m0 * b) % m0 + e % m0 < 2 * m0 := by omega
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h4
        have hk' : (necU b m0 * necK0 b m0 * b) % m0 + e % m0 = m0 * k := by rw [← hk]
        have hk2 : k ≤ 1 := by nlinarith
        interval_cases k
        · left; omega
        · right; omega
      rcases h3 with h3 | h3
      · have h5 : e % m0 = 0 := by omega
        have h6 : (necU b m0 * necK0 b m0 * b) % m0 = 0 := by omega
        have h7 : (m0 - (necU b m0 * necK0 b m0 * b) % m0) % m0 = 0 := by
          rw [h6]
          simp
        omega
      · have h5 : e % m0 = m0 - (necU b m0 * necK0 b m0 * b) % m0 := by omega
        have h7 : (m0 - (necU b m0 * necK0 b m0 * b) % m0) % m0 =
            m0 - (necU b m0 * necK0 b m0 * b) % m0 := by
          apply Nat.mod_eq_of_lt
          have h8 : (necU b m0 * necK0 b m0 * b) % m0 < m0 := hlt1
          omega
        omega
    constructor
    · rw [← hem]
      exact Nat.mod_le e m0
    · refine ⟨e / m0, ?_⟩
      have h := Nat.div_add_mod e m0
      omega
  have hcardF2 : F2.card ≤ (b - 1) / m0 + 1 := by
    rw [hF2def]
    refine le_trans Finset.card_image_le ?_
    have hcard2 : ((Finset.range b).filter
        (fun e => m0 ∣ necU b m0 * necK0 b m0 * b + e)).card ≤
        (Finset.range ((b - 1) / m0 + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun e => (e - e0v) / m0)
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter] at he
        have he2 : e < b := Finset.mem_range.1 he.1
        have hle : e - e0v ≤ b - 1 := by omega
        have hle2 : (e - e0v) / m0 ≤ (b - 1) / m0 := Nat.div_le_div_right hle
        rw [Finset.mem_coe, Finset.mem_range]
        have hlt : (e - e0v) / m0 < (b - 1) / m0 + 1 := by omega
        exact hlt
      · intro e1 he1 e2 he2 hEq
        rw [Finset.mem_coe, Finset.mem_filter] at he1 he2
        have hd1 : m0 ∣ necU b m0 * necK0 b m0 * b + e1 := he1.2
        have hd2 : m0 ∣ necU b m0 * necK0 b m0 * b + e2 := he2.2
        obtain ⟨hle1, hdvd1⟩ := he0cong e1 hd1
        obtain ⟨hle2, hdvd2⟩ := he0cong e2 hd2
        have h1 : m0 * ((e1 - e0v) / m0) = e1 - e0v := Nat.mul_div_cancel' hdvd1
        have h2 : m0 * ((e2 - e0v) / m0) = e2 - e0v := Nat.mul_div_cancel' hdvd2
        have heq : (e1 - e0v) / m0 = (e2 - e0v) / m0 := hEq
        have hgoal : e1 = e2 := by
          have e3 : e1 - e0v = e2 - e0v := by
            calc e1 - e0v = m0 * ((e1 - e0v) / m0) := h1.symm
              _ = m0 * ((e2 - e0v) / m0) := by rw [heq]
              _ = e2 - e0v := h2
          omega
        exact hgoal
    calc ((Finset.range b).filter
          (fun e => m0 ∣ necU b m0 * necK0 b m0 * b + e)).card
        ≤ (Finset.range ((b - 1) / m0 + 1)).card := hcard2
      _ = (b - 1) / m0 + 1 := Finset.card_range _
  have hunionlt : (F1 ∪ F2).card < b - 1 := by
    have hle := Finset.card_union_le F1 F2
    have hdivle : (b - 1) / m0 ≤ (b - 1) / 4 := by
      apply Nat.div_le_div_left hm04 (by omega)
    omega
  obtain ⟨a, ha⟩ : ∃ a : Fin (b - 1), a ∉ F1 ∪ F2 := by
    by_contra hcon
    push_neg at hcon
    have hsub : Finset.univ ⊆ F1 ∪ F2 := fun x _ => hcon x
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  rw [Finset.mem_union] at ha
  push_neg at ha
  obtain ⟨ha1, ha2⟩ := ha
  have ha0 : a.val ≠ 0 := by
    intro haval
    apply ha1
    rw [hF1def, Finset.mem_image]
    refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), dvd_zero m0⟩, ?_⟩
    apply Fin.ext
    simp [haval]
  -- t1, t2
  set t1 : Fin (b - 1) := ⟨((b - 1) - a.val) % (b - 1), Nat.mod_lt _ hN⟩ with ht1def
  have ht1val : t1.val = ((b - 1) - a.val) % (b - 1) := rfl
  have ht1ne : t1.val ≠ 0 := by
    rw [ht1val]
    have h1 : a.val < b - 1 := a.isLt
    have h2 : (b - 1 - a.val) % (b - 1) = b - 1 - a.val := by
      apply Nat.mod_eq_of_lt
      by_cases ha0' : a.val = 0
      · omega
      · omega
    rw [h2]
    omega
  set w2v := (necU b m0 * b ^ 2) / necB b m0 with hw2def
  set t2 : Fin (b - 1) :=
    ⟨(t1.val + ((b - 1) - w2v % (b - 1))) % (b - 1), Nat.mod_lt _ hN⟩ with ht2def
  have ht2val : t2.val = (t1.val + ((b - 1) - w2v % (b - 1))) % (b - 1) := rfl
  -- 坐标
  set z1 : Coord (Fin (b - 1)) m0 := (⟨0, hm0⟩, t1) with hz1def
  set z2 : Coord (Fin (b - 1)) m0 := (⟨necU b m0 * necK0 b m0, hc2lt⟩, t2) with hz2def
  have hlang : CoordLang b m0 δ F 0 hm0 z1 = CoordLang b m0 δ F 0 hm0 z2 := by
    ext v
    rw [mem_coordLang_iff b m0 δ F 0 hb hδ0 hm0 v z1,
      mem_coordLang_iff b m0 δ F 0 hb hδ0 hm0 v z2]
    set ℓ := v.length with hℓdef
    set e := val b v with hedef
    have he : e < b ^ ℓ := val_lt_base_pow_length hb v
    have hrun1 : ∀ q : ℕ, (run b δ q t1).val = (t1.val + q) % (b - 1) :=
      fun q => run_digitSum_val hb3 (q + 1) q (by omega) t1
    have hrun2 : ∀ q : ℕ, (run b δ q t2).val = (t2.val + q) % (b - 1) :=
      fun q => run_digitSum_val hb3 (q + 1) q (by omega) t2
    have hacc1 : ((run b δ ((z1.1.val * b ^ ℓ + e) / m0) z1.2 ∈ F) ↔
        (t1.val + e / m0) % (b - 1) = 0) := by
      have h1 : (z1.1.val * b ^ ℓ + e) = e := by simp [hz1def]
      rw [hFdef, Set.mem_singleton_iff, h1]
      constructor
      · intro h
        have hv := congrArg Fin.val h
        have h2 : (run b δ (e / m0) t1).val = 0 := hv
        rw [hrun1] at h2
        exact h2
      · intro h
        apply Fin.ext
        have h2 : (run b δ (e / m0) t1).val = 0 := by rw [hrun1]; exact h
        exact h2
    have hacc2 : ((run b δ ((z2.1.val * b ^ ℓ + e) / m0) z2.2 ∈ F) ↔
        (t2.val + (necU b m0 * necK0 b m0 * b ^ ℓ + e) / m0) % (b - 1) = 0) := by
      rw [hFdef, Set.mem_singleton_iff]
      constructor
      · intro h
        have hv := congrArg Fin.val h
        have h2 : (run b δ ((necU b m0 * necK0 b m0 * b ^ ℓ + e) / m0) t2).val = 0 := hv
        rw [hrun2] at h2
        exact h2
      · intro h
        apply Fin.ext
        have h2 : (run b δ ((necU b m0 * necK0 b m0 * b ^ ℓ + e) / m0) t2).val = 0 := by
          rw [hrun2]; exact h
        exact h2
    rw [show (z1.1.val * b ^ ℓ + e) = e by simp [hz1def],
      show (z2.1.val * b ^ ℓ + e) = necU b m0 * necK0 b m0 * b ^ ℓ + e by simp [hz2def]]
    have hacc1' : run b δ (e / m0) t1 ∈ F ↔ (t1.val + e / m0) % (b - 1) = 0 := by
      have h := hacc1
      rw [show (z1.1.val * b ^ ℓ + e) = e by simp [hz1def]] at h
      exact h
    have hacc2' : run b δ ((necU b m0 * necK0 b m0 * b ^ ℓ + e) / m0) t2 ∈ F ↔
        (t2.val + (necU b m0 * necK0 b m0 * b ^ ℓ + e) / m0) % (b - 1) = 0 := by
      have h := hacc2
      rw [show (z2.1.val * b ^ ℓ + e) = necU b m0 * necK0 b m0 * b ^ ℓ + e by simp [hz2def]] at h
      exact h
    rw [hacc1', hacc2']
    by_cases hℓ0 : ℓ = 0
    · have he0 : e = 0 := by
        rw [hℓ0, pow_zero] at he
        omega
      rw [hℓ0, he0]
      simp only [pow_zero, Nat.div_zero, add_zero]
      constructor
      · intro h
        simp only [Nat.zero_div, Nat.add_zero] at h
        rw [Nat.mod_eq_of_lt t1.isLt] at h
        exact absurd h.2 ht1ne
      · intro h
        have h2 : (necU b m0 * necK0 b m0 * 1) % m0 = necU b m0 * necK0 b m0 := by
          rw [mul_one]
          exact Nat.mod_eq_of_lt hc2lt
        omega
    by_cases hℓ1 : ℓ = 1
    · rw [hℓ1, pow_one] at he ⊢
      constructor
      · intro h
        exfalso
        have hdvd : m0 ∣ e := Nat.dvd_of_mod_eq_zero h.1
        have heq : a.val = (e / m0) % (b - 1) := by
          have h2 := h.2
          rw [ht1val] at h2
          have h3 : a.val < b - 1 := a.isLt
          have h4 : (e / m0) % (b - 1) < b - 1 := Nat.mod_lt _ hN
          have h6 : 0 < a.val := Nat.pos_of_ne_zero ha0
          have h5 : ((b - 1) - a.val) % (b - 1) = (b - 1) - a.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [h5] at h2
          exact eq_mod_of_sub_add_mod_eq_zero h6 h3 h2
        apply ha1
        rw [hF1def, Finset.mem_image]
        exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_range.2 he, hdvd⟩, Fin.ext heq.symm⟩
      · intro h
        exfalso
        have hdvd : m0 ∣ necU b m0 * necK0 b m0 * b + e := Nat.dvd_of_mod_eq_zero h.1
        have heq : a.val =
            (((necU b m0 * necK0 b m0 * b + e) / m0) +
              ((b - 1) - w2v % (b - 1))) % (b - 1) := by
          have h2 := h.2
          rw [ht2val, ht1val] at h2
          have h3 : a.val < b - 1 := a.isLt
          have h4 : w2v % (b - 1) < b - 1 := Nat.mod_lt _ hN
          have h6 : 0 < a.val := Nat.pos_of_ne_zero ha0
          have h5 : ((b - 1) - a.val) % (b - 1) = (b - 1) - a.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [h5, Nat.mod_add_mod] at h2
          have hre : b - 1 - a.val + (b - 1 - w2v % (b - 1)) +
                (necU b m0 * necK0 b m0 * b + e) / m0 =
              b - 1 - a.val + ((necU b m0 * necK0 b m0 * b + e) / m0 +
                (b - 1 - w2v % (b - 1))) := by omega
          rw [hre] at h2
          exact eq_mod_of_sub_add_mod_eq_zero h6 h3 h2
        apply ha2
        rw [hF2def, Finset.mem_image]
        refine ⟨e, Finset.mem_filter.2 ⟨Finset.mem_range.2 he, ?_⟩, Fin.ext heq.symm⟩
        have hceq : necU b m0 * necK0 b m0 * b = necU b m0 * necK0 b m0 * b := rfl
        exact hdvd
    · have hℓ2 : 2 ≤ ℓ := by omega
      obtain ⟨hm0dvd, -, hwmod⟩ := hineq ℓ hℓ2
      set wℓ := (necU b m0 * b ^ ℓ) / necB b m0 with hwℓdef
      have hD2eq : necU b m0 * necK0 b m0 * b ^ ℓ + e =
          m0 * (e / m0 + wℓ) + e % m0 := by
        have hc2eq : necU b m0 * necK0 b m0 * b ^ ℓ = m0 * wℓ := by
          have hBdv : necB b m0 ∣ necU b m0 * b ^ ℓ := by
            have hgcdv : Nat.gcd (necB b m0) (b ^ 2) ∣ b ^ ℓ := by
              have hh1 : b ^ ℓ = b ^ 2 * b ^ (ℓ - 2) := by
                rw [← pow_add]; congr 1; omega
              rw [hh1]
              exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
            have hu_eq : necU b m0 * Nat.gcd (necB b m0) (b ^ 2) = necB b m0 := by
              unfold necU
              exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
            rw [← hu_eq]
            exact Nat.mul_dvd_mul_left _ hgcdv
          have h1 : necU b m0 * b ^ ℓ = necB b m0 * wℓ := by
            rw [hwℓdef]
            exact (Nat.mul_div_cancel' hBdv).symm
          calc necU b m0 * necK0 b m0 * b ^ ℓ = necK0 b m0 * (necU b m0 * b ^ ℓ) := by ring
            _ = necK0 b m0 * (necB b m0 * wℓ) := by rw [h1]
            _ = (necK0 b m0 * necB b m0) * wℓ := by ring
            _ = m0 * wℓ := by rw [← hm0eq]
        have hde : e = m0 * (e / m0) + e % m0 := (Nat.div_add_mod e m0).symm
        calc necU b m0 * necK0 b m0 * b ^ ℓ + e
            = m0 * wℓ + e := by rw [hc2eq]
          _ = m0 * wℓ + (m0 * (e / m0) + e % m0) := by rw [← hde]
          _ = m0 * (e / m0 + wℓ) + e % m0 := by ring
      have hmodeq2 : (necU b m0 * necK0 b m0 * b ^ ℓ + e) % m0 = e % m0 := by
        rw [hD2eq, Nat.mul_add_mod, Nat.mod_mod]
      have hdiveq : (necU b m0 * necK0 b m0 * b ^ ℓ + e) / m0 = e / m0 + wℓ := by
        rw [hD2eq, Nat.mul_add_div hm0, Nat.div_eq_of_lt (Nat.mod_lt e hm0), add_zero]
      have ht2mod : (t2.val + wℓ) % (b - 1) = t1.val := by
        have hwm : wℓ % (b - 1) = w2v % (b - 1) := hwmod
        have h5 : w2v % (b - 1) < b - 1 := Nat.mod_lt _ hN
        rw [ht2val, Nat.mod_add_mod, ← Nat.add_mod_mod, hwm,
          show t1.val + (b - 1 - w2v % (b - 1)) + w2v % (b - 1) = t1.val + (b - 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt t1.isLt]
      have hsumeq : (t2.val + (necU b m0 * necK0 b m0 * b ^ ℓ + e) / m0) % (b - 1) =
          (t1.val + e / m0) % (b - 1) := by
        rw [hdiveq, show t2.val + (e / m0 + wℓ) = (t2.val + wℓ) + e / m0 by omega,
          ← Nat.mod_add_mod, ht2mod]
      rw [hmodeq2, hsumeq]
  -- 前缀见证
  obtain ⟨N1, hN1⟩ := sigma_surjective b m0 δ c0 hm0 hreach z1
  obtain ⟨N2, hN2⟩ := sigma_surjective b m0 δ c0 hm0 hreach z2
  have hqTeq : qT b δ c0 F m0 0 N1 = qT b δ c0 F m0 0 N2 := by
    rw [qT_eq_coordLang b m0 δ c0 F 0 hb hδ0 hm0 N1,
      qT_eq_coordLang b m0 δ c0 F 0 hb hδ0 hm0 N2, hN1, hN2, hlang]
  have hkeyne : genLayerKey b m0 0 hb0 hK1pos δ c0 F N1 ≠
      genLayerKey b m0 0 hb0 hK1pos δ c0 F N2 := by
    intro hkey
    have h1 : N1 % m0 = 0 := by
      have := congrArg (fun z : Coord (Fin (b - 1)) m0 => z.1.val) hN1
      rw [hz1def] at this
      exact this
    have h2 : N2 % m0 = necU b m0 * necK0 b m0 := by
      have := congrArg (fun z : Coord (Fin (b - 1)) m0 => z.1.val) hN2
      rw [hz2def] at this
      exact this
    have hfst := congrArg (fun x => x.1.val) hkey
    simp only [genLayerKey] at hfst
    rw [h1, h2, Nat.mod_eq_of_lt hc2ltK1] at hfst
    simp at hfst
    omega
  -- 计数
  have hsc : sc (LP b δ c0 F m0 0) =
      Nat.card (Set.range (CoordLang b m0 δ F 0 hm0)) := by
    rw [sc_eq_card_qT b δ c0 F m0 0 hb hm0 (by omega)]
    congr 1
    have hfun : qT b δ c0 F m0 0 = (CoordLang b m0 δ F 0 hm0) ∘ (sigma b m0 δ c0 hm0) :=
      funext fun N => qT_eq_coordLang b m0 δ c0 F 0 hb hδ0 hm0 N
    rw [hfun, (sigma_surjective b m0 δ c0 hm0 hreach).range_comp]
  have hrange : Set.range (genLayerKey b m0 0 hb0 hK1pos δ c0 F) =
      Set.range (necCoordKey b m0 hb0 hK1pos δ F) := by
    have hfun : genLayerKey b m0 0 hb0 hK1pos δ c0 F =
        (necCoordKey b m0 hb0 hK1pos δ F) ∘ (sigma b m0 δ c0 hm0) := by
      funext N
      rfl
    rw [hfun, (sigma_surjective b m0 δ c0 hm0 hreach).range_comp]
  have hGW : genGW b m0 hb0 δ F 0 =
      Nat.card (Set.range (necCoordKey b m0 hb0 hK1pos δ F)) := by
    have hcard := gen_card_range_layerKey_eq_sum b m0 0 hb0 hK1pos hm0 hcum1 δ c0 F hreach
    have hGWdef : genGW b m0 hb0 δ F 0 =
        ∑ β ∈ Finset.range (K1 m0 b), genNBeta b m0 β hb0 δ F 0 := rfl
    rw [hGWdef, ← hcard, hrange]
  rw [hsc]
  have hgoal : genGW b m0 (by omega) (digitSumDelta b) {⟨0, by omega⟩} 0 =
      Nat.card (Set.range (necCoordKey b m0 hb0 hK1pos δ F)) := hGW
  rw [hgoal]
  apply card_range_lt_of_ker_lt
  · -- ker 包含：同标签键 ⇒ 同左商
    intro z z' hg
    obtain ⟨c, t⟩ := z
    obtain ⟨c', t'⟩ := z'
    have hβeq : c.val % K1 m0 b = c'.val % K1 m0 b := congrArg (fun x => x.1.val) hg
    have hlabel : genLayerLabel b m0 (c.val % K1 m0 b) 0 (genWindow b m0 (c.val % K1 m0 b) hb0)
          δ F (c.val / K1 m0 b) t =
        genLayerLabel b m0 (c.val % K1 m0 b) 0 (genWindow b m0 (c.val % K1 m0 b) hb0)
          δ F (c'.val / K1 m0 b) t' :=
      sigma_label_eq (T := fun β : Fin (K1 m0 b) =>
          (Fin ((genWindow b m0 β.val hb0).U - (genWindow b m0 β.val hb0).L) → Fin (b - 1)) × Bool)
        (fun (β : Fin (K1 m0 b)) (α : ℕ) (s : Fin (b - 1)) =>
          genLayerLabel b m0 β.val 0 (genWindow b m0 β.val hb0) δ F α s)
        (i := ⟨c.val % K1 m0 b, Nat.mod_lt _ hK1pos⟩)
        (i' := ⟨c'.val % K1 m0 b, Nat.mod_lt _ hK1pos⟩)
        (Fin.ext hβeq) _ _ _ _ hg
    have hpsi : genPsi b m0 (c.val % K1 m0 b) (genWindow b m0 (c.val % K1 m0 b) hb0)
          (c.val / K1 m0 b) δ t =
        genPsi b m0 (c.val % K1 m0 b) (genWindow b m0 (c.val % K1 m0 b) hb0)
          (c'.val / K1 m0 b) δ t' :=
      congrArg Prod.fst hlabel
    have hbit : genAcceptBit m0 b 0 (c.val % K1 m0 b) (c.val / K1 m0 b) F t =
        genAcceptBit m0 b 0 (c.val % K1 m0 b) (c'.val / K1 m0 b) F t' :=
      congrArg Prod.snd hlabel
    have hcαβ : c.val / K1 m0 b * K1 m0 b + c.val % K1 m0 b = c.val :=
      Nat.div_add_mod' c.val (K1 m0 b)
    have hcαβ' : c'.val / K1 m0 b * K1 m0 b + c.val % K1 m0 b = c'.val := by
      rw [hβeq]; exact Nat.div_add_mod' c'.val (K1 m0 b)
    have hc1 : c.val / K1 m0 b * K1 m0 b + c.val % K1 m0 b < m0 := by
      rw [hcαβ]; exact c.isLt
    have hc2 : c'.val / K1 m0 b * K1 m0 b + c.val % K1 m0 b < m0 := by
      rw [hcαβ']; exact c'.isLt
    have key := (gen_coordLang_eq_iff_label b m0 0 hb hm0 hb_eqQ hcum1 hm0 δ F hδ0
      hmin.beh_injective (genWindow b m0 (c.val % K1 m0 b) hb0) (genWindow_complete hb0 hm0)
      hc1 hc2 t t').2 ⟨hpsi, hbit⟩
    have e1 : ((⟨c.val / K1 m0 b * K1 m0 b + c.val % K1 m0 b, hc1⟩ : Fin m0), t) = (c, t) :=
      Prod.ext (Fin.ext hcαβ) rfl
    have e2 : ((⟨c'.val / K1 m0 b * K1 m0 b + c.val % K1 m0 b, hc2⟩ : Fin m0), t') = (c', t') :=
      Prod.ext (Fin.ext hcαβ') rfl
    rw [e1, e2] at key
    exact key
  · refine ⟨z1, z2, hlang, ?_⟩
    intro hg
    have h1 : N1 % m0 = 0 := by
      have := congrArg (fun z : Coord (Fin (b - 1)) m0 => z.1.val) hN1
      rw [hz1def] at this
      exact this
    have h2 : N2 % m0 = necU b m0 * necK0 b m0 := by
      have := congrArg (fun z : Coord (Fin (b - 1)) m0 => z.1.val) hN2
      rw [hz2def] at this
      exact this
    have hkey : genLayerKey b m0 0 hb0 hK1pos δ c0 F N1 =
        genLayerKey b m0 0 hb0 hK1pos δ c0 F N2 := by
      have e1 : genLayerKey b m0 0 hb0 hK1pos δ c0 F N1 =
          necCoordKey b m0 hb0 hK1pos δ F z1 := by rw [← hN1]; rfl
      have e2 : genLayerKey b m0 0 hb0 hK1pos δ c0 F N2 =
          necCoordKey b m0 hb0 hK1pos δ F z2 := by rw [← hN2]; rfl
      rw [e1, e2, hg]
    exact hkeyne hkey

/-- 一致性：冻结稿 `sc_gen_necessity` 陈述与本模块同名定理类型全等。 -/
example (b m0 : ℕ)
    (hb : 2 ≤ b) (hm0 : 0 < m0) (hbn0 : ¬ b ∣ m0)
    (hnotgen : ¬ Nat.Coprime (m0 / Nat.gcd m0 b) b) :
    sc (LP b (digitSumDelta b) ⟨0, by omega⟩ {⟨0, by omega⟩} m0 0) <
      genGW b m0 (by omega) (digitSumDelta b) {⟨0, by omega⟩} 0 :=
  sc_gen_necessity b m0 hb hm0 hbn0 hnotgen

#print axioms sc_gen_necessity

end PPSpec
