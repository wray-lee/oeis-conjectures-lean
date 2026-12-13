import Proofs.RS_Coord
import Mathlib.Data.Set.Card

/-!
# r36 RS：奇模数分类（paper Theorem 4）

键定义见 `effCnt`/`accBit`/`oddKey`。本模块证明分类引理（充分性、必要性、
可达性、最终计数）：
- 充分性：键为右同余（接受位 + 一步后继同键），对后缀归纳；
- 必要性：不同层用单位 2 的 hitting 后缀区分，层内用 Lemma 3 的对齐块
  后缀（`occ11_block`）调出接受/拒绝，h 层用数字 1 的后继分离；
- 可达性：N=β+kq，q 由 `RS.exists_q_state` 给出。
-/

namespace RS

open EJC28P12

/-- 有效计数：`eff = cnt + kmp*δ_β (mod M)`，U 时 cnt=kmp=0，δ_β=[β>h]。 -/
def effCnt (M k β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  let h := (k - 1) / 2
  let δ : ℕ := if h < β then 1 else 0
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  let kmp : ℕ := if xs.1 = 0 then 0 else xs.2.1
  (cnt + kmp * δ) % M

/-- 接受位：`[β=r ∧ cnt=R]`（U 的 cnt=0）。 -/
def accBit (R r β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  if β = r ∧ cnt = R then 1 else 0

/-- 层键：h 层 `(β,cnt,kmp,0)`；r>h 层 `(β,eff,accbit,0)`；其余 `(β,eff,0,0)`。 -/
def oddKey (M R k r β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let h := (k - 1) / 2
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  let kmp : ℕ := if xs.1 = 0 then 0 else xs.2.1
  if β = h then (β, cnt, kmp, 0)
  else if β = r ∧ h < r then (β, effCnt M k β xs, accBit R r β xs, 0)
  else (β, effCnt M k β xs, 0, 0)

/-- β≠h 时 u 的首位（bit ℓ-1）等于 δ_β（paper Lemma 3 hitting interval 的
首位恒定式；ℓ≥1、β<k、e<2^ℓ）。 -/
lemma bit_u_eq_delta {k β ell e : ℕ} (hk : k % 2 = 1) (hβ : β < k) (hell : 0 < ell)
    (he : e < 2 ^ ell) (hne : β ≠ (k - 1) / 2) :
    Nat.testBit ((β * 2 ^ ell + e) / k) (ell - 1) = (if (k - 1) / 2 < β then true else false) := by
  have hkpos : 0 < k := by omega
  have hodd : 2 * ((k - 1) / 2) + 1 = k := by
    have h1 := Nat.div_add_mod (k - 1) 2
    have h2 : (k - 1) % 2 = 0 := by omega
    omega
  have hpow : 2 ^ ell = 2 * 2 ^ (ell - 1) := by
    conv_lhs => rw [show ell = (ell - 1) + 1 from by omega]
    rw [pow_succ]
    ring
  set u := (β * 2 ^ ell + e) / k with hu
  have hult : u < 2 ^ ell := by
    rw [hu, Nat.div_lt_iff_lt_mul hkpos]
    have h2 : (β + 1) * 2 ^ ell ≤ k * 2 ^ ell := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hbit : Nat.testBit u (ell - 1) = (u / 2 ^ (ell - 1) == 1) := by
    have h1 : u / 2 ^ (ell - 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity : (0:ℕ) < 2 ^ (ell - 1))]
      have h2 : u < 2 ^ ell := hult
      rw [hpow] at h2
      omega
    have htest : Nat.testBit u (ell - 1) = ((u / 2 ^ (ell - 1)) % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [htest]
    have hlt2 : u / 2 ^ (ell - 1) < 2 := h1
    interval_cases h01 : u / 2 ^ (ell - 1)
    · simp
    · simp
  rw [hbit]
  by_cases hgt : (k - 1) / 2 < β
  · rw [if_pos hgt]
    have hge : 2 ^ (ell - 1) ≤ u := by
      rw [hu, Nat.le_div_iff_mul_le hkpos]
      have h1 : ((k - 1) / 2 + 1) * 2 ^ ell ≤ β * 2 ^ ell :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : ((k - 1) / 2 + 1) * 2 ^ ell = k * 2 ^ (ell - 1) + 2 ^ (ell - 1) := by
        rw [hpow]
        have h3 : 2 * ((k - 1) / 2 + 1) = k + 1 := by omega
        nlinarith
      have hswap : k * 2 ^ (ell - 1) = 2 ^ (ell - 1) * k := by ring
      omega
    have hlt2 : u < 2 * 2 ^ (ell - 1) := by rw [← hpow]; exact hult
    have hdiv1 : u / 2 ^ (ell - 1) = 1 := Nat.div_eq_of_lt_le (by simpa using hge) hlt2
    simp [hdiv1]
  · rw [if_neg hgt]
    have hlt : u < 2 ^ (ell - 1) := by
      rw [hu, Nat.div_lt_iff_lt_mul hkpos]
      have h1 : β + 1 ≤ (k - 1) / 2 := by omega
      have h2 : (β + 1) * 2 ^ ell ≤ ((k - 1) / 2) * 2 ^ ell :=
        Nat.mul_le_mul_right _ h1
      have h3 : ((k - 1) / 2) * 2 ^ ell = (k - 1) * 2 ^ (ell - 1) := by
        rw [hpow]
        have h4 : 2 * ((k - 1) / 2) = k - 1 := by omega
        nlinarith
      have h4 : β * 2 ^ ell + e < (β + 1) * 2 ^ ell := by
        have h5 : (β + 1) * 2 ^ ell = β * 2 ^ ell + 2 ^ ell := by ring
        omega
      have hswap : k * 2 ^ (ell - 1) = 2 ^ (ell - 1) * k := by ring
      have hpos2 : (0:ℕ) < 2 ^ (ell - 1) := by positivity
      have hlt3 : (k - 1) * 2 ^ (ell - 1) < k * 2 ^ (ell - 1) := by
        apply Nat.mul_lt_mul_of_pos_right _ hpos2
        omega
      omega
    have hdiv0 : u / 2 ^ (ell - 1) = 0 := Nat.div_eq_of_lt hlt
    simp [hdiv0]

/-- 充分性：同键 ⟹ 同商。用 `accept_of_coord` + 块公式：β≠h 时
首位由层定（`bit_u_eq_delta`），接受式只依赖 eff（及 β=r>h 时的 accbit）；
β=h 时键含 (cnt,kmp) 全量。 -/
theorem oddKey_suff (M R k r : ℕ) (hM : 2 ≤ M) (hR : R < M) (hk : k % 2 = 1)
    (hr : r < k) (N N' : ℕ)
    (h : oddKey M R k r (N % k) (xsOf M (N / k)) = oddKey M R k r (N' % k) (xsOf M (N' / k))) :
    qRS M R k r N = qRS M R k r N' := by
  have hkpos : 0 < k := by omega
  have key : ∀ (A B : ℕ), oddKey M R k r (A % k) (xsOf M (A / k)) =
      oddKey M R k r (B % k) (xsOf M (B / k)) → ∀ w, w ∈ qRS M R k r A → w ∈ qRS M R k r B := by
    intro A B h w hw
    have hβ : (A % k) = (B % k) := by
      have e := congrArg Prod.fst h
      simp only [oddKey] at e
      split_ifs at e <;> exact e
    rw [accept_of_coord M R k r A hkpos w] at hw
    rw [hβ] at hw
    rw [accept_of_coord M R k r B hkpos w]
    obtain ⟨h1, h2⟩ := hw
    refine ⟨h1, ?_⟩
    have hacc := h2
    by_cases hh : (A % k) = (k - 1) / 2
    · have hkey : (xsOf M (A / k)).2.2 = (xsOf M (B / k)).2.2 ∧
          (xsOf M (A / k)).2.1 = (xsOf M (B / k)).2.1 := by
        have e1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
        have e2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
        have hh' : (B % k) = (k - 1) / 2 := by rw [← hβ]; exact hh
        simp only [oddKey, hh, hh', ↓reduceIte] at e1 e2
        -- U 时 xsOf=(0,0,0)：started=0 ⟹ q=0
        have hU : ∀ q : ℕ, (xsOf M q).1 = 0 → xsOf M q = (0, 0, 0) := by
          intro q hq
          by_cases hq0 : q = 0
          · rw [hq0]; exact xsOf_zero M
          · simp [xsOf, hq0] at hq
        refine ⟨?_, ?_⟩
        · by_cases hN0 : (xsOf M (A / k)).1 = 0
          · by_cases hN'0 : (xsOf M (B / k)).1 = 0
            · rw [hU _ hN0, hU _ hN'0]
            · have h1 : (xsOf M (A / k)) = (0, 0, 0) := hU _ hN0
              simp only [hN0, ↓reduceIte] at e1
              simp only [hN'0, ↓reduceIte] at e1
              -- e1 : 0 = (xsOf').2.2；目标 (xsOf).2.2 = (xsOf').2.2 且左=0
              rw [h1]
              exact e1
          · by_cases hN'0 : (xsOf M (B / k)).1 = 0
            · have h2 : (xsOf M (B / k)) = (0, 0, 0) := hU _ hN'0
              simp only [hN'0, ↓reduceIte] at e1
              simp only [hN0, ↓reduceIte] at e1
              rw [h2]
              exact e1
            · simp only [hN0, hN'0, ↓reduceIte] at e1
              exact e1
        · by_cases hN0 : (xsOf M (A / k)).1 = 0
          · by_cases hN'0 : (xsOf M (B / k)).1 = 0
            · rw [hU _ hN0, hU _ hN'0]
            · have h1 : (xsOf M (A / k)) = (0, 0, 0) := hU _ hN0
              simp only [hN0, ↓reduceIte] at e2
              simp only [hN'0, ↓reduceIte] at e2
              rw [h1]
              exact e2
          · by_cases hN'0 : (xsOf M (B / k)).1 = 0
            · have h2 : (xsOf M (B / k)) = (0, 0, 0) := hU _ hN'0
              simp only [hN'0, ↓reduceIte] at e2
              simp only [hN0, ↓reduceIte] at e2
              rw [h2]
              exact e2
            · simp only [hN0, hN'0, ↓reduceIte] at e2
              exact e2
      rw [hkey.1, hkey.2] at hacc
      exact hacc
    · -- β ≠ h：证 (cnt + bnd) % M 两侧相等。
      -- eff 相等：oddKey 在 β≠h 两支的 .2.1 都是 effCnt。
      have heff : effCnt M k (A % k) (xsOf M (A / k)) =
          effCnt M k (B % k) (xsOf M (B / k)) := by
        have e := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
        by_cases hcond : (A % k) = r ∧ (k - 1) / 2 < r
        · have hcond' : (B % k) = r ∧ (k - 1) / 2 < r := by rw [← hβ]; exact hcond
          have hh' : ¬ ((B % k) = (k - 1) / 2) := by
            rw [← hβ]; exact hh
          have hrh : ¬ (r = (k - 1) / 2) := by omega
          simp only [oddKey, hh, hh', hcond, hcond', hrh, ↓reduceIte, if_true, and_self] at e
          convert e using 3
          · exact hcond.1
          · exact hcond'.1
        · have hcond' : ¬ ((B % k) = r ∧ (k - 1) / 2 < r) := by
            rw [← hβ]; exact hcond
          have hh' : ¬ ((B % k) = (k - 1) / 2) := by
            rw [← hβ]; exact hh
          simp only [oddKey, hh, hh', hcond, hcond', ↓reduceIte] at e
          rw [hβ] at e ⊢
          exact e
      -- accbit 相等（仅 r>h 层进键；其余层 accbit 由 eff+β 定，见下）
      have haccbit : accBit R r (A % k) (xsOf M (A / k)) =
          accBit R r (B % k) (xsOf M (B / k)) := by
        by_cases hcond : (A % k) = r ∧ (k - 1) / 2 < r
        · have e := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
          have hcond' : (B % k) = r ∧ (k - 1) / 2 < r := by rw [← hβ]; exact hcond
          have hh' : ¬ ((B % k) = (k - 1) / 2) := by
            rw [← hβ]; exact hh
          have hrh : ¬ (r = (k - 1) / 2) := by omega
          simp only [oddKey, hh, hh', hcond, hcond', hrh, ↓reduceIte, if_true, and_self] at e
          convert e using 3
          · exact hcond.1
          · exact hcond'.1
        · -- β≠r 或 r≤h：accbit 由 (β=r, cnt=R) 定；
          -- β=r≤h 时 δ=0，eff=cnt%M=cnt 相等给 cnt 相等；
          -- β≠r 时两侧 accbit 都是 0（β 同 + β'同）。
          by_cases hβr : (A % k) = r
          · have hδ : ¬ ((k - 1) / 2 < (A % k)) := by
              have h1 : ¬ ((k - 1) / 2 < r) := fun hlt => hcond ⟨hβr, hlt⟩
              rw [hβr]
              exact h1
            have hcnt : (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) =
                (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) := by
              have e := heff
              simp only [effCnt, hβ, hδ, ↓reduceIte] at e
              -- (cnt + kmp*0) % M = cnt % M；cnt < M 或 =0，故 cnt 相等
              have hM0 : 0 < M := by omega
              have hc1 : (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) < M ∨
                  (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) = 0 := by
                by_cases hz : (xsOf M (A / k)).1 = 0
                · simp [hz]
                · simp only [hz, ↓reduceIte]
                  have hqpos : 0 < A / k := by
                    by_contra hc
                    have h0 : A / k = 0 := Nat.eq_zero_of_not_pos hc
                    rw [h0, xsOf_zero] at hz
                    simp at hz
                  have hcntlt : (xsOf M (A / k)).2.2 = occ11 (A / k) % M := by
                    simp [xsOf, Nat.ne_of_gt hqpos]
                  left
                  rw [hcntlt]
                  exact Nat.mod_lt _ hM0
              have hc2 : (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) < M ∨
                  (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) = 0 := by
                by_cases hz : (xsOf M (B / k)).1 = 0
                · simp [hz]
                · simp only [hz, ↓reduceIte]
                  have hqpos : 0 < B / k := by
                    by_contra hc
                    have h0 : B / k = 0 := Nat.eq_zero_of_not_pos hc
                    rw [h0, xsOf_zero] at hz
                    simp at hz
                  have hcntlt : (xsOf M (B / k)).2.2 = occ11 (B / k) % M := by
                    simp [xsOf, Nat.ne_of_gt hqpos]
                  left
                  rw [hcntlt]
                  exact Nat.mod_lt _ hM0
              have hδ' : ¬ ((k - 1) / 2 < (B % k)) := by rw [← hβ]; exact hδ
              simp only [hδ', ↓reduceIte, Nat.mul_zero, Nat.add_zero] at e
              -- e : cnt % M = cnt' % M，两侧 < M（或 0<M）
              rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
              · simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e
                exact e
              · simp only [Nat.mod_eq_of_lt h1, h2, Nat.zero_mod] at e ⊢
                exact e
              · simp only [h1, Nat.mod_eq_of_lt h2, Nat.zero_mod] at e ⊢
                exact e
              · simp only [h1, h2, Nat.zero_mod] at e ⊢
            simp only [accBit, hβ, hβr, hcnt]
          · have hβ'r : (B % k) ≠ r := by rw [← hβ]; exact hβr
            simp [accBit, hβr, hβ'r]
      -- cnt%M + bnd 相等：分 ℓ=0 与 ℓ≥1
      by_cases hl : w.length = 0
      · -- ℓ=0：u=0、bnd=0；只需 (xs.cnt) %M 相等。
        -- 由 heff（δ=0 时）或 accbit+eff（δ=1 时）排除。
        have hval0 : val 2 w = 0 := by
          have hlt : val 2 w < 2 ^ w.length :=
            val_lt_base_pow_length (by norm_num) w
          rw [hl] at hlt
          simp at hlt
          omega
        have hbit0 : Nat.testBit (((B % k) * 2 ^ w.length + val 2 w) / k)
            (w.length - 1) = false := by
          rw [hl, hval0]
          simp
        rw [hbit0] at hacc ⊢
        simp only [hl, hval0, pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_div,
          Bool.false_eq_true, and_false, ↓reduceIte] at hacc ⊢
        -- 目标化为 (cnt + occ11 0 + 0) % M = R ↔ (cnt' + occ11 0 + 0) % M = R
        have hocc0 : occ11 ((B % k) / k) = 0 := by
          rw [Nat.div_eq_of_lt (Nat.mod_lt _ hkpos)]
          exact occ11_zero
        rw [hocc0] at hacc ⊢
        simp only [Nat.add_zero] at hacc ⊢
        -- cnt = (xsOf).2.2（含 U 时为 0）；eff 给出 (cnt + kmp*δ)%M 相等
        by_cases hgt : (k - 1) / 2 < (A % k)
        · -- δ=1：eff=(cnt+kmp)%M。若 β=r>h，accbit 给 cnt=R 等价；
          -- 否则 β≠r，cnt%M 不由 eff 定——但 ℓ=0 时接受式中 bnd=0、
          -- occ(u)=0，接受 iff cnt%M=R 且 β=r；β≠r 时两侧同为假（h1 已给
          -- β 侧 mod 相等，β≠r 故 mod 条件假），矛盾由 h1 排除。
          by_cases hβr : (A % k) = r
          · -- β=r>h：hcond 成立，accbit 相等 ⟹ cnt=R ⟺ cnt'=R
            have hcond : (A % k) = r ∧ (k - 1) / 2 < r := ⟨hβr, hβr ▸ hgt⟩
            have eacc := haccbit
            have hβ'r : (B % k) = r := hβ ▸ hβr
            simp only [accBit, hβr, hβ'r, ↓reduceIte] at eacc
            -- eacc : (if cnt=R then 1 else 0) = (if cnt'=R then 1 else 0)
            by_cases hc1 : (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) = R
            · have hc2 : (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) = R := by
                by_contra hc2
                simp [hc1, hc2] at eacc
              have hcc1 : (xsOf M (A / k)).2.2 % M = R := by
                by_cases hz : (xsOf M (A / k)).1 = 0
                · have hU1 : xsOf M (A / k) = (0, 0, 0) := by
                    by_cases hq0 : A / k = 0
                    · rw [hq0]; exact xsOf_zero M
                    · simp [xsOf, hq0] at hz
                  rw [hU1]
                  simp only [hz, ↓reduceIte] at hc1
                  show (0 : ℕ) % M = R
                  rw [Nat.zero_mod]
                  exact hc1
                · simp only [hz, ↓reduceIte] at hc1
                  rw [hc1]
                  exact Nat.mod_eq_of_lt hR
              have hcc2 : (xsOf M (B / k)).2.2 % M = R := by
                by_cases hz : (xsOf M (B / k)).1 = 0
                · have hU2 : xsOf M (B / k) = (0, 0, 0) := by
                    by_cases hq0 : B / k = 0
                    · rw [hq0]; exact xsOf_zero M
                    · simp [xsOf, hq0] at hz
                  rw [hU2]
                  simp only [hz, ↓reduceIte] at hc2
                  show (0 : ℕ) % M = R
                  rw [Nat.zero_mod]
                  exact hc2
                · simp only [hz, ↓reduceIte] at hc2
                  rw [hc2]
                  exact Nat.mod_eq_of_lt hR
              rw [hcc1] at hacc
              rw [hcc2]
            · have hc2 : (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) ≠ R := by
                intro hc2
                simp [hc1, hc2] at eacc
              exfalso
              apply hc1
              have hM0 : 0 < M := by omega
              have hccA : (xsOf M (A / k)).2.2 % M = R := hacc
              by_cases hz : (xsOf M (A / k)).1 = 0
              · have hU1 : xsOf M (A / k) = (0, 0, 0) := by
                  by_cases hq0 : A / k = 0
                  · rw [hq0]; exact xsOf_zero M
                  · simp [xsOf, hq0] at hz
                rw [hU1] at hccA ⊢
                simp only [hz, ↓reduceIte, Nat.zero_mod] at hccA ⊢
                exact hccA
              · have hq : A / k ≠ 0 := by
                  intro hzero
                  rw [hzero, xsOf_zero] at hz
                  simp at hz
                have hcntlt : (xsOf M (A / k)).2.2 = occ11 (A / k) % M := by
                  simp [xsOf, hq]
                have hlt : (xsOf M (A / k)).2.2 < M := by
                  rw [hcntlt]
                  exact Nat.mod_lt _ hM0
                have heq : (xsOf M (A / k)).2.2 = R := by
                  rw [Nat.mod_eq_of_lt hlt] at hccA
                  exact hccA
                simp only [hz, ↓reduceIte]
                exact heq
          · -- β≠r：mod 条件假，但 h1 已保证 mod 相等，此支接受式两边
            -- 都是 (假 ∧ …)，实际上 hacc 的模条件 h1 给出 (β2^0+0)%k=r?
            -- β≠r 时 h1 不可能（h1 : β%k=r）。由 h1 + hβr 矛盾。
            exfalso
            simp only [hl, hval0, pow_zero, Nat.mul_one, Nat.add_zero] at h1
            rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hkpos)] at h1
            exact hβr (hβ ▸ h1)
        · -- δ=0：eff=cnt%M 相等 ⟹ cnt%M 相等
          have eeff := heff
          have hgt' : ¬ ((k - 1) / 2 < (B % k)) := by rw [← hβ]; exact hgt
          simp only [effCnt, hβ, hgt, hgt', ↓reduceIte, Nat.mul_zero, Nat.add_zero] at eeff
          -- (cnt)%M = (cnt')%M，其中 cnt 为 (if started=0 then 0 else xs.2.2)
          by_cases hz1 : (xsOf M (A / k)).1 = 0
          · by_cases hz2 : (xsOf M (B / k)).1 = 0
            · have hU1 : xsOf M (A / k) = (0, 0, 0) := by
                by_cases hq0 : A / k = 0
                · rw [hq0]; exact xsOf_zero M
                · simp [xsOf, hq0] at hz1
              have hU2 : xsOf M (B / k) = (0, 0, 0) := by
                by_cases hq0 : B / k = 0
                · rw [hq0]; exact xsOf_zero M
                · simp [xsOf, hq0] at hz2
              rw [hU1] at hacc
              rw [hU2]
              exact hacc
            · simp only [hz1, ↓reduceIte] at eeff
              rw [if_neg hz2] at eeff
              have hcc2 : (xsOf M (B / k)).2.2 % M = 0 := eeff.symm
              have hcc1 : (xsOf M (A / k)).2.2 = 0 := by
                have hU : xsOf M (A / k) = (0, 0, 0) := by
                  by_cases hq0 : A / k = 0
                  · rw [hq0]; exact xsOf_zero M
                  · simp [xsOf, hq0] at hz1
                rw [hU]
              rw [hcc1] at hacc
              rw [hcc2]
              exact hacc
          · by_cases hz2 : (xsOf M (B / k)).1 = 0
            · simp only [hz2, ↓reduceIte] at eeff
              rw [if_neg hz1] at eeff
              have hcc1 : (xsOf M (A / k)).2.2 % M = 0 := eeff
              have hcc2 : (xsOf M (B / k)).2.2 = 0 := by
                have hU : xsOf M (B / k) = (0, 0, 0) := by
                  by_cases hq0 : B / k = 0
                  · rw [hq0]; exact xsOf_zero M
                  · simp [xsOf, hq0] at hz2
                rw [hU]
              rw [hcc1] at hacc
              rw [hcc2]
              exact hacc
            · simp only [hz1, hz2, ↓reduceIte] at eeff
              rw [eeff] at hacc
              exact hacc
      · -- ℓ≥1：testBit=δ，两侧 (cnt + [kmp∧δ] + occ(u)) %M；
        -- [kmp∧δ] 即 kmp*δ（kmp<2、δ∈{0,1}），和为 eff+occ(u)。
        have hbit0 := bit_u_eq_delta hk (Nat.mod_lt _ hkpos) (Nat.pos_of_ne_zero hl)
          (val_lt_base_pow_length (by norm_num) w) hh
        have hbit : Nat.testBit (((B % k) * 2 ^ w.length + val 2 w) / k) (w.length - 1) =
            (if (k - 1) / 2 < (B % k) then true else false) := by
          rw [← hβ]
          exact hbit0
        rw [hbit] at hacc ⊢
        by_cases hgt : (k - 1) / 2 < (A % k)
        · have hgt' : (k - 1) / 2 < (B % k) := hβ ▸ hgt
          have hδt : (if (k - 1) / 2 < (B % k) then true else false) = true := if_pos hgt'
          rw [hδt]
          -- bnd = if kmp=1 then 1 else 0 = kmp（kmp<2 或 U 时 kmp 项 xs.2.1=0）
          have hb1 : ∀ q : ℕ,
              (if (xsOf M q).2.1 = 1 ∧ (true : Bool) = true then 1 else 0) =
              (if (xsOf M q).1 = 0 then 0 else (xsOf M q).2.1) := by
            intro q
            by_cases hq0 : q = 0
            · rw [hq0, xsOf_zero]
              simp
            · have hq1 : (xsOf M q).1 = 1 := by simp [xsOf, hq0]
              have hlt : (xsOf M q).2.1 < 2 := by
                have h2 : (xsOf M q).2.1 = q % 2 := by simp [xsOf, hq0]
                rw [h2]
                exact Nat.mod_lt _ (by norm_num)
              simp only [hq1, ↓reduceIte]
              by_cases hk1 : (xsOf M q).2.1 = 1
              · simp [hk1]
              · have h0 : (xsOf M q).2.1 = 0 := by omega
                simp [h0]
          rw [hδt] at hacc
          rw [hb1 (A / k)] at hacc
          rw [hb1 (B / k)]
          -- (cnt + kmp + occ) %M = (cnt' + kmp' + occ) %M 由 eff(δ=1) 给出
          have eeff := heff
          simp only [effCnt, hβ, hgt, ↓reduceIte] at eeff
          -- cnt 项：accept 式用 xs.2.2 原样（U 时 xs.2.2=0 与 if-then-0 一致）
          have hcntU1 : (xsOf M (A / k)).2.2 =
              (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) := by
            by_cases hz : (xsOf M (A / k)).1 = 0
            · have hU : xsOf M (A / k) = (0, 0, 0) := by
                by_cases hq0 : A / k = 0
                · rw [hq0]; exact xsOf_zero M
                · simp [xsOf, hq0] at hz
              rw [hU]
              simp
            · simp [hz]
          have hcntU2 : (xsOf M (B / k)).2.2 =
              (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) := by
            by_cases hz : (xsOf M (B / k)).1 = 0
            · have hU : xsOf M (B / k) = (0, 0, 0) := by
                by_cases hq0 : B / k = 0
                · rw [hq0]; exact xsOf_zero M
                · simp [xsOf, hq0] at hz
              rw [hU]
              simp
            · simp [hz]
          rw [hcntU1] at hacc
          rw [hcntU2]
          -- hacc : (cnt + occ + kmp) %M = R → 目标同形，eff 给 (cnt+kmp)%M 相等
          have hsum : ((if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) +
              occ11 (((B % k) * 2 ^ w.length + val 2 w) / k) +
              (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.1)) % M =
              ((if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) +
              occ11 (((B % k) * 2 ^ w.length + val 2 w) / k) +
              (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.1)) % M := by
            have e2 := eeff
            -- eff: (cnt + kmp*1) % M = (cnt' + kmp'*1) % M
            -- (a + occ) %M = (b + occ) %M 由 a%M=b%M：Nat.ModEq
            have hmod : ((if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) +
                (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.1)) % M =
                ((if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) +
                (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.1)) % M := by
              simpa [hgt'] using e2
            -- (cnt + occ + kmp) = (cnt + kmp) + occ，再 add_mod
            have hswap1 : ((if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) +
                occ11 (((B % k) * 2 ^ w.length + val 2 w) / k) +
                (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.1)) =
                ((if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) +
                (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.1)) +
                occ11 (((B % k) * 2 ^ w.length + val 2 w) / k) := by ring
            have hswap2 : ((if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) +
                occ11 (((B % k) * 2 ^ w.length + val 2 w) / k) +
                (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.1)) =
                ((if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) +
                (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.1)) +
                occ11 (((B % k) * 2 ^ w.length + val 2 w) / k) := by ring
            rw [hswap1, hswap2, Nat.add_mod, hmod, ← Nat.add_mod]
          rw [hsum] at hacc
          exact hacc
        · have hgt' : ¬ ((k - 1) / 2 < (B % k)) := by rw [← hβ]; exact hgt
          have hδf : (if (k - 1) / 2 < (B % k) then true else false) = false := if_neg hgt'
          rw [hδf] at hacc ⊢
          simp only [Bool.false_eq_true, and_false, ↓reduceIte, Nat.add_zero] at hacc ⊢
          -- bnd=0，两侧；eff(δ=0) 给 cnt%M 相等
          have eeff := heff
          simp only [effCnt, hβ, hgt, hgt', ↓reduceIte, Nat.mul_zero, Nat.add_zero] at eeff
          have hcntU1 : (xsOf M (A / k)).2.2 =
              (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) := by
            by_cases hz : (xsOf M (A / k)).1 = 0
            · have hU : xsOf M (A / k) = (0, 0, 0) := by
                by_cases hq0 : A / k = 0
                · rw [hq0]; exact xsOf_zero M
                · simp [xsOf, hq0] at hz
              rw [hU]
              simp
            · simp [hz]
          have hcntU2 : (xsOf M (B / k)).2.2 =
              (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) := by
            by_cases hz : (xsOf M (B / k)).1 = 0
            · have hU : xsOf M (B / k) = (0, 0, 0) := by
                by_cases hq0 : B / k = 0
                · rw [hq0]; exact xsOf_zero M
                · simp [xsOf, hq0] at hz
              rw [hU]
              simp
            · simp [hz]
          rw [hcntU1] at hacc
          rw [hcntU2]
          have hsum : ((if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) +
              occ11 (((B % k) * 2 ^ w.length + val 2 w) / k)) % M =
              ((if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) +
              occ11 (((B % k) * 2 ^ w.length + val 2 w) / k)) % M := by
            rw [Nat.add_mod, eeff, ← Nat.add_mod]
          rw [hsum] at hacc
          exact hacc
  ext w
  constructor
  · intro hw
    exact key N N' h w hw
  · intro hw
    exact key N' N h.symm w hw

/-- 窗口：在长度 2·2^P 窗口（P=4M+2）内找到 occ11 恰为 y（mod M）的数。
构造 d = A·2^P + Bfam t（A 由 exists_block 给出，t<M 调 occ11），
接缝项因 Bfam t < 2^(P-1) 而消失（仿 window_chi）。 -/
lemma window_occ (M lo y : ℕ) (hM : 0 < M) (hy : y < M) :
    ∃ d, lo ≤ d ∧ d < lo + 2 * 2 ^ (4 * M + 2) ∧ occ11 d % M = y := by
  set P := 4 * M + 2 with hPdef
  have hP : 0 < P := by positivity
  obtain ⟨A, hA1, hA2⟩ := exists_block lo (2 ^ P) (pow_pos (by norm_num) P)
  have hA1' : lo ≤ A * 2 ^ P := by rw [Nat.mul_comm]; exact hA1
  have hA2' : A * 2 ^ P < lo + 2 ^ P := by rw [Nat.mul_comm]; exact hA2
  -- A=0 时 occ11 单独处理：d=Bfam t 仍在窗口内（lo ≤ 2^P ≤ d？不，故 A≥1 需 lo>0）
  -- 若 A=0 则 lo < 2^P，取 d = 2^P + Bfam t 代替（见下方统一构造）
  by_cases hA0 : A = 0
  · -- lo < 2^P：d = 2^P + Bfam t 仍 ≥ lo，occ11 = t（接缝：首项 1 的后继位 testBit (Bfam t) (P-1)=false）
    have ht : ∃ t, t < M ∧ (t) % M = y := ⟨y, hy, Nat.mod_eq_of_lt hy⟩
    obtain ⟨t, htM, htEq⟩ := ht
    have hBlt : Bfam t < 2 ^ P := by
      have h1 := Bfam_lt t
      have h2 : 4 * t + 2 ≤ P := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
    have hBlt2 : Bfam t < 2 ^ (P - 1) := by
      have h1 := Bfam_lt t
      have h2 : 4 * t + 2 ≤ P - 1 := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
    have hlo : lo < 2 ^ P := by
      have h2 : 2 ^ P * A < lo + 2 ^ P := hA2
      subst hA0
      simp only [mul_zero] at h2
      omega
    refine ⟨2 ^ P + Bfam t, by omega, ?_, ?_⟩
    · have h3 : 2 ^ P + Bfam t < lo + 2 * 2 ^ P := by omega
      exact h3
    · have hblock : occ11 (1 * 2 ^ P + Bfam t) =
          occ11 1 + occ11 (Bfam t) + (if (1:ℕ) % 2 = 1 ∧ Nat.testBit (Bfam t) (P - 1) = true then 1 else 0) :=
        occ11_block 1 (Bfam t) P (by norm_num) hBlt hP
      have hbit : Nat.testBit (Bfam t) (P - 1) = false :=
        Nat.testBit_eq_false_of_lt hBlt2
      rw [show (2:ℕ) ^ P + Bfam t = 1 * 2 ^ P + Bfam t by ring, hblock, hbit]
      simp [occ11_one, occ11_Bfam t, htEq]
  · have hApos : 0 < A := Nat.pos_of_ne_zero hA0
    obtain ⟨t, htM, htEq⟩ : ∃ t, t < M ∧ (occ11 A + t) % M = y := by
      by_cases hle : occ11 A % M ≤ y
      · refine ⟨y - occ11 A % M, by omega, ?_⟩
        have h1 : (occ11 A + (y - occ11 A % M)) % M = y := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : y - occ11 A % M < M)]
          have h2 : occ11 A % M + (y - occ11 A % M) = y := by omega
          rw [h2]; exact Nat.mod_eq_of_lt hy
        exact h1
      · refine ⟨y + M - occ11 A % M, by omega, ?_⟩
        have h1 : (occ11 A + (y + M - occ11 A % M)) % M = y := by
          have h2 : (occ11 A + (y + M - occ11 A % M)) % M = (y + M) % M := by
            have h3 : occ11 A + (y + M - occ11 A % M) =
                (occ11 A % M + (y + M - occ11 A % M)) + M * (occ11 A / M) := by
              have hdm := Nat.div_add_mod (occ11 A) M
              -- hdm : M * (occ11 A / M) + occ11 A % M = occ11 A
              omega
            rw [h3]
            have hmodlt : occ11 A % M < M := Nat.mod_lt _ hM
            have h4 : occ11 A % M + (y + M - occ11 A % M) = y + M := by omega
            have h5 : (occ11 A % M + (y + M - occ11 A % M)) + M * (occ11 A / M) =
                (y + M) + M * (occ11 A / M) := by rw [h4]
            rw [h5, Nat.add_mul_mod_self_left]
          rw [h2, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hy
        exact h1
    have hBlt : Bfam t < 2 ^ P := by
      have h1 := Bfam_lt t
      have h2 : 4 * t + 2 ≤ P := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
    have hBlt2 : Bfam t < 2 ^ (P - 1) := by
      have h1 := Bfam_lt t
      have h2 : 4 * t + 2 ≤ P - 1 := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
    refine ⟨A * 2 ^ P + Bfam t, by omega, ?_, ?_⟩
    · have h3 : A * 2 ^ P + Bfam t < lo + 2 ^ P + 2 ^ P := by omega
      have h4 : lo + 2 * 2 ^ P = lo + 2 ^ P + 2 ^ P := by ring
      rw [h4]; exact h3
    · rw [occ11_block A (Bfam t) P hApos hBlt hP]
      have hbit : Nat.testBit (Bfam t) (P - 1) = false :=
        Nat.testBit_eq_false_of_lt hBlt2
      rw [hbit]
      simp [occ11_Bfam t]
      exact htEq

/-- hitting 后缀：层 β（<k）的任意状态 q，
存在共同长度 s≥k+1 的 u 使 `(β·2^s+u)%k = r`，
u 的 occ11 命中于 y，且最高位位（bit s-1）等于 δ_β。
-/

lemma hitting_core (k r β y : ℕ) (hk : 0 < k) (hβ : β < k) (hr : r < k)
    (M : ℕ) (hM : 2 ≤ M) (hy : y < M) :
    ∃ s u, u < 2 ^ s ∧ (β * 2 ^ s + u) % k = r ∧ occ11 ((β * 2 ^ s + u) / k) % M = y ∧
      k + 1 ≤ s := by
  have hM0 : 0 < M := by omega
  set P := 4 * M + 2 with hPdef
  set s := P + 2 * (k * 2 ^ P) + 2 * k with hsdef
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ s := ⟨_, rfl⟩
  have hsB : s < B := by rw [hB]; exact Nat.lt_pow_self (by norm_num)
  obtain ⟨lo, hlo1, hlo2⟩ := exists_block (β * B) k hk
  obtain ⟨d, hd1, hd2, hdchi⟩ := window_occ M lo y hM0 hy
  have hkd : k * lo ≤ k * d := Nat.mul_le_mul_left k hd1
  have hkd1 : k * (d + 1) ≤ k * lo + 2 * (k * 2 ^ P) := by
    have hd2' : d < lo + 2 * 2 ^ P := hd2
    have hd1' : d + 1 ≤ lo + 2 * 2 ^ P := by omega
    have h := Nat.mul_le_mul_left k hd1'
    have e : k * (lo + 2 * 2 ^ P) = k * lo + 2 * (k * 2 ^ P) := by ring
    rw [e] at h
    exact h
  have hkd2 : k * (d + 1) = k * d + k := by ring
  obtain ⟨u, hu⟩ : ∃ u, u = k * d + r - β * B := ⟨_, rfl⟩
  have hβB : β * B ≤ k * d + r := by omega
  have hsum : β * B + u = k * d + r := by omega
  have hu' : u < B := by omega
  refine ⟨s, u, by rw [← hB]; exact hu', ?_, ?_, by omega⟩
  · rw [← hB, hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · rw [← hB, hsum, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, add_zero]
    exact hdchi

/-- β≠h 时任意后缀尾部的最高位（经 /k 后）等于 δ_β（bit_u_eq_delta 的包装）。 -/
lemma bit_of_suffix {k β s u : ℕ} (hkodd : k % 2 = 1) (hβ : β < k) (hβne : β ≠ (k - 1) / 2)
    (hpos : 0 < s) (hlt : u < 2 ^ s) :
    Nat.testBit ((β * 2 ^ s + u) / k) (s - 1) =
      (if (k - 1) / 2 < β then true else false) :=
  bit_u_eq_delta hkodd hβ hpos hlt hβne

/-- 层相等：同商 ⟹ 同层 β（hitting 后缀 + eq_of_mod_eq）。 -/
lemma necc_same_layer (M R k r : ℕ) (hM : 2 ≤ M) (hR : R < M) (hkoddk : k % 2 = 1)
    (hr : r < k) (N N' : ℕ) (h : qRS M R k r N = qRS M R k r N') :
    N % k = N' % k := by
  have hkpos : 0 < k := by omega
  have hodd : k = 2 * ((k - 1) / 2) + 1 := by omega
  have hcop2k : Nat.Coprime 2 k := (Nat.coprime_two_right.mpr ⟨(k - 1) / 2, hodd⟩).symm
  have hcop : ∀ s, Nat.Coprime k (2 ^ s) := fun s =>
    (hcop2k.symm).pow_right s
  -- β=(N%k)=h 层时 bit_u_eq_delta 不适用：单独走空词+数字1 后继分离，
  -- 这里先设 β≠h；β=h 的情形在 oddKey_necc 主证明中处理。
  by_cases hβh : (N % k) = (k - 1) / 2
  · -- β=h 支：先喂一位数字 1 到 0 层（2h+1=k≡0），kmp 差进入新 cnt 差，
    -- 再走普通层（0≠h 当 k≥3；k=1 时 h=0 单独处理）
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.mod_one] at hβh ⊢
    · -- k≥3：hitting_core 在 β=h 处 mod+occ 仍成立；bit 事后已知，按 bit 分支选 y
      have hk3 : 3 ≤ k := by omega
      have hh1 : 1 ≤ (k - 1) / 2 := by omega
      -- 先取 y0 对应 bitstep=0；若实际 bitstep=1，换 y1 再取一次
      have key : ∀ yv : ℕ, yv < M →
          (∃ s u, u < 2 ^ s ∧ ((k - 1) / 2 * 2 ^ s + u) % k = r ∧
            occ11 (((k - 1) / 2 * 2 ^ s + u) / k) % M = yv ∧ k + 1 ≤ s) := fun yv hyv =>
        hitting_core k r ((k - 1) / 2) yv hkpos (by omega) hr M hM hyv
      set cntN : ℕ := (xsOf M (N / k)).2.2
      set kmpN : ℕ := (xsOf M (N / k)).2.1
      obtain ⟨y0, hy0M, hy0Eq⟩ : ∃ y0, y0 < M ∧ (cntN + y0) % M = R := by
        by_cases hle : cntN % M ≤ R
        · exact ⟨R - cntN % M, by omega, by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : R - cntN % M < M)]
            have h2 : cntN % M + (R - cntN % M) = R := by omega
            rw [h2]; exact Nat.mod_eq_of_lt hR⟩
        · exact ⟨R + M - cntN % M, by omega, by
            have hdm := Nat.div_add_mod cntN M
            have hltM : cntN % M < M := Nat.mod_lt _ (by omega)
            have h1 : (cntN + (R + M - cntN % M)) % M = R := by
              have hdm' : M * (cntN / M) + cntN % M = cntN := hdm
              rw [show cntN + (R + M - cntN % M) = (cntN % M + (R + M - cntN % M)) + M * (cntN / M) by
                omega]
              rw [Nat.add_mul_mod_self_left]
              have h2 : (cntN % M + (R + M - cntN % M)) % M = R := by
                rw [show cntN % M + (R + M - cntN % M) = R + M by omega, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt hR
              exact h2
            exact h1⟩
      obtain ⟨s, u, hu, hmod, hocc, hsge⟩ := key y0 hy0M
      by_cases hbitcase : (xsOf M (N / k)).2.1 = 1 ∧
          Nat.testBit ((((k - 1) / 2) * 2 ^ s + u) / k) (s - 1) = true
      · -- bitstep=1：喂一位数字 1 到 0 层（2h+1=k≡0），此后在 0 层走普通分离
        have hstep : (2 * ((N % k)) + 1) % k = 0 := by
          rw [hβh]
          have hodd2 : 2 * ((k - 1) / 2) + 1 = k := by omega
          rw [hodd2, Nat.mod_self]
        have hcarry : (2 * ((N % k)) + 1) / k = 1 := by
          rw [hβh]
          have hodd2 : 2 * ((k - 1) / 2) + 1 = k := by omega
          rw [hodd2]
          exact Nat.div_self hkpos
        -- 新坐标 N₁ = N*2+1：层 0，state = feedDigit (xsOf) 1
        have hcoord1 : coord M k (N * 2 + 1) =
            (0, feedDigit M (xsOf M (N / k)) 1) := by
          rw [coord_step M k N 1 hkpos (by norm_num), hstep, hcarry]
        -- 0 层（≠h，k≥3）走 β≠h 分离的同一构造：hitting_core 在层 0 取后缀
        obtain ⟨y0', hy0'M, hy0'Eq⟩ : ∃ y0', y0' < M ∧
            ((feedDigit M (xsOf M (N / k)) 1).2.2 + y0') % M = R := by
          by_cases hle : (feedDigit M (xsOf M (N / k)) 1).2.2 % M ≤ R
          · exact ⟨R - (feedDigit M (xsOf M (N / k)) 1).2.2 % M, by omega, by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : R - (feedDigit M (xsOf M (N / k)) 1).2.2 % M < M)]
              have h2 : (feedDigit M (xsOf M (N / k)) 1).2.2 % M + (R - (feedDigit M (xsOf M (N / k)) 1).2.2 % M) = R := by omega
              rw [h2]; exact Nat.mod_eq_of_lt hR⟩
          · exact ⟨R + M - (feedDigit M (xsOf M (N / k)) 1).2.2 % M, by omega, by
              have hdm := Nat.div_add_mod (feedDigit M (xsOf M (N / k)) 1).2.2 M
              have h1 : ((feedDigit M (xsOf M (N / k)) 1).2.2 + (R + M - (feedDigit M (xsOf M (N / k)) 1).2.2 % M)) % M = R := by
                have hdm2 : M * ((feedDigit M (xsOf M (N / k)) 1).2.2 / M) + (feedDigit M (xsOf M (N / k)) 1).2.2 % M = (feedDigit M (xsOf M (N / k)) 1).2.2 := hdm
                rw [show (feedDigit M (xsOf M (N / k)) 1).2.2 + (R + M - (feedDigit M (xsOf M (N / k)) 1).2.2 % M) =
                    ((feedDigit M (xsOf M (N / k)) 1).2.2 % M + (R + M - (feedDigit M (xsOf M (N / k)) 1).2.2 % M)) + M * ((feedDigit M (xsOf M (N / k)) 1).2.2 / M) by omega]
                rw [Nat.add_mul_mod_self_left]
                have hmodlt : (feedDigit M (xsOf M (N / k)) 1).2.2 % M < M := Nat.mod_lt _ (by omega)
                have h2 : ((feedDigit M (xsOf M (N / k)) 1).2.2 % M + (R + M - (feedDigit M (xsOf M (N / k)) 1).2.2 % M)) % M = R := by
                  rw [show (feedDigit M (xsOf M (N / k)) 1).2.2 % M + (R + M - (feedDigit M (xsOf M (N / k)) 1).2.2 % M) = R + M by omega, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt hR
                exact h2
              exact h1⟩
        obtain ⟨s', u', hu', hmod', hocc', hsge'⟩ := hitting_core k r 0 y0' hkpos
          (by omega) hr M hM hy0'M
        have hbit' : Nat.testBit ((0 * 2 ^ s' + u') / k) (s' - 1) = false :=
          bit_of_suffix hkoddk (by omega) (by omega) (by omega) hu'
        obtain ⟨v', hv'⟩ : ∃ v' : List (Fin 2), v' = wordOfLen (by norm_num : (2:ℕ) ≤ 2) s' u' := ⟨_, rfl⟩
        have hvval' : val 2 v' = u' := by rw [hv']; exact val_wordOfLen (by norm_num) s' u'
        have hvlen' : v'.length = s' := by rw [hv']; exact wordOfLen_length (by norm_num) hu'
        -- 复合后缀 w = [1] ++ v'（长度 s'+1，值 2^s' + u'）
        set w : List (Fin 2) := (⟨1, by norm_num⟩ : Fin 2) :: v'
        have hwlen : w.length = s' + 1 := by simp [w, hvlen']
        have hwval : val 2 w = 2 ^ s' + u' := by
          have hvc : val 2 w = (⟨1, by norm_num⟩ : Fin 2).val * 2 ^ v'.length + val 2 v' := by
            have h := val_append 2 [(⟨1, by norm_num⟩ : Fin 2)] v'
            have hval1 : val 2 [(⟨1, by norm_num⟩ : Fin 2)] = 1 := by simp [val, List.foldl]
            rw [hval1] at h
            simpa [w] using h
          rw [hvc, hvval', hvlen']
          simp
        have hmid : v' ∈ qRS M R k r (N * 2 + 1) := by
          rw [accept_of_coord M R k r (N * 2 + 1) hkpos v', hvlen', hvval']
          have hmod1 : (N * 2 + 1) % k = 0 := by
            have h1 : (N * 2 + 1) = 2 * N + 1 := by ring
            rw [h1]
            have h2 : (2 * N + 1) % k = (2 * ((N % k)) + 1) % k := by
              have hdm : k * (N / k) + N % k = N := Nat.div_add_mod N k
              have h4 : 2 * N + 1 = k * (2 * (N / k)) + (2 * (N % k) + 1) := by
                have h5 : 2 * N + 1 = 2 * (k * (N / k) + N % k) + 1 := by rw [hdm]
                rw [h5]; ring
              rw [h4, Nat.add_comm (k * (2 * (N / k))) (2 * (N % k) + 1)]
              exact Nat.add_mul_mod_self_left _ _ _
            rw [h2, hstep]
          rw [hmod1]
          have hstate1 : xsOf M ((N * 2 + 1) / k) = feedDigit M (xsOf M (N / k)) 1 := by
            have h1 : (N * 2 + 1) / k = (N / k) * 2 + 1 := by
              have hdm : k * (N / k) + N % k = N := Nat.div_add_mod N k
              have hodd2 : 2 * ((k - 1) / 2) + 1 = k := by omega
              have hβh' : N % k = (k - 1) / 2 := hβh
              have h2 : N * 2 + 1 = ((N / k) * 2 + 1) * k + (2 * ((N % k)) + 1 - k) := by
                rw [hβh']
                have h3 : 2 * ((k - 1) / 2) + 1 - k = 0 := by omega
                rw [h3]
                have h4 : ((N / k) * 2 + 1) * k = N * 2 + 1 := by
                  have h5 : ((N / k) * 2 + 1) * k = 2 * (k * (N / k)) + k := by ring
                  rw [h5]
                  have h6 : k * (N / k) = N - N % k := by omega
                  rw [h6, hβh']
                  omega
                rw [h4]
              rw [h2]
              have h3 : 2 * ((N % k)) + 1 - k = 0 := by rw [hβh']; omega
              rw [h3, add_zero]
              have hk0 : 0 < k := hkpos
              have hswap : (N / k * 2 + 1) * k = k * (N / k * 2 + 1) := by ring
              rw [hswap]
              exact Nat.mul_div_right _ hk0
            rw [h1]
            exact (feedDigit_xsOf M (N / k) 1 (by norm_num)).symm
          rw [hstate1]
          refine ⟨?_, ?_⟩
          · have h3 : (0 * 2 ^ s' + u') % k = r := hmod'
            simpa using h3
          -- occ 侧：state = feedDigit，bit 位由层 0 定为 false
          have hbs' : ¬((feedDigit M (xsOf M (N / k)) 1).2.1 = 1 ∧
              Nat.testBit ((0 * 2 ^ s' + u') / k) (s' - 1) = true) := by
            intro hc
            rw [hbit'] at hc
            simp at hc
          rw [if_neg hbs']
          have heq' : occ11 ((0 * 2 ^ s' + u') / k) =
              M * (occ11 ((0 * 2 ^ s' + u') / k) / M) + y0' := by
            have hdm := Nat.div_add_mod (occ11 ((0 * 2 ^ s' + u') / k)) M
            rw [show occ11 ((0 * 2 ^ s' + u') / k) % M = y0' from hocc'] at hdm
            omega
          rw [heq']
          have h3' : (feedDigit M (xsOf M (N / k)) 1).2.2 +
              (M * (occ11 ((0 * 2 ^ s' + u') / k) / M) + y0') + 0 =
              ((feedDigit M (xsOf M (N / k)) 1).2.2 + y0') +
                M * (occ11 ((0 * 2 ^ s' + u') / k) / M) := by ring
          rw [h3', Nat.add_mul_mod_self_left]
          exact hy0'Eq
        have hPN : w ∈ qRS M R k r N := by
          have hstep1 : (⟨1, by norm_num⟩ : Fin 2) :: v' ∈ qRS M R k r N ↔
              v' ∈ qRS M R k r (N * 2 + 1) := by
            have hlenw : ((⟨1, by norm_num⟩ : Fin 2) :: v').length = s' + 1 := by
              simp only [List.length_cons]
              rw [hvlen']
            have hvalw : val 2 ((⟨1, by norm_num⟩ : Fin 2) :: v') = 2 ^ s' + u' := hwval
            rw [mem_qRS_iff, mem_qRS_iff, hlenw, hvalw, hvlen', hvval']
            have e1 : N * 2 ^ (s' + 1) + (2 ^ s' + u') = (N * 2 + 1) * 2 ^ s' + u' := by ring
            rw [e1]
          exact hstep1.mpr hmid
        have hPN' : w ∈ qRS M R k r N' := by rw [← h]; exact hPN
        rw [accept_of_coord M R k r N' hkpos w, hwlen, hwval] at hPN'
        obtain ⟨hmodP, -⟩ := hPN'
        -- mod 化简到层 0 的 hitting 结论
        have hmodN : ((N % k) * 2 ^ (s' + 1) + (2 ^ s' + u')) % k = r := by
          have hodd2 : 2 * ((k - 1) / 2) + 1 = k := by omega
          have h1 : (N % k) * 2 ^ (s' + 1) + (2 ^ s' + u') =
              (2 * (N % k) + 1) * 2 ^ s' + u' := by ring
          rw [h1, hβh]
          have h2 : (2 * ((k - 1) / 2) + 1) * 2 ^ s' + u' = k * 2 ^ s' + u' := by rw [hodd2]
          rw [h2]
          have h3 : (0 * 2 ^ s' + u') % k = r := hmod'
          have h4 : (k * 2 ^ s' + u') % k = u' % k := by
            rw [Nat.add_comm (k * 2 ^ s') u']
            exact Nat.add_mul_mod_self_left _ _ _
          have h5 : (0 * 2 ^ s' + u') % k = u' % k := by simp
          rw [h4, ← h5]
          exact h3
        have hmodP2 : ((N' % k) * 2 ^ (s' + 1) + (2 ^ s' + u')) % k = r := hmodP
        have hEq2 : (N % k) = (N' % k) := by
          have h1 : ((N % k) * 2 ^ (s' + 1) + (2 ^ s' + u')) % k =
              ((N' % k) * 2 ^ (s' + 1) + (2 ^ s' + u')) % k := by rw [hmodN, hmodP2]
          have hcop' : Nat.Coprime k (2 ^ (s' + 1)) := (hcop2k.symm).pow_right _
          have h2 : ((2 * (N % k) + 1) * 2 ^ s' + u') % k =
              ((2 * (N' % k) + 1) * 2 ^ s' + u') % k := by
            have e1 : (N % k) * 2 ^ (s' + 1) + (2 ^ s' + u') = (2 * (N % k) + 1) * 2 ^ s' + u' := by ring
            have e2 : (N' % k) * 2 ^ (s' + 1) + (2 ^ s' + u') = (2 * (N' % k) + 1) * 2 ^ s' + u' := by ring
            rw [e1, e2] at h1; exact h1
          have h3 : (2 * (N % k) + 1) * 2 ^ s' ≡ (2 * (N' % k) + 1) * 2 ^ s' [MOD k] := by
            have := Nat.ModEq.add_right_cancel' u' (show (2 * (N % k) + 1) * 2 ^ s' + u' ≡ (2 * (N' % k) + 1) * 2 ^ s' + u' [MOD k] from h2)
            exact this
          have h4 : 2 ^ s' * (2 * (N % k) + 1) ≡ 2 ^ s' * (2 * (N' % k) + 1) [MOD k] := by
            rw [Nat.mul_comm (2 ^ s') (2 * (N % k) + 1), Nat.mul_comm (2 ^ s') (2 * (N' % k) + 1)]; exact h3
          have hcop'' : Nat.Coprime k (2 ^ s') := (hcop2k.symm).pow_right _
          have h5 := Nat.ModEq.cancel_left_of_coprime hcop'' h4
          unfold Nat.ModEq at h5
          have h6 : (2 * (N % k) + 1) % k = (2 * (N' % k) + 1) % k := h5
          have hNlt : N % k < k := Nat.mod_lt _ hkpos
          have hN'lt : N' % k < k := Nat.mod_lt _ hkpos
          have hodd2 : 2 * ((k - 1) / 2) + 1 = k := by omega
          have hmod0 : (2 * ((k - 1) / 2) + 1) % k = 0 := by rw [hodd2, Nat.mod_self]
          have h7 : (2 * (N % k) + 1) % k = (2 * ((k - 1) / 2) + 1) % k := by rw [hβh]
          rw [h7, hmod0] at h6
          have h8 : (2 * (N' % k) + 1) % k = 0 := h6.symm
          have h9 : 2 * (N' % k) + 1 = k ∨ 2 * (N' % k) + 1 = 0 ∨ 2 * (N' % k) + 1 = 2 * k := by
            have h10 : 2 * (N' % k) + 1 < 2 * k + 1 := by omega
            have h11 : 2 * (N' % k) + 1 = k * ((2 * (N' % k) + 1) / k) := by
              have hdm : k * ((2 * (N' % k) + 1) / k) + (2 * (N' % k) + 1) % k = 2 * (N' % k) + 1 :=
                Nat.div_add_mod (2 * (N' % k) + 1) k
              rw [h8, add_zero] at hdm
              exact hdm.symm
            have hdivlt : (2 * (N' % k) + 1) / k < 3 := by
              rw [Nat.div_lt_iff_lt_mul hkpos]
              have h10' : 2 * (N' % k) + 1 < 2 * k + 1 := h10
              have h3k : (3:ℕ) * k = k + k + k := by ring
              rw [h3k]
              omega
            have hdn : (2 * (N' % k) + 1) / k < 3 := hdivlt
            interval_cases hdn' : (2 * (N' % k) + 1) / k
            · right; left
              simp only [mul_zero] at h11
              omega
            · left
              omega
            · right; right
              omega
          rcases h9 with hEq | hEq | hEq
          · rw [hβh]; omega
          · omega
          · omega
        exact hEq2
      · -- bitstep=0：直接用 (s,u)
        obtain ⟨v, hv⟩ : ∃ v : List (Fin 2), v = wordOfLen (by norm_num : (2:ℕ) ≤ 2) s u := ⟨_, rfl⟩
        have hvval : val 2 v = u := by rw [hv]; exact val_wordOfLen (by norm_num) s u
        have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by norm_num) hu
        have hPN : v ∈ qRS M R k r N := by
          rw [accept_of_coord M R k r N hkpos v, hvlen, hvval]
          refine ⟨?_, ?_⟩
          · rw [hβh]; exact hmod
          · have hbs : ¬(kmpN = 1 ∧ Nat.testBit (((N % k) * 2 ^ s + u) / k) (s - 1) = true) := by
              rw [hβh]
              exact hbitcase
            rw [if_neg hbs]
            have hoccM : occ11 (((N % k) * 2 ^ s + u) / k) % M = y0 := by
              rw [hβh]; exact hocc
            have heq : occ11 (((N % k) * 2 ^ s + u) / k) =
                M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) + y0 := by
              have hdm := Nat.div_add_mod (occ11 (((N % k) * 2 ^ s + u) / k)) M
              rw [hoccM] at hdm; omega
            rw [heq]
            have h3 : cntN + (M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) + y0) + 0 =
                (cntN + y0) + M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) := by ring
            rw [h3, Nat.add_mul_mod_self_left]
            exact hy0Eq
        have hPN' : v ∈ qRS M R k r N' := by rw [← h]; exact hPN
        rw [accept_of_coord M R k r N' hkpos v, hvlen, hvval] at hPN'
        obtain ⟨hmodP, -⟩ := hPN'
        exact eq_of_mod_eq k (2 ^ s) u (N % k) (N' % k) r hkpos (hcop s)
          (Nat.mod_lt _ hkpos) (Nat.mod_lt _ hkpos) (by rw [hβh]; exact hmod) hmodP
  -- occ 侧目标值 y：使 (cnt + y + bitstep) % M = R，其中 bitstep ∈ {0,1}
  set cntN : ℕ := (xsOf M (N / k)).2.2
  set kmpN : ℕ := (xsOf M (N / k)).2.1
  set δN : ℕ := if (k - 1) / 2 < (N % k) then 1 else 0
  -- y 取使 (cntN + y + kmpN·δN) ≡ R (mod M)：y = (R - cntN - kmpN·δN) % M
  set yv : ℕ := (R + M - (cntN + kmpN * δN) % M) % M
  have hyvlt : yv < M := Nat.mod_lt _ (by omega)
  obtain ⟨s, u, hu, hmod, hocc, hsge⟩ := hitting_core k r (N % k) yv hkpos
    (Nat.mod_lt _ hkpos) hr M hM hyvlt
  have hbit : Nat.testBit (((N % k) * 2 ^ s + u) / k) (s - 1) =
      (if (k - 1) / 2 < (N % k) then true else false) :=
    bit_of_suffix hkoddk (Nat.mod_lt _ hkpos) hβh (by omega) hu
  have hbitstep : (if kmpN = 1 ∧ Nat.testBit (((N % k) * 2 ^ s + u) / k) (s - 1) = true then 1 else 0) = kmpN * δN := by
    rw [hbit]
    by_cases hgt : (k - 1) / 2 < (N % k)
    · rw [if_pos hgt] at hbit ⊢
      by_cases hk1 : kmpN = 1
      · rw [if_pos ⟨hk1, rfl⟩, hk1]
        simp [δN, hgt]
      · have hk0 : kmpN = 0 := by
          unfold kmpN at hk1 ⊢
          have h2 : (xsOf M (N / k)).2.1 < 2 := by
            by_cases hq0 : N / k = 0
            · rw [hq0]; simp [xsOf]
            · simp only [xsOf, hq0, ↓reduceIte]
              omega
          omega
        rw [if_neg (by simp [hk0]), hk0]
        simp [δN, hgt]
    · rw [if_neg hgt] at hbit ⊢
      have hδ0 : δN = 0 := by simp [δN, hgt]
      rw [if_neg (by simp), hδ0, mul_zero]
  obtain ⟨v, hv⟩ : ∃ v : List (Fin 2), v = wordOfLen (by norm_num : (2:ℕ) ≤ 2) s u := ⟨_, rfl⟩
  have hvval : val 2 v = u := by rw [hv]; exact val_wordOfLen (by norm_num) s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by norm_num) hu
  have hPN : v ∈ qRS M R k r N := by
    rw [accept_of_coord M R k r N hkpos v, hvlen, hvval]
    refine ⟨hmod, ?_⟩
    have hoccM : occ11 (((N % k) * 2 ^ s + u) / k) % M = yv := hocc
    have hsum : (cntN + occ11 (((N % k) * 2 ^ s + u) / k) + kmpN * δN) % M = R := by
      have heq : occ11 (((N % k) * 2 ^ s + u) / k) =
          M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) + yv := by
        have hdm := Nat.div_add_mod (occ11 (((N % k) * 2 ^ s + u) / k)) M
        rw [hoccM] at hdm
        omega
      rw [heq]
      have h3 : cntN + (M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) + yv) + kmpN * δN =
          (cntN + yv + kmpN * δN) + M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) := by ring
      rw [h3, Nat.add_mul_mod_self_left]
      -- (cntN + yv + kmpN·δN) % M = R：yv 的定义 + omega
      have hcntlt : cntN < M := by
        unfold cntN
        by_cases hq0 : N / k = 0
        · rw [hq0]; simp only [xsOf_zero]; omega
        · simp only [xsOf, hq0, ↓reduceIte]
          exact Nat.mod_lt _ (by omega)
      have hkplt : kmpN < 2 := by
        unfold kmpN
        by_cases hq0 : N / k = 0
        · rw [hq0]; simp [xsOf]
        · simp only [xsOf, hq0, ↓reduceIte]
          omega
      have hδ01 : δN ≤ 1 := by simp [δN]; split_ifs <;> omega
      have hmod1 : (cntN + kmpN * δN) % M = (cntN + kmpN * δN) % M := rfl
      have hyvdef : yv = (R + M - (cntN + kmpN * δN) % M) % M := rfl
      have htot : (cntN + yv + kmpN * δN) % M = R := by
        have hbase : (cntN + kmpN * δN) % M < M := Nat.mod_lt _ (by omega)
        have hyv1 : yv = (R + M - (cntN + kmpN * δN) % M) % M := rfl
        have hsum_eq : (cntN + kmpN * δN) % M + yv = R ∨ (cntN + kmpN * δN) % M + yv = R + M := by
          rw [hyv1]
          by_cases hc : (cntN + kmpN * δN) % M ≤ R
          · left
            have h8 : (R + M - (cntN + kmpN * δN) % M) % M = R - (cntN + kmpN * δN) % M := by
              rw [show R + M - (cntN + kmpN * δN) % M = (R - (cntN + kmpN * δN) % M) + M by omega,
                Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [h8]; omega
          · right
            have hlt : R + M - (cntN + kmpN * δN) % M < M := by omega
            rw [Nat.mod_eq_of_lt hlt]; omega
        have htot_eq : (cntN + yv + kmpN * δN) % M = ((cntN + kmpN * δN) % M + yv) % M := by
          rw [show cntN + yv + kmpN * δN = (cntN + kmpN * δN) + yv by ring]
          rw [Nat.add_mod]
          have hyvm : yv % M = yv := Nat.mod_eq_of_lt hyvlt
          rw [show ((cntN + kmpN * δN) % M + yv % M) % M = ((cntN + kmpN * δN) % M + yv) % M by rw [hyvm]]
        rw [htot_eq]
        rcases hsum_eq with hEq | hEq
        · rw [hEq]; exact Nat.mod_eq_of_lt hR
        · rw [hEq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hR
      exact htot
    rw [hbitstep]
    exact hsum
  have hPN' : v ∈ qRS M R k r N' := by rw [← h]; exact hPN
  rw [accept_of_coord M R k r N' hkpos v, hvlen, hvval] at hPN'
  obtain ⟨hmodP, -⟩ := hPN'
  exact eq_of_mod_eq k (2 ^ s) u (N % k) (N' % k) r hkpos (hcop s)
    (Nat.mod_lt _ hkpos) (Nat.mod_lt _ hkpos) hmod hmodP


lemma necc_eff_eq (M R k r : ℕ) (hM : 2 ≤ M) (hR : R < M) (hk : k % 2 = 1)
    (hr : r < k) (N N' : ℕ) (hβh : (N % k) ≠ (k - 1) / 2)
    (h : qRS M R k r N = qRS M R k r N') :
    effCnt M k (N % k) (xsOf M (N / k)) = effCnt M k (N' % k) (xsOf M (N' / k)) := by
  have hkpos : 0 < k := by omega
  have hlayer : N % k = N' % k := necc_same_layer M R k r hM hR hk hr N N' h

  -- β≠h：bit = δ_β（bit_of_suffix），accept 两侧总和 = eff + occ（mod M）
  have hβlt : (N % k) < k := Nat.mod_lt _ hkpos
  have hβ'lt : (N' % k) < k := Nat.mod_lt _ hkpos
  set δ : ℕ := if (k - 1) / 2 < (N % k) then 1 else 0
  -- N 侧的 eff 值：
  set effN : ℕ := effCnt M k (N % k) (xsOf M (N / k))
  set effN' : ℕ := effCnt M k (N' % k) (xsOf M (N' / k))
  obtain ⟨yv, hyvM, hyvEq⟩ : ∃ yv, yv < M ∧ (effN + yv) % M = R := by
    by_cases hle : effN % M ≤ R
    · exact ⟨R - effN % M, by omega, by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : R - effN % M < M)]
        have h2 : effN % M + (R - effN % M) = R := by omega
        rw [h2]; exact Nat.mod_eq_of_lt hR⟩
    · exact ⟨R + M - effN % M, by omega, by
        have hdm := Nat.div_add_mod effN M
        have h1 : (effN + (R + M - effN % M)) % M = R := by
          rw [show effN + (R + M - effN % M) = (effN % M + (R + M - effN % M)) + M * (effN / M) by omega]
          rw [Nat.add_mul_mod_self_left]
          have h2 : (effN % M + (R + M - effN % M)) % M = R := by
            have hltM : effN % M < M := Nat.mod_lt _ (by omega)
            rw [show effN % M + (R + M - effN % M) = R + M by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt hR
          exact h2
        exact h1⟩
  obtain ⟨s, u, hu, hmod, hocc, hsge⟩ := hitting_core k r (N % k) yv hkpos hβlt hr M hM hyvM
  have hbit : Nat.testBit (((N % k) * 2 ^ s + u) / k) (s - 1) =
      (if (k - 1) / 2 < (N % k) then true else false) :=
    bit_of_suffix hk hβlt hβh (by omega) hu
  obtain ⟨v, hv⟩ : ∃ v : List (Fin 2), v = wordOfLen (by norm_num : (2:ℕ) ≤ 2) s u := ⟨_, rfl⟩
  have hvval : val 2 v = u := by rw [hv]; exact val_wordOfLen (by norm_num) s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by norm_num) hu
  -- 两侧 accept 的 occ 总和：N 侧 = (effN + occ) %M，N' 侧 = (effN' + occ) %M
  -- accept 的 occ 总和 = (cnt + occ + bitstep) = eff + occ（mod M）：
  -- effCnt 定义即 (cnt + kmp·δ) % M，bitstep = kmp·δ（bit=δ 时）
  have hbitstepN : (if (xsOf M (N / k)).2.1 = 1 ∧
      Nat.testBit (((N % k) * 2 ^ s + u) / k) (s - 1) = true then 1 else 0) =
      (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ := by
    rw [hbit]
    by_cases hgt : (k - 1) / 2 < (N % k)
    · rw [if_pos hgt]
      have hδ1 : δ = 1 := by simp [δ, hgt]
      rw [hδ1, mul_one]
      by_cases hk1 : (xsOf M (N / k)).2.1 = 1
      · rw [if_pos ⟨hk1, rfl⟩, hk1]
        have hU : (xsOf M (N / k)).1 = 0 → xsOf M (N / k) = (0, 0, 0) := by
          intro hst
          by_cases hq0 : N / k = 0
          · rw [hq0]; exact xsOf_zero M
          · simp [xsOf, hq0] at hst
        by_cases hst : (xsOf M (N / k)).1 = 0
        · exfalso
          have hx : xsOf M (N / k) = (0, 0, 0) := hU hst
          rw [hx] at hk1
          simp at hk1
        · simp [hst]
      · have hk0 : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) = 0 := by
          by_cases hst : (xsOf M (N / k)).1 = 0
          · simp [hst]
          · have h2 : (xsOf M (N / k)).2.1 < 2 := by
              simp only [xsOf, show N / k ≠ 0 from fun h0 => hst (by rw [h0]; simp [xsOf]), ↓reduceIte]
              omega
            by_cases h21 : (xsOf M (N / k)).2.1 = 0
            · simp [hst, h21]
            · omega
        rw [hk0]
        have hne : ¬((xsOf M (N / k)).2.1 = 1 ∧ true = true) := by simp [hk1]
        rw [if_neg hne]
    · rw [if_neg hgt]
      have hδ0 : δ = 0 := by simp [δ, hgt]
      rw [hδ0, mul_zero]
      have hne : ¬((xsOf M (N / k)).2.1 = 1 ∧ false = true) := by simp
      rw [if_neg hne]
  have haccN : v ∈ qRS M R k r N := by
    rw [accept_of_coord M R k r N hkpos v, hvlen, hvval]
    refine ⟨hmod, ?_⟩
    rw [hbitstepN]
    have heff : ((xsOf M (N / k)).2.2 +
        occ11 (((N % k) * 2 ^ s + u) / k) +
        (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M =
        (effN + occ11 (((N % k) * 2 ^ s + u) / k)) % M := by
      have hcntU : (xsOf M (N / k)).2.2 =
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) := by
        by_cases hst : (xsOf M (N / k)).1 = 0
        · rw [if_pos hst]
          have hx : xsOf M (N / k) = (0, 0, 0) := by
            by_cases hq0 : N / k = 0
            · rw [hq0]; exact xsOf_zero M
            · simp [xsOf, hq0] at hst
          rw [hx]
        · rw [if_neg hst]
      rw [hcntU]
      unfold effN effCnt
      simp only []
      have hδeq : δ = (if (k - 1) / 2 < (N % k) then 1 else 0) := rfl
      rw [hδeq]
      have hring : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
          occ11 (((N % k) * 2 ^ s + u) / k) +
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) *
            (if (k - 1) / 2 < (N % k) then 1 else 0) =
          ((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) *
            (if (k - 1) / 2 < (N % k) then 1 else 0)) + occ11 (((N % k) * 2 ^ s + u) / k) := by ring
      rw [hring]
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [heff]
    have heq : occ11 (((N % k) * 2 ^ s + u) / k) =
        M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occ11 (((N % k) * 2 ^ s + u) / k)) M
      rw [hocc] at hdm
      omega
    rw [heq]
    have h3 : effN + (M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) + yv) =
        (effN + yv) + M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    exact hyvEq
  have haccN' : v ∈ qRS M R k r N' := by rw [← h]; exact haccN
  rw [accept_of_coord M R k r N' hkpos v, hvlen, hvval] at haccN'
  obtain ⟨-, hocc'⟩ := haccN'
  -- N' 侧 bitstep 同理由 δ 公用（同层 ⟹ δ 相同，bit 由 bit_of_suffix 在 N'%k 处给出）
  have hbit' : Nat.testBit (((N' % k) * 2 ^ s + u) / k) (s - 1) = (if (k - 1) / 2 < (N' % k) then true else false) :=
    bit_of_suffix hk hβ'lt (by rw [hlayer] at hβh; exact hβh) (by omega) hu
  have hδ' : (if (k - 1) / 2 < (N' % k) then 1 else 0) = δ := by
    simp only [δ]
    rw [← hlayer]
  have hbitstepN' : (if (xsOf M (N' / k)).2.1 = 1 ∧
      Nat.testBit (((N' % k) * 2 ^ s + u) / k) (s - 1) = true then 1 else 0) =
      (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ := by
    rw [hbit']
    by_cases hgt : (k - 1) / 2 < (N' % k)
    · rw [if_pos hgt]
      have hδ1 : δ = 1 := by
        have : (k - 1) / 2 < (N % k) := by rw [hlayer]; exact hgt
        simp [δ, this]
      rw [hδ1, mul_one]
      by_cases hk1 : (xsOf M (N' / k)).2.1 = 1
      · rw [if_pos ⟨hk1, rfl⟩, hk1]
        have hU : (xsOf M (N' / k)).1 = 0 → xsOf M (N' / k) = (0, 0, 0) := by
          intro hst
          by_cases hq0 : N' / k = 0
          · rw [hq0]; exact xsOf_zero M
          · simp [xsOf, hq0] at hst
        by_cases hst : (xsOf M (N' / k)).1 = 0
        · exfalso
          rw [hU hst] at hk1
          simp at hk1
        · simp [hst]
      · have hk0 : (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) = 0 := by
          by_cases hst : (xsOf M (N' / k)).1 = 0
          · simp [hst]
          · have h2 : (xsOf M (N' / k)).2.1 < 2 := by
              simp only [xsOf, show N' / k ≠ 0 from fun h0 => hst (by rw [h0]; simp [xsOf]), ↓reduceIte]
              omega
            by_cases h21 : (xsOf M (N' / k)).2.1 = 0
            · simp [hst, h21]
            · omega
        rw [hk0]
        have hne : ¬((xsOf M (N' / k)).2.1 = 1 ∧ true = true) := by simp [hk1]
        rw [if_neg hne]
    · rw [if_neg hgt]
      have hδ0 : δ = 0 := by
        have : ¬(k - 1) / 2 < (N % k) := by rw [hlayer]; exact hgt
        simp [δ, this]
      rw [hδ0, mul_zero]
      have hne : ¬((xsOf M (N' / k)).2.1 = 1 ∧ false = true) := by simp
      rw [if_neg hne]
  rw [hbitstepN'] at hocc'
  -- N' 侧总和 = effN' + occ（mod M），与 hocc' 给出 effN' = effN
  have heff' : effN' = effN := by
    have hcntU' : (xsOf M (N' / k)).2.2 =
        (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) := by
      by_cases hst : (xsOf M (N' / k)).1 = 0
      · rw [if_pos hst]
        have hx : xsOf M (N' / k) = (0, 0, 0) := by
          by_cases hq0 : N' / k = 0
          · rw [hq0]; exact xsOf_zero M
          · simp [xsOf, hq0] at hst
        rw [hx]
      · rw [if_neg hst]
    rw [hcntU'] at hocc'
    have hδeq : δ = (if (k - 1) / 2 < (N % k) then 1 else 0) := rfl
    have hδeq' : (if (k - 1) / 2 < (N' % k) then 1 else 0) = (if (k - 1) / 2 < (N % k) then 1 else 0) := by
      rw [← hlayer]
    have hoccEq : occ11 (((N' % k) * 2 ^ s + u) / k) = occ11 (((N % k) * 2 ^ s + u) / k) := by
      rw [hlayer]
    rw [hoccEq] at hocc'
    -- effN' 展开 = ((cnt') + kmp'·δ') %M，其中 δ' = if (h < N'%k) = δ（hδeq'）
    have heffN'def : effN' = ((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
        (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M := by
      unfold effN'
      simp only [effCnt, hδeq']
      rfl
    have heffNdef : effN = ((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
        (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M := by
      unfold effN
      simp only [effCnt, ← hδeq]
    rw [heffN'def, heffNdef]
    -- hocc'：((cnt') + occ + kmp'·δ) %M = R；目标：两 %M 形相等
    have hsumEq : (((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
        (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M +
        occ11 (((N % k) * 2 ^ s + u) / k)) % M =
        (((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
        (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M +
        occ11 (((N % k) * 2 ^ s + u) / k)) % M := by
      have hL : ((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
          occ11 (((N % k) * 2 ^ s + u) / k) +
          (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M = R := hocc'
      have hring1 : (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
          occ11 (((N % k) * 2 ^ s + u) / k) +
          (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ =
          ((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
          (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) +
          occ11 (((N % k) * 2 ^ s + u) / k) := by ring
      rw [hring1] at hL
      rw [Nat.add_mod] at hL
      have hRhs : R = (((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M +
          occ11 (((N % k) * 2 ^ s + u) / k) % M) % M := by
        have haccN2 : ((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
            occ11 (((N % k) * 2 ^ s + u) / k) +
            (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M = R := by
          have haccN3 := haccN
          rw [accept_of_coord M R k r N hkpos v, hvlen, hvval] at haccN3
          obtain ⟨-, h2⟩ := haccN3
          rw [hbitstepN] at h2
          have hcntU : (xsOf M (N / k)).2.2 =
              (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) := by
            by_cases hst : (xsOf M (N / k)).1 = 0
            · rw [if_pos hst]
              have hx : xsOf M (N / k) = (0, 0, 0) := by
                by_cases hq0 : N / k = 0
                · rw [hq0]; exact xsOf_zero M
                · simp [xsOf, hq0] at hst
              rw [hx]
            · rw [if_neg hst]
          rw [hcntU] at h2
          exact h2
        have hring2 : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
            occ11 (((N % k) * 2 ^ s + u) / k) +
            (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ =
            ((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
            (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) +
            occ11 (((N % k) * 2 ^ s + u) / k) := by ring
        rw [hring2, Nat.add_mod] at haccN2
        rw [← haccN2]
      rw [hRhs] at hL
      have hL2 : (((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
          (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M +
          occ11 (((N % k) * 2 ^ s + u) / k) % M) % M =
          (((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M +
          occ11 (((N % k) * 2 ^ s + u) / k) % M) % M := hL
      have hgoal : (((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
          (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M +
          occ11 (((N % k) * 2 ^ s + u) / k)) % M =
          (((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M +
          occ11 (((N % k) * 2 ^ s + u) / k)) % M := by
        simpa only [Nat.add_mod, Nat.mod_mod] using hL2
      exact hgoal
    have hlt1 : (((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
        (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M) < M :=
      Nat.mod_lt _ (by omega)
    have hlt2 : (((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
        (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) < M :=
      Nat.mod_lt _ (by omega)
    have hoccM : occ11 (((N % k) * 2 ^ s + u) / k) % M = yv := hocc
    have hyvlt : yv < M := hyvM
    -- 两 eff 均 < M，两总和 % M 相等、yv < M ⟹ eff 相等（omega 解 % 式）
    have hA : (((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
        (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M + yv) % M = R := by
      have hdm := Nat.div_add_mod (occ11 (((N % k) * 2 ^ s + u) / k)) M
      have heq : occ11 (((N % k) * 2 ^ s + u) / k) =
          M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) + yv := by
        rw [hoccM] at hdm; omega
      rw [heq] at hsumEq
      have h3 : (((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
          (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M) +
          (M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) + yv) =
          ((((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
          (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M) + yv) +
          M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) := by ring
      have h4 : (((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) +
          (M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) + yv) =
          ((((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) + yv) +
          M * (occ11 (((N % k) * 2 ^ s + u) / k) / M) := by ring
      rw [h3, h4, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hsumEq
      have h5 : ((((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) + yv) % M = R := by
        have hdm2 : effN + yv = ((((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) + yv) := by
          rw [heffNdef]
        rw [← hdm2]
        exact hyvEq
      rw [h5] at hsumEq
      exact hsumEq
    have hB : ((((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
        (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) + yv) % M = R := by
      have hdm2 : effN + yv = ((((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
        (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) + yv) := by
        rw [heffNdef]
      rw [← hdm2]
      exact hyvEq
    have hltA : (((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
        (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M) < M := hlt1
    have hltB : (((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
        (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) < M := hlt2
    have hmodeq : (((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
        (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M) ≡
        (((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
        (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) [MOD M] := by
      have h1 : ((((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
          (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M) + yv) ≡
          ((((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) + yv) [MOD M] := by
        unfold Nat.ModEq
        rw [hA, hB]
      exact Nat.ModEq.add_right_cancel' yv h1
    have hfinal : (((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
        (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M) =
        (((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
        (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) := by
      have e1 : (((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
          (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) * δ) % M) % M =
          (((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
          (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) * δ) % M) % M := hmodeq
      rw [Nat.mod_mod, Nat.mod_mod] at e1
      exact e1
    exact hfinal
  exact heff'.symm

/-- 必要性：同商 ⟹ 同键。路线：不同层用 hitting 后缀（2 模 k 为单位）；
层内 eff 不同用对齐块后缀（`occ11_block`，第一位固定在该侧 δ_β）；
h 层 cnt 不同用第一位 0 侧，kmp 不同用数字 1 后继到层 0 再分离；
r>h 层 accbit 不同用空词。 -/
theorem oddKey_necc (M R k r : ℕ) (hM : 2 ≤ M) (hR : R < M) (hk : k % 2 = 1)
    (hr : r < k) (N N' : ℕ)
    (h : qRS M R k r N = qRS M R k r N') :
    oddKey M R k r (N % k) (xsOf M (N / k)) = oddKey M R k r (N' % k) (xsOf M (N' / k)) := by
  have hkpos : 0 < k := by omega
  have hodd : k = 2 * ((k - 1) / 2) + 1 := by omega
  have hcop2k : Nat.Coprime 2 k := (Nat.coprime_two_right.mpr ⟨(k - 1) / 2, hodd⟩).symm
  have hcop : ∀ s, Nat.Coprime k (2 ^ s) := fun s => (hcop2k.symm).pow_right s
  have hlayer : N % k = N' % k := necc_same_layer M R k r hM hR hk hr N N' h
  -- β≠h 支：eff 相等是全部内容（r>h 时 accbit 由空词另行分离于下方）；
  -- 用 hitting_core 取同-u 后缀使 N 侧接受，N' 侧 accept 给 eff'=eff。
  by_cases hβh : (N % k) = (k - 1) / 2
  · -- β=h 支：cnt 分离（对齐后缀双路：bitstep=0 取 y₀，bitstep=1 取 y₁；
    -- kmp 分离：喂 [1] 后新 cnt'=cnt+kmp，再对新坐标用 cnt 分离（层 0≠h 当 k≥2；
    -- k=1 时新层仍 0=h，双路法同样适用）。
    have cnt_eq_of_h : ∀ A B : ℕ, (A % k) = (k - 1) / 2 → (B % k) = (k - 1) / 2 →
        qRS M R k r A = qRS M R k r B →
        (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) =
          (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) := by
      intro A B hAβ hBβ hAB
      -- 喂数字 0：新坐标 A0=A*2、B0=B*2。新层 β₁=(2β)%k。
      -- k≥3 时 β₁=2h≠h 且 >h（δ=1）；新 state kmp'=0（digit 0），eff₀=cnt。
      -- 一步后继同商保持：w ∈ qRS A0 ↔ (⟨0,_⟩::w) ∈ qRS A（accept+coord_step）。
      by_cases hk1 : k = 1
      · -- k=1：h=0。hitting_core 构造中 s 远超 u 的位数，bit(s-1)=false 恒定，
        -- 两侧 bitstep 同为 0，cnt 由 accept 总和分离。
        subst hk1
        have hcntA : (if (xsOf M (A / 1)).1 = 0 then 0 else (xsOf M (A / 1)).2.2) =
            occ11 A % M := by
          simp only [Nat.div_one]
          by_cases hq0 : A = 0
          · rw [hq0]; simp [xsOf, occ11_zero]
          · have hst : (xsOf M A).1 ≠ 0 := by simp [xsOf, hq0]
            rw [if_neg hst]; simp [xsOf, hq0]
        have hcntB : (if (xsOf M (B / 1)).1 = 0 then 0 else (xsOf M (B / 1)).2.2) =
            occ11 B % M := by
          simp only [Nat.div_one]
          by_cases hq0 : B = 0
          · rw [hq0]; simp [xsOf, occ11_zero]
          · have hst : (xsOf M B).1 ≠ 0 := by simp [xsOf, hq0]
            rw [if_neg hst]; simp [xsOf, hq0]
        rw [hcntA, hcntB]
        set cntA : ℕ := occ11 A % M
        obtain ⟨y0, hy0M, hy0Eq⟩ : ∃ y0, y0 < M ∧ (cntA + y0) % M = R := by
          by_cases hle : cntA % M ≤ R
          · exact ⟨R - cntA % M, by omega, by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : R - cntA % M < M)]
              have h2 : cntA % M + (R - cntA % M) = R := by omega
              rw [h2]; exact Nat.mod_eq_of_lt hR⟩
          · exact ⟨R + M - cntA % M, by omega, by
              have hdm := Nat.div_add_mod cntA M
              have h1 : (cntA + (R + M - cntA % M)) % M = R := by
                rw [show cntA + (R + M - cntA % M) = (cntA % M + (R + M - cntA % M)) + M * (cntA / M) by omega]
                rw [Nat.add_mul_mod_self_left]
                have hltM : cntA % M < M := Nat.mod_lt _ (by omega)
                rw [show cntA % M + (R + M - cntA % M) = R + M by omega, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt hR
              exact h1⟩
        -- k=1 裸构造：window_occ 给 d（occ 命中），s=P+2，u=d，bit(P+1)=false
        set P : ℕ := 4 * M + 2
        obtain ⟨d, hd1, hd2, hdocc⟩ := window_occ M 0 y0 (by omega) hy0M
        -- d < 2·2^P，取 s=P+2 后 d < 2^s，bit(s-1)=bit(P+1)：d<2^{P+1} ⟹ false
        set s : ℕ := P + 2
        have hdlt : d < 2 ^ (P + 1) := by
          have h1 : d < 0 + 2 * 2 ^ P := by
            have h2 : P = 4 * M + 2 := rfl
            rw [h2]; exact hd2
          have h2 : (2:ℕ) * 2 ^ P = 2 ^ (P + 1) := by rw [pow_succ]; ring
          omega
        obtain ⟨v, hv⟩ : ∃ v : List (Fin 2), v = wordOfLen (by norm_num : (2:ℕ) ≤ 2) s d := ⟨_, rfl⟩
        have hult : d < 2 ^ s := lt_of_lt_of_le hdlt (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hvval : val 2 v = d := by rw [hv]; exact val_wordOfLen (by norm_num) s d
        have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by norm_num) hult
        have hbit0 : Nat.testBit d (s - 1) = false := by
          have h1 : s - 1 = P + 1 := by omega
          rw [h1]
          exact Nat.testBit_eq_false_of_lt hdlt
        have haccA : v ∈ qRS M R 1 r A := by
          rw [accept_of_coord M R 1 r A (by norm_num) v, hvlen, hvval]
          refine ⟨by simp only [Nat.mod_one, Nat.zero_mod]; omega, ?_⟩
          have hbs : ¬((xsOf M (A / 1)).2.1 = 1 ∧ Nat.testBit (((A % 1) * 2 ^ s + d) / 1) (s - 1) = true) := by
            simp only [Nat.mod_one, Nat.div_one, Nat.zero_mul, Nat.zero_add]
            rw [hbit0]
            simp
          rw [if_neg hbs]
          have hcntU : (xsOf M (A / 1)).2.2 = cntA := by
            simp only [Nat.div_one]
            by_cases hst : (xsOf M A).1 = 0
            · have hx : xsOf M A = (0, 0, 0) := by
                by_cases hq0 : A = 0
                · rw [hq0]; exact xsOf_zero M
                · simp [xsOf, hq0] at hst
              rw [hx]
              have hq0 : A = 0 := by
                by_contra hne
                have h2 : (xsOf M A).1 = 1 := by simp [xsOf, hne]
                rw [hx] at h2; simp at h2
              show (0:ℕ) = occ11 A % M
              rw [hq0]; simp [occ11_zero]
            · have h2 : (xsOf M A).2.2 = occ11 A % M := by
                have hq0 : A ≠ 0 := fun h0 => hst (by rw [h0]; simp [xsOf])
                simp [xsOf, hq0]
              rw [h2]
          have heq : occ11 (((A % 1) * 2 ^ s + d) / 1) =
              M * (occ11 (((A % 1) * 2 ^ s + d) / 1) / M) + y0 := by
            have hdm := Nat.div_add_mod (occ11 (((A % 1) * 2 ^ s + d) / 1)) M
            rw [show occ11 (((A % 1) * 2 ^ s + d) / 1) % M = y0 by
              simp only [Nat.mod_one, Nat.div_one, Nat.zero_mul, Nat.zero_add]
              exact hdocc] at hdm
            omega
          rw [hcntU, heq]
          have h3 : cntA + (M * (occ11 (((A % 1) * 2 ^ s + d) / 1) / M) + y0) + 0 =
              (cntA + y0) + M * (occ11 (((A % 1) * 2 ^ s + d) / 1) / M) := by ring
          rw [h3, Nat.add_mul_mod_self_left]
          exact hy0Eq
        have haccB : v ∈ qRS M R 1 r B := by rw [← hAB]; exact haccA
        rw [accept_of_coord M R 1 r B (by norm_num) v, hvlen, hvval] at haccB
        obtain ⟨-, hocc'⟩ := haccB
        -- B 侧 bitstep 同为 0（同一 bit），总和 (cntB + y0) %M = R
        have hbsB : ¬((xsOf M (B / 1)).2.1 = 1 ∧ Nat.testBit (((B % 1) * 2 ^ s + d) / 1) (s - 1) = true) := by
          simp only [Nat.mod_one, Nat.div_one, Nat.zero_mul, Nat.zero_add]
          rw [hbit0]
          simp
        rw [if_neg hbsB] at hocc'
        have hcntUB : (xsOf M (B / 1)).2.2 = occ11 B % M := by
          simp only [Nat.div_one]
          by_cases hst : (xsOf M B).1 = 0
          · have hx : xsOf M B = (0, 0, 0) := by
              by_cases hq0 : B = 0
              · rw [hq0]; exact xsOf_zero M
              · simp [xsOf, hq0] at hst
            have hq0 : B = 0 := by
              by_contra hne
              have h2 : (xsOf M B).1 = 1 := by simp [xsOf, hne]
              rw [hx] at h2; simp at h2
            rw [hx, hq0]; simp [occ11_zero]
          · have h2 : (xsOf M B).2.2 = occ11 B % M := by
              have hq0 : B ≠ 0 := fun h0 => hst (by rw [h0]; simp [xsOf])
              simp [xsOf, hq0]
            exact h2
        rw [hcntUB] at hocc'
        have hoccM : occ11 d % M = y0 := hdocc
        have heqB : occ11 (((B % 1) * 2 ^ s + d) / 1) =
            M * (occ11 (((B % 1) * 2 ^ s + d) / 1) / M) + y0 := by
          have hdm := Nat.div_add_mod (occ11 (((B % 1) * 2 ^ s + d) / 1)) M
          rw [show occ11 (((B % 1) * 2 ^ s + d) / 1) % M = y0 by
            simp only [Nat.mod_one, Nat.div_one, Nat.zero_mul, Nat.zero_add]
            exact hoccM] at hdm
          omega
        rw [heqB] at hocc'
        have h3B : occ11 B % M + (M * (occ11 (((B % 1) * 2 ^ s + d) / 1) / M) + y0) + 0 =
            (occ11 B % M + y0) + M * (occ11 (((B % 1) * 2 ^ s + d) / 1) / M) := by ring
        rw [h3B, Nat.add_mul_mod_self_left] at hocc'
        have hltA : cntA < M := Nat.mod_lt _ (by omega)
        have hltB : occ11 B % M < M := Nat.mod_lt _ (by omega)
        have hyvlt : y0 < M := hy0M
        show occ11 A % M = occ11 B % M
        have hmodeq : occ11 A % M ≡ occ11 B % M [MOD M] := by
          have h1 : (occ11 A % M + y0) ≡ (occ11 B % M + y0) [MOD M] := by
            unfold Nat.ModEq
            rw [hy0Eq, hocc']
          exact Nat.ModEq.add_right_cancel' y0 h1
        have e1 : (occ11 A % M) % M = (occ11 B % M) % M := hmodeq
        rw [Nat.mod_mod, Nat.mod_mod] at e1
        exact e1
      · have hk3 : 3 ≤ k := by omega
        have hodd2 : 2 * ((k - 1) / 2) + 1 = k := by omega
        have hβ1 : (A * 2) % k = 2 * ((k - 1) / 2) := by
          have h1 : (A * 2) % k = (2 * (A % k)) % k := by
            have hdm : k * (A / k) + A % k = A := Nat.div_add_mod A k
            have h2 : A * 2 = 2 * (A % k) + k * (2 * (A / k)) := by
              have h3 : A * 2 = (k * (A / k) + A % k) * 2 := congrArg (· * 2) hdm.symm
              rw [h3]; ring
            rw [h2]
            exact Nat.add_mul_mod_self_left _ _ _
          rw [h1, hAβ]
          have hlt : 2 * ((k - 1) / 2) < k := by omega
          exact Nat.mod_eq_of_lt hlt
        have hβ1' : (B * 2) % k = 2 * ((k - 1) / 2) := by
          have h1 : (B * 2) % k = (2 * (B % k)) % k := by
            have hdm : k * (B / k) + B % k = B := Nat.div_add_mod B k
            have h2 : B * 2 = 2 * (B % k) + k * (2 * (B / k)) := by
              have h3 : B * 2 = (k * (B / k) + B % k) * 2 := congrArg (· * 2) hdm.symm
              rw [h3]; ring
            rw [h2]
            exact Nat.add_mul_mod_self_left _ _ _
          rw [h1, hBβ]
          have hlt : 2 * ((k - 1) / 2) < k := by omega
          exact Nat.mod_eq_of_lt hlt
        have hsucc : ∀ (X : ℕ) (w : List (Fin 2)), w ∈ qRS M R k r (X * 2) ↔
            ((⟨0, by norm_num⟩ : Fin 2) :: w) ∈ qRS M R k r X := by
          intro X w
          have hstep : ((⟨0, by norm_num⟩ : Fin 2) :: w).length = w.length + 1 := by simp
          have hvalstep : val 2 ((⟨0, by norm_num⟩ : Fin 2) :: w) = val 2 w := by
            have h := val_append 2 [(⟨0, by norm_num⟩ : Fin 2)] w
            have hval0 : val 2 [(⟨0, by norm_num⟩ : Fin 2)] = 0 := by simp [val, List.foldl]
            rw [hval0] at h
            simpa using h
          rw [mem_qRS_iff, mem_qRS_iff, hstep, hvalstep]
          have heq : X * 2 ^ (w.length + 1) + val 2 w = (X * 2) * 2 ^ w.length + val 2 w := by
            rw [pow_succ]; ring
          rw [heq]
        have hAB0 : qRS M R k r (A * 2) = qRS M R k r (B * 2) := by
          ext w
          rw [hsucc, hsucc, hAB]
        have hne1 : (A * 2) % k ≠ (k - 1) / 2 := by
          rw [hβ1]; omega
        have heff0 := necc_eff_eq M R k r hM hR hk hr (A * 2) (B * 2) hne1 hAB0
        -- 新 eff = cnt（kmp'=0）：effCnt 在新坐标展开
        have hnewA : effCnt M k ((A * 2) % k) (xsOf M ((A * 2) / k)) =
            (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) := by
          have hcoord : coord M k (A * 2) =
              ((2 * (A % k) + 0) % k, feedDigit M (xsOf M (A / k)) ((2 * (A % k) + 0) / k)) :=
            coord_step M k A 0 hkpos (by norm_num)
          have hcarry : (2 * (A % k) + 0) / k = 0 := by
            rw [hAβ]
            simp only [add_zero]
            exact Nat.div_eq_of_lt (by omega)
          have hdiv : (A * 2) / k = (A / k) * 2 := by
            have hdm : k * (A / k) + A % k = A := Nat.div_add_mod A k
            have h1 : A * 2 = (2 * (A % k) + 0) + k * ((A / k) * 2) := by
              have h2 : A * 2 = (k * (A / k) + A % k) * 2 := congrArg (· * 2) hdm.symm
              rw [h2]; ring
            rw [h1]
            have hlt : 2 * (A % k) + 0 < k := by rw [hAβ]; omega
            rw [Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt hlt, zero_add]
          have hstate : xsOf M ((A * 2) / k) = feedDigit M (xsOf M (A / k)) 0 := by
            rw [hdiv]
            exact (feedDigit_xsOf M (A / k) 0 (by norm_num)).symm
          rw [hstate]
          -- effCnt 展开：β₁=2h>h 故 δ=1；feedDigit(_,0) 的 kmp'=0
          unfold effCnt
          simp only []
          rw [hβ1]
          have hgt : (k - 1) / 2 < 2 * ((k - 1) / 2) := by omega
          rw [if_pos hgt]
          have h01 : (xsOf M (A / k)).1 = 0 ∨ (xsOf M (A / k)).1 = 1 := by
            by_cases hq0 : A / k = 0
            · left; rw [hq0]; simp [xsOf]
            · right; simp [xsOf, hq0]
          have hkmp0 : (feedDigit M (xsOf M (A / k)) 0).2.1 = 0 := by
            by_cases hst : (xsOf M (A / k)).1 = 0
            · have hx : xsOf M (A / k) = (0, 0, 0) := by
                by_cases hq0 : A / k = 0
                · rw [hq0]; exact xsOf_zero M
                · simp [xsOf, hq0] at hst
              rw [hx]; simp [feedDigit]
            · simp only [feedDigit, if_neg hst]
          have hstate1 : (feedDigit M (xsOf M (A / k)) 0).1 =
              (xsOf M (A / k)).1 := by
            by_cases hst : (xsOf M (A / k)).1 = 0
            · simp [feedDigit, hst]
            · have h1 : (xsOf M (A / k)).1 = 1 := by omega
              simp only [feedDigit, if_neg hst, h1, ↓reduceIte]
              simp
          have hcnt0 : (feedDigit M (xsOf M (A / k)) 0).2.2 =
              (if (xsOf M (A / k)).1 = 0 then 0 else (xsOf M (A / k)).2.2) % M := by
            by_cases hst : (xsOf M (A / k)).1 = 0
            · simp [feedDigit, hst]
            · have h1 : (feedDigit M (xsOf M (A / k)) 0) =
                  (1, 0, ((xsOf M (A / k)).2.2 + 0) % M) := by
                simp [feedDigit, hst]
              rw [h1]
              simp only [Prod.snd]
              rw [if_neg hst]
              simp
          -- effCnt 目标经 unfold 后：((if state0.1=0 then 0 else state0.2.2) + (if state0.1=0 then 0 else state0.2.1)*1)%M
          by_cases hst : (xsOf M (A / k)).1 = 0
          · rw [if_pos hst, if_pos (show (feedDigit M (xsOf M (A / k)) 0).1 = 0 by
              rw [hstate1]; exact hst)]
            have hx : xsOf M (A / k) = (0, 0, 0) := by
              by_cases hq0 : A / k = 0
              · rw [hq0]; exact xsOf_zero M
              · simp [xsOf, hq0] at hst
            have h2 : (feedDigit M (xsOf M (A / k)) 0).2.2 = 0 := by
              rw [hx]; simp [feedDigit]
            simp [h2, hkmp0]
          · rw [if_neg hst, if_neg (show ¬(feedDigit M (xsOf M (A / k)) 0).1 = 0 by
              rw [hstate1]; exact hst)]
            have hcntlt : ((xsOf M (A / k)).2.2) < M := by
              have hq0 : A / k ≠ 0 := fun h0 => hst (by rw [h0]; simp [xsOf])
              have h2 : (xsOf M (A / k)).2.2 = occ11 (A / k) % M := by simp [xsOf, hq0]
              rw [h2]; exact Nat.mod_lt _ (by omega)
            have hcnt0' : (feedDigit M (xsOf M (A / k)) 0).2.2 = (xsOf M (A / k)).2.2 := by
              have h3 : (feedDigit M (xsOf M (A / k)) 0).2.2 = (xsOf M (A / k)).2.2 % M := by
                rw [hcnt0, if_neg hst]
              rw [h3, Nat.mod_eq_of_lt hcntlt]
            rw [hcnt0']
            simp [Nat.mod_eq_of_lt hcntlt, hkmp0]
        have hnewB : effCnt M k ((B * 2) % k) (xsOf M ((B * 2) / k)) =
            (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) := by
          have hcoord : coord M k (B * 2) =
              ((2 * (B % k) + 0) % k, feedDigit M (xsOf M (B / k)) ((2 * (B % k) + 0) / k)) :=
            coord_step M k B 0 hkpos (by norm_num)
          have hcarry : (2 * (B % k) + 0) / k = 0 := by
            rw [hBβ]
            simp only [add_zero]
            exact Nat.div_eq_of_lt (by omega)
          have hdiv : (B * 2) / k = (B / k) * 2 := by
            have hdm : k * (B / k) + B % k = B := Nat.div_add_mod B k
            have h1 : B * 2 = (2 * (B % k) + 0) + k * ((B / k) * 2) := by
              have h2 : B * 2 = (k * (B / k) + B % k) * 2 := congrArg (· * 2) hdm.symm
              rw [h2]; ring
            rw [h1]
            have hlt : 2 * (B % k) + 0 < k := by rw [hBβ]; omega
            rw [Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt hlt, zero_add]
          have hstate : xsOf M ((B * 2) / k) = feedDigit M (xsOf M (B / k)) 0 := by
            rw [hdiv]
            exact (feedDigit_xsOf M (B / k) 0 (by norm_num)).symm
          rw [hstate]
          -- effCnt 展开：β₁=2h>h 故 δ=1；feedDigit(_,0) 的 kmp'=0
          unfold effCnt
          simp only []
          rw [hβ1']
          have hgt : (k - 1) / 2 < 2 * ((k - 1) / 2) := by omega
          rw [if_pos hgt]
          have h01 : (xsOf M (B / k)).1 = 0 ∨ (xsOf M (B / k)).1 = 1 := by
            by_cases hq0 : B / k = 0
            · left; rw [hq0]; simp [xsOf]
            · right; simp [xsOf, hq0]
          have hkmp0 : (feedDigit M (xsOf M (B / k)) 0).2.1 = 0 := by
            by_cases hst : (xsOf M (B / k)).1 = 0
            · have hx : xsOf M (B / k) = (0, 0, 0) := by
                by_cases hq0 : B / k = 0
                · rw [hq0]; exact xsOf_zero M
                · simp [xsOf, hq0] at hst
              rw [hx]; simp [feedDigit]
            · simp only [feedDigit, if_neg hst]
          have hstate1 : (feedDigit M (xsOf M (B / k)) 0).1 =
              (xsOf M (B / k)).1 := by
            by_cases hst : (xsOf M (B / k)).1 = 0
            · simp [feedDigit, hst]
            · have h1 : (xsOf M (B / k)).1 = 1 := by omega
              simp only [feedDigit, if_neg hst, h1, ↓reduceIte]
              simp
          have hcnt0 : (feedDigit M (xsOf M (B / k)) 0).2.2 =
              (if (xsOf M (B / k)).1 = 0 then 0 else (xsOf M (B / k)).2.2) % M := by
            by_cases hst : (xsOf M (B / k)).1 = 0
            · simp [feedDigit, hst]
            · have h1 : (feedDigit M (xsOf M (B / k)) 0) =
                  (1, 0, ((xsOf M (B / k)).2.2 + 0) % M) := by
                simp [feedDigit, hst]
              rw [h1]
              simp only [Prod.snd]
              rw [if_neg hst]
              simp
          -- effCnt 目标经 unfold 后：((if state0.1=0 then 0 else state0.2.2) + (if state0.1=0 then 0 else state0.2.1)*1)%M
          by_cases hst : (xsOf M (B / k)).1 = 0
          · rw [if_pos hst, if_pos (show (feedDigit M (xsOf M (B / k)) 0).1 = 0 by
              rw [hstate1]; exact hst)]
            have hx : xsOf M (B / k) = (0, 0, 0) := by
              by_cases hq0 : B / k = 0
              · rw [hq0]; exact xsOf_zero M
              · simp [xsOf, hq0] at hst
            have h2 : (feedDigit M (xsOf M (B / k)) 0).2.2 = 0 := by
              rw [hx]; simp [feedDigit]
            simp [h2, hkmp0]
          · rw [if_neg hst, if_neg (show ¬(feedDigit M (xsOf M (B / k)) 0).1 = 0 by
              rw [hstate1]; exact hst)]
            have hcntlt : ((xsOf M (B / k)).2.2) < M := by
              have hq0 : B / k ≠ 0 := fun h0 => hst (by rw [h0]; simp [xsOf])
              have h2 : (xsOf M (B / k)).2.2 = occ11 (B / k) % M := by simp [xsOf, hq0]
              rw [h2]; exact Nat.mod_lt _ (by omega)
            have hcnt0' : (feedDigit M (xsOf M (B / k)) 0).2.2 = (xsOf M (B / k)).2.2 := by
              have h3 : (feedDigit M (xsOf M (B / k)) 0).2.2 = (xsOf M (B / k)).2.2 % M := by
                rw [hcnt0, if_neg hst]
              rw [h3, Nat.mod_eq_of_lt hcntlt]
            rw [hcnt0']
            simp [Nat.mod_eq_of_lt hcntlt, hkmp0]
        rw [hnewA, hnewB] at heff0
        exact heff0
    -- cnt 相等（h 层）：
    have hcntEq : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) =
        (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) :=
      cnt_eq_of_h N N' hβh (by rw [← hlayer]; exact hβh) h
    -- kmp 分离：喂 [1]，新 cnt' = cnt + kmp（feedDigit digit=1），新层 0。
    -- 新坐标同商保持（一位后继 d=1），新层 cnt 由 cnt_eq_of_h（k=1，层 0=h）
    -- 或 eff 分离（k≥2，层 0≠h，δ=0 故 eff=cnt'）得到。
    have hsucc1 : ∀ (X : ℕ) (w : List (Fin 2)), w ∈ qRS M R k r (X * 2 + 1) ↔
        ((⟨1, by norm_num⟩ : Fin 2) :: w) ∈ qRS M R k r X := by
      intro X w
      have hstep : ((⟨1, by norm_num⟩ : Fin 2) :: w).length = w.length + 1 := by simp
      have hvalstep : val 2 ((⟨1, by norm_num⟩ : Fin 2) :: w) = 2 ^ w.length + val 2 w := by
        have h := val_append 2 [(⟨1, by norm_num⟩ : Fin 2)] w
        have hval1 : val 2 [(⟨1, by norm_num⟩ : Fin 2)] = 1 := by simp [val, List.foldl]
        rw [hval1] at h
        simpa using h
      rw [mem_qRS_iff, mem_qRS_iff, hstep, hvalstep]
      have heq : X * 2 ^ (w.length + 1) + (2 ^ w.length + val 2 w) =
          (X * 2 + 1) * 2 ^ w.length + val 2 w := by
        rw [pow_succ]; ring
      rw [heq]
    have hAB1 : qRS M R k r (N * 2 + 1) = qRS M R k r (N' * 2 + 1) := by
      ext w
      rw [hsucc1, hsucc1, h]
    have hnewlayer : (N * 2 + 1) % k = 0 := by
      have hdm : k * (N / k) + N % k = N := Nat.div_add_mod N k
      have h1 : N * 2 + 1 = (2 * (N % k) + 1) + k * (2 * (N / k)) := by
        have h2 : N * 2 + 1 = (k * (N / k) + N % k) * 2 + 1 := congrArg (· * 2 + 1) hdm.symm
        rw [h2]; ring
      rw [h1]
      have hodd2 : 2 * ((k - 1) / 2) + 1 = k := by omega
      rw [hβh, hodd2, Nat.add_mul_mod_self_left, Nat.mod_self]
    have hnewlayer' : (N' * 2 + 1) % k = 0 := by
      have hdm : k * (N' / k) + N' % k = N' := Nat.div_add_mod N' k
      have h1 : N' * 2 + 1 = (2 * (N' % k) + 1) + k * (2 * (N' / k)) := by
        have h2 : N' * 2 + 1 = (k * (N' / k) + N' % k) * 2 + 1 := congrArg (· * 2 + 1) hdm.symm
        rw [h2]; ring
      rw [h1]
      have hodd2 : 2 * ((k - 1) / 2) + 1 = k := by omega
      have hβh' : (N' % k) = (k - 1) / 2 := by rw [← hlayer]; exact hβh
      rw [hβh', hodd2, Nat.add_mul_mod_self_left, Nat.mod_self]
    -- 新坐标 cnt'：feedDigit(_,1) 的 .2.2 = (cnt + kmp) %M（started）或 0（U）
    have hnewcnt : ∀ X : ℕ, (X % k) = (k - 1) / 2 →
        (if (xsOf M ((X * 2 + 1) / k)).1 = 0 then 0 else (xsOf M ((X * 2 + 1) / k)).2.2) =
          ((if (xsOf M (X / k)).1 = 0 then 0 else (xsOf M (X / k)).2.2) +
            (if (xsOf M (X / k)).1 = 0 then 0 else (xsOf M (X / k)).2.1)) % M := by
      intro X hXβ
      have hdiv1 : (X * 2 + 1) / k = (X / k) * 2 + 1 := by
        have hdm : k * (X / k) + X % k = X := Nat.div_add_mod X k
        have h1 : X * 2 + 1 = (2 * (X % k) + 1) + k * ((X / k) * 2) := by
          have h2 : X * 2 + 1 = (k * (X / k) + X % k) * 2 + 1 := congrArg (· * 2 + 1) hdm.symm
          rw [h2]; ring
        rw [h1]
        have hlt : 2 * (X % k) + 1 < k + 1 := by rw [hXβ]; omega
        have hodd2 : 2 * ((k - 1) / 2) + 1 = k := by omega
        have hlt' : 2 * (X % k) + 1 = k ∨ 2 * (X % k) + 1 < k := by
          rw [hXβ]
          by_cases hc : 2 * ((k - 1) / 2) + 1 = k
          · left; exact hc
          · omega
        rcases hlt' with heq | hlt3
        · rw [heq]
          have h2 : k + k * ((X / k) * 2) = k * ((X / k) * 2 + 1) := by ring
          rw [h2]
          exact Nat.mul_div_right _ hkpos
        · exfalso; omega
      rw [hdiv1]
      have hstate : xsOf M ((X / k) * 2 + 1) = feedDigit M (xsOf M (X / k)) 1 := by
        exact (feedDigit_xsOf M (X / k) 1 (by norm_num)).symm
      rw [hstate]
      by_cases hst : (xsOf M (X / k)).1 = 0
      · have hx : xsOf M (X / k) = (0, 0, 0) := by
          by_cases hq0 : X / k = 0
          · rw [hq0]; exact xsOf_zero M
          · simp [xsOf, hq0] at hst
        rw [hx]
        simp [feedDigit]
      · have h1 : (feedDigit M (xsOf M (X / k)) 1) =
            (1, 1, ((xsOf M (X / k)).2.2 + (xsOf M (X / k)).2.1) % M) := by
          simp [feedDigit, hst]
        rw [if_neg hst]
        rw [if_neg (show ¬(feedDigit M (xsOf M (X / k)) 1).1 = 0 by rw [h1]; simp)]
        rw [h1]
        simp only [Prod.snd]
        rw [if_neg hst]
    -- cnt+kmp 相等：新坐标 cnt 由 cnt_eq_of_h（新层 0：k=1 时 =h；k≥2 时用 eff 分离）
    have hsumEq : ((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
        (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1)) % M =
        ((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) +
        (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1)) % M := by
      by_cases hk1 : k = 1
      · subst hk1
        have h1 := cnt_eq_of_h (N * 2 + 1) (N' * 2 + 1) (by simp [hnewlayer]) (by simp [hnewlayer']) hAB1
        rw [hnewcnt N hβh, hnewcnt N' (by rw [← hlayer]; exact hβh)] at h1
        exact h1
      · have hk2 : 2 ≤ k := by omega
        have hh1 : 1 ≤ (k - 1) / 2 := by omega
        have hne0 : (N * 2 + 1) % k ≠ (k - 1) / 2 := by rw [hnewlayer]; omega
        have heff1 := necc_eff_eq M R k r hM hR hk hr (N * 2 + 1) (N' * 2 + 1) hne0 hAB1
        -- 新层 0：δ=0 故 eff = cnt'（if 形）
        have hEff0 : ∀ β : ℕ, effCnt M k 0 (xsOf M β) =
            (if (xsOf M β).1 = 0 then 0 else (xsOf M β).2.2) := by
          intro β
          unfold effCnt
          simp only []
          rw [if_neg (by omega : ¬(k - 1) / 2 < 0)]
          simp only [mul_zero, add_zero]
          by_cases hst : (xsOf M β).1 = 0
          · simp [hst]
          · rw [if_neg hst]
            have hq0 : β ≠ 0 := fun h0 => hst (by rw [h0]; simp [xsOf])
            have h2 : (xsOf M β).2.2 = occ11 β % M := by simp [xsOf, hq0]
            rw [h2, Nat.mod_mod]
        rw [hnewlayer, hnewlayer'] at heff1
        rw [hEff0, hEff0] at heff1
        rw [hnewcnt N hβh, hnewcnt N' (by rw [← hlayer]; exact hβh)] at heff1
        exact heff1
    -- kmp 相等：cnt 相等 + (cnt+kmp)%M 相等，kmp<2
    have hkmpEq : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) =
        (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) := by
      have hlt1 : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) < 2 := by
        by_cases hst : (xsOf M (N / k)).1 = 0
        · rw [if_pos hst]; norm_num
        · rw [if_neg hst]
          have hq0 : N / k ≠ 0 := fun h0 => hst (by rw [h0]; simp [xsOf])
          simp only [xsOf, if_neg hq0]
          omega
      have hlt2 : (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) < 2 := by
        by_cases hst : (xsOf M (N' / k)).1 = 0
        · rw [if_pos hst]; norm_num
        · rw [if_neg hst]
          have hq0 : N' / k ≠ 0 := fun h0 => hst (by rw [h0]; simp [xsOf])
          simp only [xsOf, if_neg hq0]
          omega
      have hcntlt1 : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) < M := by
        by_cases hst : (xsOf M (N / k)).1 = 0
        · rw [if_pos hst]; omega
        · rw [if_neg hst]
          have hq0 : N / k ≠ 0 := fun h0 => hst (by rw [h0]; simp [xsOf])
          have h2 : (xsOf M (N / k)).2.2 = occ11 (N / k) % M := by simp [xsOf, hq0]
          rw [h2]; exact Nat.mod_lt _ (Nat.lt_of_lt_of_le (by norm_num) hM)
      have hcntlt2 : (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) < M := by
        by_cases hst : (xsOf M (N' / k)).1 = 0
        · rw [if_pos hst]; omega
        · rw [if_neg hst]
          have hq0 : N' / k ≠ 0 := fun h0 => hst (by rw [h0]; simp [xsOf])
          have h2 : (xsOf M (N' / k)).2.2 = occ11 (N' / k) % M := by simp [xsOf, hq0]
          rw [h2]; exact Nat.mod_lt _ (Nat.lt_of_lt_of_le (by norm_num) hM)
      have hmodeq : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) ≡
          (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) [MOD M] := by
        have h1 : ((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
            (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1)) ≡
            ((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) +
            (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1)) [MOD M] := by
          unfold Nat.ModEq
          rw [← hcntEq] at hsumEq
          exact hsumEq
        exact Nat.ModEq.add_left_cancel' _ h1
      have e1 : ((if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1)) % M =
          ((if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1)) % M := hmodeq
      have hk1ltM : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) < M :=
        lt_of_lt_of_le hlt1 (by omega)
      have hk2ltM : (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.1) < M :=
        lt_of_lt_of_le hlt2 (by omega)
      rw [Nat.mod_eq_of_lt hk1ltM, Nat.mod_eq_of_lt hk2ltM] at e1
      exact e1
    -- 键组装（h 层）：(β, cnt, kmp, 0)
    simp only [oddKey, hβh, ↓reduceIte]
    have hβh' : (N' % k) = (k - 1) / 2 := by rw [← hlayer]; exact hβh
    rw [if_pos hβh']
    rw [hcntEq, hkmpEq, hβh']
  · -- β≠h 支：调用 necc_eff_eq
    -- 键组装（β≠h）：oddKey = (β, eff, acc', 0)，acc' 仅在 β=r>h 时出现
    by_cases hcond : (N % k) = r ∧ (k - 1) / 2 < r
    · -- r>h 层：accbit 由空词分离
      have hcond' : (N' % k) = r ∧ (k - 1) / 2 < r := by rw [← hlayer]; exact hcond
      have haccEq : accBit R r (N % k) (xsOf M (N / k)) = accBit R r (N' % k) (xsOf M (N' / k)) := by
        have hnil : ([] : List (Fin 2)) ∈ qRS M R k r N ↔ ([] : List (Fin 2)) ∈ qRS M R k r N' := by
          rw [h]
        rw [qRS_nil_mem] at hnil
        unfold accBit
        -- cnt = R 的真值两侧相同：occ(N/k)%M = cnt（U 时两者皆 0）
        have hcntEq :∀ q : ℕ, (if (xsOf M q).1 = 0 then 0 else (xsOf M q).2.2) = occ11 q % M := by
          intro q
          by_cases hq0 : q = 0
          · rw [hq0]
            simp [xsOf, occ11_zero]
          · have hst : (xsOf M q).1 ≠ 0 := by simp [xsOf, hq0]
            rw [if_neg hst]
            simp [xsOf, hq0]
        have h1 : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) = R ↔
            (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) = R := by
          rw [hcntEq, hcntEq]
          constructor
          · intro hc
            have hmem : ([] : List (Fin 2)) ∈ qRS M R k r N := by
              rw [qRS_nil_mem]
              exact ⟨hcond.1, hc⟩
            have hmem' : ([] : List (Fin 2)) ∈ qRS M R k r N' := by rw [← h]; exact hmem
            rw [qRS_nil_mem] at hmem'
            exact hmem'.2
          · intro hc
            have hmem' : ([] : List (Fin 2)) ∈ qRS M R k r N' := by
              rw [qRS_nil_mem]
              exact ⟨hcond'.1, hc⟩
            have hmem : ([] : List (Fin 2)) ∈ qRS M R k r N := by rw [h]; exact hmem'
            rw [qRS_nil_mem] at hmem
            exact hmem.2
        by_cases hc1 : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) = R
        · have hc2 : (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) = R := h1.mp hc1
          simp [hcond.1, hc1, hcond'.1, hc2]
        · have hc2 : (if (xsOf M (N' / k)).1 = 0 then 0 else (xsOf M (N' / k)).2.2) ≠ R := fun hcc => hc1 (h1.mpr hcc)
          simp [hcond.1, hc1, hcond'.1, hc2]
      have hβh' : (N' % k) ≠ (k - 1) / 2 := by rw [← hlayer]; exact hβh
      simp only [oddKey, hβh, ↓reduceIte]
      rw [if_pos hcond, if_neg hβh', if_pos hcond']
      have heffEq : effCnt M k (N % k) (xsOf M (N / k)) = effCnt M k (N' % k) (xsOf M (N' / k)) :=
        necc_eff_eq M R k r hM hR hk hr N N' hβh h
      rw [heffEq, haccEq, hlayer]
    · have hβh' : (N' % k) ≠ (k - 1) / 2 := by rw [← hlayer]; exact hβh
      simp only [oddKey, hβh, ↓reduceIte]
      have hcond' : ¬((N' % k) = r ∧ (k - 1) / 2 < r) := by
        rw [← hlayer]; exact hcond
      rw [if_neg hcond, if_neg hβh', if_neg hcond']
      have heffEq : effCnt M k (N % k) (xsOf M (N / k)) = effCnt M k (N' % k) (xsOf M (N' / k)) :=
        necc_eff_eq M R k r hM hR hk hr N N' hβh h
      rw [heffEq, hlayer]

/-- 可达性：每个合法键由某个 N 到达。路线：N=β+kq，
started 键由 `RS.exists_q_state` 的 q 给出，U 键由 q=0（以及 cnt=0 时
`(1,0,0)` 亦在合并层）给出。 -/
theorem oddKey_reachable (M R k r β : ℕ) (hM : 2 ≤ M) (hR : R < M) (hk : k % 2 = 1)
    (hr : r < k) (hβ : β < k) (xs : ℕ × ℕ × ℕ)
    (hxs : xs = (0, 0, 0) ∨ (xs.1 = 1 ∧ xs.2.1 < 2 ∧ xs.2.2 < M)) :
    ∃ N, oddKey M R k r (N % k) (xsOf M (N / k)) = oddKey M R k r β xs := by
  have hkpos : 0 < k := by omega
  obtain ⟨a, b, c⟩ := xs
  rcases hxs with h0 | ⟨ha, hb, hc⟩
  · obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by
      exact ⟨congrArg Prod.fst h0, congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h0,
        congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h0⟩
    refine ⟨β, ?_⟩
    rw [Nat.mod_eq_of_lt hβ, Nat.div_eq_of_lt hβ, xsOf_zero]
  · have ha' : a = 1 := ha
    subst ha'
    obtain ⟨q, hqpos, hq⟩ := exists_q_state M (by omega) b c hb hc
    refine ⟨β + k * q, ?_⟩
    have hmod : (β + k * q) % k = β := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
    have hdiv : (β + k * q) / k = q := by
      rw [Nat.add_mul_div_left β q hkpos, Nat.div_eq_of_lt hβ, zero_add]
    rw [hmod, hdiv, hq]

/-- 合法坐标集到键的映射。 -/
def oddKeyOf (M R k r N : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  oddKey M R k r (N % k) (xsOf M (N / k))

/-- 层 β 的键 Finset（与 `oddKey` 的值集一致，分层定义）。 -/
def layerKeys (M R k r β : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  let h := (k - 1) / 2
  if β = h then
    (Finset.range M ×ˢ Finset.range 2).image (fun p : ℕ × ℕ => (β, p.1, p.2, 0))
  else if β = r ∧ h < r then
    (Finset.range M).image (fun e : ℕ => (β, e, 0, 0)) ∪
      {(β, R, 1, 0), (β, (R + 1) % M, 1, 0)}
  else
    (Finset.range M).image (fun e : ℕ => (β, e, 0, 0))

lemma mem_layerKeys_h {M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ} (hh : β = (k - 1) / 2) :
    y ∈ layerKeys M R k r β ↔ y.1 = β ∧ y.2.2.2 = 0 ∧ y.2.1 < M ∧ y.2.2.1 < 2 := by
  unfold layerKeys
  rw [if_pos hh]
  constructor
  · intro hy
    obtain ⟨⟨a, b⟩, hmem, hEq⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    rw [← hEq]
    exact ⟨rfl, rfl, hmem.1, hmem.2⟩
  · rintro ⟨hy1, h0, h1, h2⟩
    apply Finset.mem_image.2
    refine ⟨(y.2.1, y.2.2.1), ?_, ?_⟩
    · simp [Finset.mem_product, h1, h2]
    · obtain ⟨a, b, c, d⟩ := y
      simp only [Prod.fst, Prod.snd] at h0 hh hy1 ⊢
      rw [h0, hy1]

lemma mem_layerKeys_rh {M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hynot : β ≠ (k - 1) / 2) (hc : β = r ∧ (k - 1) / 2 < r) :
    y ∈ layerKeys M R k r β ↔
      y.1 = β ∧ ((y.2.2.1 = 0 ∧ y.2.1 < M ∧ y.2.2.2 = 0) ∨
      (y.2.2.1 = 1 ∧ (y.2.1 = R ∨ y.2.1 = (R + 1) % M) ∧ y.2.2.2 = 0)) := by
  unfold layerKeys
  rw [if_neg hynot, if_pos hc]
  constructor
  · intro hy
    rcases Finset.mem_union.1 hy with hmem | hmem
    · obtain ⟨e, he, hEq⟩ := Finset.mem_image.1 hmem
      have hlt : e < M := Finset.mem_range.1 he
      rw [← hEq]
      exact ⟨rfl, Or.inl ⟨rfl, hlt, rfl⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · rw [h]
        exact ⟨rfl, Or.inr ⟨rfl, Or.inl rfl, rfl⟩⟩
      · rw [h]
        exact ⟨rfl, Or.inr ⟨rfl, Or.inr rfl, rfl⟩⟩
  · rintro ⟨hy1, (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)⟩
    · apply Finset.mem_union_left
      apply Finset.mem_image.2
      exact ⟨y.2.1, Finset.mem_range.2 h1, by obtain ⟨a, b, c, d⟩ := y; simp_all⟩
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with h | h
      · left
        obtain ⟨a, b, c, d⟩ := y
        simp_all
      · right
        obtain ⟨a, b, c, d⟩ := y
        simp_all

lemma mem_layerKeys_else {M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hynot : β ≠ (k - 1) / 2) (hc : ¬ (β = r ∧ (k - 1) / 2 < r)) :
    y ∈ layerKeys M R k r β ↔ y.1 = β ∧ y.2.2.1 = 0 ∧ y.2.1 < M ∧ y.2.2.2 = 0 := by
  unfold layerKeys
  rw [if_neg hynot, if_neg hc]
  constructor
  · intro hy
    obtain ⟨e, he, hEq⟩ := Finset.mem_image.1 hy
    have hlt : e < M := Finset.mem_range.1 he
    rw [← hEq]
    exact ⟨rfl, rfl, hlt, rfl⟩
  · rintro ⟨hy1, h0, h1, h2⟩
    apply Finset.mem_image.2
    exact ⟨y.2.1, Finset.mem_range.2 h1, by obtain ⟨a, b, c, d⟩ := y; simp_all⟩

lemma layerKeys_card (M R k r β : ℕ) (hM : 2 ≤ M) (hR : R < M) (hk : k % 2 = 1)
    (hr : r < k) :
    (layerKeys M R k r β).card =
      if β = (k - 1) / 2 then 2 * M
      else if β = r ∧ (k - 1) / 2 < r then M + 2
      else M := by
  have hM0 : 0 < M := by omega
  unfold layerKeys
  by_cases hβh : β = (k - 1) / 2
  · simp only [hβh, ↓reduceIte]
    rw [Finset.card_image_of_injective]
    · simp [Finset.card_product]
      ring
    · intro p q hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.2.1 hpq.2.2.1
  · simp only [hβh, ↓reduceIte]
    by_cases hcond : β = r ∧ (k - 1) / 2 < r
    · obtain ⟨hβr, hrh⟩ := hcond
      subst hβr
      rw [if_pos ⟨rfl, hrh⟩, if_pos ⟨rfl, hrh⟩]
      have hdisj : Disjoint ((Finset.range M).image (fun e : ℕ => (β, e, 0, 0)))
          ({(β, R, 1, 0), (β, (R + 1) % M, 1, 0)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [Finset.mem_image, Finset.mem_range] at hy1
        obtain ⟨e, -, rfl⟩ := hy1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
        rcases hy2 with h | h
        · simp at h
        · simp at h
      rw [Finset.card_union_of_disjoint hdisj]
      have h1 : ((Finset.range M).image (fun e : ℕ => (β, e, 0, 0))).card = M := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          simp only [Prod.mk.injEq] at hab
          exact hab.2.1
      have h2 : ({(β, R, 1, 0), (β, (R + 1) % M, 1, 0)} :
          Finset (ℕ × ℕ × ℕ × ℕ)).card = 2 := by
        rw [Finset.card_pair]
        intro hcon
        have h2' : R = (R + 1) % M := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) hcon
        by_cases hR1 : R + 1 < M
        · rw [Nat.mod_eq_of_lt hR1] at h2'
          omega
        · have hRM : R + 1 = M := by omega
          rw [hRM, Nat.mod_self] at h2'
          omega
      rw [h1, h2]
    · simp only [hcond, ↓reduceIte]
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact hab.2.1

/-- 键集基数：可达键共 `M(k+1) + 2[r>h]`。路线：逐层计数
（h 层 2M、r>h 层 M+2、其余层 M）加 `Nat.card` 计算。 -/
theorem oddKey_card (M R k r : ℕ) (hM : 2 ≤ M) (hR : R < M) (hk : k % 2 = 1)
    (hr : r < k) :
    Nat.card (Set.range (oddKeyOf M R k r)) = M * (k + 1) + (if (k - 1) / 2 < r then 2 else 0) := by
  have hkpos : 0 < k := by omega
  have hM0 : 0 < M := by omega
  -- range = ∪ layerKeys β<k 的集合形
  have hset : Set.range (oddKeyOf M R k r) =
      ⋃ β < k, ↑(layerKeys M R k r β) := by
    ext y
    simp only [Set.mem_range, Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨N, rfl⟩
      refine ⟨N % k, Nat.mod_lt _ hkpos, ?_⟩
      have hxs : xsOf M (N / k) = (0, 0, 0) ∨
          ((xsOf M (N / k)).1 = 1 ∧ (xsOf M (N / k)).2.1 < 2 ∧ (xsOf M (N / k)).2.2 < M) := by
        by_cases hq0 : N / k = 0
        · left
          rw [hq0]
          exact xsOf_zero M
        · right
          refine ⟨by simp [xsOf, hq0], ?_, ?_⟩
          · have h2 : (xsOf M (N / k)).2.1 = (N / k) % 2 := by simp [xsOf, hq0]
            rw [h2]
            exact Nat.mod_lt _ (by norm_num)
          · have h2 : (xsOf M (N / k)).2.2 = occ11 (N / k) % M := by simp [xsOf, hq0]
            rw [h2]
            exact Nat.mod_lt _ hM0
      by_cases hh : (N % k) = (k - 1) / 2
      · rw [mem_layerKeys_h hh]
        simp only [oddKeyOf, oddKey, hh, ↓reduceIte]
        rcases hxs with hx | ⟨hs, hk2, hcM⟩
        · rw [hx]
          simp
          exact hM0
        · simp [hs, hcM, hk2]
      · by_cases hcond : (N % k) = r ∧ (k - 1) / 2 < r
        · rw [mem_layerKeys_rh hh hcond]
          have hrh : ¬ (r = (k - 1) / 2) := by omega
          simp [oddKeyOf, oddKey, hh, hcond, hrh]
          by_cases hacc : accBit R r (N % k) (xsOf M (N / k)) = 1
          · right
            have hcntR : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.2) = R := by
              by_contra hc
              simp [accBit, hc] at hacc
            have hefflt : effCnt M k (N % k) (xsOf M (N / k)) < M := Nat.mod_lt _ hM0
            have hgt : (k - 1) / 2 < (N % k) := by rw [hcond.1]; exact hcond.2
            have hkmp2 : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) < 2 := by
              rcases hxs with hx | ⟨hs1, hk2, -⟩
              · rw [hx]; norm_num
              · have hne : ¬ (xsOf M (N / k)).1 = 0 := by omega
                simp only [hne, ↓reduceIte]
                exact hk2
            have heff : effCnt M k (N % k) (xsOf M (N / k)) =
                (R + (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1)) % M := by
              simp [effCnt, hgt, hcntR]
            have heffr : effCnt M k r (xsOf M (N / k)) =
                (R + (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1)) % M :=
              hcond.1 ▸ heff
            have haccr : accBit R r r (xsOf M (N / k)) = 1 := hcond.1 ▸ hacc
            by_cases hk0 : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) = 0
            · refine ⟨haccr, Or.inl ?_⟩
              rw [heffr, hk0]
              simp [hR, Nat.mod_eq_of_lt hR]
            · have hk1 : (if (xsOf M (N / k)).1 = 0 then 0 else (xsOf M (N / k)).2.1) = 1 := by omega
              refine ⟨haccr, Or.inr ?_⟩
              rw [heffr, hk1]
          · left
            have hacc0 : accBit R r (N % k) (xsOf M (N / k)) = 0 := by
              rcases Nat.eq_zero_or_pos (accBit R r (N % k) (xsOf M (N / k))) with h | h
              · exact h
              · by_cases h1 : accBit R r (N % k) (xsOf M (N / k)) = 1
                · exact absurd h1 hacc
                · have hle : accBit R r (N % k) (xsOf M (N / k)) ≤ 1 := by
                    simp [accBit]
                    split_ifs <;> omega
                  omega
            exact ⟨hcond.1 ▸ hacc0, Nat.mod_lt _ hM0⟩
        · rw [mem_layerKeys_else hh hcond]
          simp [oddKeyOf, oddKey, hh, hcond, Nat.mod_lt _ hM0]
          exact Nat.mod_lt _ hM0
    · rintro ⟨β, hβ, hy⟩
      by_cases hh : β = (k - 1) / 2
      · rw [mem_layerKeys_h hh] at hy
        obtain ⟨hy1, h0, h1, h2⟩ := hy
        obtain ⟨N, hN⟩ := oddKey_reachable M R k r β hM hR hk hr hβ (1, y.2.2.1, y.2.1)
          (Or.inr ⟨rfl, h2, h1⟩)
        refine ⟨N, ?_⟩
        simp only [oddKeyOf]
        rw [hN]
        simp [oddKey, hh]
        obtain ⟨a, b, c, d⟩ := y
        simp only [Prod.fst, Prod.snd] at h0 h1 h2 hy1 ⊢
        rw [h0, hy1, hh]
      · by_cases hcond : β = r ∧ (k - 1) / 2 < r
        · rw [mem_layerKeys_rh hh hcond] at hy
          rcases hy with ⟨hy1, ⟨hc0, heM, hd0⟩ | ⟨hc1, heq, hd0⟩⟩
          · by_cases heR : y.2.1 = R
            · obtain ⟨N, hN⟩ := oddKey_reachable M R k r β hM hR hk hr hβ
                (1, 1, (R + M - 1) % M)
                (Or.inr ⟨rfl, by norm_num, Nat.mod_lt _ hM0⟩)
              refine ⟨N, ?_⟩
              simp only [oddKeyOf]
              rw [hN]
              have hgt : (k - 1) / 2 < β := hcond.1 ▸ hcond.2
              have hcnt : (R + M - 1) % M ≠ R := by
                have hlt : (R + M - 1) % M < M := Nat.mod_lt _ hM0
                by_contra hcon
                by_cases hR0 : R = 0
                · subst hR0
                  have h1 : (0 + M - 1) % M = M - 1 := by
                    have h2 : (0 : ℕ) + M - 1 = M - 1 := by omega
                    rw [h2]
                    exact Nat.mod_eq_of_lt (by omega)
                  rw [h1] at hcon
                  omega
                · by_cases hR1 : R + 1 < M
                  · have hRM : R + M - 1 = (R - 1) + M := by omega
                    rw [hRM] at hcon
                    simp [Nat.add_mod_right] at hcon
                    have h3 : (R - 1) % M = R - 1 := Nat.mod_eq_of_lt (by omega)
                    rw [h3] at hcon
                    omega
                  · have hRM : R + 1 = M := by omega
                    have h1 : (R + M - 1) % M = M - 2 := by
                      have hR' : R = M - 1 := by omega
                      have h2 : R + M - 1 = (M - 2) + M := by
                        rw [hR']
                        by_cases hM2 : M = 2
                        · subst hM2; norm_num
                        · omega
                      rw [h2, Nat.add_mod_right]
                      exact Nat.mod_eq_of_lt (by omega)
                    rw [h1] at hcon
                    omega
              have hrh : ¬ (r = (k - 1) / 2) := by omega
              simp [oddKey, hh, hcond, hrh, effCnt, accBit, hgt, hcnt, heR]
              have heff2 : (R + M - 1 + 1) % M = R := by
                by_cases hR0 : R = 0
                · subst hR0
                  have h2 : (0 : ℕ) + M - 1 + 1 = M := by omega
                  rw [h2, Nat.mod_self]
                · have h2 : R + M - 1 + 1 = R + M := by omega
                  rw [h2, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt hR
              rw [heff2]
              obtain ⟨a, b, c, d⟩ := y
              simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 heR ⊢
              rw [hd0, hc0, hy1, heR, hcond.1]
            · obtain ⟨N, hN⟩ := oddKey_reachable M R k r β hM hR hk hr hβ (1, 0, y.2.1)
                (Or.inr ⟨rfl, by norm_num, heM⟩)
              refine ⟨N, ?_⟩
              simp only [oddKeyOf]
              rw [hN]
              have hgt : (k - 1) / 2 < β := hcond.1 ▸ hcond.2
              simp [oddKey, hh, hcond, effCnt, accBit, hgt, heR]
              obtain ⟨a, b, c, d⟩ := y
              simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 ⊢
              rw [hd0, hc0, hy1, hcond.1]
              simp [effCnt, hgt, Nat.mod_eq_of_lt heM]
          · obtain ⟨N, hN⟩ := oddKey_reachable M R k r β hM hR hk hr hβ (1, 0, R)
              (Or.inr ⟨rfl, by norm_num, hR⟩)
            have hgt : (k - 1) / 2 < β := hcond.1 ▸ hcond.2
            have hrh : ¬ (r = (k - 1) / 2) := by omega
            rcases heq with heq | heq
            · refine ⟨N, ?_⟩
              simp only [oddKeyOf]
              rw [hN]
              simp [oddKey, hh, hcond, hrh, effCnt, accBit, hgt, heq]
              obtain ⟨a, b, c, d⟩ := y
              simp only [Prod.fst, Prod.snd] at hc1 heq hd0 hy1 ⊢
              rw [hd0, hc1, heq, hy1, hcond.1]
              simp [effCnt, hgt, Nat.mod_eq_of_lt hR]
            · obtain ⟨N2, hN2⟩ := oddKey_reachable M R k r β hM hR hk hr hβ (1, 1, R)
                (Or.inr ⟨rfl, by norm_num, hR⟩)
              refine ⟨N2, ?_⟩
              simp only [oddKeyOf]
              rw [hN2]
              simp [oddKey, hh, hcond, hrh, effCnt, accBit, hgt, heq]
              obtain ⟨a, b, c, d⟩ := y
              simp only [Prod.fst, Prod.snd] at hc1 heq hd0 hy1 ⊢
              rw [hd0, hc1, heq, hy1, hcond.1]
        · rw [mem_layerKeys_else hh hcond] at hy
          obtain ⟨hy1, hc0, heM, hd0⟩ := hy
          obtain ⟨N, hN⟩ := oddKey_reachable M R k r β hM hR hk hr hβ (1, 0, y.2.1)
            (Or.inr ⟨rfl, by norm_num, heM⟩)
          refine ⟨N, ?_⟩
          simp only [oddKeyOf]
          rw [hN]
          simp [oddKey, hh, hcond, effCnt]
          obtain ⟨a, b, c, d⟩ := y
          simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 ⊢
          rw [hd0, hc0, hy1]
          simp [effCnt, Nat.mod_eq_of_lt heM]
  rw [hset]
  have hU : (⋃ β < k, (layerKeys M R k r β : Set (ℕ × ℕ × ℕ × ℕ))) =
      (((Finset.range k).biUnion (layerKeys M R k r)) : Set (ℕ × ℕ × ℕ × ℕ)) := by
    ext y
    simp [Finset.mem_biUnion]
  rw [hU]
  simp only [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdisj : ∀ β ∈ Finset.range k, ∀ β' ∈ Finset.range k, β ≠ β' →
      Disjoint (layerKeys M R k r β) (layerKeys M R k r β') := by
    intro β _ β' _ hne
    rw [Finset.disjoint_left]
    intro y hy hy'
    have h1y : y.1 = β := by
      by_cases hh : β = (k - 1) / 2
      · have hmem := (mem_layerKeys_h hh).1 hy
        exact hmem.1
      · by_cases hcond : β = r ∧ (k - 1) / 2 < r
        · exact ((mem_layerKeys_rh hh hcond).1 hy).1
        · exact ((mem_layerKeys_else hh hcond).1 hy).1
    have h2y : y.1 = β' := by
      by_cases hh : β' = (k - 1) / 2
      · have hmem := (mem_layerKeys_h hh).1 hy'
        exact hmem.1
      · by_cases hcond : β' = r ∧ (k - 1) / 2 < r
        · exact ((mem_layerKeys_rh hh hcond).1 hy').1
        · exact ((mem_layerKeys_else hh hcond).1 hy').1
    exact hne (h1y.symm.trans h2y)
  rw [Finset.card_biUnion hdisj]
  have hsum : ∑ β ∈ Finset.range k, (layerKeys M R k r β).card =
      ∑ β ∈ Finset.range k, (if β = (k - 1) / 2 then 2 * M
        else if β = r ∧ (k - 1) / 2 < r then M + 2 else M) :=
    Finset.sum_congr rfl fun β _ => layerKeys_card M R k r β hM hR hk hr
  rw [hsum]
  by_cases hrh : (k - 1) / 2 < r
  · rw [if_pos hrh]
    have hmem_h : (k - 1) / 2 ∈ Finset.range k := by
      apply Finset.mem_range.2
      have hodd : 2 * ((k - 1) / 2) + 1 = k := by omega
      omega
    have hmem_r : r ∈ Finset.range k := Finset.mem_range.2 hr
    have hne : (k - 1) / 2 ≠ r := by omega
    have hmem_r_erase : r ∈ (Finset.range k).erase ((k - 1) / 2) :=
      Finset.mem_erase.2 ⟨Ne.symm hne, hmem_r⟩
    rw [← Finset.add_sum_erase _ _ hmem_h, ← Finset.add_sum_erase _ _ hmem_r_erase]
    have hcard1 : (((Finset.range k).erase ((k - 1) / 2)).erase r).card = k - 2 := by
      rw [Finset.card_erase_of_mem hmem_r_erase, Finset.card_erase_of_mem hmem_h,
        Finset.card_range]
      omega
    have hsplit : ∀ β ∈ ((Finset.range k).erase ((k - 1) / 2)).erase r,
        (if β = (k - 1) / 2 then 2 * M else if β = r ∧ (k - 1) / 2 < r then M + 2 else M) = M := by
      intro β hβ
      simp only [Finset.mem_erase] at hβ
      obtain ⟨hβ1, hβ2, -⟩ := hβ
      rw [if_neg (by omega : ¬ β = (k - 1) / 2), if_neg (by omega : ¬ (β = r ∧ (k - 1) / 2 < r))]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_const, hcard1]
    have h2M : (if (k - 1) / 2 = (k - 1) / 2 then 2 * M
        else if (k - 1) / 2 = r ∧ (k - 1) / 2 < r then M + 2 else M) = 2 * M := if_pos rfl
    have hM2 : (if r = (k - 1) / 2 then 2 * M else if r = r ∧ (k - 1) / 2 < r then M + 2 else M) = M + 2 := by
      rw [if_neg (by omega : ¬ r = (k - 1) / 2), if_pos ⟨rfl, hrh⟩]
    rw [h2M, hM2]
    have hk2 : 2 ≤ k := by omega
    simp only [nsmul_eq_mul]
    have h1 : (k - 2) * M + 2 * M = k * M := by
      rw [← add_mul, Nat.sub_add_cancel hk2, Nat.mul_comm]
    have h1' : (k - 2) * M = k * M - 2 * M := by
      have hkk : (k - 2) * M + 2 * M = k * M := h1
      omega
    have h3 : (2 * M) + ((M + 2) + (k - 2) * M) = M * (k + 1) + 2 := by
      rw [h1']
      have hMk : M * (k + 1) = k * M + M := by ring
      rw [hMk]
      omega
    exact h3
  · rw [if_neg hrh]
    have hmem_h : (k - 1) / 2 ∈ Finset.range k := by
      apply Finset.mem_range.2
      have hodd : 2 * ((k - 1) / 2) + 1 = k := by omega
      omega
    rw [← Finset.add_sum_erase _ _ hmem_h]
    have hsplit : ∀ β ∈ (Finset.range k).erase ((k - 1) / 2),
        (if β = (k - 1) / 2 then 2 * M else if β = r ∧ (k - 1) / 2 < r then M + 2 else M) = M := by
      intro β hβ
      simp only [Finset.mem_erase] at hβ
      rw [if_neg (by omega : ¬ β = (k - 1) / 2),
        if_neg (by intro hc; exact hrh hc.2)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_const]
    have hcard1 : ((Finset.range k).erase ((k - 1) / 2)).card = k - 1 := by
      rw [Finset.card_erase_of_mem hmem_h, Finset.card_range]
    rw [hcard1]
    have h2M : (if (k - 1) / 2 = (k - 1) / 2 then 2 * M
        else if (k - 1) / 2 = r ∧ (k - 1) / 2 < r then M + 2 else M) = 2 * M := if_pos rfl
    rw [h2M]
    simp only [nsmul_eq_mul]
    have h1 : (k - 1) * M + M = k * M := by
      have h2 : k - 1 + 1 = k := by omega
      nth_rewrite 2 [← one_mul M]
      rw [← add_mul, h2]
    have h1' : (k - 1) * M = k * M - M := by omega
    have h3 : (2 * M) + (k - 1) * M = M * (k + 1) := by
      rw [h1']
      have hMk : M * (k + 1) = k * M + M := by ring
      rw [hMk]
      omega
    exact h3

/-- Theorem 4 本体：奇模数计数。由 `oddKey_suff`/`oddKey_necc`/`
`oddKey_reachable`/`oddKey_card` 与 `sc_eq_card_qRS` 组装。 -/
theorem sc_odd (M R k r : ℕ) (hM : 2 ≤ M) (hR : R < M) (hk : k % 2 = 1) (hr : r < k) :
    sc (LRS M R k r) = M * (k + 1) + (if (k - 1) / 2 < r then 2 else 0) := by
  rw [sc_eq_card_qRS M R k r (by omega : 0 < k) hr]
  rw [← oddKey_card M R k r hM hR hk hr]
  -- card(range qRS) = card(range oddKeyOf)：两 range 间双射
  have hbij : Function.Bijective (fun S : Set.range (qRS M R k r) =>
      (⟨oddKeyOf M R k r (Classical.choose S.2), ⟨Classical.choose S.2, rfl⟩⟩ :
        Set.range (oddKeyOf M R k r))) := by
    constructor
    · -- 单射：同键 ⟹ suff ⟹ 同商
      intro S₁ S₂ hEq
      have hEq1 : oddKeyOf M R k r (Classical.choose S₁.2) =
          oddKeyOf M R k r (Classical.choose S₂.2) := by
        have := congrArg Subtype.val hEq
        exact this
      have hsuff := oddKey_suff M R k r hM hR hk hr (Classical.choose S₁.2)
        (Classical.choose S₂.2) hEq1
      have hspec₁ := Classical.choose_spec S₁.2
      have hspec₂ := Classical.choose_spec S₂.2
      apply Subtype.ext
      rw [← hspec₁, ← hspec₂]
      exact hsuff
    · -- 满射：任一键 y 由 suff/necc 对应 qRS
      intro T
      obtain ⟨y, hy⟩ := T
      obtain ⟨N, hN⟩ := hy
      have hmemN : qRS M R k r N ∈ Set.range (qRS M R k r) := ⟨N, rfl⟩
      refine ⟨⟨qRS M R k r N, hmemN⟩, ?_⟩
      apply Subtype.ext
      have hspec := Classical.choose_spec hmemN
      have hEq : qRS M R k r N = qRS M R k r (Classical.choose hmemN) := hspec.symm
      have hnecc := oddKey_necc M R k r hM hR hk hr N (Classical.choose hmemN) hEq
      have hgoal : oddKeyOf M R k r (Classical.choose hmemN) = y := by
        rw [← hN]
        exact hnecc.symm
      exact hgoal
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

end RS
