import Proofs.MuDiv_GenSeg
import Proofs.MuDiv_UpperSeg
import Proofs.MuDiv_UpperA2
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring

/-!
# α 奇 excursion 的接缝件（GenOddA）

冻结底座 `MuDiv_GenSeg` 的朴素 `++` 块定义与 `seq.py` 的 emit 去重不一致
（共享点重复输出）：bottomOdd 出口 = 首个 upGroup 的 segDrev 首点，
upGroup 之间亦然，长螺旋扇区间亦然。本文件自研带 drop-head 的块定义
`downPairO/upGroupO/spiralSectorO/bottomOddO/excursionO`，
与 `check_odd.py` 的验证 walk 逐元一致。

坐标值：`valOf P r k s = r*S + (k + s*a) % S`（`omegaOf_sector_eq`）。
接缝邻接全部化为该显式值后按差 a/b 判定。
-/

set_option maxHeartbeats 800000

namespace Leaper

variable {a b : ℕ} (P : GenParams a b)

/-- α 偶/奇通用参数事实包：q≥1 时 d<a、以及 S、b 的展开。 -/
theorem odd_d_lt_a (hq : 1 ≤ P.q) : P.d < a := by
  have h1 : a = P.q * P.d + P.e := P.ha
  have h2 : 1 ≤ P.e := P.he1
  have h3 : 0 < P.d := P.hdpos
  have hmul : P.d ≤ P.q * P.d := by
    conv_lhs => rw [show P.d = 1 * P.d from (one_mul _).symm]
    exact Nat.mul_le_mul_right P.d hq
  omega

theorem hb_eq : b = a + P.d := by
  have h1 : P.d = b - a := P.hd
  have h2 : 0 < P.d := P.hdpos
  have h3 : a ≤ b := by omega
  omega

theorem hS2_hd : P.S = 2 * a + P.d := by
  have h1 : P.S = a + b := P.hS
  have h2 : b = a + P.d := hb_eq P
  omega

/-- 值显式公式：`valOf P r k s = r*S + (k + s*a) % S`（k<d）。 -/
theorem valOf_eq_mod {r k s : ℕ} (hk : k < P.d) :
    valOf P r k s = r * P.S + (k + s * a) % P.S := by
  unfold valOf
  rw [omegaOf_sector_eq P hk]

/-- `valOf P r k 0 = r*S + k`。 -/
theorem valOf_zero {r k : ℕ} (hk : k < P.d) :
    valOf P r k 0 = r * P.S + k := by
  rw [valOf_eq_mod P hk]
  have hS : 0 < P.S := P.hSpos
  have hkd : k < P.S := by
    have h1 : P.d ≤ P.S := by
      have h2 : P.S = (2 * P.q + 1) * P.d + 2 * P.e := P.hS_closed
      have hpos : 0 < P.d := P.hdpos
      nlinarith
    omega
  simp only [zero_mul, add_zero]
  rw [Nat.mod_eq_of_lt hkd]

/-- `valOf P r k 1 = r*S + k + a`。 -/
theorem valOf_one {r k : ℕ} (hk : k < P.d) :
    valOf P r k 1 = r * P.S + (k + a) := by
  rw [valOf_eq_mod P hk]
  have hka : k + 1 * a < P.S := by
    have hS1 : P.S = a + b := P.hS
    have hb : b = a + P.d := hb_eq P
    have hkd : k < P.d := hk
    simp only [one_mul]
    omega
  rw [Nat.mod_eq_of_lt hka]
  simp only [one_mul]

/-- `valOf P r k (Lk-1)` 的 off 值：`(k + (Lk-1)*a) % S`。Lk-1 为偶数（Lk 奇）。 -/
theorem valOf_end_mod {r k : ℕ} (hk : k < P.d) :
    valOf P r k (LkOf P.q P.d P.e k - 1) =
      r * P.S + (k + (LkOf P.q P.d P.e k - 1) * a) % P.S := by
  rw [valOf_eq_mod P hk]

/-! ## 接缝邻接原语：全部写成 `valRel2 a b x y`，x y 为显式 valOf -/

theorem rel_mod_succ {r k s : ℕ} (hk : k < P.d) (hr : r < P.α) :
    valRel2 a b (valOf P r k s) (valOf P r k (s + 1)) := by
  have h1 := omegaOf_succ_rel (S := P.S) (a := a) (b := b) (t := k * P.u + s) P.hSpos P.hS
  have e1 : k * P.u + (s + 1) = (k * P.u + s) + 1 := by ring
  unfold valOf
  rw [show k * P.u + (s + 1) = (k * P.u + s) + 1 from e1]
  unfold valRel2 at h1 ⊢
  rcases h1 with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- off 末点公式：`(k + (Lk-1)*a) % S = (k+e)%d + b`。 -/
theorem off_end_eq {k : ℕ} (hq : 1 ≤ P.q) (hk : k < P.d) :
    (k + (LkOf P.q P.d P.e k - 1) * a) % P.S = (k + P.e) % P.d + b := by
  have hb0 : b = a + P.d := hb_eq P
  have hS0 : P.S = a + b := P.hS
  have hk' : (k + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
  have hstep := sector_step_mod P hk
  have hge2 : 2 ≤ LkOf P.q P.d P.e k := LkOf_ge_two hq
  have h1 : k + (LkOf P.q P.d P.e k - 1) * a + a = k + LkOf P.q P.d P.e k * a := by
    have e1 : LkOf P.q P.d P.e k = (LkOf P.q P.d P.e k - 1) + 1 := by omega
    conv_rhs => rw [e1]
    ring
  have hge_b : b ≤ (k + (LkOf P.q P.d P.e k - 1) * a) % P.S := by
    obtain ⟨m, hm_decomp⟩ : ∃ m, LkOf P.q P.d P.e k - 1 = 2 * m := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with hL | hL
      · rw [hL]
        exact ⟨P.q, by omega⟩
      · rw [hL]
        exact ⟨P.q + 1, by omega⟩
    have hm1 : 1 ≤ m := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with hL | hL
      · rw [hL] at hm_decomp hge2
        omega
      · rw [hL] at hm_decomp hge2
        omega
    have hsl : 2 * m < LkOf P.q P.d P.e k := by omega
    obtain ⟨_, hgb⟩ := off_even_eq P hk hm1 hsl
    rw [omegaOf_sector_eq P hk] at hgb
    have earg : 2 * m = LkOf P.q P.d P.e k - 1 := by omega
    rw [earg] at hgb
    exact hgb
  have hmod_eq : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S = (k + P.e) % P.d + b := by
    have hs1 : (k + (LkOf P.q P.d P.e k - 1) * a + a) % P.S = (k + P.e) % P.d := by
      have h1c : k + (LkOf P.q P.d P.e k - 1) * a + a = k + LkOf P.q P.d P.e k * a := h1
      rw [h1c]; exact hstep
    have h2 : ((k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a) % P.S
        = ((k + (LkOf P.q P.d P.e k - 1) * a + a) % P.S) := by
      have hstep2 : ((k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a) % P.S
          = (k + (LkOf P.q P.d P.e k - 1) * a + a) % P.S := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hstep2
    rw [hs1] at h2
    have hltS : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S < P.S := Nat.mod_lt _ P.hSpos
    by_cases hbig : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a < P.S
    · rw [Nat.mod_eq_of_lt hbig] at h2
      have hkb : (k + P.e) % P.d + b < P.S := by
        have hkd : (k + P.e) % P.d < P.d := hk'
        omega
      omega
    · have hlt2 : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a < P.S + P.S := by
        have haS : a < P.S := by
          have hposa : 0 < a := by
            have h1a : a = P.q * P.d + P.e := P.ha
            have h2a : 1 ≤ P.e := P.he1
            omega
          omega
        omega
      have e3 : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a
          = ((k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a - P.S) + P.S := by omega
      rw [e3, Nat.add_mod_right] at h2
      have hsmall_lt : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a - P.S < P.S := by omega
      rw [Nat.mod_eq_of_lt hsmall_lt] at h2
      have hsmall : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a - P.S
          = (k + P.e) % P.d := h2
      have hmod_val : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S = (k + P.e) % P.d + b := by omega
      exact hmod_val

  exact hmod_eq

/-- 末行边：`(r,k,Lk-1) → (r,k',0)`，k'=(k+e)%d，行内差 b。
数值核对（check_odd.py，a≤120）：`(k+(Lk-1)*a)%S = k'+b` 恒成立
（`sector_step_mod` 给 `(k+Lk*a)%S=k'`，而 `s=Lk-1` 在 U 段内、off≥a，
由 `omegaOf_succ_rel` 的后继关系差 b 落在 [a,S) 故无绕回）。
此处用 ZMod 消法：`(k+(Lk-1)*a) + a ≡ k' + S`，
两边同减 a（模 S）得目标同余，再由两边 < S 定等。 -/
theorem rel_end_to_next_zero {r k : ℕ} (hq : 1 ≤ P.q) (hk : k < P.d) :
    valRel2 a b (valOf P r k (LkOf P.q P.d P.e k - 1))
      (valOf P r ((k + P.e) % P.d) 0) := by
  have hk' : (k + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
  have hstep := sector_step_mod P hk
  have hge2 : 2 ≤ LkOf P.q P.d P.e k := LkOf_ge_two hq
  have hb : b = a + P.d := hb_eq P
  have hS1 : P.S = a + b := P.hS
  have hkdS : (k + P.e) % P.d < P.S := by
    have h1 : P.d ≤ P.S := by omega
    omega
  have h1 : k + (LkOf P.q P.d P.e k - 1) * a + a = k + LkOf P.q P.d P.e k * a := by
    have e1 : LkOf P.q P.d P.e k = (LkOf P.q P.d P.e k - 1) + 1 := by omega
    conv_rhs => rw [e1]
    ring
  have hge_b : b ≤ (k + (LkOf P.q P.d P.e k - 1) * a) % P.S := by
    obtain ⟨m, hm_decomp⟩ : ∃ m, LkOf P.q P.d P.e k - 1 = 2 * m := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with hL | hL
      · rw [hL]
        exact ⟨P.q, by omega⟩
      · rw [hL]
        exact ⟨P.q + 1, by omega⟩
    have hm1 : 1 ≤ m := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with hL | hL
      · rw [hL] at hm_decomp hge2
        omega
      · rw [hL] at hm_decomp hge2
        omega
    have hsl : 2 * m < LkOf P.q P.d P.e k := by omega
    obtain ⟨_, hgb⟩ := off_even_eq P hk hm1 hsl
    rw [omegaOf_sector_eq P hk] at hgb
    have earg : 2 * m = LkOf P.q P.d P.e k - 1 := by omega
    rw [earg] at hgb
    exact hgb
  have hmod_eq : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S = (k + P.e) % P.d + b := by
    have hs1 : (k + (LkOf P.q P.d P.e k - 1) * a + a) % P.S = (k + P.e) % P.d := by
      have h1c : k + (LkOf P.q P.d P.e k - 1) * a + a = k + LkOf P.q P.d P.e k * a := h1
      rw [h1c]; exact hstep
    have h2 : ((k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a) % P.S
        = ((k + (LkOf P.q P.d P.e k - 1) * a + a) % P.S) := by
      have hstep2 : ((k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a) % P.S
          = (k + (LkOf P.q P.d P.e k - 1) * a + a) % P.S := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hstep2
    rw [hs1] at h2
    have hltS : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S < P.S := Nat.mod_lt _ P.hSpos
    by_cases hbig : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a < P.S
    · rw [Nat.mod_eq_of_lt hbig] at h2
      have hkb : (k + P.e) % P.d + b < P.S := by
        have hkd : (k + P.e) % P.d < P.d := hk'
        omega
      omega
    · have hlt2 : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a < P.S + P.S := by
        have haS : a < P.S := by
          have hposa : 0 < a := by
            have h1a : a = P.q * P.d + P.e := P.ha
            have h2a : 1 ≤ P.e := P.he1
            omega
          omega
        omega
      have e3 : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a
          = ((k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a - P.S) + P.S := by omega
      rw [e3, Nat.add_mod_right] at h2
      have hsmall_lt : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a - P.S < P.S := by omega
      rw [Nat.mod_eq_of_lt hsmall_lt] at h2
      have hsmall : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a - P.S
          = (k + P.e) % P.d := h2
      have hmod_val : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S = (k + P.e) % P.d + b := by omega
      exact hmod_val
  rw [valOf_eq_mod P hk, valOf_zero P hk', hmod_eq]
  unfold valRel2
  exact Or.inr (Or.inr (Or.inr (by ring)))

/-- off 偶点下界 b：`s=2m (1≤m, s<Lk)` 时 `b ≤ omegaOf(k*u+s)`。直接转写
`off_even_eq` 的后半。 -/
theorem off_ge_b_even {k m : ℕ} (hk : k < P.d) (hm : 1 ≤ m)
    (hsl : 2 * m < LkOf P.q P.d P.e k) :
    b ≤ omegaOf P.S a (k * P.u + 2 * m) :=
  (off_even_eq P hk hm hsl).2

/-- E1 型接缝（下行）：`(r,k,c(k,r)) → (r-1,k,c(k,r-1)+1)`。两点同 off 列、
行差 S，值差 = S - a = b？数值核对：差 a。证明走显式值：
源 off 为偶位 ≥b（off_ge_b_even），目标 off = 源 + a 模 S 绕回，故行差
配合恰差 a。统一走 `rel_E1` 的显式公式引理（见下）。 -/
theorem rel_E1_down {r k : ℕ} (hq : 1 ≤ P.q) (hr : 2 ≤ r) (hrα : r ≤ P.q)
    (hk : k < P.d) :
    valRel2 a b (valOf P r k (cOf P.d P.e k r))
      (valOf P (r - 1) k (cOf P.d P.e k (r - 1) + 1)) := by
  have hPα : P.α = P.q + 1 := P.hα
  have hc1 : cOf P.d P.e k r = cOf P.d P.e k (r - 1) + 2 := cOf_succ hr
  have hcle : cOf P.d P.e k r ≤ LkOf P.q P.d P.e k - 2 :=
    cOf_le_LkOf_sub_two hrα (by omega)
  have hS_exp : P.S = a + b := P.hS
  have hb_eq2 : b = a + P.d := hb_eq P
  have hrow : r * P.S = (r - 1) * P.S + P.S := by
    have e : r = (r - 1) + 1 := by omega
    conv_lhs => rw [e]
    ring
  by_cases hL : P.d ≤ k + P.e
  · have hcs : cOf P.d P.e k r = 2 * r + 1 := cOf_L hL
    have hct : cOf P.d P.e k (r - 1) + 1 = 2 * r := by
      rw [cOf_L hL]; omega
    have hsl_s : 2 * r + 1 < LkOf P.q P.d P.e k := by
      rw [LkOf_L hL] at hcle ⊢
      omega
    have hsl_t : 2 * r < LkOf P.q P.d P.e k := by omega
    obtain ⟨hos, -, -⟩ := off_odd_eq P hk (m := r) (by omega) hsl_s
    obtain ⟨hot, -⟩ := off_even_eq P hk (m := r) (by omega) hsl_t
    have e1 : omegaOf P.S a (k * P.u + cOf P.d P.e k r) = k + a - r * P.d := by
      rw [hcs]
      exact hos
    have e2 : omegaOf P.S a (k * P.u + (cOf P.d P.e k (r - 1) + 1)) = k + 2 * a - (r - 1) * P.d := by
      rw [hct]
      exact hot
    have hle1 : r * P.d ≤ k + a := by
      have h2 : a = P.q * P.d + P.e := P.ha
      have h3 : r ≤ P.q := hrα
      have hmul : r * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d h3
      omega
    have hle2 : (r - 1) * P.d ≤ k + 2 * a := by
      have h2 : a = P.q * P.d + P.e := P.ha
      have hmul : (r - 1) * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d (by omega)
      omega
    have hexp : r * P.d = (r - 1) * P.d + P.d := by
      have e : r = (r - 1) + 1 := by omega
      conv_lhs => rw [e]
      ring
    unfold valOf
    rw [hrow, e1, e2]
    unfold valRel2
    exact Or.inr (Or.inl (by omega))
  · have hcs : cOf P.d P.e k r = 2 * r - 1 := cOf_S hL
    have hct : cOf P.d P.e k (r - 1) + 1 = 2 * (r - 1) := by
      rw [cOf_S hL]; omega
    have hm : 1 ≤ r - 1 := by omega
    have hsl_s : 2 * (r - 1) + 1 < LkOf P.q P.d P.e k := by
      have h1 : cOf P.d P.e k r < LkOf P.q P.d P.e k := by omega
      rw [hcs] at h1
      omega
    have hsl_t : 2 * (r - 1) < LkOf P.q P.d P.e k := by omega
    obtain ⟨hos, -, -⟩ := off_odd_eq P hk (m := r - 1) hm hsl_s
    obtain ⟨hot, -⟩ := off_even_eq P hk (m := r - 1) hm hsl_t
    have e1 : omegaOf P.S a (k * P.u + cOf P.d P.e k r) = k + a - (r - 1) * P.d := by
      have harg : cOf P.d P.e k r = 2 * (r - 1) + 1 := by omega
      rw [harg]
      exact hos
    have e2 : omegaOf P.S a (k * P.u + (cOf P.d P.e k (r - 1) + 1)) = k + 2 * a - ((r - 1) - 1) * P.d := by
      rw [hct]
      exact hot
    have hle1 : (r - 1) * P.d ≤ k + a := by
      have h2 : a = P.q * P.d + P.e := P.ha
      have hmul : (r - 1) * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d (by omega)
      omega
    have hle2 : ((r - 1) - 1) * P.d ≤ k + 2 * a := by
      have h2 : a = P.q * P.d + P.e := P.ha
      have hmul : ((r - 1) - 1) * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d (by omega)
      omega
    have hexp : r * P.d = (r - 1) * P.d + P.d := by
      have e : r = (r - 1) + 1 := by omega
      conv_lhs => rw [e]
      ring
    have hexp2 : (r - 1) * P.d = ((r - 1) - 1) * P.d + P.d := by
      have e : r - 1 = ((r - 1) - 1) + 1 := by omega
      conv_lhs => rw [e]
      ring
    unfold valOf
    rw [hrow]
    rw [e1]
    rw [e2]
    unfold valRel2
    exact Or.inr (Or.inl (by omega))

/-- E2 型上行：`(r,k,1) → (r+1,k,0)`，差 b。 -/
theorem rel_E2_up {r k : ℕ} (hk : k < P.d) :
    valRel2 a b (valOf P r k 1) (valOf P (r + 1) k 0) := by
  have hb : b = a + P.d := hb_eq P
  have hS1 : P.S = a + b := P.hS
  rw [valOf_one P hk, valOf_zero P hk]
  have hrow : (r + 1) * P.S = r * P.S + P.S := by ring
  rw [hrow]
  unfold valRel2
  exact Or.inr (Or.inr (Or.inl (by omega)))

/-- M/P0 型下行：`(1,k,c(k,1)) → (0,k,2)`。S 类差 b，L 类差 a。 -/
theorem rel_MP_down {k : ℕ} (hq : 1 ≤ P.q) (hk : k < P.d) :
    valRel2 a b (valOf P 1 k (cOf P.d P.e k 1)) (valOf P 0 k 2) := by
  have hb : b = a + P.d := hb_eq P
  have hS1 : P.S = a + b := P.hS
  have h2 : a = P.q * P.d + P.e := P.ha
  by_cases hL : P.d ≤ k + P.e
  · have hc : cOf P.d P.e k 1 = 3 := by rw [cOf_L hL]
    have hsl : 2 * 1 < LkOf P.q P.d P.e k := by rw [LkOf_L hL]; omega
    obtain ⟨ho2, -⟩ := off_even_eq P hk (m := 1) (by omega) hsl
    have e1 : omegaOf P.S a (k * P.u + cOf P.d P.e k 1) = k + a - P.d := by
      rw [hc]
      have harg : (3 : ℕ) = 2 * 1 + 1 := by omega
      have hodd := off_odd_eq P hk (m := 1) (by omega) (by rw [LkOf_L hL]; omega)
      rw [harg]
      obtain ⟨h1, -, -⟩ := hodd
      omega
    have e2 : omegaOf P.S a (k * P.u + 2) = k + 2 * a := by
      have h := ho2
      have harg : k * P.u + 2 * 1 = k * P.u + 2 := by ring
      rw [harg] at h
      omega
    unfold valOf
    rw [e1, e2]
    simp only [one_mul, zero_mul]
    unfold valRel2
    exact Or.inr (Or.inl (by omega))
  · have hc : cOf P.d P.e k 1 = 1 := by rw [cOf_S hL]
    rw [hc]
    have hsl : 2 * 1 < LkOf P.q P.d P.e k := by rw [LkOf_S hL]; omega
    obtain ⟨ho2, -⟩ := off_even_eq P hk (m := 1) (by omega) hsl
    have e2 : omegaOf P.S a (k * P.u + 2) = k + 2 * a := by
      have h := ho2
      have harg : k * P.u + 2 * 1 = k * P.u + 2 := by ring
      rw [harg] at h
      omega
    have e1 : omegaOf P.S a (k * P.u + 1) = k + a := omegaOf_sector_one P hk
    unfold valOf
    rw [e1, e2]
    simp only [one_mul, zero_mul]
    unfold valRel2
    exact Or.inr (Or.inr (Or.inr (by omega)))

/-- 前驱末边（行内）：`(r,k,0) → (r,k-e,L_{k-e}-1)`，差 b。
即末行边反向读法在前驱扇区上的形式：`(r,k'',L-1) → (r,k''+e,0)` 的逆。 -/
theorem rel_pred_end {r k : ℕ} (hq : 1 ≤ P.q) (hk : k < P.d) :
    valRel2 a b (valOf P r k 0)
      (valOf P r ((k + P.d - P.e) % P.d)
        (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)) := by
  have hk' : (k + P.d - P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
  have hmod : ((k + P.d - P.e) % P.d + P.e) % P.d = k := by
    have hed : P.e < P.d := P.hed
    have hde : P.e ≤ k + P.d := by omega
    have h2 : k + P.d - P.e + P.e = k + P.d := by omega
    have h4 : ((k + P.d - P.e) % P.d + P.e) % P.d = (k + P.d - P.e + P.e) % P.d := by
      have hpe : P.e % P.d = P.e := Nat.mod_eq_of_lt hed
      have h1 : ((k + P.d - P.e) % P.d + P.e) % P.d
          = (((k + P.d - P.e) % P.d + P.e % P.d)) % P.d := by rw [hpe]
      rw [h1, ← Nat.add_mod]
    rw [h4, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have h := rel_end_to_next_zero P hq (r := r) (k := (k + P.d - P.e) % P.d) hk'
  rw [hmod] at h
  unfold valRel2 at h ⊢
  rcases h with h1 | h1 | h1 | h1
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inr (Or.inr (Or.inl (by omega)))

/-- 新 h 边：`(1,k,1) → (1,k,0)`，差 a（行内）。 -/
theorem rel_new_h {k : ℕ} (hk : k < P.d) :
    valRel2 a b (valOf P 1 k 1) (valOf P 1 k 0) := by
  rw [valOf_one P hk, valOf_zero P hk]
  unfold valRel2
  exact Or.inr (Or.inl (by omega))

/-- 长螺旋进入：`(1,K0,L-1) → (1,0,0)`（K0=d-e，前驱末边的行 1 形式）。 -/
theorem rel_bottom_entry {K0 : ℕ} (hq : 1 ≤ P.q) (hK0 : K0 = P.d - P.e)
    (hK0lt : K0 < P.d) :
    valRel2 a b (valOf P 1 K0 (LkOf P.q P.d P.e K0 - 1)) (valOf P 1 0 0) := by
  have h := rel_end_to_next_zero P hq (r := 1) (k := K0) hK0lt
  have hmod0 : (K0 + P.e) % P.d = 0 := by
    have hed : P.e < P.d := P.hed
    rw [hK0]
    have e1 : P.d - P.e + P.e = P.d := by omega
    rw [e1, Nat.mod_self]
  rw [hmod0] at h
  exact h

/-- 短底转新 P 边：`(1,K0,L_{K0}-1) → (2,ss,0)`，ss=(K0+e)%d ≠ 0，差 a。
及续边 `(2,ss,0) → (2,K0,L_{K0}-1)`，差 b（末行边形）。 -/
theorem rel_new_P {K0 : ℕ} (hq : 1 ≤ P.q) (hK0 : K0 < P.d) :
    valRel2 a b (valOf P 1 K0 (LkOf P.q P.d P.e K0 - 1))
      (valOf P 2 ((K0 + P.e) % P.d) 0) := by
  have hb_eq3 : b = a + P.d := hb_eq P
  have hS_exp : P.S = a + b := P.hS
  have hk' : (K0 + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
  have h2 := rel_end_to_next_zero P hq (r := 1) (k := K0) hK0
  have hval2 : valOf P 2 ((K0 + P.e) % P.d) 0 = 2 * P.S + ((K0 + P.e) % P.d) := by
    rw [valOf_zero P hk']
  have hval1 : valOf P 1 ((K0 + P.e) % P.d) 0 = P.S + ((K0 + P.e) % P.d) := by
    rw [valOf_zero P hk']; simp
  have hge : b ≤ (K0 + (LkOf P.q P.d P.e K0 - 1) * a) % P.S := by
    have hge2 : 2 ≤ LkOf P.q P.d P.e K0 := LkOf_ge_two hq
    obtain ⟨m, hm_decomp⟩ : ∃ m, LkOf P.q P.d P.e K0 - 1 = 2 * m := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := K0) with hL | hL
      · exact ⟨P.q, by rw [hL]; omega⟩
      · exact ⟨P.q + 1, by rw [hL]; omega⟩
    have hm1 : 1 ≤ m := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := K0) with hL | hL
      · rw [hL] at hm_decomp hge2
        omega
      · rw [hL] at hm_decomp hge2
        omega
    have hsl : 2 * m < LkOf P.q P.d P.e K0 := by omega
    obtain ⟨_, hgb⟩ := off_even_eq P hK0 hm1 hsl
    rw [omegaOf_sector_eq P hK0] at hgb
    have earg : 2 * m = LkOf P.q P.d P.e K0 - 1 := by omega
    rw [earg] at hgb
    exact hgb
  have hmod_eq : (K0 + (LkOf P.q P.d P.e K0 - 1) * a) % P.S = (K0 + P.e) % P.d + b := by
    have hstep := sector_step_mod P hK0
    have h1e : K0 + (LkOf P.q P.d P.e K0 - 1) * a + a = K0 + LkOf P.q P.d P.e K0 * a := by
      have e1 : LkOf P.q P.d P.e K0 = (LkOf P.q P.d P.e K0 - 1) + 1 := by
        have hge2 : 2 ≤ LkOf P.q P.d P.e K0 := LkOf_ge_two hq
        omega
      conv_rhs => rw [e1]
      ring
    have hs1 : (K0 + (LkOf P.q P.d P.e K0 - 1) * a + a) % P.S = (K0 + P.e) % P.d := by
      rw [h1e]; exact hstep
    have hltS : (K0 + (LkOf P.q P.d P.e K0 - 1) * a) % P.S < P.S := Nat.mod_lt _ P.hSpos
    have h2m : ((K0 + (LkOf P.q P.d P.e K0 - 1) * a) % P.S + a) % P.S
        = ((K0 + (LkOf P.q P.d P.e K0 - 1) * a + a) % P.S) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hs1] at h2m
    by_cases hbig : (K0 + (LkOf P.q P.d P.e K0 - 1) * a) % P.S + a < P.S
    · rw [Nat.mod_eq_of_lt hbig] at h2m
      have hkb : (K0 + P.e) % P.d + b < P.S := by omega
      omega
    · have hlt2 : (K0 + (LkOf P.q P.d P.e K0 - 1) * a) % P.S + a < P.S + P.S := by
        have haS : a < P.S := by
          have hposa : 0 < a := by
            have h1a : a = P.q * P.d + P.e := P.ha
            have h2a : 1 ≤ P.e := P.he1
            omega
          omega
        omega
      have e3 : (K0 + (LkOf P.q P.d P.e K0 - 1) * a) % P.S + a
          = ((K0 + (LkOf P.q P.d P.e K0 - 1) * a) % P.S + a - P.S) + P.S := by omega
      rw [e3, Nat.add_mod_right] at h2m
      have hsmall_lt : (K0 + (LkOf P.q P.d P.e K0 - 1) * a) % P.S + a - P.S < P.S := by omega
      rw [Nat.mod_eq_of_lt hsmall_lt] at h2m
      omega
  rw [valOf_eq_mod P hK0, hval2, hmod_eq]
  unfold valRel2
  exact Or.inl (by omega)

theorem rel_bottom_cont {K0 : ℕ} (hq : 1 ≤ P.q) (hK0 : K0 < P.d) :
    valRel2 a b (valOf P 2 ((K0 + P.e) % P.d) 0)
      (valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1)) := by
  have hk' : (K0 + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
  have h := rel_end_to_next_zero P hq (r := 2) (k := K0) hK0
  unfold valRel2 at h ⊢
  have hsw : ∀ x y : ℕ, x + a = y ∨ y + a = x ∨ x + b = y ∨ y + b = x →
      y + a = x ∨ x + a = y ∨ y + b = x ∨ x + b = y := by
    intro x y hh
    rcases hh with h1 | h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inr (Or.inl h1))
  exact hsw _ _ h

/-! ## 自研块定义（drop-head 去重，与 seq.py emit 一致） -/

/-- 下行对（全 append）：与 GenSeg `downPair` 相同。 -/
def downPairO (P : GenParams a b) (r k : ℕ) : List ℕ :=
  segU P r k ++ segD P (r - 1) k ++ [valOf P (r - 1) ((k + P.e) % P.d) 0]

/-- 回程组（首点已由前块输出，drop-head）：`segDrev` 去首点后接。 -/
def upGroupO (P : GenParams a b) (r k : ℕ) : List ℕ :=
  (segDrev P (r - 1) k).tail ++ segUrev P r k ++
    [valOf P (r + 1) k 0, valOf P (r + 1) ((k + P.d - P.e) % P.d)
      (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)]

/-- 长螺旋中间扇区（全 append，首块内部 drop-head 已含）：与 GenSeg `spiralSector` 相同。 -/
def spiralSectorO (P : GenParams a b) (k : ℕ) : List ℕ :=
  segD0rev P k ++ [valOf P 1 k (cOf P.d P.e k 1)] ++ (segUrev P 1 k).tail ++
    [valOf P 1 k 0, valOf P 0 k 1, valOf P 0 k 0,
      valOf P 0 ((k + P.d - P.e) % P.d) (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)]

/-- 长螺旋扇区 0 完整访问（drop-head 首点）。 -/
def spiralSector0O (P : GenParams a b) (K0 : ℕ) : List ℕ :=
  (segD0rev P 0).tail ++ [valOf P 1 0 (cOf P.d P.e 0 1)] ++ (segUrev P 1 0).tail ++
    [valOf P 2 0 0, valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1)]

/-- α 奇底区：短底转或长螺旋（扇区间 drop-head，首扇区全 append）。 -/
def bottomOddO (P : GenParams a b) (K0 : ℕ) : List ℕ :=
  if (K0 + P.e) % P.d = 0 then
    [valOf P 1 0 0, valOf P 0 0 1, valOf P 0 0 0] ++
      spiralSectorO P (JGs P.d P.e 0) ++
      ((List.range (P.d - 2)).flatMap (fun i => (spiralSectorO P (JGs P.d P.e (i + 1))).tail)) ++
      spiralSector0O P K0
  else
    bottomOddShort P K0 ((K0 + P.e) % P.d)

/-- α 奇 excursion 块（全 append 拼接，up 首组 drop-head）。 -/
def excursionO (P : GenParams a b) (j : ℕ) : List ℕ :=
  ((List.range ((P.α - 3) / 2)).flatMap
      (fun t => downPairO P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d))) ++
    segU P 2 ((j + ((P.α - 3) / 2) * P.e) % P.d) ++
    segD P 1 ((j + ((P.α - 3) / 2) * P.e) % P.d) ++
    bottomOddO P ((j + ((P.α - 3) / 2) * P.e) % P.d) ++
    ((List.range ((P.α - 3) / 2)).flatMap
      (fun t => upGroupO P (3 + 2 * t) ((j + (((P.α - 3) / 2) - t) * P.e) % P.d)))

/-- valRel2 对称性辅助。 -/
theorem valRel2_symm {x y : ℕ} (h : valRel2 a b x y) : valRel2 a b y x := by
  unfold valRel2 at h ⊢
  rcases h with h1 | h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inr h1))
  · exact Or.inr (Or.inr (Or.inl h1))

/-- E1 型上行：`(r-1,k,c(r-1)+1) → (r,k,c(r))`（rel_E1_down 的对称）。 -/
theorem rel_E1_up {r k : ℕ} (hq : 1 ≤ P.q) (hr : 2 ≤ r) (hrα : r ≤ P.q)
    (hk : k < P.d) :
    valRel2 a b (valOf P (r - 1) k (cOf P.d P.e k (r - 1) + 1))
      (valOf P r k (cOf P.d P.e k r)) :=
  valRel2_symm (a := a) (b := b) (rel_E1_down P hq hr hrα hk)

/-- E2 反向：`(r+1,k,0) → (r,k,1)`（rel_E2_up 的对称）。 -/
theorem rel_E2_down {r k : ℕ} (hk : k < P.d) :
    valRel2 a b (valOf P (r + 1) k 0) (valOf P r k 1) :=
  valRel2_symm (a := a) (b := b) (rel_E2_up P hk)

/-- 行 0 的 h 边反向：`(0,k,1) → (0,k,0)`，差 a。 -/
theorem rel_h_down {k : ℕ} (hk : k < P.d) :
    valRel2 a b (valOf P 0 k 1) (valOf P 0 k 0) := by
  rw [valOf_one P hk, valOf_zero P hk]
  unfold valRel2
  exact Or.inr (Or.inl (by omega))

/-- 行尾点非空界：`0 < Lk-1-c`（r ≤ q）。 -/
theorem hD_pos {r k : ℕ} (hr : r ≤ P.q) (hr1 : 1 ≤ r) :
    0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r := by
  have h1 : cOf P.d P.e k r ≤ LkOf P.q P.d P.e k - 2 :=
    cOf_le_LkOf_sub_two hr hr1
  rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with h | h <;> omega

/-- 行 0 段非空界：`0 < Lk-2`（q ≥ 2） ɑ。 -/
theorem hD0_pos {k : ℕ} (hq2 : 2 ≤ P.q) :
    0 < LkOf P.q P.d P.e k - 2 := by
  rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with h | h <;> omega

/-! ## 块链 -/

theorem downPairO_chain {r k : ℕ} (hq : 1 ≤ P.q) (hr : 2 ≤ r) (hrα : r ≤ P.q)
    (hk : k < P.d) :
    (downPairO P r k).IsChain (valRel2 a b) := by
  have hD : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1) :=
    hD_pos P (by omega) (by omega)
  have step1 : ((segU P r k) ++ (segD P (r - 1) k)).IsChain (valRel2 a b) := by
    refine chain_append2 (segU_chain P) (segD_chain P) ?_
    intro x hx y hy
    have hx2 : x = valOf P r k (cOf P.d P.e k r) := by
      rw [segU_getLast P (by omega)] at hx
      exact (Option.some.inj (Option.mem_def.mp hx)).symm
    have hy2 : y = valOf P (r - 1) k (cOf P.d P.e k (r - 1) + 1) := by
      rw [segD_head P hD] at hy
      exact (Option.some.inj (Option.mem_def.mp hy)).symm
    rw [hx2, hy2]
    exact rel_E1_down P hq hr hrα hk
  unfold downPairO
  refine chain_append2 step1 (List.isChain_singleton _) ?_
  intro x hx y hy
  have hne : (segD P (r - 1) k) ≠ [] := by
    intro hempty
    have := segD_length P (r := r - 1) (k := k)
    rw [hempty] at this
    simp at this
    omega
  have hx2 : x = valOf P (r - 1) k (LkOf P.q P.d P.e k - 1) := by
    rw [List.getLast?_append_of_ne_nil _ hne, segD_getLast P hD] at hx
    exact (Option.some.inj (Option.mem_def.mp hx)).symm
  have hy2 : y = valOf P (r - 1) ((k + P.e) % P.d) 0 := by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    exact hy.symm
  rw [hx2, hy2]
  exact rel_end_to_next_zero P hq hk

theorem upGroupO_chain {r k : ℕ} (hq : 1 ≤ P.q) (hr : 2 ≤ r) (hrα : r ≤ P.q)
    (hk : k < P.d) :
    (upGroupO P r k).IsChain (valRel2 a b) := by
  have hD : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1) :=
    hD_pos P (by omega) (by omega)
  have hDrev_ne : segDrev P (r - 1) k ≠ [] := by
    intro hempty
    have := segDrev_length P (r := r - 1) (k := k)
    rw [hempty] at this
    simp at this
    omega
  have htail_chain : ((segDrev P (r - 1) k).tail).IsChain (valRel2 a b) :=
    (segDrev_chain P hk).tail
  have step1 : (((segDrev P (r - 1) k).tail) ++ (segUrev P r k)).IsChain (valRel2 a b) := by
    refine chain_append2 htail_chain (segUrev_chain P hk (by omega)) ?_
    intro x hx y hy
    have hy2 : y = valOf P r k (cOf P.d P.e k r) := by
      rw [segUrev_head P (by omega)] at hy
      exact (Option.some.inj (Option.mem_def.mp hy)).symm
    have hx2 : x = valOf P (r - 1) k (cOf P.d P.e k (r - 1) + 1) := by
      have hgl : ((segDrev P (r - 1) k).tail).getLast? = (segDrev P (r - 1) k).getLast? := by
        obtain ⟨hd, tl, hdecomp⟩ : ∃ hd tl, segDrev P (r - 1) k = hd :: tl := by
          cases hseg : segDrev P (r - 1) k with
          | nil => exact absurd hseg hDrev_ne
          | cons hd tl => exact ⟨hd, tl, rfl⟩
        rw [hdecomp]
        cases tl with
        | nil =>
          rw [hdecomp] at hx
          simp at hx
        | cons a as => simp [List.getLast?_cons_cons]
      rw [hgl, segDrev_getLast P hD] at hx
      exact (Option.some.inj (Option.mem_def.mp hx)).symm
    rw [hx2, hy2]
    exact rel_E1_up P hq hr hrα hk
  have step2 : (((segDrev P (r - 1) k).tail ++ segUrev P r k) ++
      [valOf P (r + 1) k 0]).IsChain (valRel2 a b) := by
    refine chain_append2 step1 (List.isChain_singleton _) ?_
    intro x hx y hy
    have hne : segUrev P r k ≠ [] := by
      intro hempty
      have := segUrev_length P (r := r) (k := k)
      rw [hempty] at this
      simp at this
      have := cOf_pos (d := P.d) (e := P.e) (k := k) (r := r) (by omega)
      omega
    have hx2 : x = valOf P r k 1 := by
      rw [List.getLast?_append_of_ne_nil _ hne, segUrev_getLast P (by omega)] at hx
      exact (Option.some.inj (Option.mem_def.mp hx)).symm
    have hy2 : y = valOf P (r + 1) k 0 := by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy.symm
    rw [hx2, hy2]
    exact rel_E2_up P hk
  unfold upGroupO
  rw [show (segDrev P (r - 1) k).tail ++ segUrev P r k ++
        [valOf P (r + 1) k 0, valOf P (r + 1) ((k + P.d - P.e) % P.d)
          (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)]
      = (((segDrev P (r - 1) k).tail ++ segUrev P r k) ++ [valOf P (r + 1) k 0]) ++
        [valOf P (r + 1) ((k + P.d - P.e) % P.d)
          (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)] from by
    simp [List.append_assoc]]
  refine chain_append2 step2 (List.isChain_singleton _) ?_
  intro x hx y hy
  have hx2 : x = valOf P (r + 1) k 0 := by
    rw [List.getLast?_append_of_ne_nil _ (by simp : ([valOf P (r + 1) k 0] : List ℕ) ≠ [])] at hx
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    exact hx.symm
  have hy2 : y = valOf P (r + 1) ((k + P.d - P.e) % P.d)
      (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1) := by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    exact hy.symm
  rw [hx2, hy2]
  exact rel_pred_end P hq hk

/-- segUrev 的 tail 在 c>1 时非空且端点同 segUrev。 -/
theorem segUrev_tail_getLast {k : ℕ} (hk : k < P.d) (hc : 1 < cOf P.d P.e k 1) :
    ((segUrev P 1 k).tail).getLast? = some (valOf P 1 k 1) := by
  have hne : segUrev P 1 k ≠ [] := by
    intro hempty
    have hlen := segUrev_length P (r := 1) (k := k)
    rw [hempty] at hlen
    simp at hlen
    omega
  obtain ⟨hd, tl, hdecomp⟩ : ∃ hd tl, segUrev P 1 k = hd :: tl := by
    cases hseg : segUrev P 1 k with
    | nil => exact absurd hseg hne
    | cons hd tl => exact ⟨hd, tl, rfl⟩
  have htl_ne : tl ≠ [] := by
    intro hempty
    have hlen2 := segUrev_length P (r := 1) (k := k)
    rw [hdecomp, hempty] at hlen2
    simp at hlen2
    omega
  have hgl : (segUrev P 1 k).getLast? = some (valOf P 1 k 1) := segUrev_getLast P (by omega)
  rw [hdecomp] at hgl ⊢
  simp only [List.tail_cons] at hgl ⊢
  cases tl with
  | nil => exact absurd rfl htl_ne
  | cons a as =>
    rw [List.getLast?_cons_cons] at hgl
    exact hgl

theorem segUrev_tail_head {k : ℕ} (hc : 1 < cOf P.d P.e k 1) :
    ((segUrev P 1 k).tail).head? = some (valOf P 1 k (cOf P.d P.e k 1 - 1)) := by
  have hlen : (segUrev P 1 k).length = cOf P.d P.e k 1 := segUrev_length P
  have h0 : ((segUrev P 1 k).tail).length = cOf P.d P.e k 1 - 1 := by
    rw [List.length_tail, hlen]
  have hne : (segUrev P 1 k).tail ≠ [] := by
    intro hempty
    rw [hempty] at h0
    simp at h0
    omega
  have hget : (segUrev P 1 k).tail[0]'(by omega) = valOf P 1 k (cOf P.d P.e k 1 - 1) := by
    have h1 : (segUrev P 1 k)[1]'(by omega) = valOf P 1 k (cOf P.d P.e k 1 - 1) := by
      unfold segUrev posSegB valOf
      simp only [List.getElem_map, List.getElem_range]
      have earg : k * P.u + cOf P.d P.e k 1 + P.S - 1
          = k * P.u + (cOf P.d P.e k 1 - 1) + P.S := by omega
      rw [earg]
      have hper : omegaOf P.S a (k * P.u + (cOf P.d P.e k 1 - 1) + P.S)
          = omegaOf P.S a (k * P.u + (cOf P.d P.e k 1 - 1)) := by
        unfold omegaOf
        rw [Nat.add_mul, Nat.add_mul_mod_self_left]
      rw [hper]
    have h2 : (segUrev P 1 k).tail[0]'(by omega) = (segUrev P 1 k)[1]'(by omega) := by
      rw [List.getElem_tail]
    rw [h2, h1]
  have hhead : ((segUrev P 1 k).tail).head? = some ((segUrev P 1 k).tail[0]'(by omega)) := by
    rw [List.head?_eq_getElem?]
    simp [List.getElem?_eq_getElem]
  rw [hhead, hget]

theorem spiralSectorO_chain {k : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q) (hk : k < P.d) :
    (spiralSectorO P k).IsChain (valRel2 a b) := by
  have hD0 : 0 < LkOf P.q P.d P.e k - 2 := hD0_pos P hq2
  have step1 : ((segD0rev P k) ++ [valOf P 1 k (cOf P.d P.e k 1)]).IsChain (valRel2 a b) := by
    refine chain_append2 (segD0rev_chain P hk) (List.isChain_singleton _) ?_
    intro x hx y hy
    have hx2 : x = valOf P 0 k 2 := by
      rw [segD0rev_getLast P hk hD0] at hx
      exact (Option.some.inj (Option.mem_def.mp hx)).symm
    have hy2 : y = valOf P 1 k (cOf P.d P.e k 1) := by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy.symm
    rw [hx2, hy2]
    exact valRel2_symm (a := a) (b := b) (rel_MP_down P hq hk)
  have step2 : (((segD0rev P k) ++ [valOf P 1 k (cOf P.d P.e k 1)]) ++
      (segUrev P 1 k).tail).IsChain (valRel2 a b) := by
    refine chain_append2 step1 ((segUrev_chain P hk (by omega)).tail) ?_
    intro x hx y hy
    have hx2 : x = valOf P 1 k (cOf P.d P.e k 1) := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      exact hx.symm
    by_cases hc1 : cOf P.d P.e k 1 = 1
    · have htail_empty : (segUrev P 1 k).tail = [] := by
        have hlen2 : (segUrev P 1 k).length = 1 := by
          rw [segUrev_length P, hc1]
        have hlen3 : ((segUrev P 1 k).tail).length = 0 := by
          rw [List.length_tail, hlen2]
        exact List.length_eq_zero_iff.mp hlen3
      rw [htail_empty] at hy
      simp at hy
    · have hc : 1 < cOf P.d P.e k 1 := by
        have := cOf_pos (d := P.d) (e := P.e) (k := k) (r := 1) (by omega)
        omega
      have hy2 : y = valOf P 1 k (cOf P.d P.e k 1 - 1) := by
        rw [segUrev_tail_head P hc] at hy
        exact (Option.some.inj (Option.mem_def.mp hy)).symm
      rw [hx2, hy2]
      have hsucc := omegaOf_succ_rel (S := P.S) (a := a) (b := b)
        (t := k * P.u + (cOf P.d P.e k 1 - 1)) P.hSpos P.hS
      have earg : k * P.u + (cOf P.d P.e k 1 - 1) + 1 = k * P.u + cOf P.d P.e k 1 := by omega
      rw [earg] at hsucc
      have hlt1 : omegaOf P.S a (k * P.u + (cOf P.d P.e k 1 - 1)) < P.S := omegaOf_lt P.hSpos
      have hlt2 : omegaOf P.S a (k * P.u + cOf P.d P.e k 1) < P.S := omegaOf_lt P.hSpos
      unfold valOf
      unfold valRel2 at hsucc ⊢
      have hS_exp : P.S = a + b := P.hS
      rcases hsucc with hh | hh | hh | hh
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
  have hx_step2 : ∀ x ∈ (((segD0rev P k) ++ [valOf P 1 k (cOf P.d P.e k 1)]) ++
      (segUrev P 1 k).tail).getLast?, x = valOf P 1 k 1 := by
    intro x hx
    by_cases hne : (segUrev P 1 k).tail ≠ []
    · have hc : 1 < cOf P.d P.e k 1 := by
        have hlen2 : ((segUrev P 1 k).tail).length = cOf P.d P.e k 1 - 1 := by
          rw [List.length_tail, segUrev_length P]
        have hpos : 0 < ((segUrev P 1 k).tail).length := List.length_pos_of_ne_nil hne
        have hcpos : 1 ≤ cOf P.d P.e k 1 := cOf_pos (by omega)
        omega
      rw [List.getLast?_append_of_ne_nil _ hne, segUrev_tail_getLast P hk hc] at hx
      exact (Option.some.inj (Option.mem_def.mp hx)).symm
    · push Not at hne
      have hc1 : cOf P.d P.e k 1 = 1 := by
        have hlen2 : ((segUrev P 1 k).tail).length = cOf P.d P.e k 1 - 1 := by
          rw [List.length_tail, segUrev_length P]
        rw [hne] at hlen2
        simp at hlen2
        have hcpos : 1 ≤ cOf P.d P.e k 1 := cOf_pos (by omega)
        omega
      rw [hne] at hx
      simp only [List.append_nil] at hx
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      rw [hc1] at hx
      exact hx.symm
  have step3 : ((((segD0rev P k) ++ [valOf P 1 k (cOf P.d P.e k 1)]) ++
        (segUrev P 1 k).tail) ++ [valOf P 1 k 0]).IsChain (valRel2 a b) := by
    refine chain_append2 step2 (List.isChain_singleton _) ?_
    intro x hx y hy
    have hx2 : x = valOf P 1 k 1 := hx_step2 x hx
    have hy2 : y = valOf P 1 k 0 := by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy.symm
    rw [hx2, hy2]
    exact rel_new_h P hk
  have step4 : (((((segD0rev P k) ++ [valOf P 1 k (cOf P.d P.e k 1)]) ++
        (segUrev P 1 k).tail) ++ [valOf P 1 k 0]) ++ [valOf P 0 k 1]).IsChain (valRel2 a b) := by
    refine chain_append2 step3 (List.isChain_singleton _) ?_
    intro x hx y hy
    have hx2 : x = valOf P 1 k 0 := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      exact hx.symm
    have hy2 : y = valOf P 0 k 1 := by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy.symm
    rw [hx2, hy2]
    exact valRel2_symm (a := a) (b := b) (rel_E2_up P (r := 0) hk)
  have step5 : ((((((segD0rev P k) ++ [valOf P 1 k (cOf P.d P.e k 1)]) ++
        (segUrev P 1 k).tail) ++ [valOf P 1 k 0]) ++ [valOf P 0 k 1]) ++
        [valOf P 0 k 0]).IsChain (valRel2 a b) := by
    refine chain_append2 step4 (List.isChain_singleton _) ?_
    intro x hx y hy
    have hx2 : x = valOf P 0 k 1 := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      exact hx.symm
    have hy2 : y = valOf P 0 k 0 := by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy.symm
    rw [hx2, hy2]
    exact rel_h_down P hk
  unfold spiralSectorO
  have hgoal : segD0rev P k ++ [valOf P 1 k (cOf P.d P.e k 1)] ++ (segUrev P 1 k).tail ++
        [valOf P 1 k 0, valOf P 0 k 1, valOf P 0 k 0,
          valOf P 0 ((k + P.d - P.e) % P.d) (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)]
      = (segD0rev P k ++ [valOf P 1 k (cOf P.d P.e k 1)] ++ (segUrev P 1 k).tail ++
          [valOf P 1 k 0] ++ [valOf P 0 k 1] ++ [valOf P 0 k 0]) ++
        [valOf P 0 ((k + P.d - P.e) % P.d) (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hgoal]
  refine chain_append2 step5 (List.isChain_singleton _) ?_
  intro x hx y hy
  have hx2 : x = valOf P 0 k 0 := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    exact hx.symm
  have hy2 : y = valOf P 0 ((k + P.d - P.e) % P.d)
      (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1) := by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    exact hy.symm
  rw [hx2, hy2]
  exact rel_pred_end P hq hk

theorem spiralSector0O_chain {K0 : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hK0lt : K0 < P.d) (hK0 : K0 = P.d - P.e) :
    (spiralSector0O P K0).IsChain (valRel2 a b) := by
  have hk0 : (0 : ℕ) < P.d := P.hdpos
  have hD0 : 0 < LkOf P.q P.d P.e 0 - 2 := hD0_pos P hq2
  have step1 : ((((segD0rev P 0).tail) ++ [valOf P 1 0 (cOf P.d P.e 0 1)]) ++
      ((segUrev P 1 0).tail)).IsChain (valRel2 a b) := by
    have htail_chain : ((segD0rev P 0).tail).IsChain (valRel2 a b) :=
      (segD0rev_chain P hk0).tail
    have step0 : (((segD0rev P 0).tail) ++ [valOf P 1 0 (cOf P.d P.e 0 1)]).IsChain (valRel2 a b) := by
      refine chain_append2 htail_chain (List.isChain_singleton _) ?_
      intro x hx y hy
      have hx2 : x = valOf P 0 0 2 := by
        have hne : (segD0rev P 0).tail ≠ [] := by
          intro hempty
          have hlen2 : ((segD0rev P 0).tail).length = LkOf P.q P.d P.e 0 - 3 := by
            rw [List.length_tail, segD0rev_length P]
            have h1 : 2 ≤ LkOf P.q P.d P.e 0 := LkOf_ge_two (by omega)
            omega
          rw [hempty] at hlen2
          simp at hlen2
          have hLk : LkOf P.q P.d P.e 0 = 2 * P.q + 1 ∨ LkOf P.q P.d P.e 0 = 2 * P.q + 3 :=
            LkOf_cases
          omega
        have hgl : ((segD0rev P 0).tail).getLast? = (segD0rev P 0).getLast? := by
          obtain ⟨hd, tl, hdecomp⟩ : ∃ hd tl, segD0rev P 0 = hd :: tl := by
            cases hseg : segD0rev P 0 with
            | nil =>
              have hlen := segD0rev_length P (k := 0)
              rw [hseg] at hlen
              simp at hlen
              omega
            | cons hd tl => exact ⟨hd, tl, rfl⟩
          rw [hdecomp]
          cases tl with
          | nil =>
            rw [hdecomp] at hx
            simp at hx
          | cons a as => simp [List.getLast?_cons_cons]
        rw [hgl, segD0rev_getLast P hk0 hD0] at hx
        exact (Option.some.inj (Option.mem_def.mp hx)).symm
      have hy2 : y = valOf P 1 0 (cOf P.d P.e 0 1) := by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact hy.symm
      rw [hx2, hy2]
      exact valRel2_symm (a := a) (b := b) (rel_MP_down P hq hk0)
    refine chain_append2 step0 ((segUrev_chain P (r := 1) (k := 0) hk0 (by omega)).tail) ?_
    intro x hx y hy
    have hx2 : x = valOf P 1 0 (cOf P.d P.e 0 1) := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      exact hx.symm
    by_cases hc1 : cOf P.d P.e 0 1 = 1
    · have htail_empty : (segUrev P 1 0).tail = [] := by
        have hlen2 : (segUrev P 1 0).length = 1 := by
          rw [segUrev_length P, hc1]
        have hlen3 : ((segUrev P 1 0).tail).length = 0 := by
          rw [List.length_tail, hlen2]
        exact List.length_eq_zero_iff.mp hlen3
      rw [htail_empty] at hy
      simp at hy
    · have hc : 1 < cOf P.d P.e 0 1 := by
        have := cOf_pos (d := P.d) (e := P.e) (k := 0) (r := 1) (by omega)
        omega
      have hy2 : y = valOf P 1 0 (cOf P.d P.e 0 1 - 1) := by
        rw [segUrev_tail_head P hc] at hy
        exact (Option.some.inj (Option.mem_def.mp hy)).symm
      rw [hx2, hy2]
      have hsucc := omegaOf_succ_rel (S := P.S) (a := a) (b := b)
        (t := 0 * P.u + (cOf P.d P.e 0 1 - 1)) P.hSpos P.hS
      have earg : 0 * P.u + (cOf P.d P.e 0 1 - 1) + 1 = 0 * P.u + cOf P.d P.e 0 1 := by omega
      rw [earg] at hsucc
      have hlt1 : omegaOf P.S a (0 * P.u + (cOf P.d P.e 0 1 - 1)) < P.S := omegaOf_lt P.hSpos
      have hlt2 : omegaOf P.S a (0 * P.u + cOf P.d P.e 0 1) < P.S := omegaOf_lt P.hSpos
      unfold valOf
      unfold valRel2 at hsucc ⊢
      have hS_exp : P.S = a + b := P.hS
      rcases hsucc with hh | hh | hh | hh
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
  have hx_step1 : ∀ x ∈ ((((segD0rev P 0).tail) ++ [valOf P 1 0 (cOf P.d P.e 0 1)]) ++
      (segUrev P 1 0).tail).getLast?, x = valOf P 1 0 1 := by
    intro x hx
    by_cases hne : (segUrev P 1 0).tail ≠ []
    · have hc : 1 < cOf P.d P.e 0 1 := by
        have hlen2 : ((segUrev P 1 0).tail).length = cOf P.d P.e 0 1 - 1 := by
          rw [List.length_tail, segUrev_length P]
        have hpos : 0 < ((segUrev P 1 0).tail).length := List.length_pos_of_ne_nil hne
        have hcpos : 1 ≤ cOf P.d P.e 0 1 := cOf_pos (by omega)
        omega
      rw [List.getLast?_append_of_ne_nil _ hne, segUrev_tail_getLast P hk0 hc] at hx
      exact (Option.some.inj (Option.mem_def.mp hx)).symm
    · push Not at hne
      have hc1 : cOf P.d P.e 0 1 = 1 := by
        have hlen2 : ((segUrev P 1 0).tail).length = cOf P.d P.e 0 1 - 1 := by
          rw [List.length_tail, segUrev_length P]
        rw [hne] at hlen2
        simp at hlen2
        have hcpos : 1 ≤ cOf P.d P.e 0 1 := cOf_pos (by omega)
        omega
      rw [hne] at hx
      simp only [List.append_nil] at hx
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      rw [hc1] at hx
      exact hx.symm
  have step2 : (((((segD0rev P 0).tail) ++ [valOf P 1 0 (cOf P.d P.e 0 1)]) ++
        (segUrev P 1 0).tail) ++ [valOf P 2 0 0]).IsChain (valRel2 a b) := by
    refine chain_append2 step1 (List.isChain_singleton _) ?_
    intro x hx y hy
    have hx2 : x = valOf P 1 0 1 := hx_step1 x hx
    have hy2 : y = valOf P 2 0 0 := by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy.symm
    rw [hx2, hy2]
    exact rel_E2_up P (r := 1) hk0
  unfold spiralSector0O
  have hgoal : (segD0rev P 0).tail ++ [valOf P 1 0 (cOf P.d P.e 0 1)] ++ (segUrev P 1 0).tail ++
        [valOf P 2 0 0, valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1)]
      = ((((segD0rev P 0).tail ++ [valOf P 1 0 (cOf P.d P.e 0 1)]) ++ (segUrev P 1 0).tail) ++
          [valOf P 2 0 0]) ++ [valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1)] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hgoal]
  refine chain_append2 step2 (List.isChain_singleton _) ?_
  intro x hx y hy
  have hx2 : x = valOf P 2 0 0 := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    exact hx.symm
  have hy2 : y = valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1) := by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    exact hy.symm
  rw [hx2, hy2]
  have hmod0 : (0 + P.e) % P.d = P.e := by
    have hed : P.e < P.d := P.hed
    simp [Nat.mod_eq_of_lt hed]
  have hK0e : (K0 + P.e) % P.d = 0 := by
    have hed : P.e < P.d := P.hed
    have e1 : K0 + P.e = P.d := by omega
    rw [e1, Nat.mod_self]
  have h := rel_bottom_cont P hq hK0lt
  rw [hK0e] at h
  unfold valRel2 at h ⊢
  rcases h with h1 | h1 | h1 | h1
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- JGs 步进：`JGs d e (i+1) = (JGs d e i + (d-e)) % d`。 -/
theorem JGs_succ {d e i : ℕ} (hdpos : 0 < d) (he1 : 1 ≤ e) :
    JGs d e (i + 1) = (JGs d e i + (d - e)) % d := by
  unfold JGs
  have h1 : (d - e) + (i + 1) * (d - e) = ((d - e) + i * (d - e)) + (d - e) := by ring
  rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show d - e < d by omega)]

/-- JGs 0 = d-e。 -/
theorem JGs_zero {d e : ℕ} : JGs d e 0 = (d - e) % d := by
  unfold JGs
  simp

/-- spiralSectorO 首点。 -/
theorem spiralSectorO_head {k : ℕ} (hk : k < P.d) (hpos : 0 < LkOf P.q P.d P.e k - 2) :
    (spiralSectorO P k).head? = some (valOf P 0 k (LkOf P.q P.d P.e k - 1)) := by
  unfold spiralSectorO
  have hne : segD0rev P k ≠ [] := by
    intro hempty
    have hlen := segD0rev_length P (k := k)
    rw [hempty] at hlen
    simp at hlen
    omega
  simp only [List.append_assoc] 
  rw [List.head?_append_of_ne_nil _ hne]
  exact segD0rev_head P hk hpos

/-- spiralSectorO 末点。 -/
theorem spiralSectorO_getLast {k : ℕ} (hk : k < P.d) :
    (spiralSectorO P k).getLast? =
      some (valOf P 0 ((k + P.d - P.e) % P.d)
        (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)) := by
  unfold spiralSectorO
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  simp

/-- segD0rev 的 tail 首点：`(0,k,Lk-2)`（Lk≥4 时）。 -/
theorem segD0rev_tail_head {k : ℕ} (hpos : 1 < LkOf P.q P.d P.e k - 2) :
    ((segD0rev P k).tail).head? = some (valOf P 0 k (LkOf P.q P.d P.e k - 2)) := by
  have hget1 : (segD0rev P k)[1]'(by
      have hlen := segD0rev_length P (k := k)
      omega) = valOf P 0 k (LkOf P.q P.d P.e k - 2) := by
    unfold segD0rev posSegB valOf
    simp only [List.getElem_map, List.getElem_range]
    have earg : k * P.u + LkOf P.q P.d P.e k - 1 + P.S - 1
        = k * P.u + (LkOf P.q P.d P.e k - 2) + P.S := by omega
    rw [earg]
    have hper : omegaOf P.S a (k * P.u + (LkOf P.q P.d P.e k - 2) + P.S)
        = omegaOf P.S a (k * P.u + (LkOf P.q P.d P.e k - 2)) := by
      unfold omegaOf
      rw [Nat.add_mul, Nat.add_mul_mod_self_left]
    rw [hper]
  have hget0 : ((segD0rev P k).tail)[0]'(by
      have hlen := segD0rev_length P (k := k)
      rw [List.length_tail, hlen]
      omega) = valOf P 0 k (LkOf P.q P.d P.e k - 2) := by
    have h2 : ((segD0rev P k).tail)[0]'(by
        have hlen := segD0rev_length P (k := k)
        rw [List.length_tail, hlen]
        omega) = (segD0rev P k)[1]'(by
        have hlen := segD0rev_length P (k := k)
        omega) := by
      rw [List.getElem_tail]
    rw [h2, hget1]
  have hhead : ((segD0rev P k).tail).head?
      = some (((segD0rev P k).tail)[0]'(by
        have hlen := segD0rev_length P (k := k)
        rw [List.length_tail, hlen]
        omega)) := by
    rw [List.head?_eq_getElem?]
    simp [List.getElem?_eq_getElem]
  rw [hhead, hget0]

/-! ## bottomOddO 与 excursionO 的链 -/

/-- flatMap 的 head?：首块非空时等于首块 head?。 -/
theorem flatMap_head {f : ℕ → List ℕ} {n : ℕ} (hn : 0 < n) (hne : ∀ i, i < n → f i ≠ []) :
    ((List.range n).flatMap f).head? = (f 0).head? := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp [List.range_succ]
    · rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_singleton]
      rw [List.head?_append_of_ne_nil _ (by
        intro hempty
        have hmem : f 0 ⊆ (List.range n).flatMap f := by
          intro v hv
          rw [List.mem_flatMap]
          exact ⟨0, List.mem_range.mpr (by omega), hv⟩
        rw [hempty] at hmem
        have hne0 := hne 0 (by omega)
        obtain ⟨v, hv⟩ : ∃ v, v ∈ f 0 := by
          cases hfh : f 0 with
          | nil => exact absurd hfh hne0
          | cons hd tl => exact ⟨hd, by simp [hfh]⟩
        have := hmem hv
        simp at this)]
      exact ih (by omega) (fun i hi => hne i (by omega))

/-- flatMap 的 getLast?：末块非空时等于末块 getLast?。 -/
theorem flatMap_getLast {f : ℕ → List ℕ} {n : ℕ} (hn : 0 < n) (hne : ∀ i, i < n → f i ≠ []) :
    ((List.range n).flatMap f).getLast? = (f (n - 1)).getLast? := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h1 : n + 1 - 1 = n := by omega
    rw [h1, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_singleton]
    exact List.getLast?_append_of_ne_nil _ (hne n (by omega))

/-- spiralSectorO 的 tail 非空（q≥2）。 -/
theorem spiralSectorO_tail_ne {k : ℕ} (hq2 : 2 ≤ P.q) (hk : k < P.d) :
    (spiralSectorO P k).tail ≠ [] := by
  intro hempty
  have hlen : (spiralSectorO P k).tail.length = 0 := by
    rw [hempty]; simp
  have hlen2 : (spiralSectorO P k).length = 1 := by
    have h1 : ((spiralSectorO P k).tail).length = (spiralSectorO P k).length - 1 := by
      rw [List.length_tail]
    have hpos_len : 0 < (spiralSectorO P k).length := by
      have hmem : valOf P 0 k (LkOf P.q P.d P.e k - 1) ∈ spiralSectorO P k := by
        unfold spiralSectorO
        apply List.mem_append_left
        apply List.mem_append_left
        have hh := segD0rev_head P hk (hD0_pos P hq2)
        have hmem_head : valOf P 0 k (LkOf P.q P.d P.e k - 1) ∈ (segD0rev P k).head? := by
          rw [hh]
          exact Option.mem_some_self _
        have hcons := List.eq_cons_of_mem_head? hmem_head
        rw [hcons]
        exact List.mem_cons_self
      exact List.length_pos_of_mem hmem
    omega
  unfold spiralSectorO at hlen2
  simp only [List.length_append, segD0rev_length, segUrev_length, List.length_tail,
    List.length_cons, List.length_nil] at hlen2
  have h1 : 0 < LkOf P.q P.d P.e k - 2 := hD0_pos P hq2
  have h2 : 1 ≤ cOf P.d P.e k 1 := cOf_pos (by omega)
  omega

/-- 长螺旋主体 flatMap 的链（归纳）。前提：q≥2 站立。 -/
theorem spiralFlat_chain {n : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hn : n ≤ P.d - 2) :
    (((List.range n).flatMap (fun i => (spiralSectorO P (JGs P.d P.e (i + 1))).tail))).IsChain
      (valRel2 a b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n ≤ P.d - 2 := by omega
    have hih := ih hn'
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_singleton]
    refine chain_append2 hih (spiralSectorO_chain P hq hq2 (JGs_lt P.hdpos)).tail ?_
    · intro x hx y hy
      have hk_next : JGs P.d P.e (n + 1 + 1) < P.d := JGs_lt P.hdpos
      have hk_cur : JGs P.d P.e (n + 1) < P.d := JGs_lt P.hdpos
      have hpos_next : 0 < LkOf P.q P.d P.e (JGs P.d P.e (n + 1 + 1)) - 2 := hD0_pos P hq2
      have hpos1 : 1 < LkOf P.q P.d P.e (JGs P.d P.e (n + 1 + 1)) - 2 := by
        rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := JGs P.d P.e (n + 1 + 1)) with h | h <;> omega
      have hstep : JGs P.d P.e (n + 1 + 1) = (JGs P.d P.e (n + 1) + P.d - P.e) % P.d := by
        have h := JGs_succ (d := P.d) (e := P.e) (i := n + 1) P.hdpos P.he1
        have h2 : (JGs P.d P.e (n + 1) + (P.d - P.e)) % P.d
            = (JGs P.d P.e (n + 1) + P.d - P.e) % P.d := by
          have hed : P.e < P.d := P.hed
          have heq : JGs P.d P.e (n + 1) + (P.d - P.e) = JGs P.d P.e (n + 1) + P.d - P.e := by omega
          rw [heq]
        rw [h2] at h
        exact h
      have hx2 : x = valOf P 0 (JGs P.d P.e (n + 1))
          (LkOf P.q P.d P.e (JGs P.d P.e (n + 1)) - 1) := by
        by_cases hn0 : n = 0
        · subst hn0
          simp only [List.range_zero, List.flatMap_nil, List.nil_append] at hx
          simp at hx
        · have hgl := flatMap_getLast (f := fun i => (spiralSectorO P (JGs P.d P.e (i + 1))).tail)
            (n := n) (by omega) (fun i _ => spiralSectorO_tail_ne P hq2 (JGs_lt P.hdpos))
          have hlast_eq : (n - 1) + 1 = n := by omega
          rw [hgl, hlast_eq] at hx
          have hgl2 : ((spiralSectorO P (JGs P.d P.e n)).tail).getLast?
              = (spiralSectorO P (JGs P.d P.e n)).getLast? := by
            have hne : spiralSectorO P (JGs P.d P.e n) ≠ [] := by
              intro hempty
              have := spiralSectorO_tail_ne P hq2 (k := JGs P.d P.e n) (JGs_lt P.hdpos)
              rw [hempty] at this
              simp at this
            obtain ⟨hd, tl, hdecomp⟩ : ∃ hd tl, spiralSectorO P (JGs P.d P.e n) = hd :: tl := by
              cases hseg : spiralSectorO P (JGs P.d P.e n) with
              | nil => exact absurd hseg hne
              | cons hd tl => exact ⟨hd, tl, rfl⟩
            rw [hdecomp]
            cases tl with
            | nil =>
              rw [hdecomp] at hx
              simp at hx
            | cons a as => simp [List.getLast?_cons_cons]
          rw [hgl2, spiralSectorO_getLast P (JGs_lt P.hdpos)] at hx
          have hstepn : JGs P.d P.e (n + 1) = (JGs P.d P.e n + P.d - P.e) % P.d := by
            have h := JGs_succ (d := P.d) (e := P.e) (i := n) P.hdpos P.he1
            have h2 : (JGs P.d P.e n + (P.d - P.e)) % P.d
                = (JGs P.d P.e n + P.d - P.e) % P.d := by
              have hed : P.e < P.d := P.hed
              have heq : JGs P.d P.e n + (P.d - P.e) = JGs P.d P.e n + P.d - P.e := by omega
              rw [heq]
            rw [h2] at h
            exact h
          rw [← hstepn] at hx
          exact (Option.some.inj (Option.mem_def.mp hx)).symm
      have hy2 : y = valOf P 0 (JGs P.d P.e (n + 1))
          (LkOf P.q P.d P.e (JGs P.d P.e (n + 1)) - 2) := by
        have hhead : ((spiralSectorO P (JGs P.d P.e (n + 1))).tail).head?
            = some (valOf P 0 (JGs P.d P.e (n + 1))
              (LkOf P.q P.d P.e (JGs P.d P.e (n + 1)) - 2)) := by
          unfold spiralSectorO
          obtain ⟨hd, tl, hdecomp⟩ : ∃ hd tl, segD0rev P (JGs P.d P.e (n + 1)) = hd :: tl := by
            cases hseg : segD0rev P (JGs P.d P.e (n + 1)) with
            | nil =>
              have hlen := segD0rev_length P (k := JGs P.d P.e (n + 1))
              rw [hseg] at hlen
              simp at hlen
              have hpos : 0 < LkOf P.q P.d P.e (JGs P.d P.e (n + 1)) - 2 := hD0_pos P hq2
              omega
            | cons hd tl => exact ⟨hd, tl, rfl⟩
          have htl_ne : tl ≠ [] := by
            intro hempty
            have hlen := segD0rev_length P (k := JGs P.d P.e (n + 1))
            rw [hdecomp, hempty] at hlen
            simp at hlen
            have hpos : 1 < LkOf P.q P.d P.e (JGs P.d P.e (n + 1)) - 2 := by
              rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := JGs P.d P.e (n + 1)) with h | h <;> omega
            omega
          rw [hdecomp]
          simp only [List.cons_append, List.tail_cons, List.append_assoc]
          rw [List.head?_append_of_ne_nil _ htl_ne]
          have htl_head : tl.head? = some (valOf P 0 (JGs P.d P.e (n + 1))
              (LkOf P.q P.d P.e (JGs P.d P.e (n + 1)) - 2)) := by
            have hpos1' : 1 < LkOf P.q P.d P.e (JGs P.d P.e (n + 1)) - 2 := by
              rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := JGs P.d P.e (n + 1)) with h | h <;> omega
            have h1 := segD0rev_tail_head P (k := JGs P.d P.e (n + 1)) hpos1'
            rw [hdecomp] at h1
            simpa using h1
          exact htl_head
        rw [hhead] at hy
        exact (Option.some.inj (Option.mem_def.mp hy)).symm
      rw [hx2, hy2]
      have hsucc := omegaOf_succ_rel (S := P.S) (a := a) (b := b)
        (t := (JGs P.d P.e (n + 1)) * P.u + (LkOf P.q P.d P.e (JGs P.d P.e (n + 1)) - 2)) P.hSpos P.hS
      have earg : (JGs P.d P.e (n + 1)) * P.u + (LkOf P.q P.d P.e (JGs P.d P.e (n + 1)) - 2) + 1
          = (JGs P.d P.e (n + 1)) * P.u + (LkOf P.q P.d P.e (JGs P.d P.e (n + 1)) - 1) := by
        have h1 : 0 < LkOf P.q P.d P.e (JGs P.d P.e (n + 1)) - 2 := hD0_pos P hq2
        omega
      rw [earg] at hsucc
      unfold valOf
      unfold valRel2 at hsucc ⊢
      have hS_exp : P.S = a + b := P.hS
      rcases hsucc with hh | hh | hh | hh
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))

theorem bottomOddO_chain {K0 : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q) (hK0lt : K0 < P.d) :
    (bottomOddO P K0).IsChain (valRel2 a b) := by
  by_cases hss : (K0 + P.e) % P.d = 0
  · have hK0eq : K0 = P.d - P.e := by
      have hed : P.e < P.d := P.hed
      have h1 : K0 + P.e < 2 * P.d := by
        have h2 : K0 < P.d := hK0lt
        omega
      have h2m : (K0 + P.e) % P.d = K0 + P.e ∨ (K0 + P.e) % P.d = K0 + P.e - P.d := by
        by_cases hbig : P.d ≤ K0 + P.e
        · right
          rw [Nat.mod_eq_sub_mod hbig]
          have hlt : K0 + P.e - P.d < P.d := by omega
          rw [Nat.mod_eq_of_lt hlt]
        · left
          rw [Nat.mod_eq_of_lt (by omega)]
      have he1 : 1 ≤ P.e := P.he1
      rcases h2m with h | h
      · have hcontra : K0 + P.e = 0 := by omega
        omega
      · have hdvd : P.d ∣ K0 + P.e := Nat.dvd_of_mod_eq_zero hss
        have hpos_sum : 0 < K0 + P.e := by omega
        have hlt_sum : K0 + P.e < 2 * P.d := h1
        have heq2 : K0 + P.e = P.d := by
          obtain ⟨t, ht⟩ := hdvd
          have ht1 : t = 1 := by
            have hpos2 : 0 < K0 + P.e := hpos_sum
            rw [ht] at hpos2 hlt_sum
            have hdpos : 0 < P.d := P.hdpos
            have htpos : 0 < t := by
              by_cases ht0 : t = 0
              · subst ht0; simp at hpos2
              · omega
            have htd : t < 2 := by
              by_contra hcon
              push Not at hcon
              have hd2 : P.d * 2 ≤ P.d * t := Nat.mul_le_mul_left P.d hcon
              omega
            omega
          rw [ht1] at ht
          omega
        omega
    have hk0 : (0 : ℕ) < P.d := P.hdpos
    have hpartial : ([valOf P 1 0 0, valOf P 0 0 1, valOf P 0 0 0] : List ℕ).IsChain (valRel2 a b) := by
      have hstep1 : ([valOf P 1 0 0, valOf P 0 0 1] : List ℕ).IsChain (valRel2 a b) := by
        refine chain_append2 (List.isChain_singleton _) (List.isChain_singleton _) ?_
        intro x hx y hy
        have hx2 : x = valOf P 1 0 0 := by
          simp only [List.head?_cons, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
          exact hx.symm
        have hy2 : y = valOf P 0 0 1 := by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          exact hy.symm
        rw [hx2, hy2]
        exact valRel2_symm (a := a) (b := b) (rel_E2_up P (r := 0) hk0)
      refine chain_append2 hstep1 (List.isChain_singleton _) ?_
      intro x hx y hy
      have hx2 : x = valOf P 0 0 1 := by
        simp only [List.getLast?_cons, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        exact hx.symm
      have hy2 : y = valOf P 0 0 0 := by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact hy.symm
      rw [hx2, hy2]
      exact rel_h_down P hk0
    have hJ0 : JGs P.d P.e 0 = K0 := by
      rw [JGs_zero]
      by_cases hd0 : P.d - P.e < P.d
      · rw [Nat.mod_eq_of_lt hd0, hK0eq]
      · have hed : P.e < P.d := P.hed
        have he1 : 1 ≤ P.e := P.he1
        omega
    have step_first : (([valOf P 1 0 0, valOf P 0 0 1, valOf P 0 0 0] : List ℕ) ++
        spiralSectorO P (JGs P.d P.e 0)).IsChain (valRel2 a b) := by
      refine chain_append2 hpartial (spiralSectorO_chain P hq hq2 (JGs_lt P.hdpos)) ?_
      intro x hx y hy
      have hx2 : x = valOf P 0 0 0 := by
        have hgl : ([valOf P 1 0 0, valOf P 0 0 1, valOf P 0 0 0] : List ℕ).getLast?
            = some (valOf P 0 0 0) := rfl
        rw [hgl] at hx
        exact (Option.some.inj (Option.mem_def.mp hx)).symm
      have hy2 : y = valOf P 0 (JGs P.d P.e 0) (LkOf P.q P.d P.e (JGs P.d P.e 0) - 1) := by
        have hpos : 0 < LkOf P.q P.d P.e (JGs P.d P.e 0) - 2 := hD0_pos P hq2
        rw [spiralSectorO_head P (JGs_lt P.hdpos) hpos] at hy
        exact (Option.some.inj (Option.mem_def.mp hy)).symm
      rw [hx2, hy2, hJ0, hK0eq]
      have h := rel_end_to_next_zero P hq (r := 0) (k := P.d - P.e) (by
        have hed : P.e < P.d := P.hed
        have he1 : 1 ≤ P.e := P.he1
        omega)
      have hmod0 : (P.d - P.e + P.e) % P.d = 0 := by
        have hed : P.e < P.d := P.hed
        have e1 : P.d - P.e + P.e = P.d := by omega
        rw [e1, Nat.mod_self]
      rw [hmod0] at h
      exact valRel2_symm (a := a) (b := b) h
    have step_flat : ((([valOf P 1 0 0, valOf P 0 0 1, valOf P 0 0 0] : List ℕ) ++
          spiralSectorO P (JGs P.d P.e 0)) ++
        ((List.range (P.d - 2)).flatMap (fun i => (spiralSectorO P (JGs P.d P.e (i + 1))).tail))).IsChain
        (valRel2 a b) := by
      refine chain_append2 step_first (spiralFlat_chain P hq hq2 (by omega)) ?_
      intro x hx y hy
      have hx2 : x = valOf P 0 ((JGs P.d P.e 0 + P.d - P.e) % P.d)
          (LkOf P.q P.d P.e ((JGs P.d P.e 0 + P.d - P.e) % P.d) - 1) := by
        have hne_sec : spiralSectorO P (JGs P.d P.e 0) ≠ [] := by
          intro hempty
          have := spiralSectorO_tail_ne P hq2 (k := JGs P.d P.e 0) (JGs_lt P.hdpos)
          rw [hempty] at this
          simp at this
        rw [List.getLast?_append_of_ne_nil _ hne_sec, spiralSectorO_getLast P (JGs_lt P.hdpos)] at hx
        exact (Option.some.inj (Option.mem_def.mp hx)).symm
      have hy2 : y = valOf P 0 (JGs P.d P.e 1)
          (LkOf P.q P.d P.e (JGs P.d P.e 1) - 2) := by
        by_cases hd2 : P.d - 2 = 0
        · rw [hd2] at hy
          simp at hy
        · have hhead := flatMap_head (f := fun i => (spiralSectorO P (JGs P.d P.e (i + 1))).tail) (n := P.d - 2) (by omega) (fun i _ => spiralSectorO_tail_ne P hq2 (JGs_lt P.hdpos))

          rw [hhead] at hy
          have hpos1 : 1 < LkOf P.q P.d P.e (JGs P.d P.e 1) - 2 := by
            rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := JGs P.d P.e 1) with h | h
            · rw [h]; omega
            · rw [h]; omega
          have hhead2 : ((spiralSectorO P (JGs P.d P.e 1)).tail).head?
            = some (valOf P 0 (JGs P.d P.e 1) (LkOf P.q P.d P.e (JGs P.d P.e 1) - 2)) := by
            unfold spiralSectorO
            obtain ⟨hd, tl, hdecomp⟩ : ∃ hd tl, segD0rev P (JGs P.d P.e 1) = hd :: tl := by
              cases hseg : segD0rev P (JGs P.d P.e 1) with
              | nil =>
                have hlen := segD0rev_length P (k := JGs P.d P.e 1)
                rw [hseg] at hlen
                simp at hlen
                have hpos : 0 < LkOf P.q P.d P.e (JGs P.d P.e 1) - 2 := by omega
                omega
              | cons hd tl => exact ⟨hd, tl, rfl⟩
            have htl_ne : tl ≠ [] := by
              intro hempty
              have hlen := segD0rev_length P (k := JGs P.d P.e 1)
              rw [hdecomp, hempty] at hlen
              simp at hlen
              omega
            rw [hdecomp]
            simp only [List.cons_append, List.tail_cons, List.append_assoc]
            rw [List.head?_append_of_ne_nil _ htl_ne]
            have h1 := segD0rev_tail_head P (k := JGs P.d P.e 1) hpos1
            rw [hdecomp] at h1
            simpa using h1
          rw [hhead2] at hy
          exact (Option.some.inj (Option.mem_def.mp hy)).symm
      have hstep01 : JGs P.d P.e 1 = (JGs P.d P.e 0 + P.d - P.e) % P.d := by
        have h := JGs_succ (d := P.d) (e := P.e) (i := 0) P.hdpos P.he1
        have h2 : (JGs P.d P.e 0 + (P.d - P.e)) % P.d
            = (JGs P.d P.e 0 + P.d - P.e) % P.d := by
          have hed : P.e < P.d := P.hed
          have heq : JGs P.d P.e 0 + (P.d - P.e) = JGs P.d P.e 0 + P.d - P.e := by omega
          rw [heq]
        rw [h2] at h
        exact h
      rw [hx2, hy2]
      rw [← hstep01]
      have hsucc := omegaOf_succ_rel (S := P.S) (a := a) (b := b)
        (t := (JGs P.d P.e 1) * P.u + (LkOf P.q P.d P.e (JGs P.d P.e 1) - 2)) P.hSpos P.hS
      have earg : (JGs P.d P.e 1) * P.u + (LkOf P.q P.d P.e (JGs P.d P.e 1) - 2) + 1
          = (JGs P.d P.e 1) * P.u + (LkOf P.q P.d P.e (JGs P.d P.e 1) - 1) := by
        have h1 : 0 < LkOf P.q P.d P.e (JGs P.d P.e 1) - 2 := hD0_pos P hq2
        omega
      rw [earg] at hsucc
      unfold valOf
      unfold valRel2 at hsucc ⊢
      have hS_exp : P.S = a + b := P.hS
      rcases hsucc with hh | hh | hh | hh
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    unfold bottomOddO
    rw [if_pos hss]
    have hgoal : [valOf P 1 0 0, valOf P 0 0 1, valOf P 0 0 0] ++
          spiralSectorO P (JGs P.d P.e 0) ++
          (List.range (P.d - 2)).flatMap (fun i => (spiralSectorO P (JGs P.d P.e (i + 1))).tail) ++
          spiralSector0O P K0
        = ((([valOf P 1 0 0, valOf P 0 0 1, valOf P 0 0 0] ++
            spiralSectorO P (JGs P.d P.e 0)) ++
          (List.range (P.d - 2)).flatMap (fun i => (spiralSectorO P (JGs P.d P.e (i + 1))).tail)) ++
          spiralSector0O P K0) := by
      simp only [List.append_assoc]
    rw [hgoal]
    refine chain_append2 step_flat (spiralSector0O_chain P hq hq2 hK0lt hK0eq) ?_
    intro x hx y hy
    have hJlast : JGs P.d P.e (P.d - 1) = 0 := JGs_last P.hdpos P.he1 P.hed
    have hstep_last : (JGs P.d P.e (P.d - 2) + P.d - P.e) % P.d = 0 := by
      have h := JGs_succ (d := P.d) (e := P.e) (i := P.d - 2) P.hdpos P.he1
      have h2 : (JGs P.d P.e (P.d - 2) + (P.d - P.e)) % P.d
          = (JGs P.d P.e (P.d - 2) + P.d - P.e) % P.d := by
        have hed : P.e < P.d := P.hed
        have heq : JGs P.d P.e (P.d - 2) + (P.d - P.e)
            = JGs P.d P.e (P.d - 2) + P.d - P.e := by omega
        rw [heq]
      rw [h2] at h
      have hidx : P.d - 2 + 1 = P.d - 1 := by
        have hd2 : 2 ≤ P.d := by
          have h1 : 1 ≤ P.e := P.he1
          have h2 : P.e < P.d := P.hed
          omega
        omega
      rw [hidx, hJlast] at h
      exact h.symm
    have hx2 : x = valOf P 0 0 (LkOf P.q P.d P.e 0 - 1) := by
      by_cases hd2eq : P.d - 2 = 0
      · simp only [hd2eq, List.range_zero, List.flatMap_nil, List.append_nil] at hx
        have hne_sec : spiralSectorO P (JGs P.d P.e 0) ≠ [] := by
          intro hempty
          have := spiralSectorO_tail_ne P hq2 (k := JGs P.d P.e 0) (JGs_lt P.hdpos)
          rw [hempty] at this
          simp at this
        rw [List.getLast?_append_of_ne_nil _ hne_sec,
          spiralSectorO_getLast P (JGs_lt P.hdpos), hJ0, hK0eq] at hx
        have hmod0 : (P.d - P.e + P.d - P.e) % P.d = 0 := by
          have hed : P.e < P.d := P.hed
          have he1 : 1 ≤ P.e := P.he1
          have hd2v : P.d = 2 := by omega
          have hev : P.e = 1 := by omega
          have e1 : P.d - P.e + P.d - P.e = P.d := by omega
          rw [e1, Nat.mod_self]
        rw [hmod0] at hx
        exact (Option.some.inj (Option.mem_def.mp hx)).symm
      · have hne_flat : ((List.range (P.d - 2)).flatMap
              (fun i => (spiralSectorO P (JGs P.d P.e (i + 1))).tail)) ≠ [] := by
          have hmem1 : (spiralSectorO P (JGs P.d P.e 1)).tail ⊆
              (List.range (P.d - 2)).flatMap
                (fun i => (spiralSectorO P (JGs P.d P.e (i + 1))).tail) := by
            intro v hv
            rw [List.mem_flatMap]
            exact ⟨0, List.mem_range.mpr (by omega), hv⟩
          intro hempty
          have hne1 := spiralSectorO_tail_ne P hq2 (k := JGs P.d P.e 1) (JGs_lt P.hdpos)
          obtain ⟨v, hv⟩ : ∃ v, v ∈ (spiralSectorO P (JGs P.d P.e 1)).tail := by
            cases hseg : (spiralSectorO P (JGs P.d P.e 1)).tail with
            | nil => exact absurd hseg hne1
            | cons hd tl => exact ⟨hd, by simp⟩
          rw [hempty] at hmem1
          have := hmem1 hv
          simp at this
        have hgl := flatMap_getLast (f := fun i => (spiralSectorO P (JGs P.d P.e (i + 1))).tail)
          (n := P.d - 2) (by omega) (fun i _ => spiralSectorO_tail_ne P hq2 (JGs_lt P.hdpos))
        have hlast_idx : P.d - 2 - 1 + 1 = P.d - 2 := by
          have hd2 : 2 ≤ P.d := by
            have h1 : 1 ≤ P.e := P.he1
            have h2 : P.e < P.d := P.hed
            omega
          omega
        rw [List.getLast?_append_of_ne_nil _ hne_flat, hgl, hlast_idx] at hx
        have hgl2 : ((spiralSectorO P (JGs P.d P.e (P.d - 2))).tail).getLast?
            = (spiralSectorO P (JGs P.d P.e (P.d - 2))).getLast? := by
          have hne : spiralSectorO P (JGs P.d P.e (P.d - 2)) ≠ [] := by
            intro hempty
            have := spiralSectorO_tail_ne P hq2 (k := JGs P.d P.e (P.d - 2)) (JGs_lt P.hdpos)
            rw [hempty] at this
            simp at this
          obtain ⟨hd, tl, hdecomp⟩ : ∃ hd tl, spiralSectorO P (JGs P.d P.e (P.d - 2)) = hd :: tl := by
            cases hseg : spiralSectorO P (JGs P.d P.e (P.d - 2)) with
            | nil => exact absurd hseg hne
            | cons hd tl => exact ⟨hd, tl, rfl⟩
          rw [hdecomp]
          cases tl with
          | nil =>
            rw [hdecomp] at hx
            simp at hx
          | cons a as => simp [List.getLast?_cons_cons]
        rw [hgl2, spiralSectorO_getLast P (JGs_lt P.hdpos)] at hx
        have hidx2 : P.d - 2 + 1 = P.d - 1 := by
          have hd2 : 2 ≤ P.d := by
            have h1 : 1 ≤ P.e := P.he1
            have h2 : P.e < P.d := P.hed
            omega
          omega
        rw [hstep_last] at hx
        exact (Option.some.inj (Option.mem_def.mp hx)).symm
    have hy2 : y = valOf P 0 0 (LkOf P.q P.d P.e 0 - 2) := by
      have hpos1 : 1 < LkOf P.q P.d P.e 0 - 2 := by
        rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := 0) with h | h <;> omega
      have hhead0 : (spiralSector0O P K0).head? = some (valOf P 0 0 (LkOf P.q P.d P.e 0 - 2)) := by
        have hne_tail : (segD0rev P 0).tail ≠ [] := by
          intro hempty
          have hlen2 : ((segD0rev P 0).tail).length = LkOf P.q P.d P.e 0 - 3 := by
            rw [List.length_tail, segD0rev_length]
            omega
          rw [hempty] at hlen2
          simp at hlen2
          omega
        unfold spiralSector0O
        simp only [List.append_assoc]
        rw [List.head?_append_of_ne_nil _ hne_tail]
        exact segD0rev_tail_head P hpos1
      rw [hhead0] at hy
      exact (Option.some.inj (Option.mem_def.mp hy)).symm
    rw [hx2, hy2]
    have hsucc := omegaOf_succ_rel (S := P.S) (a := a) (b := b)
      (t := 0 * P.u + (LkOf P.q P.d P.e 0 - 2)) P.hSpos P.hS
    have earg : 0 * P.u + (LkOf P.q P.d P.e 0 - 2) + 1
        = 0 * P.u + (LkOf P.q P.d P.e 0 - 1) := by
      have h1 : 0 < LkOf P.q P.d P.e 0 - 2 := hD0_pos P hq2
      omega
    rw [earg] at hsucc
    unfold valOf
    unfold valRel2 at hsucc ⊢
    have hS_exp : P.S = a + b := P.hS
    rcases hsucc with hh | hh | hh | hh
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · unfold bottomOddO
    rw [if_neg hss]
    unfold bottomOddShort
    refine chain_append2 (List.isChain_singleton _) (List.isChain_singleton _) ?_
    intro x hx y hy
    have hx2 : x = valOf P 2 ((K0 + P.e) % P.d) 0 := by
      have hgl : ([valOf P 2 ((K0 + P.e) % P.d) 0] : List ℕ).getLast?
          = some (valOf P 2 ((K0 + P.e) % P.d) 0) := rfl
      rw [hgl] at hx
      exact (Option.some.inj (Option.mem_def.mp hx)).symm
    have hy2 : y = valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1) := by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy.symm
    rw [hx2, hy2]
    exact rel_bottom_cont P hq hK0lt


/-! ## O 块端点与长度 -/

theorem downPairO_getLast {r k : ℕ} (hq : 1 ≤ P.q) (hr : 2 ≤ r) (hrα : r ≤ P.q)
    (hk : k < P.d) :
    (downPairO P r k).getLast? = some (valOf P (r - 1) ((k + P.e) % P.d) 0) := by
  have hD : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1) :=
    hD_pos P (by omega) (by omega)
  have hne : (segD P (r - 1) k) ≠ [] := by
    intro hempty
    have hlen := segD_length P (r := r - 1) (k := k)
    rw [hempty] at hlen
    simp at hlen
    omega
  unfold downPairO
  rw [List.getLast?_append_of_ne_nil _ (by simp : ([valOf P (r - 1) ((k + P.e) % P.d) 0] : List ℕ) ≠ [])]
  rfl

theorem upGroupO_getLast {r k : ℕ} :
    (upGroupO P r k).getLast? = some
      (valOf P (r + 1) ((k + P.d - P.e) % P.d)
        (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)) := by
  unfold upGroupO
  rw [List.getLast?_append_of_ne_nil _ (by simp :
    ([valOf P (r + 1) k 0, valOf P (r + 1) ((k + P.d - P.e) % P.d)
      (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)] : List ℕ) ≠ [])]
  simp

theorem upGroupO_head {r k : ℕ} (hq : 1 ≤ P.q) (hr : 2 ≤ r) (hrα : r ≤ P.q)
    (hk : k < P.d) :
    (upGroupO P r k).head? = some (valOf P (r - 1) k (LkOf P.q P.d P.e k - 2)) := by
  have hD : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1) :=
    hD_pos P (by omega) (by omega)
  have hD2 : 1 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1) := by
    by_cases hL : P.d ≤ k + P.e
    · rw [LkOf_L hL, cOf_L hL]; omega
    · rw [LkOf_S hL, cOf_S hL]
      have hr1 : 1 ≤ r - 1 := by omega
      omega
  have hne_tail : (segDrev P (r - 1) k).tail ≠ [] := by
    intro hempty
    have hlen := segDrev_length P (r := r - 1) (k := k)
    have hlen2 : ((segDrev P (r - 1) k).tail).length
        = LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1) - 1 := by
      rw [List.length_tail, segDrev_length]
    rw [hempty] at hlen2
    simp at hlen2
    omega
  unfold upGroupO
  simp only [List.append_assoc]
  rw [List.head?_append_of_ne_nil _ hne_tail]
  have hget1 : (segDrev P (r - 1) k)[1]'(by
      have hlen := segDrev_length P (r := r - 1) (k := k)
      omega) = valOf P (r - 1) k (LkOf P.q P.d P.e k - 2) := by
    unfold segDrev posSegB valOf
    simp only [List.getElem_map, List.getElem_range]
    have hper : omegaOf P.S a (k * P.u + LkOf P.q P.d P.e k - 1 + P.S - 1)
        = omegaOf P.S a (k * P.u + (LkOf P.q P.d P.e k - 2)) := by
      have earg : k * P.u + LkOf P.q P.d P.e k - 1 + P.S - 1
          = (k * P.u + (LkOf P.q P.d P.e k - 2)) + P.S := by
        have hSpos : 0 < P.S := P.hSpos
        have hLk2 : 2 ≤ LkOf P.q P.d P.e k := LkOf_ge_two hq
        omega
      rw [earg]
      unfold omegaOf
      rw [Nat.add_mul, Nat.add_mul_mod_self_left]
    rw [hper]
  have htl_pos : 0 < (segDrev P (r - 1) k).tail.length := by
    rw [List.length_tail, segDrev_length]; omega
  have hhead_eq : ((segDrev P (r - 1) k).tail).head?
      = some ((segDrev P (r - 1) k).tail[0]'htl_pos) := by
    rw [List.head?_eq_getElem?]
    exact List.getElem?_eq_getElem htl_pos
  rw [hhead_eq, List.getElem_tail]
  simp only [Option.some.injEq]
  have hget1' : (segDrev P (r - 1) k)[1]'(by
      have hlen := segDrev_length P (r := r - 1) (k := k)
      omega) = valOf P (r - 1) k (LkOf P.q P.d P.e k - 2) := hget1
  have hgoal_eq : (segDrev P (r - 1) k)[0 + 1]'(by
      have hlen := segDrev_length P (r := r - 1) (k := k)
      omega) = (segDrev P (r - 1) k)[1]'(by
      have hlen := segDrev_length P (r := r - 1) (k := k)
      omega) := rfl
  rw [hgoal_eq, hget1']

theorem downPairO_length {r k : ℕ} :
    (downPairO P r k).length
      = cOf P.d P.e k r + (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1)) + 1 := by
  unfold downPairO
  rw [List.length_append, List.length_append, segU_length, segD_length]
  simp [List.length_singleton]

theorem upGroupO_length {r k : ℕ} :
    (upGroupO P r k).length
      = (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1) - 1)
        + cOf P.d P.e k r + 2 := by
  unfold upGroupO
  rw [List.length_append, List.length_append, List.length_tail, segDrev_length,
    segUrev_length]
  simp

theorem spiralSectorO_length {k : ℕ} :
    (spiralSectorO P k).length
      = (LkOf P.q P.d P.e k - 2) + 1 + (cOf P.d P.e k 1 - 1) + 4 := by
  unfold spiralSectorO
  rw [List.length_append, List.length_append, List.length_append, List.length_tail,
    segD0rev_length, segUrev_length]
  simp

theorem spiralSector0O_length {K0 : ℕ} (hq : 1 ≤ P.q) :
    (spiralSector0O P K0).length
      = (LkOf P.q P.d P.e 0 - 3) + 1 + (cOf P.d P.e 0 1 - 1) + 2 := by
  unfold spiralSector0O
  rw [List.length_append, List.length_append, List.length_append, List.length_tail,
    List.length_tail, segD0rev_length, segUrev_length]
  simp only [List.length_cons, List.length_nil, Nat.zero_add]
  have h3 : 3 ≤ LkOf P.q P.d P.e 0 := by
    rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := 0) with h | h
    · rw [h]; omega
    · rw [h]; omega
  have hq' : 1 ≤ P.q := hq
  have hc1 : 1 ≤ cOf P.d P.e 0 1 := cOf_pos (by omega)
  omega

/-! ## O 块余下端点 -/

theorem downPairO_head {r k : ℕ} (hr : 1 ≤ r) :
    (downPairO P r k).head? = some (valOf P r k 1) := by
  unfold downPairO
  simp only [List.append_assoc]
  have hne : segU P r k ≠ [] := by
    intro hempty
    have hlen := segU_length P (r := r) (k := k)
    rw [hempty] at hlen
    simp at hlen
    have := cOf_pos (d := P.d) (e := P.e) (k := k) (r := r) hr
    omega
  rw [List.head?_append_of_ne_nil _ hne]
  exact segU_head P hr

theorem bottomOddO_getLast {K0 : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q) (hK0lt : K0 < P.d) :
    (bottomOddO P K0).getLast?
      = some (valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1)) := by
  by_cases hss : (K0 + P.e) % P.d = 0
  · have hK0eq : K0 = P.d - P.e := by
      have hed : P.e < P.d := P.hed
      have h1 : K0 + P.e < 2 * P.d := by omega
      have he1 : 1 ≤ P.e := P.he1
      have hdvd : P.d ∣ K0 + P.e := Nat.dvd_of_mod_eq_zero hss
      obtain ⟨t, ht⟩ := hdvd
      have ht1 : t = 1 := by
        have hpos2 : 0 < K0 + P.e := by omega
        rw [ht] at hpos2 h1
        have hdpos : 0 < P.d := P.hdpos
        have htpos : 0 < t := by
          by_cases ht0 : t = 0
          · subst ht0; simp at hpos2
          · omega
        have htd : t < 2 := by
          by_contra hcon
          push Not at hcon
          have hd2 : P.d * 2 ≤ P.d * t := Nat.mul_le_mul_left P.d hcon
          omega
        omega
      rw [ht1] at ht
      omega
    unfold bottomOddO
    rw [if_pos hss]
    have hne : spiralSector0O P K0 ≠ [] := by
      intro hempty
      have hlen := spiralSector0O_length P (K0 := K0) hq
      rw [hempty] at hlen
      simp at hlen
    rw [List.getLast?_append_of_ne_nil _ hne]
    unfold spiralSector0O
    rw [show (segD0rev P 0).tail ++ [valOf P 1 0 (cOf P.d P.e 0 1)] ++
          (segUrev P 1 0).tail ++ [valOf P 2 0 0, valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1)]
        = ((segD0rev P 0).tail ++ [valOf P 1 0 (cOf P.d P.e 0 1)] ++ (segUrev P 1 0).tail) ++
          [valOf P 2 0 0, valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1)] from by
      simp only [List.append_assoc]]
    rw [List.getLast?_append_of_ne_nil _ (by simp :
      ([valOf P 2 0 0, valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1)] : List ℕ) ≠ [])]
    rfl
  · unfold bottomOddO
    rw [if_neg hss]
    unfold bottomOddShort
    simp

theorem bottomOddO_head {K0 : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q) (hK0lt : K0 < P.d) :
    (bottomOddO P K0).head? =
      some (if (K0 + P.e) % P.d = 0 then valOf P 1 0 0
            else valOf P 2 ((K0 + P.e) % P.d) 0) := by
  by_cases hss : (K0 + P.e) % P.d = 0
  · unfold bottomOddO
    rw [if_pos hss, if_pos hss]
    simp
  · unfold bottomOddO
    rw [if_neg hss, if_neg hss]
    unfold bottomOddShort
    simp

/-! ## excursionO 链 -/

theorem excursionDown_chain {t : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (ht : t ≤ (P.α - 3) / 2) (j : ℕ) (hj : j < P.d) :
    (((List.range t).flatMap
      (fun u => downPairO P (P.α - 1 - 2 * u) ((j + u * P.e) % P.d)))).IsChain
      (valRel2 a b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t ≤ (P.α - 3) / 2 := by omega
    have hih := ih ht'
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_singleton]
    have hα : P.α = P.q + 1 := P.hα
    have hhk : (j + t * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    have hstep : P.α - 1 - 2 * t ≤ P.q := by
      have h1 : 2 * t ≤ P.α - 3 := by
        omega
      omega
    have hstep2 : 2 ≤ P.α - 1 - 2 * t := by
      have h1 : 2 * t ≤ P.α - 3 := by
        omega
      omega
    refine chain_append2 hih (downPairO_chain P hq hstep2 hstep hhk) ?_
    intro x hx y hy
    by_cases ht0 : t = 0
    · subst ht0
      simp only [List.range_zero, List.flatMap_nil, List.nil_append] at hx
      simp at hx
    · have hgl := flatMap_getLast
        (f := fun u => downPairO P (P.α - 1 - 2 * u) ((j + u * P.e) % P.d))
        (n := t) (by omega)
        (fun u hu => by
          have hr2 : 2 ≤ P.α - 1 - 2 * u := by
            have h1 : 2 * u ≤ P.α - 3 := by
              omega
            omega
          have hrq : P.α - 1 - 2 * u ≤ P.q := by omega
          have hkk : (j + u * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
          intro hempty
          have hlen := downPairO_length P (r := P.α - 1 - 2 * u)
            (k := (j + u * P.e) % P.d)
          rw [hempty] at hlen
          simp at hlen)
      rw [hgl] at hx
      have hgl2 := downPairO_getLast P hq
        (r := P.α - 1 - 2 * (t - 1)) (k := (j + (t - 1) * P.e) % P.d)
        (by
          have h1 : 2 * (t - 1) ≤ P.α - 3 := by
            omega
          omega)
        (by omega)
        (Nat.mod_lt _ P.hdpos)
      rw [hgl2] at hx
      have hhead := downPairO_head P (r := P.α - 1 - 2 * t)
        (k := (j + t * P.e) % P.d) (by omega)
      rw [hhead] at hy
      have hx2 : x = valOf P (P.α - 1 - 2 * (t - 1) - 1)
          (((j + (t - 1) * P.e) % P.d + P.e) % P.d) 0 :=
        (Option.some.inj (Option.mem_def.mp hx)).symm
      have hy2 : y = valOf P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d) 1 :=
        (Option.some.inj (Option.mem_def.mp hy)).symm
      rw [hx2, hy2]
      have hkk : ((j + t * P.e) % P.d) < P.d := Nat.mod_lt _ P.hdpos
      have htarget : ((j + (t - 1) * P.e) % P.d + P.e) % P.d = (j + t * P.e) % P.d := by
        have hteq : (t - 1) * P.e + P.e = t * P.e := by
          have h1t : 1 ≤ t := by omega
          calc (t - 1) * P.e + P.e = ((t - 1) + 1) * P.e := by ring
          _ = t * P.e := by rw [Nat.sub_add_cancel h1t]
        have h2 : j + (t - 1) * P.e + P.e = j + t * P.e := by omega
        have key : ((j + (t - 1) * P.e) % P.d + P.e) % P.d
            = ((j + (t - 1) * P.e + P.e) % P.d) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [key, h2]
      rw [htarget]
      have h := rel_E2_down P (r := P.α - 1 - 2 * t)
        (k := (j + t * P.e) % P.d) hkk
      have hroweq : P.α - 1 - 2 * (t - 1) - 1 = P.α - 1 - 2 * t + 1 := by
        have h1 : 2 * (t - 1) ≤ P.α - 3 := by
          omega
        omega
      rw [hroweq]
      exact h

theorem excursionUp_chain {t : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (ht : t ≤ (P.α - 3) / 2) (j : ℕ) (hj : j < P.d) :
    (((List.range t).flatMap
      (fun u => upGroupO P (3 + 2 * u) ((j + (((P.α - 3) / 2) - u) * P.e) % P.d)))).IsChain
      (valRel2 a b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t ≤ (P.α - 3) / 2 := by omega
    have hih := ih ht'
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_singleton]
    have hα : P.α = P.q + 1 := P.hα
    have hkk : (j + (((P.α - 3) / 2) - t) * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    have hstep : 3 + 2 * t ≤ P.q := by
      have h1 : 2 * t ≤ P.α - 3 := by
        omega
      omega
    refine chain_append2 hih (upGroupO_chain P hq (by omega) hstep hkk) ?_
    intro x hx y hy
    by_cases ht0 : t = 0
    · subst ht0
      simp only [List.range_zero, List.flatMap_nil, List.nil_append] at hx
      simp at hx
    · have hgl := flatMap_getLast
        (f := fun u => upGroupO P (3 + 2 * u)
          ((j + (((P.α - 3) / 2) - u) * P.e) % P.d))
        (n := t) (by omega)
        (fun u hu => by
          have hrq : 3 + 2 * u ≤ P.q := by
            have h1 : 2 * u ≤ P.α - 3 := by
              omega
            omega
          have hkk2 : (j + (((P.α - 3) / 2) - u) * P.e) % P.d < P.d :=
            Nat.mod_lt _ P.hdpos
          intro hempty
          have hlen := upGroupO_length P (r := 3 + 2 * u)
            (k := (j + (((P.α - 3) / 2) - u) * P.e) % P.d)
          rw [hempty] at hlen
          simp at hlen)
      rw [hgl] at hx
      have hgl2 := upGroupO_getLast P (r := 3 + 2 * (t - 1))
        (k := (j + (((P.α - 3) / 2) - (t - 1)) * P.e) % P.d)
      rw [hgl2] at hx
      have hhead := upGroupO_head P hq (r := 3 + 2 * t)
        (k := (j + (((P.α - 3) / 2) - t) * P.e) % P.d) (by omega)
        (by
          have h1 : 2 * t ≤ P.α - 3 := by
            omega
          omega)
        (Nat.mod_lt _ P.hdpos)
      rw [hhead] at hy
      have hx2 : x = valOf P (3 + 2 * (t - 1) + 1)
          (((j + (((P.α - 3) / 2) - (t - 1)) * P.e) % P.d + P.d - P.e) % P.d)
          (LkOf P.q P.d P.e (((j + (((P.α - 3) / 2) - (t - 1)) * P.e) % P.d + P.d - P.e) % P.d) - 1) :=
        (Option.some.inj (Option.mem_def.mp hx)).symm
      have hy2 : y = valOf P (3 + 2 * t - 1)
          ((j + (((P.α - 3) / 2) - t) * P.e) % P.d)
          (LkOf P.q P.d P.e ((j + (((P.α - 3) / 2) - t) * P.e) % P.d) - 2) :=
        (Option.some.inj (Option.mem_def.mp hy)).symm
      rw [hx2, hy2]
      have htarget : ((j + (((P.α - 3) / 2) - (t - 1)) * P.e) % P.d + P.d - P.e) % P.d
          = (j + (((P.α - 3) / 2) - t) * P.e) % P.d := by
        have hteq : (((P.α - 3) / 2) - (t - 1)) = (((P.α - 3) / 2) - t) + 1 := by omega
        have e2 : (((P.α - 3) / 2) - t) * P.e + P.e
            = (((P.α - 3) / 2) - (t - 1)) * P.e := by
          rw [hteq]; ring
        have h2 : j + (((P.α - 3) / 2) - (t - 1)) * P.e
            = (j + (((P.α - 3) / 2) - t) * P.e) + P.e := by omega
        have hpe : P.e < P.d := P.hed
        have key : (((j + (((P.α - 3) / 2) - t) * P.e) + P.e) % P.d + P.d - P.e) % P.d
            = (j + (((P.α - 3) / 2) - t) * P.e) % P.d := by
          have hpe2 : P.e < P.d := P.hed
          have he1 : 1 ≤ P.e := P.he1
          have step1 : (((j + (((P.α - 3) / 2) - t) * P.e) + P.e) % P.d + P.d - P.e) % P.d
              = (((j + (((P.α - 3) / 2) - t) * P.e) + P.e) + P.d - P.e) % P.d := by
            have hX : ∀ x y : ℕ, ((x % P.d) + y) % P.d = (x + y) % P.d := by
              intro x y
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h := hX ((j + (((P.α - 3) / 2) - t) * P.e) + P.e) (P.d - P.e)
            have e1 : (j + (((P.α - 3) / 2) - t) * P.e) + P.e + (P.d - P.e)
                = (j + (((P.α - 3) / 2) - t) * P.e) + P.e + P.d - P.e := by omega
            have e2 : ((j + (((P.α - 3) / 2) - t) * P.e) + P.e) % P.d + (P.d - P.e)
                = ((j + (((P.α - 3) / 2) - t) * P.e) + P.e) % P.d + P.d - P.e := by omega
            rw [e1, e2] at h
            exact h
          rw [step1]
          have hC2 : (j + (((P.α - 3) / 2) - t) * P.e) + P.e + P.d - P.e
              = (j + (((P.α - 3) / 2) - t) * P.e) + P.d := by omega
          rw [hC2, Nat.add_mod_right]
        have hmod_eq : (j + (((P.α - 3) / 2) - (t - 1)) * P.e) % P.d
            = ((j + (((P.α - 3) / 2) - t) * P.e) + P.e) % P.d := by rw [h2]
        rw [hmod_eq]
        exact key
      rw [htarget]
      have hk_next : (j + (((P.α - 3) / 2) - t) * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
      have hsucc := rel_mod_succ P (r := 3 + 2 * t - 1)
        (k := (j + (((P.α - 3) / 2) - t) * P.e) % P.d)
        (s := LkOf P.q P.d P.e ((j + (((P.α - 3) / 2) - t) * P.e) % P.d) - 2) hk_next (by omega)
      have earg : LkOf P.q P.d P.e ((j + (((P.α - 3) / 2) - t) * P.e) % P.d) - 2 + 1
          = LkOf P.q P.d P.e ((j + (((P.α - 3) / 2) - t) * P.e) % P.d) - 1 := by
        have h1 : 2 ≤ LkOf P.q P.d P.e ((j + (((P.α - 3) / 2) - t) * P.e) % P.d) :=
          LkOf_ge_two hq
        omega
      rw [earg] at hsucc
      rw [show 3 + 2 * (t - 1) + 1 = 3 + 2 * t - 1 from by omega]
      exact valRel2_symm (a := a) (b := b) hsucc

/-! ## excursionO 链 -/

theorem excursionO_chain {j : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hαodd : (P.α - 3) % 2 = 0) (hj : j < P.d) :
    (excursionO P j).IsChain (valRel2 a b) := by
  have hα : P.α = P.q + 1 := P.hα
  set m := (P.α - 3) / 2 with hm_def
  set K0 := (j + m * P.e) % P.d with hK0_def
  have hK0lt : K0 < P.d := Nat.mod_lt _ P.hdpos
  have hdown : (((List.range m).flatMap
      (fun t => downPairO P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d)))).IsChain
      (valRel2 a b) := excursionDown_chain P hq hq2 (le_refl _) j hj
  have hup : (((List.range m).flatMap
      (fun t => upGroupO P (3 + 2 * t) ((j + (m - t) * P.e) % P.d)))).IsChain
      (valRel2 a b) := excursionUp_chain P hq hq2 (le_refl _) j hj
  have hstepA : ((((List.range m).flatMap
        (fun t => downPairO P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d)))) ++
      segU P 2 K0).IsChain (valRel2 a b) := by
    refine chain_append2 hdown (segU_chain P) ?_
    intro x hx y hy
    by_cases hm0 : m = 0
    · simp only [hm0, List.range_zero, List.flatMap_nil, List.nil_append] at hx
      simp at hx
    · have hgl := flatMap_getLast
        (f := fun t => downPairO P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d))
        (n := m) (by omega)
        (fun u hu => by
          intro hempty
          have hlen := downPairO_length P (r := P.α - 1 - 2 * u)
            (k := (j + u * P.e) % P.d)
          rw [hempty] at hlen
          simp at hlen)
      rw [hgl] at hx
      have hgl2 := downPairO_getLast P hq
        (r := P.α - 1 - 2 * (m - 1)) (k := (j + (m - 1) * P.e) % P.d)
        (by omega) (by omega) (Nat.mod_lt _ P.hdpos)
      rw [hgl2] at hx
      have hhead := segU_head P (r := 2) (k := K0) (by omega)
      rw [hhead] at hy
      have hx2 : x = valOf P (P.α - 1 - 2 * (m - 1) - 1)
          (((j + (m - 1) * P.e) % P.d + P.e) % P.d) 0 :=
        (Option.some.inj (Option.mem_def.mp hx)).symm
      have hy2 : y = valOf P 2 K0 1 :=
        (Option.some.inj (Option.mem_def.mp hy)).symm
      rw [hx2, hy2]
      have htarget : ((j + (m - 1) * P.e) % P.d + P.e) % P.d = K0 := by
        have hteq : (m - 1) * P.e + P.e = m * P.e := by
          have h1m : 1 ≤ m := by omega
          calc (m - 1) * P.e + P.e = ((m - 1) + 1) * P.e := by ring
          _ = m * P.e := by rw [Nat.sub_add_cancel h1m]
        have h2 : j + (m - 1) * P.e + P.e = j + m * P.e := by omega
        have key : ((j + (m - 1) * P.e) % P.d + P.e) % P.d
            = ((j + (m - 1) * P.e + P.e) % P.d) := by
          have hX : ∀ x y : ℕ, ((x % P.d) + y) % P.d = (x + y) % P.d := by
            intro x y
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact hX _ _
        rw [key, h2, hK0_def]
      have hrow : P.α - 1 - 2 * (m - 1) - 1 = 3 := by
        have hm_eq : m = (P.α - 3) / 2 := hm_def
        have hα3 : P.α = 2 * m + 3 := by omega
        have hm1 : 1 ≤ m := by omega
        omega
      rw [htarget, hrow]
      exact rel_E2_down P (r := 2) (k := K0) hK0lt
  have hstepB : (((((List.range m).flatMap
        (fun t => downPairO P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d))) ++
      segU P 2 K0) ++ segD P 1 K0)).IsChain (valRel2 a b) := by
    refine chain_append2 hstepA (segD_chain P) ?_
    intro x hx y hy
    have hneU : segU P 2 K0 ≠ [] := by
      intro hempty
      have hlen := segU_length P (r := 2) (k := K0)
      rw [hempty] at hlen
      simp at hlen
      have := cOf_pos (d := P.d) (e := P.e) (k := K0) (r := 2) (by omega)
      omega
    rw [List.getLast?_append_of_ne_nil _ hneU, segU_getLast P (r := 2) (k := K0) (by omega)] at hx
    have hD1 : 0 < LkOf P.q P.d P.e K0 - 1 - cOf P.d P.e K0 1 := hD_pos P (by omega) (by omega)
    rw [segD_head P (r := 1) (k := K0) hD1] at hy
    have hx2 : x = valOf P 2 K0 (cOf P.d P.e K0 2) :=
      (Option.some.inj (Option.mem_def.mp hx)).symm
    have hy2 : y = valOf P 1 K0 (cOf P.d P.e K0 1 + 1) :=
      (Option.some.inj (Option.mem_def.mp hy)).symm
    rw [hx2, hy2]
    exact rel_E1_down P hq (r := 2) (k := K0) (by omega) (by omega) hK0lt
  have hstepC : ((((((List.range m).flatMap
        (fun t => downPairO P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d))) ++
      segU P 2 K0) ++ segD P 1 K0) ++ bottomOddO P K0)).IsChain (valRel2 a b) := by
    refine chain_append2 hstepB (bottomOddO_chain P hq hq2 hK0lt) ?_
    intro x hx y hy
    have hD1 : 0 < LkOf P.q P.d P.e K0 - 1 - cOf P.d P.e K0 1 := hD_pos P (by omega) (by omega)
    have hneD : segD P 1 K0 ≠ [] := by
      intro hempty
      have hlen := segD_length P (r := 1) (k := K0)
      rw [hempty] at hlen
      simp at hlen
      omega
    rw [List.getLast?_append_of_ne_nil _ hneD, segD_getLast P (r := 1) (k := K0) hD1] at hx
    have hx2 : x = valOf P 1 K0 (LkOf P.q P.d P.e K0 - 1) :=
      (Option.some.inj (Option.mem_def.mp hx)).symm
    rw [hx2] at *
    by_cases hss : (K0 + P.e) % P.d = 0
    · have hhead := bottomOddO_head P hq hq2 hK0lt (K0 := K0)
      rw [if_pos hss] at hhead
      rw [hhead] at hy
      have hy2 : y = valOf P 1 0 0 :=
        (Option.some.inj (Option.mem_def.mp hy)).symm
      rw [hy2]
      have hK0eq : K0 = P.d - P.e := by
        have hed : P.e < P.d := P.hed
        have h1 : K0 + P.e < 2 * P.d := by omega
        have he1 : 1 ≤ P.e := P.he1
        have hdvd : P.d ∣ K0 + P.e := Nat.dvd_of_mod_eq_zero hss
        obtain ⟨t, ht⟩ := hdvd
        have ht1 : t = 1 := by
          have hpos2 : 0 < K0 + P.e := by omega
          rw [ht] at hpos2 h1
          have hdpos : 0 < P.d := P.hdpos
          have htpos : 0 < t := by
            by_cases ht0 : t = 0
            · subst ht0; simp at hpos2
            · omega
          have htd : t < 2 := by
            by_contra hcon
            push Not at hcon
            have hd2 : P.d * 2 ≤ P.d * t := Nat.mul_le_mul_left P.d hcon
            omega
          omega
        rw [ht1] at ht
        omega
      exact rel_bottom_entry P hq hK0eq hK0lt
    · have hhead := bottomOddO_head P hq hq2 hK0lt (K0 := K0)
      rw [if_neg hss] at hhead
      rw [hhead] at hy
      have hy2 : y = valOf P 2 ((K0 + P.e) % P.d) 0 :=
        (Option.some.inj (Option.mem_def.mp hy)).symm
      rw [hy2]
      exact rel_new_P P hq hK0lt
  unfold excursionO
  rw [hm_def] at *
  refine chain_append2 hstepC hup ?_
  intro x hx y hy
  by_cases hm0 : m = 0
  · have hm0' : (P.α - 3) / 2 = 0 := by omega
    simp only [hm0', List.range_zero, List.flatMap_nil, List.head?_nil] at hy
    simp at hy
  · have hgl := bottomOddO_getLast P hq hq2 hK0lt (K0 := K0)
    have hne_bot : bottomOddO P K0 ≠ [] := by
      intro hempty
      have hh := bottomOddO_head P hq hq2 hK0lt (K0 := K0)
      rw [hempty] at hh
      simp at hh
    rw [List.getLast?_append_of_ne_nil _ hne_bot] at hx
    rw [hgl] at hx
    have hhead := flatMap_head
      (f := fun t => upGroupO P (3 + 2 * t) ((j + (m - t) * P.e) % P.d))
      (n := m) (by omega)
      (fun u hu => by
        intro hempty
        have hlen := upGroupO_length P (r := 3 + 2 * u)
          (k := (j + (m - u) * P.e) % P.d)
        rw [hempty] at hlen
        simp at hlen)
    rw [hhead] at hy
    have hhead0 := upGroupO_head P hq (r := 3) (k := (j + (m - 0) * P.e) % P.d)
      (by omega) (by omega) (Nat.mod_lt _ P.hdpos)
    rw [hhead0] at hy
    have hk0eq : ((j + (m - 0) * P.e) % P.d) = K0 := by
      rw [hK0_def, Nat.sub_zero]
    have hx2 : x = valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1) :=
      (Option.some.inj (Option.mem_def.mp hx)).symm
    have hy2 : y = valOf P (3 - 1) ((j + (m - 0) * P.e) % P.d)
        (LkOf P.q P.d P.e ((j + (m - 0) * P.e) % P.d) - 2) :=
      (Option.some.inj (Option.mem_def.mp hy)).symm
    rw [hx2, hy2, hk0eq]
    have hsucc := rel_mod_succ P (r := 2) (k := K0)
      (s := LkOf P.q P.d P.e K0 - 2) hK0lt (by omega)
    have earg : LkOf P.q P.d P.e K0 - 2 + 1 = LkOf P.q P.d P.e K0 - 1 := by
      have h1 : 2 ≤ LkOf P.q P.d P.e K0 := LkOf_ge_two hq
      omega
    rw [earg] at hsucc
    exact valRel2_symm (a := a) (b := b) hsucc

/-! ## 整表 tourListO -/

/-- 整表：d 个 excursion 块按 JFp 序拼接，每块后插补点 `α*S + (j+e)`。 -/
def tourListO (P : GenParams a b) : List ℕ :=
  (List.range P.d).flatMap (fun s =>
    excursionO P (JFp P.d P.e s) ++ [P.α * P.S + ((JFp P.d P.e s + P.e) % P.d)])

theorem mod_step {x : ℕ} (hdpos : 0 < P.d) :
    ((x % P.d + P.e) % P.d) = ((x + P.e) % P.d) := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem downPairO_ne_nil {r k : ℕ} (hq : 1 ≤ P.q) (hr : 2 ≤ r) (hrα : r ≤ P.q)
    (hk : k < P.d) : downPairO P r k ≠ [] := by
  intro hempty
  have hlen := downPairO_length P (r := r) (k := k)
  rw [hempty] at hlen
  simp at hlen

theorem upGroupO_ne_nil {r k : ℕ} (hq : 1 ≤ P.q) (hr : 2 ≤ r) (hrα : r ≤ P.q)
    (hk : k < P.d) : upGroupO P r k ≠ [] := by
  intro hempty
  have hlen := upGroupO_length P (r := r) (k := k)
  rw [hempty] at hlen
  simp at hlen

theorem flatMap_ne_nil_down {n : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hn : 0 < n) (j : ℕ) (hj : j < P.d) :
    ((List.range n).flatMap
      (fun t => downPairO P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d))) ≠ [] := by
  have hα : P.α = P.q + 1 := P.hα
  intro hempty
  have h0mem : downPairO P (P.α - 1 - 2 * 0) ((j + 0 * P.e) % P.d) ⊆
      (List.range n).flatMap
        (fun t => downPairO P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d)) := by
    intro v hv
    rw [List.mem_flatMap]
    exact ⟨0, List.mem_range.mpr hn, hv⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∈ downPairO P (P.α - 1 - 2 * 0) ((j + 0 * P.e) % P.d) := by
    have hne : downPairO P (P.α - 1 - 2 * 0) ((j + 0 * P.e) % P.d) ≠ [] :=
      downPairO_ne_nil P hq (by omega) (by omega) (Nat.mod_lt _ P.hdpos)
    cases hseg : downPairO P (P.α - 1 - 2 * 0) ((j + 0 * P.e) % P.d) with
    | nil => exact absurd hseg hne
    | cons hd tl => exact ⟨hd, by simp⟩
  rw [hempty] at h0mem
  have := h0mem hv
  simp at this

theorem excursionO_head {j : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hαodd : (P.α - 3) % 2 = 0) (hj : j < P.d) :
    (excursionO P j).head? = some (valOf P (P.α - 1) j 1) := by
  have hα : P.α = P.q + 1 := P.hα
  set m := (P.α - 3) / 2 with hm_def
  unfold excursionO
  by_cases hm0 : (P.α - 3) / 2 = 0
  · rw [hm0]
    simp only [List.range_zero, List.flatMap_nil, List.nil_append, List.append_nil]
    have hk0 : (j + 0 * P.e) % P.d = j := by
      rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hj]
    rw [hk0]
    have hr2 : P.α - 1 = 2 := by omega
    rw [hr2]
    have hne : segU P 2 j ≠ [] := by
      intro hempty
      have hlen := segU_length P (r := 2) (k := j)
      rw [hempty] at hlen
      simp at hlen
      have := cOf_pos (d := P.d) (e := P.e) (k := j) (r := 2) (by omega)
      omega
    simp only [List.append_assoc]
    rw [List.head?_append_of_ne_nil _ hne]
    exact segU_head P (r := 2) (k := j) (by omega)
  · have hne : ((List.range ((P.α - 3) / 2)).flatMap
        (fun t => downPairO P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d))) ≠ [] := by
      intro hempty
      have hmem0 : downPairO P (P.α - 1 - 2 * 0) ((j + 0 * P.e) % P.d) ⊆
          (List.range ((P.α - 3) / 2)).flatMap
            (fun t => downPairO P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d)) := by
        intro v hv
        rw [List.mem_flatMap]
        exact ⟨0, List.mem_range.mpr (by omega), hv⟩
      have hne0 : downPairO P (P.α - 1 - 2 * 0) ((j + 0 * P.e) % P.d) ≠ [] :=
        downPairO_ne_nil P hq (by omega) (by omega) (Nat.mod_lt _ P.hdpos)
      obtain ⟨v, hv⟩ : ∃ v, v ∈ downPairO P (P.α - 1 - 2 * 0) ((j + 0 * P.e) % P.d) := by
        cases hseg : downPairO P (P.α - 1 - 2 * 0) ((j + 0 * P.e) % P.d) with
        | nil => exact absurd hseg hne0
        | cons hd tl => exact ⟨hd, by simp⟩
      rw [hempty] at hmem0
      have := hmem0 hv
      simp at this
    simp only [List.append_assoc]
    rw [List.head?_append_of_ne_nil _ hne]
    rw [flatMap_head (n := (P.α - 3) / 2) (by omega)
      (fun u hu => downPairO_ne_nil P hq (r := P.α - 1 - 2 * u) (k := (j + u * P.e) % P.d) (by omega) (by omega) (Nat.mod_lt _ P.hdpos))]
    have hhead0 := downPairO_head P (r := P.α - 1 - 2 * 0) (k := (j + 0 * P.e) % P.d) (by omega)
    rw [hhead0]
    have hr0 : P.α - 1 - 2 * 0 = P.α - 1 := by omega
    have hk0 : (j + 0 * P.e) % P.d = j := by
      rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hj]
    rw [hr0, hk0]

theorem excursionO_getLast {j : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hαodd : (P.α - 3) % 2 = 0) (hj : j < P.d) :
    (excursionO P j).getLast? = some
      (valOf P (P.α - 1) j (LkOf P.q P.d P.e j - 1)) := by
  have hα : P.α = P.q + 1 := P.hα
  set m := (P.α - 3) / 2 with hm_def
  set K0 := (j + m * P.e) % P.d with hK0_def
  have hK0lt : K0 < P.d := Nat.mod_lt _ P.hdpos
  unfold excursionO
  by_cases hm0 : (P.α - 3) / 2 = 0
  · rw [hm0]
    simp only [List.range_zero, List.flatMap_nil, List.append_nil, List.nil_append]
    have hk0 : (j + 0 * P.e) % P.d = j := by
      rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hj]
    rw [hk0]
    have hrα : P.α - 1 = 2 := by omega
    rw [hrα]
    have hgl := bottomOddO_getLast P hq hq2 hj (K0 := j)
    rw [← hgl]
    rw [show segU P 2 j ++ segD P 1 j ++ bottomOddO P j
        = (segU P 2 j ++ segD P 1 j) ++ bottomOddO P j from by
      simp only [List.append_assoc]]
    rw [List.getLast?_append_of_ne_nil _ (by
      intro hempty
      have hh := bottomOddO_head P hq hq2 hj (K0 := j)
      rw [hempty] at hh
      simp at hh : (bottomOddO P j ≠ []))]
  · have hne_up : ((List.range ((P.α - 3) / 2)).flatMap
        (fun t => upGroupO P (3 + 2 * t) ((j + (((P.α - 3) / 2) - t) * P.e) % P.d))) ≠ [] := by
      intro hempty
      have hmem1 : upGroupO P (3 + 2 * (((P.α - 3) / 2) - 1))
          ((j + (((P.α - 3) / 2) - (((P.α - 3) / 2) - 1)) * P.e) % P.d) ⊆
          (List.range ((P.α - 3) / 2)).flatMap
            (fun t => upGroupO P (3 + 2 * t) ((j + (((P.α - 3) / 2) - t) * P.e) % P.d)) := by
        intro v hv
        rw [List.mem_flatMap]
        refine ⟨((P.α - 3) / 2) - 1, List.mem_range.mpr (by omega), hv⟩
      have hne1 : upGroupO P (3 + 2 * (((P.α - 3) / 2) - 1))
          ((j + (((P.α - 3) / 2) - (((P.α - 3) / 2) - 1)) * P.e) % P.d) ≠ [] :=
        upGroupO_ne_nil P hq (by omega) (by omega) (Nat.mod_lt _ P.hdpos)
      obtain ⟨v, hv⟩ : ∃ v, v ∈ upGroupO P (3 + 2 * (((P.α - 3) / 2) - 1))
          ((j + (((P.α - 3) / 2) - (((P.α - 3) / 2) - 1)) * P.e) % P.d) := by
        cases hseg : upGroupO P (3 + 2 * (((P.α - 3) / 2) - 1))
            ((j + (((P.α - 3) / 2) - (((P.α - 3) / 2) - 1)) * P.e) % P.d) with
        | nil => exact absurd hseg hne1
        | cons hd tl => exact ⟨hd, by simp⟩
      rw [hempty] at hmem1
      have := hmem1 hv
      simp at this
    rw [List.getLast?_append_of_ne_nil _ hne_up]
    rw [flatMap_getLast (n := (P.α - 3) / 2) (by omega)
      (fun u hu => upGroupO_ne_nil P hq (r := 3 + 2 * u)
        (k := (j + (((P.α - 3) / 2) - u) * P.e) % P.d) (by omega) (by omega)
        (Nat.mod_lt _ P.hdpos))]
    have hgl := upGroupO_getLast P (r := 3 + 2 * (((P.α - 3) / 2) - 1))
      (k := (j + (((P.α - 3) / 2) - (((P.α - 3) / 2) - 1)) * P.e) % P.d)
    rw [hgl]
    have hrow : 3 + 2 * (((P.α - 3) / 2) - 1) + 1 = P.α - 1 := by omega
    have hsec : ((j + (((P.α - 3) / 2) - (((P.α - 3) / 2) - 1)) * P.e) % P.d + P.d - P.e) % P.d
        = j := by
      have h1 : ((P.α - 3) / 2) - (((P.α - 3) / 2) - 1) = 1 := by omega
      rw [h1]
      have hX : ∀ x y : ℕ, ((x % P.d) + y) % P.d = (x + y) % P.d := by
        intro x y
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hstep : ((j + 1 * P.e) % P.d + (P.d - P.e)) % P.d = (j + 1 * P.e + (P.d - P.e)) % P.d := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hed : P.e < P.d := P.hed
      have h2 : j + 1 * P.e + (P.d - P.e) = j + P.d := by omega
      have h3 : (j + P.d) % P.d = j % P.d := by
        rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      rw [show ((j + 1 * P.e) % P.d + P.d - P.e) % P.d = ((j + 1 * P.e) % P.d + (P.d - P.e)) % P.d from by congr 1; omega, hstep, h2, h3, Nat.mod_eq_of_lt hj]
    rw [hsec, hrow]

/-! ## 整表链：excursion 后插补点 p -/

theorem rel_B_to_p {j : ℕ} (hq : 1 ≤ P.q) (hj : j < P.d) :
    valRel2 a b (valOf P (P.α - 1) j (LkOf P.q P.d P.e j - 1))
      (P.α * P.S + ((j + P.e) % P.d)) := by
  have hS : P.S = a + b := P.hS
  have hb : b = a + P.d := hb_eq P
  have hend := off_end_eq P hq hj
  have hαpos : 0 < P.α := by have := P.hα; omega
  have eα : P.α = (P.α - 1) + 1 := by omega
  have hval : valOf P (P.α - 1) j (LkOf P.q P.d P.e j - 1)
      = (P.α - 1) * P.S + ((j + P.e) % P.d + b) := by
    rw [valOf_eq_mod P hj, hend]
  rw [hval]
  refine Or.inl ?_
  have e1 : (P.α - 1) * P.S + ((j + P.e) % P.d + b) + a
      = (P.α - 1) * P.S + (((j + P.e) % P.d + b) + a) := by ring
  rw [e1]
  have e2 : P.α * P.S = (P.α - 1) * P.S + P.S := by
    conv_lhs => rw [eα]
    ring
  rw [e2]
  have hfin : (P.α - 1) * P.S + (((j + P.e) % P.d + b) + a)
      = (P.α - 1) * P.S + P.S + ((j + P.e) % P.d) := by
    have hSb : P.S = a + b := hS
    omega
  exact hfin

theorem rel_p_to_A {j : ℕ} (hj : j < P.d) :
    valRel2 a b (P.α * P.S + ((j + P.e) % P.d))
      (valOf P (P.α - 1) ((j + P.e) % P.d) 1) := by
  have hS : P.S = a + b := P.hS
  have hαpos : 0 < P.α := by have := P.hα; omega
  have eα : P.α = (P.α - 1) + 1 := by omega
  have h1 : valOf P (P.α - 1) ((j + P.e) % P.d) 1
      = (P.α - 1) * P.S + (((j + P.e) % P.d) + a) := valOf_one P (Nat.mod_lt _ P.hdpos)
  rw [h1]
  refine Or.inr (Or.inr (Or.inr ?_))
  have e2 : P.α * P.S = (P.α - 1) * P.S + P.S := by
    conv_lhs => rw [eα]
    ring
  omega

theorem tourBlockO_chain {j : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hαodd : (P.α - 3) % 2 = 0) (hj : j < P.d) :
    ((excursionO P j) ++ [P.α * P.S + ((j + P.e) % P.d)]).IsChain (valRel2 a b) := by
  refine chain_append2 (excursionO_chain P hq hq2 hαodd hj) (List.isChain_singleton _) ?_
  intro x hx y hy
  have hgl := excursionO_getLast P hq hq2 hαodd hj
  rw [hgl] at hx
  have hx2 : x = valOf P (P.α - 1) j (LkOf P.q P.d P.e j - 1) :=
    (Option.some.inj (Option.mem_def.mp hx)).symm
  rw [hx2]
  have hy2 : y = P.α * P.S + ((j + P.e) % P.d) := by
    have h2 : ([P.α * P.S + ((j + P.e) % P.d)] : List ℕ).head?
        = some (P.α * P.S + ((j + P.e) % P.d)) := rfl
    rw [h2] at hy
    exact (Option.some.inj (Option.mem_def.mp hy)).symm
  rw [hy2]
  exact rel_B_to_p P hq hj

theorem tourListO_chain_step {n : ℕ} (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hαodd : (P.α - 3) % 2 = 0) (hn : n ≤ P.d) :
    (((List.range n).flatMap (fun s =>
      excursionO P (JFp P.d P.e s) ++ [P.α * P.S + ((JFp P.d P.e s + P.e) % P.d)])).IsChain
      (valRel2 a b)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n ≤ P.d := by omega
    have hih := ih hn'
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_singleton]
    have hjn : JFp P.d P.e n < P.d := JFp_lt P.hdpos
    have hblock := tourBlockO_chain P hq hq2 hαodd hjn
    refine chain_append2 hih hblock ?_
    intro x hx y hy
    have hgl : ((List.range n).flatMap (fun s =>
        excursionO P (JFp P.d P.e s) ++ [P.α * P.S + ((JFp P.d P.e s + P.e) % P.d)])).getLast?
        = some (P.α * P.S + ((JFp P.d P.e (n - 1) + P.e) % P.d)) := by
      have hn0 : 0 < n := by
        by_contra h0
        push Not at h0
        have hn0' : n = 0 := by omega
        subst hn0'
        exact absurd hx (by simp)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      show ((List.range (n' + 1)).flatMap (fun s =>
        excursionO P (JFp P.d P.e s) ++ [P.α * P.S + ((JFp P.d P.e s + P.e) % P.d)])).getLast?
        = some (P.α * P.S + ((JFp P.d P.e n' + P.e) % P.d))
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_singleton]
      rw [List.getLast?_append_of_ne_nil _ (by
        intro hempty
        have hne : excursionO P (JFp P.d P.e n') ++
            [P.α * P.S + ((JFp P.d P.e n' + P.e) % P.d)] ≠ [] := by
          intro h2
          have hlen := congrArg List.length h2
          simp at hlen
        exact hne hempty)]
      have hlast : ([P.α * P.S + ((JFp P.d P.e n' + P.e) % P.d)] : List ℕ).getLast?
          = some (P.α * P.S + ((JFp P.d P.e n' + P.e) % P.d)) := rfl
      rw [List.getLast?_append_of_ne_nil _ (by simp :
        ([P.α * P.S + ((JFp P.d P.e n' + P.e) % P.d)] : List ℕ) ≠ []), hlast]
    rw [hgl] at hx
    have hx2 : x = P.α * P.S + ((JFp P.d P.e (n - 1) + P.e) % P.d) :=
      (Option.some.inj (Option.mem_def.mp hx)).symm
    have hhead := excursionO_head P hq hq2 hαodd hjn
    have hne_exc : excursionO P (JFp P.d P.e n) ≠ [] := by
      intro hempty
      rw [hempty] at hhead
      simp at hhead
    rw [List.head?_append_of_ne_nil _ hne_exc, hhead] at hy
    have hy2 : y = valOf P (P.α - 1) (JFp P.d P.e n) 1 :=
      (Option.some.inj (Option.mem_def.mp hy)).symm
    rw [hx2, hy2]
    have hsec : (JFp P.d P.e (n - 1) + P.e) % P.d = JFp P.d P.e n := by
      have hn0 : 0 < n := by
        by_contra h0
        push Not at h0
        have hn0' : n = 0 := by omega
        subst hn0'
        simp only [List.range_zero, List.flatMap_nil, List.getLast?_nil] at hgl
        simp at hgl
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      show (JFp P.d P.e n' + P.e) % P.d = JFp P.d P.e (n' + 1)
      unfold JFp
      have hX : ∀ x y : ℕ, ((x % P.d) + y) % P.d = (x + y) % P.d := by
        intro x y
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hX]
      congr 1
      ring
    have hrel := rel_p_to_A P (j := JFp P.d P.e (n - 1)) (JFp_lt P.hdpos)
    rw [hsec] at hrel
    rw [hsec]
    exact hrel

theorem tourListO_chain (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hαodd : (P.α - 3) % 2 = 0) :
    (tourListO P).IsChain (valRel2 a b) :=
  tourListO_chain_step P hq hq2 hαodd (le_refl _)


/-! ## 整表长度：排列和、栅栏和与长螺旋计数 -/

theorem sum_cOf1_eq (hq : 1 ≤ P.q) :
    ∑ k ∈ Finset.range P.d, cOf P.d P.e k 1 = P.d + 2 * P.e := by
  have hterm : ∀ k ∈ Finset.range P.d, cOf P.d P.e k 1 = (if P.d ≤ k + P.e then 3 else 1) := by
    intro k _
    by_cases hL : P.d ≤ k + P.e
    · rw [cOf_L hL, if_pos hL]
    · rw [cOf_S hL, if_neg hL]
  rw [Finset.sum_congr rfl hterm]
  -- 直接按阈值 d-e 分段计数 via range 分割
  have hdecomp : Finset.range P.d = Finset.range (P.d - P.e) ∪ Finset.Ico (P.d - P.e) P.d := by
    have h1 : P.d - P.e ≤ P.d := by omega
    have h2 : 0 ≤ P.d - P.e := Nat.zero_le _
    have hr1 : Finset.range P.d = Finset.Ico 0 P.d := Finset.range_eq_Ico P.d
    have hr2 : Finset.range (P.d - P.e) = Finset.Ico 0 (P.d - P.e) := Finset.range_eq_Ico (P.d - P.e)
    rw [hr1, hr2, ← Finset.Ico_union_Ico_eq_Ico h2 h1]
  rw [hdecomp, Finset.sum_union]
  · have h1 : ∀ k ∈ Finset.range (P.d - P.e), (if P.d ≤ k + P.e then (3 : ℕ) else 1) = 1 := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)]
    have h2 : ∀ k ∈ Finset.Ico (P.d - P.e) P.d, (if P.d ≤ k + P.e then (3 : ℕ) else 1) = 3 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [if_pos (by omega)]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    have hc2 : (Finset.Ico (P.d - P.e) P.d).card = P.e := by
      rw [Nat.card_Ico]
      have hed : P.e < P.d := P.hed
      omega
    simp [Finset.sum_const, Finset.card_range, hc2, smul_eq_mul]
    have hed : P.e < P.d := P.hed
    have he1 : 1 ≤ P.e := P.he1
    omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_range] at hx
    rw [Finset.mem_Ico] at hy
    omega

theorem cOf_add {k r : ℕ} (hk : k < P.d) (hr : 1 ≤ r) :
    cOf P.d P.e k (r + 1) = cOf P.d P.e k r + 2 := by
  by_cases hL : P.d ≤ k + P.e
  · rw [cOf_L hL, cOf_L hL]; omega
  · rw [cOf_S hL, cOf_S hL]; omega

theorem cOf_succ_sub {k r : ℕ} (hk : k < P.d) (hr : r ≤ P.q) (hr1 : 1 ≤ r) :
    cOf P.d P.e k (r + 1) - cOf P.d P.e k r = 2 := by
  rw [cOf_add P hk hr1]
  omega

theorem image_JGs_sub_one (hqcop : Nat.Coprime P.e P.d) (hd2 : 2 ≤ P.d) :
    Finset.image (fun i => JGs P.d P.e i) (Finset.range (P.d - 1)) = (Finset.range P.d) \ {0} := by
  apply Finset.Subset.antisymm
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_range] at hi
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have hlt : JGs P.d P.e i < P.d := JGs_lt P.hdpos
      exact hlt
    · rw [Finset.mem_singleton]
      exact fun h => JGs_ne_zero_of_lt P.hdpos hqcop P.he1 P.hed hi h
  · intro x hx
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hx
    obtain ⟨hxlt, hx0⟩ := hx
    have heled : P.e ≤ P.d := le_of_lt P.hed
    obtain ⟨i, hi, hieq⟩ := JGs_surj P.hdpos hqcop heled hxlt
    have hine : i ≠ P.d - 1 := by
      intro hi'
      rw [hi'] at hieq
      have h0 := JGs_last P.hdpos P.he1 P.hed
      rw [h0] at hieq
      exact hx0 hieq.symm
    have hilt : i < P.d - 1 := by omega
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_range.mpr hilt, hieq⟩

theorem sum_LkOf_JGs (hqcop : Nat.Coprime P.e P.d) (hd2 : 2 ≤ P.d) :
    ∑ i ∈ Finset.range (P.d - 1), LkOf P.q P.d P.e (JGs P.d P.e i)
      = P.S - LkOf P.q P.d P.e 0 := by
  have himg := image_JGs_sub_one P hqcop hd2
  have hinj : Set.InjOn (fun i => JGs P.d P.e i) (Finset.range (P.d - 1)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    exact JGs_inj_on_range_sub_one P.hdpos hqcop P.he1 P.hed hx hy hxy
  have hsum := Finset.sum_image (s := Finset.range (P.d - 1))
    (g := fun i => JGs P.d P.e i) (f := fun k => LkOf P.q P.d P.e k) hinj
  rw [himg] at hsum
  rw [← hsum]
  have hsplit := Finset.add_sum_erase (Finset.range P.d)
    (fun k => LkOf P.q P.d P.e k) (Finset.mem_range.mpr P.hdpos)
  rw [← Finset.sdiff_singleton_eq_erase] at hsplit
  have hS : (∑ k ∈ Finset.range P.d, LkOf P.q P.d P.e k) = P.S := P.sum_LkOf_eq
  omega

theorem sum_cOf1_JGs (hqcop : Nat.Coprime P.e P.d) (hq : 1 ≤ P.q) (hd2 : 2 ≤ P.d) :
    ∑ i ∈ Finset.range (P.d - 1), cOf P.d P.e (JGs P.d P.e i) 1
      = ∑ k ∈ Finset.range P.d, cOf P.d P.e k 1 - cOf P.d P.e 0 1 := by
  have himg := image_JGs_sub_one P hqcop hd2
  have hinj : Set.InjOn (fun i => JGs P.d P.e i) (Finset.range (P.d - 1)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    exact JGs_inj_on_range_sub_one P.hdpos hqcop P.he1 P.hed hx hy hxy
  have hsum := Finset.sum_image (s := Finset.range (P.d - 1))
    (g := fun i => JGs P.d P.e i) (f := fun k => cOf P.d P.e k 1) hinj
  rw [himg] at hsum
  rw [← hsum]
  have hsplit := Finset.add_sum_erase (Finset.range P.d)
    (fun k => cOf P.d P.e k 1) (Finset.mem_range.mpr P.hdpos)
  rw [← Finset.sdiff_singleton_eq_erase] at hsplit
  have hle : cOf P.d P.e 0 1 ≤ ∑ k ∈ Finset.range P.d, cOf P.d P.e k 1 :=
    Finset.single_le_sum (f := fun k => cOf P.d P.e k 1)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr P.hdpos)
  omega

theorem sum_LkOf_JFp (hqcop : Nat.Coprime P.e P.d) :
    ∑ s ∈ Finset.range P.d, LkOf P.q P.d P.e (JFp P.d P.e s) = P.S := by
  have hbij : Finset.image (fun s => JFp P.d P.e s) (Finset.range P.d) = Finset.range P.d := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨s, -, rfl⟩ := hx
      exact Finset.mem_range.mpr (JFp_lt P.hdpos)
    · have hinjOn0 : Set.InjOn (fun s => JFp P.d P.e s) (Finset.range P.d) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_range] at hx hy
        exact JFp_inj P.hdpos hqcop hx hy hxy
      rw [Finset.card_range, Finset.card_image_of_injOn hinjOn0]
      simp
  have hinjOn : Set.InjOn (fun s => JFp P.d P.e s) (Finset.range P.d) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    exact JFp_inj P.hdpos hqcop hx hy hxy
  have himg := Finset.sum_image (s := Finset.range P.d)
    (g := fun s => JFp P.d P.e s) (f := fun k => LkOf P.q P.d P.e k) hinjOn
  rw [hbij] at himg
  rw [← himg]
  exact P.sum_LkOf_eq


theorem list_sum_map_range_eq (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

theorem bottomOddO_length {K0 : ℕ} (hq : 1 ≤ P.q) (hd2 : 2 ≤ P.d) (hK0 : K0 < P.d) :
    (bottomOddO P K0).length
      = if (K0 + P.e) % P.d = 0 then
          3 + (∑ i ∈ Finset.range (P.d - 1),
            ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
              + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4))
          - (P.d - 2)
          + ((LkOf P.q P.d P.e 0 - 3) + 1 + (cOf P.d P.e 0 1 - 1) + 2)
        else 2 := by
  unfold bottomOddO
  by_cases hss : (K0 + P.e) % P.d = 0
  · rw [if_pos hss, if_pos hss]
    have hflat : ((List.range (P.d - 2)).flatMap
        (fun i => (spiralSectorO P (JGs P.d P.e (i + 1))).tail)).length
        = ∑ i ∈ Finset.range (P.d - 2),
          ((LkOf P.q P.d P.e (JGs P.d P.e (i + 1)) - 2) + 1
            + (cOf P.d P.e (JGs P.d P.e (i + 1)) 1 - 1) + 4 - 1) := by
      rw [List.length_flatMap]
      rw [list_sum_map_range_eq]
      apply Finset.sum_congr rfl
      intro i _
      rw [List.length_tail, spiralSectorO_length]
    have hsp0 : (spiralSectorO P (JGs P.d P.e 0)).length
        = (LkOf P.q P.d P.e (JGs P.d P.e 0) - 2) + 1
          + (cOf P.d P.e (JGs P.d P.e 0) 1 - 1) + 4 :=
      spiralSectorO_length P
    have hsum_split : (∑ i ∈ Finset.range (P.d - 1),
          ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
            + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4))
        = ((LkOf P.q P.d P.e (JGs P.d P.e 0) - 2) + 1
            + (cOf P.d P.e (JGs P.d P.e 0) 1 - 1) + 4)
          + ∑ i ∈ Finset.range (P.d - 2),
            ((LkOf P.q P.d P.e (JGs P.d P.e (i + 1)) - 2) + 1
              + (cOf P.d P.e (JGs P.d P.e (i + 1)) 1 - 1) + 4) := by
      have hdecomp : P.d - 1 = (P.d - 2) + 1 := by omega
      conv_lhs => rw [hdecomp, Finset.sum_range_succ']
      rw [Nat.add_comm]
    have hge : P.d - 2 ≤ ∑ i ∈ Finset.range (P.d - 2),
        ((LkOf P.q P.d P.e (JGs P.d P.e (i + 1)) - 2) + 1
          + (cOf P.d P.e (JGs P.d P.e (i + 1)) 1 - 1) + 4) := by
      calc P.d - 2 = ∑ _i ∈ Finset.range (P.d - 2), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by
            have h1 : 2 ≤ LkOf P.q P.d P.e (JGs P.d P.e (i + 1)) := LkOf_ge_two hq
            omega)
    rw [List.length_append, List.length_append, List.length_append,
      hflat, hsp0, spiralSector0O_length P hq]
    simp only [List.length_cons, List.length_nil]
    have hflat2 : (∑ i ∈ Finset.range (P.d - 2),
          ((LkOf P.q P.d P.e (JGs P.d P.e (i + 1)) - 2) + 1
            + (cOf P.d P.e (JGs P.d P.e (i + 1)) 1 - 1) + 4 - 1))
        = (∑ i ∈ Finset.range (P.d - 2),
          ((LkOf P.q P.d P.e (JGs P.d P.e (i + 1)) - 2) + 1
            + (cOf P.d P.e (JGs P.d P.e (i + 1)) 1 - 1) + 4)) - (P.d - 2) := by
      have htg : ∀ i ∈ Finset.range (P.d - 2),
          1 ≤ ((LkOf P.q P.d P.e (JGs P.d P.e (i + 1)) - 2) + 1
            + (cOf P.d P.e (JGs P.d P.e (i + 1)) 1 - 1) + 4) := by
        intro i _
        have h1 : 2 ≤ LkOf P.q P.d P.e (JGs P.d P.e (i + 1)) := LkOf_ge_two hq
        omega
      rw [Finset.sum_tsub_distrib _ htg]
      simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hflat2]
    omega
  · rw [if_neg hss, if_neg hss]
    unfold bottomOddShort
    simp


theorem aux_step1 (hge : P.d + (P.d + 2 * P.e) ≤ P.S) :
    (P.d + 2 * P.e + 2 * P.d) + (P.S - P.d - (P.d + 2 * P.e)) = P.S + P.d := by
  have hle : P.d + 2 * P.e ≤ P.S - P.d := by omega
  have h1 : P.S - P.d - (P.d + 2 * P.e) + (P.d + 2 * P.e) = P.S - P.d :=
    Nat.sub_add_cancel hle
  omega

theorem aux_step2 (m : ℕ) (hSd : P.d ≤ P.S) :
    2 * (m * (P.S - P.d + 2 * P.d + P.d)) = 2 * (m * P.S) + 4 * (m * P.d) := by
  have e2 : P.S - P.d + 2 * P.d + P.d = P.S + 2 * P.d := by omega
  rw [e2]
  ring

theorem tourListO_length (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hαodd : (P.α - 3) % 2 = 0) (hqcop : Nat.Coprime P.e P.d) (hd2 : 2 ≤ P.d) :
    (tourListO P).length = P.α * P.S + P.d := by
  have hα : P.α = P.q + 1 := P.hα
  set m := (P.α - 3) / 2 with hm_def
  have hsumLk : ∑ k ∈ Finset.range P.d, LkOf P.q P.d P.e k = P.S := P.sum_LkOf_eq
  have hsumC1 : ∑ k ∈ Finset.range P.d, cOf P.d P.e k 1 = P.d + 2 * P.e := sum_cOf1_eq P hq
  have hsumJGsLk : ∑ i ∈ Finset.range (P.d - 1), LkOf P.q P.d P.e (JGs P.d P.e i)
      = P.S - LkOf P.q P.d P.e 0 := sum_LkOf_JGs P hqcop hd2
  have hsumJGsC : ∑ i ∈ Finset.range (P.d - 1), cOf P.d P.e (JGs P.d P.e i) 1
      = ∑ k ∈ Finset.range P.d, cOf P.d P.e k 1 - cOf P.d P.e 0 1 :=
    sum_cOf1_JGs P hqcop hq hd2
  have hsumLk1 : (∑ k ∈ Finset.range P.d, (LkOf P.q P.d P.e k - 1)) = P.S - P.d :=
    P.sum_LkOf_sub_one_eq
  have hexp : ∀ j, (excursionO P j).length =
      (∑ t ∈ Finset.range m,
        (cOf P.d P.e ((j + t * P.e) % P.d) (P.α - 1 - 2 * t)
          + (LkOf P.q P.d P.e ((j + t * P.e) % P.d) - 1
            - cOf P.d P.e ((j + t * P.e) % P.d) (P.α - 1 - 2 * t - 1)) + 1))
      + cOf P.d P.e ((j + m * P.e) % P.d) 2
      + (LkOf P.q P.d P.e ((j + m * P.e) % P.d) - 1 - cOf P.d P.e ((j + m * P.e) % P.d) 1)
      + (if ((j + m * P.e) % P.d + P.e) % P.d = 0 then
          3 + (∑ i ∈ Finset.range (P.d - 1),
            ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
              + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4))
          - (P.d - 2)
          + ((LkOf P.q P.d P.e 0 - 3) + 1 + (cOf P.d P.e 0 1 - 1) + 2)
        else 2)
      + (∑ t ∈ Finset.range m,
        ((LkOf P.q P.d P.e ((j + (m - t) * P.e) % P.d) - 1
            - cOf P.d P.e ((j + (m - t) * P.e) % P.d) (3 + 2 * t - 1) - 1)
          + cOf P.d P.e ((j + (m - t) * P.e) % P.d) (3 + 2 * t) + 2)) := by
    intro j
    unfold excursionO
    rw [List.length_append, List.length_append, List.length_append, List.length_append]
    have hf1 : ((List.range m).flatMap
        (fun t => downPairO P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d))).length
        = ∑ t ∈ Finset.range m,
          (cOf P.d P.e ((j + t * P.e) % P.d) (P.α - 1 - 2 * t)
            + (LkOf P.q P.d P.e ((j + t * P.e) % P.d) - 1
              - cOf P.d P.e ((j + t * P.e) % P.d) (P.α - 1 - 2 * t - 1)) + 1) := by
      rw [List.length_flatMap]
      rw [list_sum_map_range_eq]
      apply Finset.sum_congr rfl
      intro t _
      exact downPairO_length P
    have hf2 : ((List.range m).flatMap
        (fun t => upGroupO P (3 + 2 * t) ((j + (m - t) * P.e) % P.d))).length
        = ∑ t ∈ Finset.range m,
          ((LkOf P.q P.d P.e ((j + (m - t) * P.e) % P.d) - 1
              - cOf P.d P.e ((j + (m - t) * P.e) % P.d) (3 + 2 * t - 1) - 1)
            + cOf P.d P.e ((j + (m - t) * P.e) % P.d) (3 + 2 * t) + 2) := by
      rw [List.length_flatMap]
      rw [list_sum_map_range_eq]
      apply Finset.sum_congr rfl
      intro t _
      exact upGroupO_length P
    rw [hf1, hf2, segU_length, segD_length,
      bottomOddO_length P hq hd2 (Nat.mod_lt _ P.hdpos)]
  have hsum_flat : ∀ n ≤ P.d,
      ((List.range n).flatMap (fun s =>
        excursionO P (JFp P.d P.e s) ++
          [P.α * P.S + ((JFp P.d P.e s + P.e) % P.d)])).length
      = ∑ s ∈ Finset.range n, ((excursionO P (JFp P.d P.e s)).length + 1) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hn' : n ≤ P.d := by omega
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_singleton]
      rw [List.length_append, ih hn', Finset.sum_range_succ]
      simp only [List.length_append, List.length_singleton]
  have hperm1 : ∀ u : ℕ,
      (∑ s ∈ Finset.range P.d,
        (LkOf P.q P.d P.e ((JFp P.d P.e s + u * P.e) % P.d) - 1))
      = ∑ k ∈ Finset.range P.d, (LkOf P.q P.d P.e k - 1) := by
    intro u
    have hbij : Finset.image (fun s => (JFp P.d P.e s + u * P.e) % P.d)
        (Finset.range P.d) = Finset.range P.d := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨s, -, rfl⟩ := hx
        exact Finset.mem_range.mpr (Nat.mod_lt _ P.hdpos)
      · have hinjOn0 : Set.InjOn (fun s => (JFp P.d P.e s + u * P.e) % P.d)
            (Finset.range P.d) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_range] at hx hy
          have hcancel : ∀ a1 b1 : ℕ, (a1 + u * P.e) % P.d = (b1 + u * P.e) % P.d → a1 % P.d = b1 % P.d := by
            intro a1 b1 h1
            have hcc : ((a1 + u * P.e : ℕ) : ZMod P.d) = ((b1 + u * P.e : ℕ) : ZMod P.d) :=
              (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
            simp only [Nat.cast_add, Nat.cast_mul] at hcc
            have h2 : (a1 : ZMod P.d) = (b1 : ZMod P.d) := add_right_cancel hcc
            exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
          have h4 : JFp P.d P.e x = JFp P.d P.e y := by
            have hlt1 : JFp P.d P.e x < P.d := JFp_lt P.hdpos
            have hlt2 : JFp P.d P.e y < P.d := JFp_lt P.hdpos
            have h5 := hcancel _ _ hxy
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h5
            exact h5
          exact JFp_inj P.hdpos hqcop hx hy h4
        rw [Finset.card_range, Finset.card_image_of_injOn hinjOn0]
        simp
    have hinjOn : Set.InjOn (fun s => (JFp P.d P.e s + u * P.e) % P.d)
        (Finset.range P.d) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_range] at hx hy
      have hcancel : ∀ a1 b1 : ℕ, (a1 + u * P.e) % P.d = (b1 + u * P.e) % P.d → a1 % P.d = b1 % P.d := by
        intro a1 b1 h1
        have hcc : ((a1 + u * P.e : ℕ) : ZMod P.d) = ((b1 + u * P.e : ℕ) : ZMod P.d) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
        simp only [Nat.cast_add, Nat.cast_mul] at hcc
        have h2 : (a1 : ZMod P.d) = (b1 : ZMod P.d) := add_right_cancel hcc
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
      have h4 : JFp P.d P.e x = JFp P.d P.e y := by
        have hlt1 : JFp P.d P.e x < P.d := JFp_lt P.hdpos
        have hlt2 : JFp P.d P.e y < P.d := JFp_lt P.hdpos
        have h5 := hcancel _ _ hxy
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h5
        exact h5
      exact JFp_inj P.hdpos hqcop hx hy h4
    have himg := Finset.sum_image (s := Finset.range P.d)
      (g := fun s => (JFp P.d P.e s + u * P.e) % P.d)
      (f := fun k => LkOf P.q P.d P.e k - 1) hinjOn
    rw [hbij] at himg
    exact himg.symm
  have hperm2 : ∀ (v u : ℕ),
      (∑ s ∈ Finset.range P.d,
        cOf P.d P.e ((JFp P.d P.e s + u * P.e) % P.d) v)
      = ∑ s ∈ Finset.range P.d, cOf P.d P.e s v := by
    intro v u
    have hbij : Finset.image (fun s => (JFp P.d P.e s + u * P.e) % P.d)
        (Finset.range P.d) = Finset.range P.d := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨s, -, rfl⟩ := hx
        exact Finset.mem_range.mpr (Nat.mod_lt _ P.hdpos)
      · have hinjOn0 : Set.InjOn (fun s => (JFp P.d P.e s + u * P.e) % P.d)
            (Finset.range P.d) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_range] at hx hy
          have hcancel : ∀ a1 b1 : ℕ, (a1 + u * P.e) % P.d = (b1 + u * P.e) % P.d → a1 % P.d = b1 % P.d := by
            intro a1 b1 h1
            have hcc : ((a1 + u * P.e : ℕ) : ZMod P.d) = ((b1 + u * P.e : ℕ) : ZMod P.d) :=
              (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
            simp only [Nat.cast_add, Nat.cast_mul] at hcc
            have h2 : (a1 : ZMod P.d) = (b1 : ZMod P.d) := add_right_cancel hcc
            exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
          have h4 : JFp P.d P.e x = JFp P.d P.e y := by
            have hlt1 : JFp P.d P.e x < P.d := JFp_lt P.hdpos
            have hlt2 : JFp P.d P.e y < P.d := JFp_lt P.hdpos
            have h5 := hcancel _ _ hxy
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h5
            exact h5
          exact JFp_inj P.hdpos hqcop hx hy h4
        rw [Finset.card_range, Finset.card_image_of_injOn hinjOn0]
        simp
    have hinjOn : Set.InjOn (fun s => (JFp P.d P.e s + u * P.e) % P.d)
        (Finset.range P.d) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_range] at hx hy
      have hcancel : ∀ a1 b1 : ℕ, (a1 + u * P.e) % P.d = (b1 + u * P.e) % P.d → a1 % P.d = b1 % P.d := by
        intro a1 b1 h1
        have hcc : ((a1 + u * P.e : ℕ) : ZMod P.d) = ((b1 + u * P.e : ℕ) : ZMod P.d) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
        simp only [Nat.cast_add, Nat.cast_mul] at hcc
        have h2 : (a1 : ZMod P.d) = (b1 : ZMod P.d) := add_right_cancel hcc
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
      have h4 : JFp P.d P.e x = JFp P.d P.e y := by
        have hlt1 : JFp P.d P.e x < P.d := JFp_lt P.hdpos
        have hlt2 : JFp P.d P.e y < P.d := JFp_lt P.hdpos
        have h5 := hcancel _ _ hxy
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h5
        exact h5
      exact JFp_inj P.hdpos hqcop hx hy h4
    have himg := Finset.sum_image (s := Finset.range P.d)
      (g := fun s => (JFp P.d P.e s + u * P.e) % P.d)
      (f := fun k => cOf P.d P.e k v) hinjOn
    rw [hbij] at himg
    exact himg.symm
  have htelesc_down : ∀ r : ℕ, 2 ≤ r →
      (∑ s ∈ Finset.range P.d, cOf P.d P.e s r)
      = (∑ s ∈ Finset.range P.d, cOf P.d P.e s (r - 1)) + 2 * P.d := by
    intro r hr
    have hterm : ∀ k ∈ Finset.range P.d, cOf P.d P.e k r = cOf P.d P.e k (r - 1) + 2 := by
      intro k _
      by_cases hL : P.d ≤ k + P.e
      · rw [cOf_L hL, cOf_L hL]; omega
      · rw [cOf_S hL, cOf_S hL]; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have htelesc_up : ∀ r : ℕ, 1 ≤ r →
      (∑ s ∈ Finset.range P.d, cOf P.d P.e s (r + 1))
      = (∑ s ∈ Finset.range P.d, cOf P.d P.e s r) + 2 * P.d := by
    intro r hr
    have hterm : ∀ k ∈ Finset.range P.d, cOf P.d P.e k (r + 1) = cOf P.d P.e k r + 2 := by
      intro k _
      by_cases hL : P.d ≤ k + P.e
      · rw [cOf_L hL, cOf_L hL]; omega
      · rw [cOf_S hL, cOf_S hL]; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have hlong_count : (∑ s ∈ Finset.range P.d,
        (if ((JFp P.d P.e s + m * P.e) % P.d + P.e) % P.d = 0 then
          3 + (∑ i ∈ Finset.range (P.d - 1),
            ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
              + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4))
          - (P.d - 2)
          + ((LkOf P.q P.d P.e 0 - 3) + 1 + (cOf P.d P.e 0 1 - 1) + 2)
        else 2))
      = 2 * P.d + ((∑ i ∈ Finset.range (P.d - 1),
            ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
              + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4))
          - (P.d - 2)
          + ((LkOf P.q P.d P.e 0 - 3) + 1 + (cOf P.d P.e 0 1 - 1) + 2) + 1) := by
    have hlong_unique : ∀ s ∈ Finset.range P.d,
        ((JFp P.d P.e s + m * P.e) % P.d + P.e) % P.d = 0
          ↔ ((JFp P.d P.e s + m * P.e) % P.d) = P.d - P.e := by
      intro s _
      have hed2 : P.e < P.d := P.hed
      have he1' : 1 ≤ P.e := P.he1
      have hlt1 : (JFp P.d P.e s + m * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
      have hde : P.d - P.e < P.d := by omega
      constructor
      · intro h
        have hdvd : P.d ∣ (JFp P.d P.e s + m * P.e) % P.d + P.e := Nat.dvd_of_mod_eq_zero h
        obtain ⟨t, ht⟩ := hdvd
        have hlt : (JFp P.d P.e s + m * P.e) % P.d + P.e < 2 * P.d := by omega
        have ht1 : t = 1 := by
          have hpos2 : 0 < (JFp P.d P.e s + m * P.e) % P.d + P.e := by omega
          rw [ht] at hpos2 hlt
          have hdpos : 0 < P.d := P.hdpos
          have htpos : 0 < t := by
            by_cases ht0 : t = 0
            · subst ht0; simp at hpos2
            · omega
          have htd : t < 2 := by
            by_contra hcon
            push Not at hcon
            have hd2 : P.d * 2 ≤ P.d * t := Nat.mul_le_mul_left P.d hcon
            omega
          omega
        rw [ht1] at ht
        omega
      · intro h
        rw [h]
        have e1 : P.d - P.e + P.e = P.d := by omega
        rw [e1, Nat.mod_self]
    set s0 := (P.d - (m + 1) % P.d) % P.d with hs0_def
    have hs0 : s0 < P.d := Nat.mod_lt _ P.hdpos
    have hs0mem : s0 ∈ Finset.range P.d := Finset.mem_range.mpr hs0
    have hs0val : (JFp P.d P.e s0 + m * P.e) % P.d = P.d - P.e := by
      have hstep1 : (JFp P.d P.e s0 + m * P.e) % P.d = ((s0 + m) * P.e) % P.d := by
        show ((s0 * P.e) % P.d + m * P.e) % P.d = ((s0 + m) * P.e) % P.d
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        ring
      rw [hstep1]
      have hsm : (s0 + m + 1) % P.d = 0 := by
        have hdiv : P.d * ((m + 1) / P.d) + (m + 1) % P.d = m + 1 := Nat.div_add_mod _ _
        have hdpos : 0 < P.d := P.hdpos
        have hmodlt : (m + 1) % P.d < P.d := Nat.mod_lt _ P.hdpos
        have hmodpos : 0 < (m + 1) % P.d ∨ (m + 1) % P.d = 0 := by omega
        have hs0_eq : s0 = (P.d - (m + 1) % P.d) % P.d := hs0_def
        have hsum_eq : s0 + (m + 1) % P.d = P.d ∨ s0 + (m + 1) % P.d = 0 := by
          rw [hs0_eq]
          by_cases hm0 : (m + 1) % P.d = 0
          · right
            rw [hm0]
            simp
          · left
            have h1 : (P.d - (m + 1) % P.d) % P.d = P.d - (m + 1) % P.d := by
              rw [Nat.mod_eq_of_lt (by omega)]
            omega
        have hfinal : s0 + m + 1 = P.d * (((m + 1) / P.d) + 1) ∨ s0 + m + 1 = P.d * ((m + 1) / P.d) := by
          rcases hsum_eq with hsum_eq | hsum_eq
          · left
            have e1 : P.d * (((m + 1) / P.d) + 1) = P.d * ((m + 1) / P.d) + P.d := by ring
            omega
          · right; omega
        rcases hfinal with hfinal | hfinal
        · rw [hfinal, Nat.mul_mod_right]
        · rw [hfinal, Nat.mul_mod_right]
      have hk0eq : ((s0 + m) * P.e) % P.d = P.d - P.e := by
        have hmod0 : (((s0 + m) * P.e) % P.d + P.e) % P.d = 0 := by
          have hX : ∀ x y : ℕ, ((x % P.d) + y) % P.d = (x + y) % P.d := by
            intro x y
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h1 : ((s0 + m) * P.e + P.e) % P.d = 0 := by
            have h2 : (s0 + m) * P.e + P.e = (s0 + m + 1) * P.e := by ring
            rw [h2, Nat.mul_mod, hsm]
            simp
          have h3 := hX ((s0 + m) * P.e) P.e
          rw [h1] at h3
          exact h3
        have hdvd : P.d ∣ ((s0 + m) * P.e) % P.d + P.e := Nat.dvd_of_mod_eq_zero hmod0
        obtain ⟨t, ht⟩ := hdvd
        have hlt1 : (s0 + m) * P.e % P.d < P.d := Nat.mod_lt _ P.hdpos
        have hed2 : P.e < P.d := P.hed
        have hlt : ((s0 + m) * P.e) % P.d + P.e < 2 * P.d := by omega
        have ht1 : t = 1 := by
          have hpos2 : 0 < ((s0 + m) * P.e) % P.d + P.e := by
            have he1' : 1 ≤ P.e := P.he1
            omega
          rw [ht] at hpos2 hlt
          have hdpos : 0 < P.d := P.hdpos
          have htpos : 0 < t := by
            by_cases ht0 : t = 0
            · subst ht0; simp at hpos2
            · omega
          have htd : t < 2 := by
            by_contra hcon
            push Not at hcon
            have hd2 : P.d * 2 ≤ P.d * t := Nat.mul_le_mul_left P.d hcon
            omega
          omega
        rw [ht1] at ht
        omega
      exact hk0eq
    have hcond : ∀ s ∈ Finset.range P.d,
        (((JFp P.d P.e s + m * P.e) % P.d + P.e) % P.d = 0) ↔ s = s0 := by
      intro s hs
      have hslt : s < P.d := Finset.mem_range.mp hs
      rw [hlong_unique s hs]
      have hcancel : ∀ a1 b1 : ℕ, (a1 + m * P.e) % P.d = (b1 + m * P.e) % P.d → a1 % P.d = b1 % P.d := by
        intro a1 b1 hh
        have hcc : ((a1 + m * P.e : ℕ) : ZMod P.d) = ((b1 + m * P.e : ℕ) : ZMod P.d) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
        simp only [Nat.cast_add, Nat.cast_mul] at hcc
        have h3 : (a1 : ZMod P.d) = (b1 : ZMod P.d) := add_right_cancel hcc
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h3
      constructor
      · intro h
        have h1 : (JFp P.d P.e s + m * P.e) % P.d = (JFp P.d P.e s0 + m * P.e) % P.d := by
          rw [h, hs0val]
        have h4 := hcancel _ _ h1
        rw [Nat.mod_eq_of_lt (JFp_lt P.hdpos), Nat.mod_eq_of_lt (JFp_lt P.hdpos)] at h4
        exact JFp_inj P.hdpos hqcop hslt hs0 h4
      · intro hseq
        rw [hseq]
        exact hs0val
    have hsplit := Finset.add_sum_erase (Finset.range P.d)
      (fun s => if ((JFp P.d P.e s + m * P.e) % P.d + P.e) % P.d = 0 then
        3 + (∑ i ∈ Finset.range (P.d - 1),
          ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
            + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4))
        - (P.d - 2)
        + ((LkOf P.q P.d P.e 0 - 3) + 1 + (cOf P.d P.e 0 1 - 1) + 2)
      else 2) hs0mem
    rw [← hsplit, ← Finset.sdiff_singleton_eq_erase]
    have hrest : ∀ s ∈ (Finset.range P.d) \ {s0},
        (if ((JFp P.d P.e s + m * P.e) % P.d + P.e) % P.d = 0 then
          3 + (∑ i ∈ Finset.range (P.d - 1),
            ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
              + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4))
          - (P.d - 2)
          + ((LkOf P.q P.d P.e 0 - 3) + 1 + (cOf P.d P.e 0 1 - 1) + 2)
        else 2) = 2 := by
      intro s hs
      rw [Finset.mem_sdiff] at hs
      have hne : s ≠ s0 := by
        intro hseq
        exact hs.2 (by rw [hseq]; exact Finset.mem_singleton_self s0)
      rw [if_neg]
      intro hcond0
      exact hne ((hcond s (Finset.mem_range.mpr (Finset.mem_range.mp hs.1))).mp hcond0)
    rw [Finset.sum_congr rfl hrest]
    have hSsp_ge : P.d - 1 ≤ ∑ i ∈ Finset.range (P.d - 1),
        ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
          + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4) := by
      have htg : ∀ i ∈ Finset.range (P.d - 1),
          1 ≤ ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
            + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4) := by
        intro i _
        have hLk : 2 ≤ LkOf P.q P.d P.e (JGs P.d P.e i) := LkOf_ge_two hq
        omega
      calc P.d - 1 = ∑ _i ∈ Finset.range (P.d - 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum htg
    have hcond0 : ((JFp P.d P.e s0 + m * P.e) % P.d + P.e) % P.d = 0 :=
      (hcond s0 hs0mem).mpr rfl
    split_ifs with hif
    · have hcard : ((Finset.range P.d) \ {s0}).card = P.d - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hs0mem)]
        simp
      have hsum2 : (∑ x ∈ (Finset.range P.d) \ {s0}, (2 : ℕ)) = (P.d - 1) * 2 := by
        rw [Finset.sum_const, hcard, smul_eq_mul]
      rw [hsum2]
      omega
  unfold tourListO
  rw [hsum_flat P.d (le_refl _)]
  have hstep1 : ∀ s ∈ Finset.range P.d, (excursionO P (JFp P.d P.e s)).length + 1 =
      (∑ t ∈ Finset.range m,
        (cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t)
          + (LkOf P.q P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) - 1
            - cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t - 1)) + 1))
      + cOf P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) 2
      + (LkOf P.q P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) - 1 - cOf P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) 1)
      + (if ((JFp P.d P.e s + m * P.e) % P.d + P.e) % P.d = 0 then
          3 + (∑ i ∈ Finset.range (P.d - 1),
            ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
              + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4))
          - (P.d - 2)
          + ((LkOf P.q P.d P.e 0 - 3) + 1 + (cOf P.d P.e 0 1 - 1) + 2)
        else 2)
      + (∑ t ∈ Finset.range m,
        ((LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 1
            - cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1) - 1)
          + cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t) + 2))
      + 1 := by
    intro s hs
    rw [hexp (JFp P.d P.e s)]
  rw [Finset.sum_congr rfl hstep1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hlong_count]
  have hswap1 : (∑ s ∈ Finset.range P.d, ∑ t ∈ Finset.range m,
        (cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t)
          + (LkOf P.q P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) - 1
            - cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t - 1)) + 1))
      = ∑ t ∈ Finset.range m, ∑ s ∈ Finset.range P.d,
        (cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t)
          + (LkOf P.q P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) - 1
            - cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t - 1)) + 1) :=
    Finset.sum_comm
  have hswap2 : (∑ s ∈ Finset.range P.d, ∑ t ∈ Finset.range m,
        ((LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 1
            - cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1) - 1)
          + cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t) + 2))
      = ∑ t ∈ Finset.range m, ∑ s ∈ Finset.range P.d,
        ((LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 1
            - cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1) - 1)
          + cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t) + 2) :=
    Finset.sum_comm
  rw [hswap1, hswap2]
  have hdown_t : ∀ t ∈ Finset.range m,
      (∑ s ∈ Finset.range P.d,
        (cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t)
          + (LkOf P.q P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) - 1
            - cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t - 1)) + 1))
      = (P.S - P.d) + 2 * P.d + P.d := by
    intro t ht
    have ht' : t < m := Finset.mem_range.mp ht
    have hA : (∑ s ∈ Finset.range P.d,
          cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t))
        = ∑ s ∈ Finset.range P.d, cOf P.d P.e s (P.α - 1 - 2 * t) := hperm2 _ _
    have hB : (∑ s ∈ Finset.range P.d,
          (LkOf P.q P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) - 1))
        = ∑ s ∈ Finset.range P.d, (LkOf P.q P.d P.e s - 1) := hperm1 _
    have hC : (∑ s ∈ Finset.range P.d,
          cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t - 1))
        = ∑ s ∈ Finset.range P.d, cOf P.d P.e s (P.α - 1 - 2 * t - 1) := hperm2 _ _
    have hle2 : ∀ s ∈ Finset.range P.d,
        cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t - 1)
          ≤ LkOf P.q P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) - 1 := by
      intro s _
      have hk : (JFp P.d P.e s + t * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
      have h1 : cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t - 1)
          ≤ LkOf P.q P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) - 2 :=
        cOf_le_LkOf_sub_two (by omega) (by omega)
      have hLk : 2 ≤ LkOf P.q P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) := LkOf_ge_two hq
      omega
    have htele : (∑ s ∈ Finset.range P.d, cOf P.d P.e s (P.α - 1 - 2 * t))
        = (∑ s ∈ Finset.range P.d, cOf P.d P.e s (P.α - 1 - 2 * t - 1)) + 2 * P.d :=
      htelesc_down _ (by omega)
    have hsplit : (∑ s ∈ Finset.range P.d,
          (cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t)
            + (LkOf P.q P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) - 1
              - cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t - 1)) + 1))
        = (∑ s ∈ Finset.range P.d, cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t))
          + ((∑ s ∈ Finset.range P.d, (LkOf P.q P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) - 1))
            - (∑ s ∈ Finset.range P.d, cOf P.d P.e ((JFp P.d P.e s + t * P.e) % P.d) (P.α - 1 - 2 * t - 1)))
          + (∑ s ∈ Finset.range P.d, (1 : ℕ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_tsub_distrib _ hle2]
    rw [hsplit, hA, hB, hC, htele, hsumLk1]
    have hsum1 : (∑ s ∈ Finset.range P.d, (1 : ℕ)) = P.d := by simp
    rw [hsum1]
    have hCd_ge : (∑ s ∈ Finset.range P.d, cOf P.d P.e s (P.α - 1 - 2 * t - 1))
        ≤ P.S - P.d := by
      rw [← hsumLk1]
      exact Finset.sum_le_sum (fun s hs => by
        have hk : s < P.d := Finset.mem_range.mp hs
        have h1 : cOf P.d P.e s (P.α - 1 - 2 * t - 1) ≤ LkOf P.q P.d P.e s - 2 :=
          cOf_le_LkOf_sub_two (by omega) (by omega)
        have hLk : 2 ≤ LkOf P.q P.d P.e s := LkOf_ge_two hq
        omega)
    omega
  have hup_t : ∀ t ∈ Finset.range m,
      (∑ s ∈ Finset.range P.d,
        ((LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 1
            - cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1) - 1)
          + cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t) + 2))
      = (P.S - P.d) + 2 * P.d + P.d := by
    intro t ht
    have ht' : t < m := Finset.mem_range.mp ht
    have hA : (∑ s ∈ Finset.range P.d,
          cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t))
        = ∑ s ∈ Finset.range P.d, cOf P.d P.e s (3 + 2 * t) := hperm2 _ _
    have hB : (∑ s ∈ Finset.range P.d,
          (LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 1))
        = ∑ s ∈ Finset.range P.d, (LkOf P.q P.d P.e s - 1) := hperm1 _
    have hC : (∑ s ∈ Finset.range P.d,
          cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1))
        = ∑ s ∈ Finset.range P.d, cOf P.d P.e s (3 + 2 * t - 1) := hperm2 _ _
    have hle2 : ∀ s ∈ Finset.range P.d,
        cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1)
          ≤ LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 1 := by
      intro s _
      have hk : (JFp P.d P.e s + t * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
      have h1 : cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1)
          ≤ LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 2 :=
        cOf_le_LkOf_sub_two (by omega) (by omega)
      have hLk : 2 ≤ LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) := LkOf_ge_two hq
      omega
    have htele : (∑ s ∈ Finset.range P.d, cOf P.d P.e s (3 + 2 * t))
        = (∑ s ∈ Finset.range P.d, cOf P.d P.e s (3 + 2 * t - 1)) + 2 * P.d := by
      have hrow : 3 + 2 * t - 1 + 1 = 3 + 2 * t := by omega
      have h := htelesc_up (3 + 2 * t - 1) (by omega)
      rw [hrow] at h
      exact h
    have hsplit : (∑ s ∈ Finset.range P.d,
          ((LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 1
              - cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1) - 1)
            + cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t) + 2))
        = ((∑ s ∈ Finset.range P.d, (LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 1))
            - (∑ s ∈ Finset.range P.d, cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1)))
          + (∑ s ∈ Finset.range P.d, cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t))
          + (∑ s ∈ Finset.range P.d, (1 : ℕ)) := by
      have hterm : ∀ s ∈ Finset.range P.d,
          ((LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 1
              - cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1) - 1)
            + cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t) + 2)
          = (LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 1
              - cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1))
            + (cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t) + 1) := by
        intro s hs
        set X := LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) with hXdef
        set c0 := cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1) with hcdef
        set C0 := cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t) with hCdef
        have hb2 : c0 ≤ X - 2 := cOf_le_LkOf_sub_two (by omega) (by omega)
        have hX2 : 2 ≤ X := LkOf_ge_two hq
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_tsub_distrib _ hle2,
        Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hge1 : (∑ s ∈ Finset.range P.d, cOf P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) (3 + 2 * t - 1))
          ≤ ∑ s ∈ Finset.range P.d, (LkOf P.q P.d P.e ((JFp P.d P.e s + (m - t) * P.e) % P.d) - 1) :=
        Finset.sum_le_sum hle2
      omega
    rw [hsplit, hA, hB, hC, htele, hsumLk1]
    have hsumc : (∑ s ∈ Finset.range P.d, cOf P.d P.e s (3 + 2 * t - 1))
        ≤ ∑ s ∈ Finset.range P.d, (LkOf P.q P.d P.e s - 1) := by
      have hle2' : ∀ s ∈ Finset.range P.d,
          cOf P.d P.e s (3 + 2 * t - 1) ≤ LkOf P.q P.d P.e s - 1 := by
        intro s _
        have hk : s < P.d := Finset.mem_range.mp ‹s ∈ Finset.range P.d›
        have h1 : cOf P.d P.e s (3 + 2 * t - 1) ≤ LkOf P.q P.d P.e s - 2 :=
          cOf_le_LkOf_sub_two (by omega) (by omega)
        have hLk : 2 ≤ LkOf P.q P.d P.e s := LkOf_ge_two hq
        omega
      exact Finset.sum_le_sum hle2'
    rw [hsumLk1] at hsumc
    have hsum1 : (∑ s ∈ Finset.range P.d, (1 : ℕ)) = P.d := by simp
    rw [hsum1]
    omega
  rw [Finset.sum_congr rfl hdown_t, Finset.sum_congr rfl hup_t]
  have hsegD_sum : (∑ s ∈ Finset.range P.d,
        (LkOf P.q P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) - 1
          - cOf P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) 1))
      = (∑ k ∈ Finset.range P.d, (LkOf P.q P.d P.e k - 1))
        - (∑ k ∈ Finset.range P.d, cOf P.d P.e k 1) := by
    have hle2 : ∀ s ∈ Finset.range P.d,
        cOf P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) 1
          ≤ LkOf P.q P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) - 1 := by
      intro s _
      have h1 : cOf P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) 1
          ≤ LkOf P.q P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) - 2 :=
        cOf_le_LkOf_sub_two (by omega) (by omega)
      have hLk : 2 ≤ LkOf P.q P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) := LkOf_ge_two hq
      omega
    rw [Finset.sum_tsub_distrib _ hle2, hperm1 m, hperm2 1 m]
  have hsegU_sum : (∑ s ∈ Finset.range P.d,
        cOf P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) 2)
      = ∑ k ∈ Finset.range P.d, cOf P.d P.e k 2 :=
    hperm2 2 m
  have hc2_eq : (∑ k ∈ Finset.range P.d, cOf P.d P.e k 2)
      = (∑ k ∈ Finset.range P.d, cOf P.d P.e k 1) + 2 * P.d :=
    htelesc_up 1 (by omega)
  rw [hsegD_sum, hsegU_sum, hc2_eq, hsumLk1, hsumC1]
  have hSsp_expand : (∑ i ∈ Finset.range (P.d - 1),
        ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
          + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4))
      = ((∑ i ∈ Finset.range (P.d - 1), (LkOf P.q P.d P.e (JGs P.d P.e i) - 2))
        + (∑ i ∈ Finset.range (P.d - 1), (cOf P.d P.e (JGs P.d P.e i) 1 - 1)))
        + (P.d - 1) * 5 := by
    have h1 : ∀ i ∈ Finset.range (P.d - 1),
        ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + 1
          + (cOf P.d P.e (JGs P.d P.e i) 1 - 1) + 4)
        = ((LkOf P.q P.d P.e (JGs P.d P.e i) - 2) + (cOf P.d P.e (JGs P.d P.e i) 1 - 1)) + 5 := by
      intro i _
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hSsp_expand]
  have hsumLk2 : (∑ i ∈ Finset.range (P.d - 1), (LkOf P.q P.d P.e (JGs P.d P.e i) - 2))
      = (P.S - LkOf P.q P.d P.e 0) - 2 * (P.d - 1) := by
    have hle : ∀ i ∈ Finset.range (P.d - 1), 2 ≤ LkOf P.q P.d P.e (JGs P.d P.e i) := by
      intro i _
      exact LkOf_ge_two hq
    rw [Finset.sum_tsub_distrib _ hle, hsumJGsLk]
    simp [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have hsumC1m1 : (∑ i ∈ Finset.range (P.d - 1), (cOf P.d P.e (JGs P.d P.e i) 1 - 1))
      = (P.d + 2 * P.e - cOf P.d P.e 0 1) - (P.d - 1) := by
    have hle : ∀ i ∈ Finset.range (P.d - 1), 1 ≤ cOf P.d P.e (JGs P.d P.e i) 1 := by
      intro i _
      exact cOf_pos (by omega)
    rw [Finset.sum_tsub_distrib _ hle, hsumJGsC, hsumC1]
    simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hsumLk2, hsumC1m1]
  have hLk0_ge : 3 ≤ LkOf P.q P.d P.e 0 := by
    rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := 0) with h | h <;> omega
  have hc01_ge : 1 ≤ cOf P.d P.e 0 1 := cOf_pos (by omega)
  have hS1 : LkOf P.q P.d P.e 0 + 2 * (P.d - 1) ≤ P.S := by
    have hge : 2 * (P.d - 1) ≤ ∑ i ∈ Finset.range (P.d - 1), LkOf P.q P.d P.e (JGs P.d P.e i) := by
      calc 2 * (P.d - 1) = ∑ _i ∈ Finset.range (P.d - 1), 2 := by
            simp [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => LkOf_ge_two hq)
    rw [hsumJGsLk] at hge
    omega
  have hS2 : cOf P.d P.e 0 1 + (P.d - 1) ≤ P.d + 2 * P.e := by
    have hge : (P.d - 1) ≤ ∑ i ∈ Finset.range (P.d - 1), cOf P.d P.e (JGs P.d P.e i) 1 := by
      calc (P.d - 1) = ∑ _i ∈ Finset.range (P.d - 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => cOf_pos (by omega))
    rw [hsumJGsC, hsumC1] at hge
    omega
  have hα_eq : P.α = 2 * m + 3 := by omega
  have hSd : P.d ≤ P.S := by
    rw [P.hS_closed]
    have e1 : (2 * P.q + 1) * P.d = P.d + 2 * P.q * P.d := by ring
    omega
  have hαS : P.α * P.S = 2 * (m * (P.S - P.d)) + 2 * (m * P.d) + 3 * P.S := by
    have e1 : m * (P.S - P.d) + m * P.d = m * P.S := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hSd]
    rw [hα_eq]
    have e2 : (2 * m + 3) * P.S = 2 * (m * P.S) + 3 * P.S := by ring
    rw [e2]
    omega
  rw [hαS]
  have hsum_const_m : (∑ x ∈ Finset.range m, (P.S - P.d + 2 * P.d + P.d)) = m * (P.S - P.d + 2 * P.d + P.d) := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum_one : (∑ x ∈ Finset.range P.d, (1 : ℕ)) = P.d := by simp
  rw [hsum_const_m, hsum_one]
  have hm_expand : m * (P.S - P.d + 2 * P.d + P.d)
      = m * (P.S - P.d) + m * (2 * P.d) + m * P.d := by ring
  have hm2 : m * (2 * P.d) = 2 * (m * P.d) := by ring
  have hSd2 : P.d ≤ P.S := by
    rw [P.hS_closed]
    have e1 : (2 * P.q + 1) * P.d = P.d + 2 * P.q * P.d := by ring
    omega
  have hmd : m * (P.S - P.d) + m * P.d = m * P.S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hSd2]
  have hmS : 2 * (m * (P.S - P.d)) + 2 * (m * P.d) = 2 * (m * P.S) := by
    have e1 : m * (P.S - P.d) + m * P.d = m * P.S := hmd
    omega
  have hαS2 : P.α * P.S = 2 * (m * P.S) + 3 * P.S := by
    rw [hα_eq]
    ring
  have hSsp_ge : P.d - 2 ≤ (P.S - LkOf P.q P.d P.e 0) - 2 * (P.d - 1)
        + ((P.d + 2 * P.e - cOf P.d P.e 0 1) - (P.d - 1)) + (P.d - 1) * 5 := by
    omega
  have hBlk : (P.S - LkOf P.q P.d P.e 0 - 2 * (P.d - 1) + (P.d + 2 * P.e - cOf P.d P.e 0 1 - (P.d - 1)) + (P.d - 1) * 5 -
                (P.d - 2) +
              (LkOf P.q P.d P.e 0 - 3 + 1 + (cOf P.d P.e 0 1 - 1) + 2) +
            1)
      = P.S + 2 * P.e + 2 * P.d := by
    have h1 : (P.S - LkOf P.q P.d P.e 0 - 2 * (P.d - 1) + (P.d + 2 * P.e - cOf P.d P.e 0 1 - (P.d - 1)) + (P.d - 1) * 5)
        = (P.S - (LkOf P.q P.d P.e 0 + 2 * (P.d - 1))) + (P.d + 2 * P.e - (cOf P.d P.e 0 1 + (P.d - 1))) + (P.d - 1) * 5 := by
      have e1 : P.S - LkOf P.q P.d P.e 0 - 2 * (P.d - 1) = P.S - (LkOf P.q P.d P.e 0 + 2 * (P.d - 1)) := by omega
      have e2 : P.d + 2 * P.e - cOf P.d P.e 0 1 - (P.d - 1) = P.d + 2 * P.e - (cOf P.d P.e 0 1 + (P.d - 1)) := by omega
      rw [e1, e2]
    have h2 : (P.S - (LkOf P.q P.d P.e 0 + 2 * (P.d - 1))) + (P.d + 2 * P.e - (cOf P.d P.e 0 1 + (P.d - 1))) + (P.d - 1) * 5
        = (P.S + 2 * P.e) - (LkOf P.q P.d P.e 0 + cOf P.d P.e 0 1) + (P.d - 1) * 5 - 2 * (P.d - 1) - (P.d - 1) + P.d := by
      have e1 : P.S - (LkOf P.q P.d P.e 0 + 2 * (P.d - 1)) + (P.d + 2 * P.e - (cOf P.d P.e 0 1 + (P.d - 1)))
          = ((P.S + 2 * P.e) - (LkOf P.q P.d P.e 0 + cOf P.d P.e 0 1)) + P.d - 2 * (P.d - 1) - (P.d - 1) := by omega
      rw [e1]
      omega
    have h3 : ((P.S + 2 * P.e) - (LkOf P.q P.d P.e 0 + cOf P.d P.e 0 1) + (P.d - 1) * 5 - 2 * (P.d - 1) - (P.d - 1) + P.d)
        - (P.d - 2) + (LkOf P.q P.d P.e 0 - 3 + 1 + (cOf P.d P.e 0 1 - 1) + 2) + 1
        = P.S + 2 * P.e + 2 * P.d := by
      have e1 : LkOf P.q P.d P.e 0 - 3 + 1 + (cOf P.d P.e 0 1 - 1) + 2
          = (LkOf P.q P.d P.e 0 + cOf P.d P.e 0 1) - 1 := by omega
      rw [e1]
      have e2 : (P.S + 2 * P.e) - (LkOf P.q P.d P.e 0 + cOf P.d P.e 0 1) + (P.d - 1) * 5 - 2 * (P.d - 1) - (P.d - 1) + P.d - (P.d - 2)
          = ((P.S + 2 * P.e) - (LkOf P.q P.d P.e 0 + cOf P.d P.e 0 1)) + (P.d - 1) * 5 - 2 * (P.d - 1) - (P.d - 1) + 2 := by omega
      rw [e2]
      have e3 : ((P.S + 2 * P.e) - (LkOf P.q P.d P.e 0 + cOf P.d P.e 0 1)) + (P.d - 1) * 5 - 2 * (P.d - 1) - (P.d - 1) + 2
            + (LkOf P.q P.d P.e 0 + cOf P.d P.e 0 1 - 1) + 1
          = (P.S + 2 * P.e) + (P.d - 1) * 5 - 2 * (P.d - 1) - (P.d - 1) + 2 := by
        have hge : LkOf P.q P.d P.e 0 + cOf P.d P.e 0 1 ≤ P.S + 2 * P.e := by omega
        omega
      rw [e3]
      have e4 : (P.d - 1) * 5 - 2 * (P.d - 1) - (P.d - 1) = 2 * (P.d - 1) := by
        have h1 : (P.d - 1) * 5 = 2 * (P.d - 1) + 3 * (P.d - 1) := by ring
        omega
      have e5 : P.S + 2 * P.e + (P.d - 1) * 5 - 2 * (P.d - 1) - (P.d - 1) + 2
          = P.S + 2 * P.e + 2 * P.d := by omega
      exact e5
    rw [h1, h2, h3]
  rw [hBlk]
  have hge : P.d + (P.d + 2 * P.e) ≤ P.S := by
    have hSc : P.S = (2 * P.q + 1) * P.d + 2 * P.e := P.hS_closed
    have hq1 : 1 ≤ P.q := hq
    nlinarith [P.hdpos, P.he1]
  have htotal : 2 * (m * (P.S - P.d + 2 * P.d + P.d)) + (P.d + 2 * P.e + 2 * P.d)
        + (P.S - P.d - (P.d + 2 * P.e))
        + (2 * P.d + (P.S + 2 * P.e + 2 * P.d))
        + P.d
      = P.α * P.S + P.d := by
    have step1 : (P.d + 2 * P.e + 2 * P.d) + (P.S - P.d - (P.d + 2 * P.e)) = P.S + P.d :=
      aux_step1 P hge
    have step2 : 2 * (m * (P.S - P.d + 2 * P.d + P.d))
        = 2 * (m * P.S) + 4 * (m * P.d) :=
      aux_step2 P m hSd2
    have step3 : P.α * P.S = 2 * (m * P.S) + 3 * P.S := hαS2
    have hSexp : P.S = 4 * (m * P.d) + 5 * P.d + 2 * P.e := by
      have hSc : P.S = (2 * P.q + 1) * P.d + 2 * P.e := P.hS_closed
      have hqeq : P.q = 2 * m + 2 := by omega
      rw [hSc, hqeq]
      ring
    rw [step2, step3]
    have hfin : 2 * (m * P.S) + 4 * (m * P.d) + (P.d + 2 * P.e + 2 * P.d)
          + (P.S - P.d - (P.d + 2 * P.e))
          + (2 * P.d + (P.S + 2 * P.e + 2 * P.d)) + P.d
        = 2 * (m * P.S) + 3 * P.S + P.d := by
      have e5 : 2 * (m * P.S) + 4 * (m * P.d) + (P.d + 2 * P.e + 2 * P.d)
            + (P.S - P.d - (P.d + 2 * P.e))
            + (2 * P.d + (P.S + 2 * P.e + 2 * P.d)) + P.d
          = 2 * (m * P.S) + 4 * (m * P.d) + ((P.d + 2 * P.e + 2 * P.d)
            + (P.S - P.d - (P.d + 2 * P.e)))
            + (2 * P.d + (P.S + 2 * P.e + 2 * P.d)) + P.d := by ring
      rw [e5, step1]
      omega
    exact hfin
  omega


/-! ## 覆盖：rev 段成员（经 valOf 单射处理去首点）、块成员与整表满射 -/

theorem valOf_ne_of_s_ne (hda : P.d < a) {r k s t : ℕ} (hk : k < P.d)
    (hs : s < LkOf P.q P.d P.e k) (ht : t < LkOf P.q P.d P.e k) (hne : s ≠ t) :
    valOf P r k s ≠ valOf P r k t := by
  intro h
  exact hne (valOf_inj P hda hk hk hs ht h).2.2

theorem mem_segUrev {r k s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ cOf P.d P.e k r) :
    valOf P r k s ∈ segUrev P r k := by
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < cOf P.d P.e k r ∧ s = cOf P.d P.e k r - i :=
    ⟨cOf P.d P.e k r - s, by omega, by omega⟩
  unfold segUrev valOf
  rw [posSegB_mem]
  refine ⟨i, hi, ?_⟩
  have earg : k * P.u + cOf P.d P.e k r + P.S - i
      = (k * P.u + (cOf P.d P.e k r - i)) + P.S := by
    have hSpos : 0 < P.S := P.hSpos
    omega
  rw [earg]
  unfold omegaOf
  have hper : ((k * P.u + (cOf P.d P.e k r - i)) + P.S) * a % P.S
      = (k * P.u + (cOf P.d P.e k r - i)) * a % P.S := by
    rw [Nat.add_mul, Nat.add_mul_mod_self_left]
  rw [hper]

theorem mem_segDrev {r k s : ℕ}
    (hs1 : cOf P.d P.e k r + 1 ≤ s) (hs2 : s ≤ LkOf P.q P.d P.e k - 1) :
    valOf P r k s ∈ segDrev P r k := by
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r
      ∧ s = LkOf P.q P.d P.e k - 1 - i :=
    ⟨LkOf P.q P.d P.e k - 1 - s, by omega, by omega⟩
  unfold segDrev valOf
  rw [posSegB_mem]
  refine ⟨i, hi, ?_⟩
  have earg : k * P.u + LkOf P.q P.d P.e k - 1 + P.S - i
      = (k * P.u + (LkOf P.q P.d P.e k - 1 - i)) + P.S := by
    have hSpos : 0 < P.S := P.hSpos
    omega
  rw [earg]
  unfold omegaOf
  have hper : ((k * P.u + (LkOf P.q P.d P.e k - 1 - i)) + P.S) * a % P.S
      = (k * P.u + (LkOf P.q P.d P.e k - 1 - i)) * a % P.S := by
    rw [Nat.add_mul, Nat.add_mul_mod_self_left]
  rw [hper]

theorem mem_segD0rev {k s : ℕ} (hs1 : 2 ≤ s)
    (hs2 : s ≤ LkOf P.q P.d P.e k - 1) :
    valOf P 0 k s ∈ segD0rev P k := by
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < LkOf P.q P.d P.e k - 2
      ∧ s = LkOf P.q P.d P.e k - 1 - i :=
    ⟨LkOf P.q P.d P.e k - 1 - s, by omega, by omega⟩
  unfold segD0rev valOf
  rw [posSegB_mem]
  refine ⟨i, hi, ?_⟩
  have earg : k * P.u + LkOf P.q P.d P.e k - 1 + P.S - i
      = (k * P.u + (LkOf P.q P.d P.e k - 1 - i)) + P.S := by
    have hSpos : 0 < P.S := P.hSpos
    omega
  rw [earg]
  unfold omegaOf
  have hper : ((k * P.u + (LkOf P.q P.d P.e k - 1 - i)) + P.S) * a % P.S
      = (k * P.u + (LkOf P.q P.d P.e k - 1 - i)) * a % P.S := by
    rw [Nat.add_mul, Nat.add_mul_mod_self_left]
  rw [hper]

theorem mem_segU_of {r k s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ cOf P.d P.e k r) :
    valOf P r k s ∈ segU P r k := by
  rw [mem_segU]
  exact ⟨s - 1, by omega, by congr 2; omega⟩

theorem mem_segD_of {r k s : ℕ} (hs1 : cOf P.d P.e k r + 1 ≤ s)
    (hs2 : s ≤ LkOf P.q P.d P.e k - 1) :
    valOf P r k s ∈ segD P r k := by
  rw [mem_segD]
  exact ⟨s - (cOf P.d P.e k r + 1), by omega, by congr 2; omega⟩

theorem mem_tail_segUrev (hda : P.d < a) {r k s : ℕ} (hk : k < P.d) (hr1 : 1 ≤ r) (hrq : r ≤ P.q)
    (hs1 : 1 ≤ s) (hs2 : s ≤ cOf P.d P.e k r) (hne : s ≠ cOf P.d P.e k r) :
    valOf P r k s ∈ (segUrev P r k).tail := by
  have hmem : valOf P r k s ∈ segUrev P r k := mem_segUrev P hs1 hs2
  have hhead : (segUrev P r k).head? = some (valOf P r k (cOf P.d P.e k r)) :=
    segUrev_head P hr1
  have hLk : 2 ≤ LkOf P.q P.d P.e k := LkOf_ge_two (by omega)
  have hsc : cOf P.d P.e k r < LkOf P.q P.d P.e k := by
    have h1 : cOf P.d P.e k r ≤ LkOf P.q P.d P.e k - 2 :=
      cOf_le_LkOf_sub_two hrq hr1
    omega
  have hne2 : valOf P r k s ≠ valOf P r k (cOf P.d P.e k r) :=
    valOf_ne_of_s_ne P hda hk (by omega) hsc hne
  cases hseg : segUrev P r k with
  | nil =>
    rw [hseg] at hhead
    exact absurd hhead.symm (Option.some_ne_none _)
  | cons y ys =>
    rw [hseg] at hhead
    have hy : y = valOf P r k (cOf P.d P.e k r) := Option.some.inj hhead
    subst hy
    simp only [List.tail_cons, List.mem_cons]
    rw [hseg] at hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with h | h
    · exact absurd h hne2
    · exact h

theorem mem_tail_segDrev (hda : P.d < a) (hq : 1 ≤ P.q) {r k s : ℕ} (hk : k < P.d)
    (hs1 : cOf P.d P.e k r + 1 ≤ s) (hs2 : s ≤ LkOf P.q P.d P.e k - 1)
    (hne : s ≠ LkOf P.q P.d P.e k - 1) :
    valOf P r k s ∈ (segDrev P r k).tail := by
  have hmem : valOf P r k s ∈ segDrev P r k := mem_segDrev P hs1 hs2
  have hpos : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r := by omega
  have hhead : (segDrev P r k).head? = some (valOf P r k (LkOf P.q P.d P.e k - 1)) :=
    segDrev_head P hpos
  have hLk : 2 ≤ LkOf P.q P.d P.e k := LkOf_ge_two hq
  have hne2 : valOf P r k s ≠ valOf P r k (LkOf P.q P.d P.e k - 1) :=
    valOf_ne_of_s_ne P hda hk (by omega) (by omega) hne
  cases hseg : segDrev P r k with
  | nil =>
    rw [hseg] at hhead
    exact absurd hhead.symm (Option.some_ne_none _)
  | cons y ys =>
    rw [hseg] at hhead
    have hy : y = valOf P r k (LkOf P.q P.d P.e k - 1) := Option.some.inj hhead
    subst hy
    simp only [List.tail_cons, List.mem_cons]
    rw [hseg] at hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with h | h
    · exact absurd h hne2
    · exact h

theorem mem_tail_segD0rev (hda : P.d < a) (hq : 1 ≤ P.q) {k s : ℕ} (hk : k < P.d)
    (hs1 : 2 ≤ s) (hs2 : s ≤ LkOf P.q P.d P.e k - 1)
    (hne : s ≠ LkOf P.q P.d P.e k - 1) :
    valOf P 0 k s ∈ (segD0rev P k).tail := by
  have hmem : valOf P 0 k s ∈ segD0rev P k := mem_segD0rev P hs1 hs2
  have hpos : 0 < LkOf P.q P.d P.e k - 2 := by
    have hLk : 2 ≤ LkOf P.q P.d P.e k := LkOf_ge_two hq
    omega
  have hhead : (segD0rev P k).head? = some (valOf P 0 k (LkOf P.q P.d P.e k - 1)) :=
    segD0rev_head P hk hpos
  have hLk : 2 ≤ LkOf P.q P.d P.e k := LkOf_ge_two hq
  have hne2 : valOf P 0 k s ≠ valOf P 0 k (LkOf P.q P.d P.e k - 1) :=
    valOf_ne_of_s_ne P hda hk (by omega) (by omega) hne
  cases hseg : segD0rev P k with
  | nil =>
    rw [hseg] at hhead
    exact absurd hhead.symm (Option.some_ne_none _)
  | cons y ys =>
    rw [hseg] at hhead
    have hy : y = valOf P 0 k (LkOf P.q P.d P.e k - 1) := Option.some.inj hhead
    subst hy
    simp only [List.tail_cons, List.mem_cons]
    rw [hseg] at hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with h | h
    · exact absurd h hne2
    · exact h


/-- downPairO 成员：U 段 (r>0)、D 段 (r-1)、末点 (r-1,k+e,0)。 -/
theorem mem_downPairO_U {r k s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ cOf P.d P.e k r) :
    valOf P r k s ∈ downPairO P r k := by
  unfold downPairO
  simp only [List.append_assoc, List.mem_append]
  exact Or.inl (mem_segU_of P hs1 hs2)

theorem mem_downPairO_D {r k s : ℕ} (hs1 : cOf P.d P.e k r + 1 ≤ s)
    (hs2 : s ≤ LkOf P.q P.d P.e k - 1) :
    valOf P r k s ∈ downPairO P (r + 1) k := by
  unfold downPairO
  simp only [Nat.add_sub_cancel, List.append_assoc, List.mem_append]
  exact Or.inr (Or.inl (mem_segD_of P hs1 hs2))

theorem mem_downPairO_end {r k : ℕ} (hk : k < P.d) :
    valOf P (r - 1) ((k + P.e) % P.d) 0 ∈ downPairO P r k := by
  unfold downPairO
  simp only [List.append_assoc, List.mem_append, List.mem_singleton]
  exact Or.inr (Or.inr trivial)

theorem mem_upGroupO_Drev_tail (hda : P.d < a) (hq : 1 ≤ P.q) {r k s : ℕ} (hk : k < P.d)
    (hs1 : cOf P.d P.e k (r - 1) + 1 ≤ s) (hs2 : s ≤ LkOf P.q P.d P.e k - 1)
    (hne : s ≠ LkOf P.q P.d P.e k - 1) :
    valOf P (r - 1) k s ∈ upGroupO P r k := by
  unfold upGroupO
  simp only [List.append_assoc, List.mem_append]
  exact Or.inl (mem_tail_segDrev P hda hq hk hs1 hs2 hne)

theorem mem_upGroupO_Urev {r k s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ cOf P.d P.e k r) :
    valOf P r k s ∈ upGroupO P r k := by
  unfold upGroupO
  simp only [List.append_assoc, List.mem_append]
  exact Or.inr (Or.inl (mem_segUrev P hs1 hs2))

theorem mem_upGroupO_mid {r k : ℕ} :
    valOf P (r + 1) k 0 ∈ upGroupO P r k := by
  unfold upGroupO
  simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inr (Or.inr (Or.inl trivial))

theorem mem_upGroupO_end {r k : ℕ} :
    valOf P (r + 1) ((k + P.d - P.e) % P.d)
      (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1) ∈ upGroupO P r k := by
  unfold upGroupO
  simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inr (Or.inr (Or.inr trivial))

theorem mem_spiralSectorO_D0 {k s : ℕ} (hs1 : 2 ≤ s)
    (hs2 : s ≤ LkOf P.q P.d P.e k - 1) :
    valOf P 0 k s ∈ spiralSectorO P k := by
  unfold spiralSectorO
  simp only [List.append_assoc, List.mem_append]
  exact Or.inl (mem_segD0rev P hs1 hs2)

theorem mem_spiralSectorO_mid {k : ℕ} :
    valOf P 1 k (cOf P.d P.e k 1) ∈ spiralSectorO P k := by
  unfold spiralSectorO
  simp only [List.append_assoc, List.mem_append, List.mem_singleton]
  exact Or.inr (Or.inl trivial)

theorem mem_spiralSectorO_Urev_tail (hda : P.d < a) (hq : 1 ≤ P.q) {k s : ℕ} (hk : k < P.d)
    (hs1 : 1 ≤ s) (hs2 : s ≤ cOf P.d P.e k 1) (hne : s ≠ cOf P.d P.e k 1) :
    valOf P 1 k s ∈ spiralSectorO P k := by
  unfold spiralSectorO
  simp only [List.append_assoc, List.mem_append]
  exact Or.inr (Or.inr (Or.inl (mem_tail_segUrev P hda hk (by omega) (by omega) hs1 hs2 hne)))

theorem mem_spiralSectorO_singletons {k : ℕ} :
    valOf P 1 k 0 ∈ spiralSectorO P k
    ∧ valOf P 0 k 1 ∈ spiralSectorO P k
    ∧ valOf P 0 k 0 ∈ spiralSectorO P k
    ∧ valOf P 0 ((k + P.d - P.e) % P.d)
        (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1) ∈ spiralSectorO P k := by
  unfold spiralSectorO
  simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> tauto

theorem mem_spiralSector0O_D0_tail (hda : P.d < a) (hq : 1 ≤ P.q) {K0 s : ℕ}
    (hs1 : 2 ≤ s) (hs2 : s ≤ LkOf P.q P.d P.e 0 - 1)
    (hne : s ≠ LkOf P.q P.d P.e 0 - 1) :
    valOf P 0 0 s ∈ spiralSector0O P K0 := by
  unfold spiralSector0O
  simp only [List.append_assoc, List.mem_append]
  exact Or.inl (mem_tail_segD0rev P hda hq P.hdpos hs1 hs2 hne)

theorem mem_spiralSector0O_tail_pieces (hda : P.d < a) (hq : 1 ≤ P.q) {K0 s : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ cOf P.d P.e 0 1) (hne : s ≠ cOf P.d P.e 0 1) :
    valOf P 1 0 s ∈ spiralSector0O P K0 := by
  unfold spiralSector0O
  simp only [List.append_assoc, List.mem_append]
  exact Or.inr (Or.inr (Or.inl (mem_tail_segUrev P hda P.hdpos (by omega) (by omega) hs1 hs2 hne)))

theorem mem_spiralSector0O_singletons {K0 : ℕ} :
    valOf P 1 0 (cOf P.d P.e 0 1) ∈ spiralSector0O P K0
    ∧ valOf P 2 0 0 ∈ spiralSector0O P K0
    ∧ valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1) ∈ spiralSector0O P K0 := by
  unfold spiralSector0O
  simp only [List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false]
  refine ⟨?_, ?_, ?_⟩ <;> tauto


theorem mem_excursionO_down_U {j t k s : ℕ} (ht : t < (P.α - 3) / 2)
    (hk_eq : (j + t * P.e) % P.d = k)
    (hmem : valOf P (P.α - 1 - 2 * t) k s ∈ downPairO P (P.α - 1 - 2 * t) k) :
    valOf P (P.α - 1 - 2 * t) k s ∈ excursionO P j := by
  unfold excursionO
  simp only [List.append_assoc, List.mem_append, List.mem_flatMap]
  refine Or.inl ⟨t, List.mem_range.mpr ht, ?_⟩
  rw [hk_eq]
  exact hmem

theorem mem_excursionO_down_D {j t k s : ℕ} (ht : t < (P.α - 3) / 2)
    (hk_eq : (j + t * P.e) % P.d = k)
    (hmem : valOf P (P.α - 2 - 2 * t) k s ∈ downPairO P (P.α - 1 - 2 * t) k) :
    valOf P (P.α - 2 - 2 * t) k s ∈ excursionO P j := by
  unfold excursionO
  simp only [List.append_assoc, List.mem_append, List.mem_flatMap]
  refine Or.inl ⟨t, List.mem_range.mpr ht, ?_⟩
  rw [hk_eq]
  exact hmem

theorem mem_excursionO_of_up {j t k s : ℕ} (ht : t < (P.α - 3) / 2)
    (hk_eq : (j + (((P.α - 3) / 2) - t) * P.e) % P.d = k)
    (hmem : valOf P (3 + 2 * t) k s ∈ upGroupO P (3 + 2 * t) k) :
    valOf P (3 + 2 * t) k s ∈ excursionO P j := by
  unfold excursionO
  simp only [List.append_assoc, List.mem_append, List.mem_flatMap]
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨t, List.mem_range.mpr ht, ?_⟩)))
  rw [hk_eq]
  exact hmem

theorem mem_excursionO_of_segU2 {j s : ℕ}
    (hmem : valOf P 2 ((j + ((P.α - 3) / 2) * P.e) % P.d) s ∈
      segU P 2 ((j + ((P.α - 3) / 2) * P.e) % P.d)) :
    valOf P 2 ((j + ((P.α - 3) / 2) * P.e) % P.d) s ∈ excursionO P j := by
  unfold excursionO
  simp only [List.append_assoc, List.mem_append]
  exact Or.inr (Or.inl hmem)

theorem mem_excursionO_of_segD1 {j s : ℕ}
    (hmem : valOf P 1 ((j + ((P.α - 3) / 2) * P.e) % P.d) s ∈
      segD P 1 ((j + ((P.α - 3) / 2) * P.e) % P.d)) :
    valOf P 1 ((j + ((P.α - 3) / 2) * P.e) % P.d) s ∈ excursionO P j := by
  unfold excursionO
  simp only [List.append_assoc, List.mem_append]
  exact Or.inr (Or.inr (Or.inl hmem))

theorem mem_excursionO_of_bottom {j s : ℕ}
    (hmem : valOf P 2 ((j + ((P.α - 3) / 2) * P.e) % P.d) s ∈
      bottomOddO P ((j + ((P.α - 3) / 2) * P.e) % P.d)) :
    valOf P 2 ((j + ((P.α - 3) / 2) * P.e) % P.d) s ∈ excursionO P j := by
  unfold excursionO
  simp only [List.append_assoc, List.mem_append]
  exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))

theorem mem_excursionO_of_bottom1 {j s : ℕ}
    (hmem : valOf P 1 ((j + ((P.α - 3) / 2) * P.e) % P.d) s ∈
      bottomOddO P ((j + ((P.α - 3) / 2) * P.e) % P.d)) :
    valOf P 1 ((j + ((P.α - 3) / 2) * P.e) % P.d) s ∈ excursionO P j := by
  unfold excursionO
  simp only [List.append_assoc, List.mem_append]
  exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))

theorem mem_excursionO_of_bottom0 {j s : ℕ}
    (hmem : valOf P 0 ((j + ((P.α - 3) / 2) * P.e) % P.d) s ∈
      bottomOddO P ((j + ((P.α - 3) / 2) * P.e) % P.d)) :
    valOf P 0 ((j + ((P.α - 3) / 2) * P.e) % P.d) s ∈ excursionO P j := by
  unfold excursionO
  simp only [List.append_assoc, List.mem_append]
  exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))


theorem mem_valOf_ne_head_tail (hda : P.d < a) {l : List ℕ} {x y : ℕ}
    (hhead : l.head? = some x) (hxy : y ≠ x) (hmem : y ∈ l) :
    y ∈ l.tail := by
  cases hl : l with
  | nil =>
    rw [hl] at hhead
    simp at hhead
  | cons z zs =>
    rw [hl] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [List.tail_cons, List.mem_cons]
    rw [hl] at hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with h | h
    · exact absurd h hxy
    · exact h

end Leaper
