import Proofs.MuDiv_UpperA3
import Proofs.MuDiv_Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# 通用扇区底座（GenSeg）：`GenParams`、扇区坐标双射、段定义、JF 变体

蓝图 §3.1/§3.2 的共用部分（冻结，Even/Odd 写手在此之上搭建）。参数
`a<b<2a`、互素、`d=b-a≥2`；`a=qd+e`、`α=q+1`、`S=a+b`、`n*=αS+d`。
坐标 `V(r,k,s)=rS+ω(ku+s)`（`ω t = t*a % S`，`u=a⁻¹ mod S`）。

已钉签名见 `.scratch/r49-conj1/leanG3/log-Seg.md`。本模块给出段定义与
段内 chain/head/getLast/length/mem/nodup、两层转移与 excursion 的定义
（其 chain 在 Even/Odd 层由接缝合法性拼接）、`JFp/JGs` 双射、
`nodup_of_length_surj` 与扇区覆盖（值 < αS 的 `(r,k,s)` 覆盖）。
-/

namespace Leaper

/-! ## LkOf / cOf 分类与恒等式 -/

/-- 扇区长度：L 类（`d ≤ k+e`）为 `2q+3`，S 类为 `2q+1`。 -/
def LkOf (q d e k : ℕ) : ℕ := if d ≤ k + e then 2 * q + 3 else 2 * q + 1

/-- U 段长：L 类 `2r+1`，S 类 `2r-1`（`r ≥ 1` 时使用）。 -/
def cOf (d e k r : ℕ) : ℕ := if d ≤ k + e then 2 * r + 1 else 2 * r - 1

theorem LkOf_L {q d e k : ℕ} (h : d ≤ k + e) : LkOf q d e k = 2 * q + 3 := by
  unfold LkOf; rw [if_pos h]

theorem LkOf_S {q d e k : ℕ} (h : ¬ d ≤ k + e) : LkOf q d e k = 2 * q + 1 := by
  unfold LkOf; rw [if_neg h]

theorem cOf_L {d e k r : ℕ} (h : d ≤ k + e) : cOf d e k r = 2 * r + 1 := by
  unfold cOf; rw [if_pos h]

theorem cOf_S {d e k r : ℕ} (h : ¬ d ≤ k + e) : cOf d e k r = 2 * r - 1 := by
  unfold cOf; rw [if_neg h]

theorem LkOf_cases {q d e k : ℕ} :
    LkOf q d e k = 2 * q + 1 ∨ LkOf q d e k = 2 * q + 3 := by
  by_cases h : d ≤ k + e
  · exact Or.inr (LkOf_L h)
  · exact Or.inl (LkOf_S h)

theorem cOf_pos {d e k r : ℕ} (hr : 1 ≤ r) : 1 ≤ cOf d e k r := by
  by_cases hL : d ≤ k + e
  · rw [cOf_L hL]; omega
  · rw [cOf_S hL]
    have h1 : 2 * r - 1 ≥ 1 := by omega
    omega

theorem LkOf_ge_two {q d e k : ℕ} (hq : 1 ≤ q) : 2 ≤ LkOf q d e k := by
  rcases LkOf_cases (q := q) (d := d) (e := e) (k := k) with h | h <;> omega

/-- `cOf ≤ LkOf - 2`（`1 ≤ r ≤ q`，即 `r ≤ α-1`）。 -/
theorem cOf_le_LkOf_sub_two {q d e k r : ℕ} (hr : r ≤ q) (hr1 : 1 ≤ r) :
    cOf d e k r ≤ LkOf q d e k - 2 := by
  by_cases hL : d ≤ k + e
  · rw [cOf_L hL, LkOf_L hL]; omega
  · rw [cOf_S hL, LkOf_S hL]; omega

/-- 顶行等式 `cOf(…,q) = LkOf - 2`（`q ≥ 1`）。 -/
theorem cOf_top {q d e k : ℕ} (hq : 1 ≤ q) : cOf d e k q = LkOf q d e k - 2 := by
  by_cases hL : d ≤ k + e
  · rw [cOf_L hL, LkOf_L hL]; omega
  · rw [cOf_S hL, LkOf_S hL]; omega

/-- `α=2`（`q=1`）退化等式。 -/
theorem cOf_top_alpha2 {d e k : ℕ} : cOf d e k 1 = LkOf 1 d e k - 2 :=
  cOf_top (q := 1) (by norm_num)

/-- `cOf(r) = cOf(r-1)+2`（`r ≥ 2`）。 -/
theorem cOf_succ {d e k r : ℕ} (hr : 2 ≤ r) :
    cOf d e k r = cOf d e k (r - 1) + 2 := by
  by_cases hL : d ≤ k + e
  · rw [cOf_L hL, cOf_L hL]; omega
  · rw [cOf_S hL, cOf_S hL]; omega

theorem sum_LkOf {q d e : ℕ} (he : e ≤ d) :
    ∑ k ∈ Finset.range d, LkOf q d e k = (2 * q + 1) * d + 2 * e := by
  have hterm : ∀ k : ℕ, LkOf q d e k = (2 * q + 1) + (if d - e ≤ k then 2 else 0) := by
    intro k
    by_cases hL : d - e ≤ k
    · have hd : d ≤ k + e := by omega
      rw [LkOf_L hd, if_pos hL]
    · have hd : ¬ d ≤ k + e := by omega
      rw [LkOf_S hd, if_neg hL, add_zero]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
  have hconst : (∑ _k ∈ Finset.range d, (2 * q + 1)) = (2 * q + 1) * d := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have hbool : (∑ k ∈ Finset.range d, (if d - e ≤ k then (2 : ℕ) else 0)) = 2 * e := by
    have h1 : ∀ k : ℕ, (if d - e ≤ k then (2 : ℕ) else 0)
        = (if d - e ≤ k then 1 else 0) * 2 := by
      intro k; by_cases h : d - e ≤ k <;> simp [h]
    rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.sum_mul]
    have h2 : (∑ k ∈ Finset.range d, (if d - e ≤ k then (1 : ℕ) else 0)) = e := by
      rw [Finset.sum_boole]
      have hfilter : (Finset.range d).filter (fun k => d - e ≤ k) = Finset.Ico (d - e) d := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hfilter, Nat.card_Ico]
      have hsub : d - (d - e) = e := by omega
      have : (↑(d - (d - e)) : ℕ) = e := by exact_mod_cast hsub
      omega
    rw [h2, Nat.mul_comm]
  rw [hconst, hbool]

theorem sum_LkOf_sub_one {q d e : ℕ} (he : e ≤ d) :
    ∑ k ∈ Finset.range d, (LkOf q d e k - 1) = (2 * q + 1) * d + 2 * e - d := by
  have hle : ∀ k ∈ Finset.range d, 1 ≤ LkOf q d e k := fun k _ => by
    rcases LkOf_cases (q := q) (d := d) (e := e) (k := k) with h | h <;> omega
  rw [Finset.sum_tsub_distrib _ hle, sum_LkOf he, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one]

/-! ## GenParams / gen_facts -/

/-- 一般构造的参数打包（蓝图 §3.2 签名逐字）。 -/
structure GenParams (a b : ℕ) where
  d : ℕ
  e : ℕ
  q : ℕ
  α : ℕ
  S : ℕ
  u : ℕ
  hd : d = b - a
  hS : S = a + b
  ha : a = q * d + e
  hα : α = q + 1
  he1 : 1 ≤ e
  hed : e < d
  hu1 : u * a % S = 1 % S
  hu2 : u < S
  hcop_ed : Nat.Coprime e d

namespace GenParams

variable {a b : ℕ} (P : GenParams a b)

theorem hS_closed : P.S = (2 * P.q + 1) * P.d + 2 * P.e := by
  have hdpos : 0 < P.d := by
    have h1 : 1 ≤ P.e := P.he1
    have h2 : P.e < P.d := P.hed
    omega
  have hb : b = a + P.d := by
    have h1 : P.d = b - a := P.hd
    omega
  have hexp : (P.q + 1) * P.d = P.q * P.d + P.d := by ring
  have hexp2 : (2 * P.q + 1) * P.d = 2 * (P.q * P.d) + P.d := by ring
  have h2 : b = (P.q + 1) * P.d + P.e := by
    have h1 : a = P.q * P.d + P.e := P.ha
    omega
  have h3 : P.S = a + b := P.hS
  have h4 : a = P.q * P.d + P.e := P.ha
  omega

theorem sum_LkOf_eq : ∑ k ∈ Finset.range P.d, LkOf P.q P.d P.e k = P.S := by
  rw [sum_LkOf P.hed.le, P.hS_closed]

theorem sum_LkOf_sub_one_eq :
    ∑ k ∈ Finset.range P.d, (LkOf P.q P.d P.e k - 1) = P.S - P.d := by
  rw [sum_LkOf_sub_one P.hed.le, P.hS_closed]

theorem hdpos : 0 < P.d := by
  have h1 : 1 ≤ P.e := P.he1
  have h2 : P.e < P.d := P.hed
  omega

theorem hSpos : 0 < P.S := by
  have h1 : 0 < P.d := P.hdpos
  have h2 : P.d = b - a := P.hd
  have h3 : P.S = a + b := P.hS
  omega

theorem hα_eq_div : P.α = b / (b - a) := by
  have hdpos : 0 < P.d := P.hdpos
  have hb : b = a + P.d := by
    have h1 : P.d = b - a := P.hd
    have hposd : 0 < P.d := P.hdpos
    omega
  have h2 : b / P.d = P.q + 1 := by
    have hexp : (P.q + 1) * P.d = P.q * P.d + P.d := by ring
    have e1 : b = (P.q + 1) * P.d + P.e := by
      have h1 : a = P.q * P.d + P.e := P.ha
      omega
    have hdvd : (b / P.d) = ((P.q + 1) * P.d + P.e) / P.d :=
      congrArg (fun x => x / P.d) e1
    have hcomm : (P.q + 1) * P.d = P.d * (P.q + 1) := Nat.mul_comm _ _
    rw [hcomm] at hdvd
    rw [Nat.mul_add_div hdpos, Nat.div_eq_of_lt P.hed, add_zero] at hdvd
    exact hdvd
  have hα1 : P.α = P.q + 1 := P.hα
  have e2 : b - a = P.d := P.hd.symm
  rw [hα1, e2, h2]

theorem nstar_eq : P.α * P.S + P.d = b / (b - a) * (a + b) + (b - a) := by
  have h1 : P.α = b / (b - a) := P.hα_eq_div
  have h2 : P.S = a + b := P.hS
  have h3 : P.d = b - a := P.hd
  rw [h1, h2, h3]

theorem ua_modeq : P.u * a ≡ 1 [MOD P.S] := P.hu1

theorem LkOf_le_S {k : ℕ} (hk : k < P.d) : LkOf P.q P.d P.e k ≤ P.S := by
  have hsum : ∑ k ∈ Finset.range P.d, LkOf P.q P.d P.e k = P.S := P.sum_LkOf_eq
  rw [← hsum]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hk)

theorem LkOf_lt_S {k : ℕ} (hk : k < P.d) : LkOf P.q P.d P.e k < P.S := by
  have hS1 : P.S = (2 * P.q + 1) * P.d + 2 * P.e := P.hS_closed
  have hposd : 0 < P.d := P.hdpos
  have he1 : 1 ≤ P.e := P.he1
  have hed' : P.e < P.d := P.hed
  have hLk_le : LkOf P.q P.d P.e k ≤ 2 * P.q + 3 := by
    rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with h | h <;> omega
  have hgoal : LkOf P.q P.d P.e k < (2 * P.q + 1) * P.d + 2 * P.e := by
    have hexp : (2 * P.q + 1) * P.d = 2 * (P.q * P.d) + P.d := by ring
    have hd2 : 2 ≤ P.d := by omega
    by_cases hq0 : P.q = 0
    · have hLk0 : LkOf P.q P.d P.e k ≤ 3 := by
        have h1 : LkOf P.q P.d P.e k ≤ 2 * P.q + 3 := hLk_le
        omega
      have hRHS : (2 * P.q + 1) * P.d + 2 * P.e = P.d + 2 * P.e := by
        rw [hq0]; ring
      have hgoal2 : LkOf P.q P.d P.e k < P.d + 2 * P.e := by omega
      omega
    · have hq1 : 1 ≤ P.q := by omega
      have hmul : P.d ≤ P.q * P.d := by nlinarith [hq1, hposd]
      have hmul2 : P.q * P.d ≥ P.d := hmul
      have hLk_le2 : LkOf P.q P.d P.e k ≤ 2 * P.q + 3 := hLk_le
      have hgoal2 : LkOf P.q P.d P.e k < 2 * (P.q * P.d) + P.d + 2 * P.e := by
        have hmul3 : 2 * P.q + 3 ≤ 2 * (P.q * P.d) + P.d := by
          have h1 : P.q ≤ P.q * P.d := by
            have hposd1 : 1 ≤ P.d := hposd
            nlinarith [hq1, hposd1]
          have h2 : 3 ≤ P.d + 2 * P.e := by omega
          have h3 : 2 * P.q ≤ 2 * (P.q * P.d) := by omega
          have h4 : 2 * (P.q * P.d) + P.d ≥ 2 * P.q + P.d := by omega
          have h5 : P.q * P.d = P.q + P.q * (P.d - 1) := by
            have hd2' : 2 ≤ P.d := hd2
            have e1 : P.d = (P.d - 1) + 1 := by omega
            conv_lhs => rw [e1]
            ring
          have h6 : P.q * (P.d - 1) ≥ P.q := by
            have hposd1 : 1 ≤ P.d - 1 := by omega
            nlinarith [hq1, hposd1]
          omega
        have hLk2 : LkOf P.q P.d P.e k ≤ 2 * P.q + 3 := hLk_le
        omega
      omega
  omega

end GenParams

/-- 参数存在性（蓝图 §3.2）。 -/
theorem gen_facts {a b : ℕ} (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) : Nonempty (GenParams a b) := by
  set d := b - a with hd_def
  set S := a + b with hS_def
  set e := a % d with he_def
  set q := a / d with hq_def
  have hdpos : 0 < d := by omega
  have hSpos : 0 < S := by omega
  have he1 : 1 ≤ e := by
    by_contra hcon
    push_neg at hcon
    have h0 : e = 0 := by omega
    have hdvd_a : d ∣ a := by
      have hdecomp : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
      rw [← he_def, h0] at hdecomp
      have h9 : a = d * (a / d) := by omega
      exact ⟨a / d, h9⟩
    have hgcd : d ∣ Nat.gcd a b := Nat.dvd_gcd hdvd_a (by
      have hb : b = a + d := by omega
      rw [hb]; exact Nat.dvd_add hdvd_a dvd_rfl)
    rw [hcop] at hgcd
    have h1dvd : d ≤ 1 := Nat.le_of_dvd (by norm_num) hgcd
    omega
  have hed : e < d := Nat.mod_lt _ hdpos
  have hdecomp : a = q * d + e := by
    have h := (Nat.div_add_mod a d).symm
    rw [← hq_def, ← he_def] at h
    have hcomm : d * q = q * d := Nat.mul_comm d q
    omega
  have hcop_ed : Nat.Coprime e d := by
    have h := coprime_e_d (a := a) (b := b) hab hcop
    have h2 : a % (b - a) = e := rfl
    rwa [h2] at h
  have hcopAS : Nat.Coprime a S := coprime_add hcop
  obtain ⟨u, hu1, hu2, -⟩ := exists_pos_inv (a := a) (S := S) hSpos hcopAS
  exact ⟨{
    d := d
    e := e
    q := q
    α := q + 1
    S := S
    u := u
    hd := rfl
    hS := rfl
    ha := hdecomp
    hα := rfl
    he1 := he1
    hed := hed
    hu1 := hu1
    hu2 := hu2
    hcop_ed := hcop_ed }⟩

/-! ## valOf 与扇区坐标双射 -/

variable {a b : ℕ} (P : GenParams a b)

/-- `V(r,k,s) = rS + ω(ku+s)`。 -/
def valOf (P : GenParams a b) (r k s : ℕ) : ℕ :=
  r * P.S + omegaOf P.S a (k * P.u + s)

theorem valOf_lt {r k s : ℕ} (hr : r < P.α) :
    valOf P r k s < P.α * P.S := by
  unfold valOf
  have h1 : omegaOf P.S a (k * P.u + s) < P.S := omegaOf_lt P.hSpos
  have h2 : (r + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by omega)
  have hexp : (r + 1) * P.S = r * P.S + P.S := by ring
  omega

theorem valOf_mod_eq {r k s : ℕ} :
    valOf P r k s = r * P.S + ((k * P.u + s) * a) % P.S := rfl

theorem posOf_omegaOf_mod {t : ℕ} :
    posOf P.S P.u (omegaOf P.S a t) = t % P.S := by
  have h := posOf_omegaOf_eq (S := P.S) (a := a) (u := P.u) (t := t % P.S)
    P.hSpos P.ua_modeq (Nat.mod_lt _ P.hSpos)
  have e : omegaOf P.S a (t % P.S) = omegaOf P.S a t := by
    unfold omegaOf
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [e] at h
  exact h

theorem valOf_div {r k s : ℕ} : (valOf P r k s) / P.S = r := by
  unfold valOf
  have hlt : omegaOf P.S a (k * P.u + s) < P.S := omegaOf_lt P.hSpos
  have e : (r * P.S + omegaOf P.S a (k * P.u + s)) / P.S
      = r + omegaOf P.S a (k * P.u + s) / P.S := by
    have hcomm : r * P.S = P.S * r := Nat.mul_comm r P.S
    conv_lhs => rw [hcomm]
    rw [Nat.mul_add_div P.hSpos]
  rw [e, Nat.div_eq_of_lt hlt, add_zero]

theorem valOf_mod {r k s : ℕ} :
    (valOf P r k s) % P.S = omegaOf P.S a (k * P.u + s) := by
  unfold valOf
  have hlt : omegaOf P.S a (k * P.u + s) < P.S := omegaOf_lt P.hSpos
  have hcomm : r * P.S = P.S * r := Nat.mul_comm r P.S
  have hadd : omegaOf P.S a (k * P.u + s) + r * P.S = r * P.S + omegaOf P.S a (k * P.u + s) := by ring
  conv_lhs => rw [← hadd, hcomm]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- 同扇区内 `(k*P.u+s) % P.S` 单射（长度 `< P.S`，模下消 `k*P.u`）。 -/
theorem sector_t_inj {k : ℕ} (hk : k < P.d) {s₁ s₂ : ℕ}
    (hs1 : s₁ < LkOf P.q P.d P.e k) (hs2 : s₂ < LkOf P.q P.d P.e k)
    (h : (k * P.u + s₁) % P.S = (k * P.u + s₂) % P.S) : s₁ = s₂ := by
  have hS1 : s₁ < P.S := lt_of_lt_of_le hs1 (P.LkOf_lt_S hk).le
  have hS2 : s₂ < P.S := lt_of_lt_of_le hs2 (P.LkOf_lt_S hk).le
  have hm : (k * P.u + s₁) ≡ k * P.u + s₂ [MOD P.S] := h
  have hcast : ((k * P.u : ℕ) : ZMod P.S) + (s₁ : ZMod P.S)
      = ((k * P.u : ℕ) : ZMod P.S) + (s₂ : ZMod P.S) := by
    have hc := (ZMod.natCast_eq_natCast_iff' (k * P.u + s₁) (k * P.u + s₂) P.S).mpr hm
    simpa [Nat.cast_add] using hc
  have hs : (s₁ : ZMod P.S) = (s₂ : ZMod P.S) := add_left_cancel hcast
  have hm2 : s₁ ≡ s₂ [MOD P.S] := (ZMod.natCast_eq_natCast_iff' s₁ s₂ P.S).mp hs
  rw [Nat.ModEq, Nat.mod_eq_of_lt hS1, Nat.mod_eq_of_lt hS2] at hm2
  exact hm2

/-- 单扇区像大小 `= Lk`。 -/
theorem sector_image_card {k : ℕ} (hk : k < P.d) :
    ((Finset.range (LkOf P.q P.d P.e k)).image (fun s => (k * P.u + s) % P.S)).card
      = LkOf P.q P.d P.e k := by
  classical
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_range] at hx hy
  exact sector_t_inj P hk hx hy hxy

/-- 缺陷偏移：扇区 `k` 的 `t = k*P.u` 处，`omegaOf = k`（`k < d ≤ S`）。

`omegaOf (k*P.u) = ((k*P.u)*a) % S`，而 `(k*P.u)*a ≡ k`（`ua_modeq`），
且 `k < S`，故模下唯一。 -/
theorem omegaOf_sector_base {k : ℕ} (hk : k < P.d) :
    omegaOf P.S a (k * P.u) = k := by
  have hS : 0 < P.S := P.hSpos
  have hkS : k < P.S := by
    have h1 : P.d ≤ P.S := by
      have h2 : P.S = (2 * P.q + 1) * P.d + 2 * P.e := P.hS_closed
      have hpos : 0 < P.d := P.hdpos
      have hexp : (2 * P.q + 1) * P.d = 2 * (P.q * P.d) + P.d := by ring
      omega
    omega
  have hmodeq : omegaOf P.S a (k * P.u) ≡ k [MOD P.S] := by
    have hua : P.u * a ≡ 1 [MOD P.S] := P.ua_modeq
    have step : ∀ x : ℕ, x * (P.u * a) ≡ x [MOD P.S] := by
      intro x
      calc x * (P.u * a) ≡ x * 1 [MOD P.S] := Nat.ModEq.mul_left x hua
        _ = x := by simp
    have h1 : (k * P.u) * a ≡ k [MOD P.S] := by
      have e : (k * P.u) * a = k * (P.u * a) := by ring
      rw [e]
      exact step k
    unfold omegaOf
    exact (Nat.mod_modEq _ _).trans h1
  have hlt : omegaOf P.S a (k * P.u) < P.S := omegaOf_lt hS
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hkS] at hmodeq
  exact hmodeq

/-- `off_one`：`omegaOf(k*P.u+1) = k + a`（`k+a < S`，无绕回）。 -/
theorem omegaOf_sector_one {k : ℕ} (hk : k < P.d) :
    omegaOf P.S a (k * P.u + 1) = k + a := by
  have hS : 0 < P.S := P.hSpos
  have hbase := omegaOf_sector_base P hk
  have hlt2 : omegaOf P.S a (k * P.u + 1) < P.S := omegaOf_lt hS
  have hka : k + a < P.S := by
    have hb : b = a + P.d := by
      have h1 : P.d = b - a := P.hd
      have hpos : 0 < P.d := P.hdpos
      omega
    have hS1 : P.S = a + b := P.hS
    have hka1 : k < P.d := hk
    omega
  have hmodeq : omegaOf P.S a (k * P.u + 1) ≡ k + a [MOD P.S] := by
    have hsucc : omegaOf P.S a ((k * P.u) + 1) ≡ omegaOf P.S a (k * P.u) + a [MOD P.S] := by
      calc omegaOf P.S a ((k * P.u) + 1) ≡ ((k * P.u) + 1) * a [MOD P.S] :=
            Nat.mod_modEq _ _
        _ = (k * P.u) * a + a := by ring
        _ ≡ (k * P.u) * a % P.S + a [MOD P.S] :=
            (Nat.ModEq.add_right a (Nat.mod_modEq _ _)).symm
        _ ≡ omegaOf P.S a (k * P.u) + a [MOD P.S] := rfl
    have e : k * P.u + 1 = (k * P.u) + 1 := by ring
    rw [e]
    rw [hbase] at hsucc
    exact hsucc
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hka] at hmodeq
  exact hmodeq

/-- `off_two`：`omegaOf(k*P.u+2) = k + 2*a - (kb-1)*P.d`，其中 `kb = (k*P.u+2)*a / P.S`；
更可用形式：它 `≡ k+2a` 且 `≥ b+1`（paper §0 偶行）。此版本只给出模等式，
不等式 `≥ b` 在 Even/Odd 的接缝合法性中用 `off_two_ge_b` 另证。 -/
theorem omegaOf_sector_two_modeq {k : ℕ} :
    omegaOf P.S a (k * P.u + 2) ≡ k + 2 * a [MOD P.S] := by
  have h1 : omegaOf P.S a (k * P.u + 2) ≡ ((k * P.u + 2) * a) [MOD P.S] :=
    Nat.mod_modEq _ _
  have hua : P.u * a ≡ 1 [MOD P.S] := P.ua_modeq
  have step : ∀ x : ℕ, x * (P.u * a) ≡ x [MOD P.S] := by
    intro x
    calc x * (P.u * a) ≡ x * 1 [MOD P.S] := Nat.ModEq.mul_left x hua
      _ = x := by simp
  have h2 : (k * P.u + 2) * a = k * (P.u * a) + 2 * a := by ring
  have h3 : (k * P.u + 2) * a ≡ k + 2 * a [MOD P.S] := by
    rw [h2]
    exact (step k).add_right _
  exact h1.trans h3

/-- 缺陷步进余数：`(k + Lk_k * a) % S = (k+e) % d`。paper §0 右端行。 -/
theorem sector_step_mod {k : ℕ} (hk : k < P.d) :
    (k + LkOf P.q P.d P.e k * a) % P.S = (k + P.e) % P.d := by
  have ha_eq : a = P.q * P.d + P.e := P.ha
  have hS_eq : P.S = (2 * P.q + 1) * P.d + 2 * P.e := P.hS_closed
  by_cases hL : P.d ≤ k + P.e
  · have hLk : LkOf P.q P.d P.e k = 2 * P.q + 3 := LkOf_L hL
    have e1 : k + LkOf P.q P.d P.e k * a = (k + P.e - P.d) + (P.q + 1) * P.S := by
      have hsub : P.d ≤ k + P.e := hL
      have hk' : k < P.d := hk
      have h2 : P.S = (2 * P.q + 1) * P.d + 2 * P.e := hS_eq
      have h3 : a = P.q * P.d + P.e := ha_eq
      have hexp : (2 * P.q + 3) * a + P.d = (P.q + 1) * P.S + P.e := by
        nlinarith [h2, h3]
      have hsum2 : k + P.e - P.d + P.d = k + P.e := by omega
      calc k + LkOf P.q P.d P.e k * a = k + (2 * P.q + 3) * a := by rw [hLk]
        _ = (k + P.e - P.d) + (P.q + 1) * P.S := by
          have hgoal : k + (2 * P.q + 3) * a + P.d = (k + P.e - P.d) + (P.q + 1) * P.S + P.d := by
            have h1 : k + P.e - P.d + P.d = k + P.e := hsum2
            have hexp2 : (2 * P.q + 3) * a + P.d = (P.q + 1) * P.S + P.e := hexp
            omega
          exact Nat.add_right_cancel hgoal
    have hlt : k + P.e - P.d < P.d := by
      have hk' : k < P.d := hk
      have hed' : P.e < P.d := P.hed
      omega
    have hsum : k + P.e - P.d + P.d = k + P.e := by omega
    have hmodS : k + (2 * P.q + 3) * a = (k + P.e - P.d) + (P.q + 1) * P.S := by
      have hsub : P.d ≤ k + P.e := hL
      have hk' : k < P.d := hk
      have h2 : P.S = (2 * P.q + 1) * P.d + 2 * P.e := hS_eq
      have h3 : a = P.q * P.d + P.e := ha_eq
      have hexp : (2 * P.q + 3) * a + P.d = (P.q + 1) * P.S + P.e := by
        nlinarith [h2, h3]
      have hsum2 : k + P.e - P.d + P.d = k + P.e := by omega
      omega
    have hrw : (k + LkOf P.q P.d P.e k * a) % P.S = k + P.e - P.d := by
      rw [hLk]
      conv_lhs => rw [show k + (2 * P.q + 3) * a = (k + P.e - P.d) + (P.q + 1) * P.S from hmodS]
      have hltS : k + P.e - P.d < P.S := by
        have h1 : P.d ≤ P.S := by
          have h2 : P.S = (2 * P.q + 1) * P.d + 2 * P.e := P.hS_closed
          have hpos : 0 < P.d := P.hdpos
          have hexp : (2 * P.q + 1) * P.d = 2 * (P.q * P.d) + P.d := by ring
          omega
        omega
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltS]
    rw [hrw]
    have e2 : (k + P.e) % P.d = k + P.e - P.d := by
      have h1 : k + P.e = (k + P.e - P.d) + P.d := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [e2]
  · have hLk : LkOf P.q P.d P.e k = 2 * P.q + 1 := LkOf_S hL
    have hlt : k + P.e < P.d := by omega
    have hmodS : k + (2 * P.q + 1) * a = (k + P.e) + P.q * P.S := by
      have hsub : ¬ P.d ≤ k + P.e := hL
      have hk' : k < P.d := hk
      have hexp : (2 * P.q + 1) * a = P.q * P.S + P.e := by
        have h2 : P.S = (2 * P.q + 1) * P.d + 2 * P.e := hS_eq
        have h3 : a = P.q * P.d + P.e := ha_eq
        nlinarith [h2, h3]
      omega
    have hrw : (k + LkOf P.q P.d P.e k * a) % P.S = k + P.e := by
      rw [hLk]
      conv_lhs => rw [show k + (2 * P.q + 1) * a = (k + P.e) + P.q * P.S from hmodS]
      have hltS : k + P.e < P.S := by
        have h1 : P.d ≤ P.S := by
          have h2 : P.S = (2 * P.q + 1) * P.d + 2 * P.e := P.hS_closed
          have hpos : 0 < P.d := P.hdpos
          nlinarith [h2, hpos]
        omega
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltS]
    rw [hrw, Nat.mod_eq_of_lt hlt]

/-- 扇区内偏移的显式余数（paper §0）：`omegaOf(k*P.u+s)` 为 `k + s*a` 在
`[0,S)` 内的代表，故等于 `(k + s*a) % S`。 -/
theorem omegaOf_sector_eq {k s : ℕ} (hk : k < P.d) :
    omegaOf P.S a (k * P.u + s) = (k + s * a) % P.S := by
  have hS : 0 < P.S := P.hSpos
  have hua : P.u * a ≡ 1 [MOD P.S] := P.ua_modeq
  have step : ∀ x : ℕ, x * (P.u * a) ≡ x [MOD P.S] := by
    intro x
    calc x * (P.u * a) ≡ x * 1 [MOD P.S] := Nat.ModEq.mul_left x hua
      _ = x := by simp
  have h1 : ((k * P.u + s) * a) ≡ k + s * a [MOD P.S] := by
    have e : (k * P.u + s) * a = k * (P.u * a) + s * a := by ring
    rw [e]
    exact (step k).add_right _
  have hlt1 : omegaOf P.S a (k * P.u + s) < P.S := omegaOf_lt hS
  have hlt2 : (k + s * a) % P.S < P.S := Nat.mod_lt _ hS
  have hm : omegaOf P.S a (k * P.u + s) ≡ (k + s * a) % P.S [MOD P.S] :=
    (Nat.mod_modEq _ _).trans (h1.trans (Nat.mod_modEq _ _).symm)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm
  exact hm

/-- 扇区内偏移避开缺陷带：`0 < s < Lk_k` 时 `omegaOf ≥ d`。 -/
theorem off_ge_d_of_pos {k s : ℕ} (hk : k < P.d) (hs0 : 0 < s)
    (hsl : s < LkOf P.q P.d P.e k) :
    P.d ≤ omegaOf P.S a (k * P.u + s) := by
  rw [omegaOf_sector_eq P hk]
  have ha_eq : a = P.q * P.d + P.e := P.ha
  have hS_eq : P.S = (2 * P.q + 1) * P.d + 2 * P.e := P.hS_closed
  have hS2 : P.S = 2 * a + P.d := by
    have hb : b = a + P.d := by
      have h1d : P.d = b - a := P.hd
      have hposd : 0 < P.d := P.hdpos
      omega
    have hS1 : P.S = a + b := P.hS
    omega
  have hb_eq : b = a + P.d := by
    have h1d : P.d = b - a := P.hd
    have hposd : 0 < P.d := P.hdpos
    omega
  by_cases hpar : Even s
  · obtain ⟨m, rfl⟩ := hpar
    have hm1 : 1 ≤ m := by omega
    have hmk : (k + 2 * m * a) = (k + 2 * a - (m - 1) * P.d) + (m - 1) * P.S := by
      have hsub : (m - 1) * P.d ≤ k + 2 * a := by
        have hle : m ≤ P.q + 1 := by
          by_cases hL : P.d ≤ k + P.e
          · have h1 : m + m < LkOf P.q P.d P.e k := hsl
            rw [LkOf_L hL] at h1; omega
          · have h1 : m + m < LkOf P.q P.d P.e k := hsl
            rw [LkOf_S hL] at h1; omega
        have h2 : (m - 1) * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d (by omega)
        omega
      have hexp : (m - 1) * P.S = (m - 1) * (2 * a + P.d) := by
        have h1 : P.S = 2 * a + P.d := hS2
        rw [h1]
      have hexp2 : (m - 1) * (2 * a + P.d) = (m - 1) * (2 * a) + (m - 1) * P.d := by ring
      have hexp3 : 2 * m * a = 2 * a + (m - 1) * (2 * a) := by
        have hmpos : 0 < m := hm1
        have e1 : m = (m - 1) + 1 := by omega
        conv_lhs => rw [e1]
        ring
      omega
    have hRlt : k + 2 * a - (m - 1) * P.d < P.S := by
      have h1 : k + 2 * a - (m - 1) * P.d ≤ k + 2 * a := by omega
      have h2 : k + 2 * a < 2 * a + P.d := by omega
      have h3 : P.S = 2 * a + P.d := hS2
      omega
    have hmod : (k + (m + m) * a) % P.S = k + 2 * a - (m - 1) * P.d := by
      have harg : k + (m + m) * a = k + 2 * m * a := by ring
      rw [harg]
      conv_lhs => rw [hmk]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRlt]
    rw [hmod]
    have hle : m ≤ P.q + 1 := by
      by_cases hL : P.d ≤ k + P.e
      · have h1 : m + m < LkOf P.q P.d P.e k := hsl
        rw [LkOf_L hL] at h1; omega
      · have h1 : m + m < LkOf P.q P.d P.e k := hsl
        rw [LkOf_S hL] at h1; omega
    have hle2 : m ≤ P.q + 1 := hle
    have h2 : (m - 1) * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d (by omega)
    have h3 : a = P.q * P.d + P.e := ha_eq
    have h4 : k < P.d := hk
    have h5 : 1 ≤ P.e := P.he1
    have hposd : 0 < P.d := P.hdpos
    have hed' : P.e < P.d := P.hed
    have hgoal : P.d ≤ k + 2 * a - (m - 1) * P.d := by
      have hexp : a = P.q * P.d + P.e := ha_eq
      have hmul : (m - 1) * P.d ≤ P.q * P.d := h2
      have hmul2 : (m - 1) * P.d + P.d ≤ P.q * P.d + P.d := by omega
      have hgoal2 : k + 2 * a - (m - 1) * P.d ≥ P.d := by
        have hk1 : k < P.d := hk
        have h2' : (m - 1) * P.d ≤ P.q * P.d := hmul
        have hexp2 : a = P.q * P.d + P.e := hexp
        have hqd : P.q = 0 ∨ P.d ≤ P.q * P.d := by
          by_cases hq0 : P.q = 0
          · exact Or.inl hq0
          · right
            have hposd : 0 < P.d := P.hdpos
            have hq1 : 1 ≤ P.q := by omega
            nlinarith
        rcases hqd with hq0 | hqd
        · rw [hq0] at h2'
          have h2z : (m - 1) * P.d ≤ 0 := by
            have h00 : (0 : ℕ) * P.d = 0 := by simp
            omega
          have hLk : LkOf P.q P.d P.e k = 2 * P.q + 1 ∨ LkOf P.q P.d P.e k = 2 * P.q + 3 :=
            LkOf_cases
          have hs2 : m + m < LkOf P.q P.d P.e k := hsl
          have heq0 : (m - 1) * P.d = 0 := by omega
          have hsub_le : k + 2 * a - (m - 1) * P.d = k + 2 * a := by omega
          rw [hsub_le]
          rcases hLk with hLk | hLk
          · rw [hLk, hq0] at hs2
            omega
          · rw [hLk, hq0] at hs2
            have hL : P.d ≤ k + P.e := by
              by_contra hc
              push Not at hc
              have : LkOf P.q P.d P.e k = 2 * P.q + 1 := LkOf_S (by omega)
              omega
            omega
        · omega
      have hgoal22 : k + 2 * a - (m - 1) * P.d ≥ P.d := hgoal2
      omega
    exact hgoal
  · obtain ⟨m, hm⟩ : ∃ m, s = 2 * m + 1 := by
      rcases Nat.even_or_odd s with h | h
      · exact absurd h hpar
      · obtain ⟨m, rfl⟩ := h; exact ⟨m, rfl⟩
    subst hm
    have hmk : k + (2 * m + 1) * a = (k + a - m * P.d) + m * P.S := by
      have hsub : m * P.d ≤ k + a := by
        have hle : 2 * m + 1 < LkOf P.q P.d P.e k := hsl
        have hmq : m ≤ P.q := by
          by_cases hL : P.d ≤ k + P.e
          · rw [LkOf_L hL] at hle; omega
          · rw [LkOf_S hL] at hle; omega
        have h2 : m * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d hmq
        have h3 : a = P.q * P.d + P.e := ha_eq
        have h4 : k < P.d := hk
        have h5 : 1 ≤ P.e := P.he1
        omega
      have hexp : m * P.S = m * (2 * a + P.d) := by
        have h1 : P.S = 2 * a + P.d := hS2
        rw [h1]
      have hexp2 : m * (2 * a + P.d) = m * (2 * a) + m * P.d := by ring
      have hexp3 : (2 * m + 1) * a = m * (2 * a) + a := by ring
      omega
    have hRlt : k + a - m * P.d < P.S := by
      have h1 : k + a - m * P.d ≤ k + a := by omega
      have h2 : k + a < P.S := by
        have hS1 : P.S = a + b := P.hS
        have hkd : k < P.d := hk
        omega
      omega
    have hmod : (k + (2 * m + 1) * a) % P.S = k + a - m * P.d := by
      conv_lhs => rw [hmk]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRlt]
    rw [hmod]
    have hmq : m ≤ P.q := by
      have hle : 2 * m + 1 < LkOf P.q P.d P.e k := hsl
      by_cases hL : P.d ≤ k + P.e
      · rw [LkOf_L hL] at hle; omega
      · rw [LkOf_S hL] at hle; omega
    by_cases hmq' : m < P.q
    · have h2 : m * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d hmq
      have hexp : a = P.q * P.d + P.e := ha_eq
      have hposd : 0 < P.d := P.hdpos
      have hkd : k < P.d := hk
      have he1 : 1 ≤ P.e := P.he1
      have hed' : P.e < P.d := P.hed
      have hmul : (m + 1) * P.d ≤ P.q * P.d := by
        have h1 : m + 1 ≤ P.q := by omega
        exact Nat.mul_le_mul_right P.d h1
      have hgoal : P.d ≤ k + a - m * P.d := by
        have hexp2 : (m + 1) * P.d = m * P.d + P.d := by ring
        omega
      omega
    · have hmeq : m = P.q := by omega
      subst hmeq
      have hodd : k + a - P.q * P.d = k + P.e := by
        have hexp : a = P.q * P.d + P.e := ha_eq
        omega
      rw [hodd]
      by_cases hL : P.d ≤ k + P.e
      · omega
      · have h1 : 2 * P.q + 1 < LkOf P.q P.d P.e k := hsl
        rw [LkOf_S hL] at h1
        have hexp : a = P.q * P.d + P.e := ha_eq
        omega

/-- `off_even`：`s=2m`（`1≤m`，`s<Lk`）时余数 `= k+2a-(m-1)d ≥ b`。 -/
theorem off_even_eq {k m : ℕ} (hk : k < P.d) (hm : 1 ≤ m)
    (hsl : 2 * m < LkOf P.q P.d P.e k) :
    omegaOf P.S a (k * P.u + 2 * m) = k + 2 * a - (m - 1) * P.d ∧
      b ≤ omegaOf P.S a (k * P.u + 2 * m) := by
  rw [omegaOf_sector_eq P hk]
  have ha_eq : a = P.q * P.d + P.e := P.ha
  have hS2 : P.S = 2 * a + P.d := by
    have hb : b = a + P.d := by
      have h1d : P.d = b - a := P.hd
      have hposd : 0 < P.d := P.hdpos
      omega
    have hS1 : P.S = a + b := P.hS
    omega
  have hmk : k + (2 * m) * a = (k + 2 * a - (m - 1) * P.d) + (m - 1) * P.S := by
    have hle : m ≤ P.q + 1 := by
      by_cases hL : P.d ≤ k + P.e
      · rw [LkOf_L hL] at hsl; omega
      · rw [LkOf_S hL] at hsl; omega
    have hsub : (m - 1) * P.d ≤ k + 2 * a := by
      have h2 : (m - 1) * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d (by omega)
      omega
    have hexp : (m - 1) * P.S = (m - 1) * (2 * a + P.d) := by
      have h1 : P.S = 2 * a + P.d := hS2
      rw [h1]
    have hexp2 : (m - 1) * (2 * a + P.d) = (m - 1) * (2 * a) + (m - 1) * P.d := by ring
    have hexp3 : (2 * m) * a = 2 * a + (m - 1) * (2 * a) := by
      have e1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [e1]
      ring
    omega
  have hRlt : k + 2 * a - (m - 1) * P.d < P.S := by
    have h1 : k + 2 * a - (m - 1) * P.d ≤ k + 2 * a := Nat.sub_le _ _
    have h2 : k + 2 * a < 2 * a + P.d := by omega
    have h3 : P.S = 2 * a + P.d := hS2
    omega
  have hmod : (k + (2 * m) * a) % P.S = k + 2 * a - (m - 1) * P.d := by
    conv_lhs => rw [hmk]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRlt]
  refine ⟨hmod, ?_⟩
  rw [hmod]
  have hb : b = a + P.d := by
    have h1d : P.d = b - a := P.hd
    have hposd : 0 < P.d := P.hdpos
    omega
  have hle : m ≤ P.q + 1 := by
    by_cases hL : P.d ≤ k + P.e
    · rw [LkOf_L hL] at hsl; omega
    · rw [LkOf_S hL] at hsl; omega
  have h2 : (m - 1) * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d (by omega)
  have h3 : a = P.q * P.d + P.e := ha_eq
  have h4 : k < P.d := hk
  have h5 : 1 ≤ P.e := P.he1
  have hposd : 0 < P.d := P.hdpos
  have hgoal : k + 2 * a - (m - 1) * P.d ≥ b := by
    have hexp : a = P.q * P.d + P.e := ha_eq
    have hb2 : b = a + P.d := hb
    have hmul : (m - 1) * P.d + P.d ≤ P.q * P.d + P.d := by
      have h1 : (m - 1) * P.d ≤ P.q * P.d := h2
      omega
    have hgoal2 : k + 2 * a - (m - 1) * P.d ≥ a + P.d := by
      have hk1 : k < P.d := hk
      have h2' : (m - 1) * P.d ≤ P.q * P.d := h2
      have hexp2 : a = P.q * P.d + P.e := hexp
      have hqd : P.q = 0 ∨ P.d ≤ P.q * P.d := by
        by_cases hq0 : P.q = 0
        · exact Or.inl hq0
        · right
          have hposd2 : 0 < P.d := P.hdpos
          have hq1 : 1 ≤ P.q := by omega
          nlinarith
      rcases hqd with hq0 | hqd
      · rw [hq0] at h2'
        have h2z : (m - 1) * P.d ≤ 0 := by
          have h00 : (0 : ℕ) * P.d = 0 := by simp
          omega
        have hLk : LkOf P.q P.d P.e k = 2 * P.q + 1 ∨ LkOf P.q P.d P.e k = 2 * P.q + 3 :=
          LkOf_cases
        have hs2 : 2 * m < LkOf P.q P.d P.e k := hsl
        have heq0 : (m - 1) * P.d = 0 := by omega
        have hsub_le : k + 2 * a - (m - 1) * P.d = k + 2 * a := by omega
        rw [hsub_le]
        rcases hLk with hLk | hLk
        · rw [hLk, hq0] at hs2
          omega
        · rw [hLk, hq0] at hs2
          have hL : P.d ≤ k + P.e := by
            by_contra hc
            push Not at hc
            have : LkOf P.q P.d P.e k = 2 * P.q + 1 := LkOf_S (by omega)
            omega
          omega
      · have hqd2 : P.d ≤ P.q * P.d := hqd
        have hkle : (m - 1) * P.d ≤ k + 2 * a := by
          have h1 : (m - 1) * P.d ≤ P.q * P.d := h2'
          have h2 : a = P.q * P.d + P.e := hexp2
          omega
        have htr : k + 2 * a - (m - 1) * P.d + (m - 1) * P.d = k + 2 * a := by omega
        have hcase : P.d ≤ k + P.e ∨ m ≤ P.q := by
          by_cases hL : P.d ≤ k + P.e
          · exact Or.inl hL
          · right
            have h1 : 2 * m < LkOf P.q P.d P.e k := hsl
            rw [LkOf_S hL] at h1
            omega
        rcases hcase with hL | hmq
        · have h2 : a = P.q * P.d + P.e := hexp2
          omega
        · have h2le : (m - 1) * P.d ≤ P.q * P.d := h2'
          have h3 : (m - 1) * P.d + P.d ≤ P.q * P.d := by
            rcases Nat.eq_zero_or_pos (P.q - (m - 1)) with hz | hz
            · omega
            · have h1 : (m - 1) + 1 ≤ P.q := by omega
              have hexp3 : ((m - 1) + 1) * P.d = (m - 1) * P.d + P.d := by ring
              have hle : ((m - 1) + 1) * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d h1
              omega
          have h2 : a = P.q * P.d + P.e := hexp2
          omega
    have hb2c : b = a + P.d := hb
    have hgoal2c : k + 2 * a - (m - 1) * P.d ≥ a + P.d := hgoal2
    have htrunc : k + 2 * a - (m - 1) * P.d + (m - 1) * P.d = k + 2 * a := by
      have h1 : (m - 1) * P.d ≤ P.q * P.d := h2
      have h9 : a = P.q * P.d + P.e := ha_eq
      have hkle : (m - 1) * P.d ≤ k + 2 * a := by omega
      omega
    have hfin : b ≤ k + 2 * a - (m - 1) * P.d := by
      have h1 : a + P.d ≤ k + 2 * a - (m - 1) * P.d := hgoal2c
      have h2 : b = a + P.d := hb2c
      omega
    exact hfin
  exact hgoal

/-- `off_odd`：`s=2m+1`（`1≤m`，`s<Lk`）时余数 `= k+a-m*d ∈ [d, a)`。 -/
theorem off_odd_eq {k m : ℕ} (hk : k < P.d) (hm : 1 ≤ m)
    (hsl : 2 * m + 1 < LkOf P.q P.d P.e k) :
    omegaOf P.S a (k * P.u + (2 * m + 1)) = k + a - m * P.d ∧
      P.d ≤ omegaOf P.S a (k * P.u + (2 * m + 1)) ∧
        omegaOf P.S a (k * P.u + (2 * m + 1)) < a := by
  rw [omegaOf_sector_eq P hk]
  have ha_eq : a = P.q * P.d + P.e := P.ha
  have hS2 : P.S = 2 * a + P.d := by
    have hb : b = a + P.d := by
      have h1d : P.d = b - a := P.hd
      have hposd : 0 < P.d := P.hdpos
      omega
    have hS1 : P.S = a + b := P.hS
    omega
  have hmk : k + (2 * m + 1) * a = (k + a - m * P.d) + m * P.S := by
    have hmq : m ≤ P.q := by
      by_cases hL : P.d ≤ k + P.e
      · rw [LkOf_L hL] at hsl; omega
      · rw [LkOf_S hL] at hsl; omega
    have hsub : m * P.d ≤ k + a := by
      have h2 : m * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d hmq
      have h3 : a = P.q * P.d + P.e := ha_eq
      have h4 : k < P.d := hk
      have h5 : 1 ≤ P.e := P.he1
      omega
    have hexp : m * P.S = m * (2 * a + P.d) := by
      have h1 : P.S = 2 * a + P.d := hS2
      rw [h1]
    have hexp2 : m * (2 * a + P.d) = m * (2 * a) + m * P.d := by ring
    have hexp3 : (2 * m + 1) * a = m * (2 * a) + a := by ring
    omega
  have hRlt : k + a - m * P.d < P.S := by
    have h1 : k + a - m * P.d ≤ k + a := Nat.sub_le _ _
    have h2 : k + a < P.S := by
      have hb : b = a + P.d := by
        have h1d : P.d = b - a := P.hd
        have hposd : 0 < P.d := P.hdpos
        omega
      have hS1 : P.S = a + b := P.hS
      have hkd : k < P.d := hk
      omega
    omega
  have hmod : (k + (2 * m + 1) * a) % P.S = k + a - m * P.d := by
    conv_lhs => rw [hmk]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRlt]
  refine ⟨hmod, ?_, ?_⟩
  · rw [hmod]
    have hmq : m ≤ P.q := by
      by_cases hL : P.d ≤ k + P.e
      · rw [LkOf_L hL] at hsl; omega
      · rw [LkOf_S hL] at hsl; omega
    by_cases hmq' : m < P.q
    · have kha : k + a - m * P.d ≥ P.d := by
        have h2 : m * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d hmq
        have hexp : a = P.q * P.d + P.e := ha_eq
        have hposd : 0 < P.d := P.hdpos
        have hkd : k < P.d := hk
        have he1 : 1 ≤ P.e := P.he1
        have hed' : P.e < P.d := P.hed
        have hmul : (m + 1) * P.d ≤ P.q * P.d := by
          have h1 : m + 1 ≤ P.q := by omega
          exact Nat.mul_le_mul_right P.d h1
        have hexp2 : (m + 1) * P.d = m * P.d + P.d := by ring
        omega
      omega
    · have hmeq : m = P.q := by omega
      subst hmeq
      have hodd : k + a - P.q * P.d = k + P.e := by
        have hexp : a = P.q * P.d + P.e := ha_eq
        omega
      rw [hodd]
      by_cases hL : P.d ≤ k + P.e
      · omega
      · have h1 : 2 * P.q + 1 < LkOf P.q P.d P.e k := hsl
        rw [LkOf_S hL] at h1
        have hexp : a = P.q * P.d + P.e := ha_eq
        omega
  · rw [hmod]
    have hposd : 0 < P.d := P.hdpos
    have hm1 : 1 ≤ m := hm
    have hkd : k < P.d := hk
    have hmul : P.d ≤ m * P.d := by nlinarith [hm1, hposd]
    have hge : m * P.d ≥ P.d := hmul
    have hlt : k + a - m * P.d < a := by
      have h1 : m * P.d ≥ P.d := hmul
      have hsubdvd : k + a - m * P.d ≤ k + a := Nat.sub_le _ _
      have hexp : k + a - m * P.d + m * P.d = k + a := by
        have hsub : m * P.d ≤ k + a := by
          have hexp2 : a = P.q * P.d + P.e := ha_eq
          have hmq2 : m ≤ P.q := by
            by_cases hL : P.d ≤ k + P.e
            · have hle2 : 2 * m + 1 < LkOf P.q P.d P.e k := hsl
              rw [LkOf_L hL] at hle2; omega
            · have hle2 : 2 * m + 1 < LkOf P.q P.d P.e k := hsl
              rw [LkOf_S hL] at hle2; omega
          have h2 : m * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d hmq2
          have h4 : k < P.d := hk
          have h5 : 1 ≤ P.e := P.he1
          omega
        omega
      omega
    exact hlt

/-- 扇区中心单射：`omegaOf` 坐标相等 → 同扇区同 `s`。由 off 分类互不交
（`[0,d)`、`[d,a)`、`[a,b)`、`[b,S)`）与同类显式公式读出。 -/
theorem sector_inj {k₁ k₂ s₁ s₂ : ℕ} (hda : P.d < a) (hk1 : k₁ < P.d) (hk2 : k₂ < P.d)
    (hs1 : s₁ < LkOf P.q P.d P.e k₁) (hs2 : s₂ < LkOf P.q P.d P.e k₂)
    (h : omegaOf P.S a (k₁ * P.u + s₁) = omegaOf P.S a (k₂ * P.u + s₂)) :
    k₁ = k₂ ∧ s₁ = s₂ := by
  have hb_eq : b = a + P.d := by
    have h1d : P.d = b - a := P.hd
    have hposd : 0 < P.d := P.hdpos
    omega
  -- 分类的谓词：对每点导出 (类, 公式)
  have hclass : ∀ (k s : ℕ), k < P.d → s < LkOf P.q P.d P.e k →
      (s = 0 ∧ omegaOf P.S a (k * P.u + s) = k) ∨
      (s = 1 ∧ omegaOf P.S a (k * P.u + s) = k + a) ∨
      (∃ m, 1 ≤ m ∧ s = 2 * m ∧ omegaOf P.S a (k * P.u + s) = k + 2 * a - (m - 1) * P.d
        ∧ b ≤ omegaOf P.S a (k * P.u + s)) ∨
      (∃ m, 1 ≤ m ∧ s = 2 * m + 1 ∧ omegaOf P.S a (k * P.u + s) = k + a - m * P.d
        ∧ P.d ≤ omegaOf P.S a (k * P.u + s) ∧ omegaOf P.S a (k * P.u + s) < a) := by
    intro k s hk hs
    by_cases hs0 : s = 0
    · subst hs0
      exact Or.inl ⟨rfl, omegaOf_sector_base P hk⟩
    by_cases hs1 : s = 1
    · subst hs1
      exact Or.inr (Or.inl ⟨rfl, omegaOf_sector_one P hk⟩)
    have hspos : 0 < s := by omega
    by_cases hpar : Even s
    · obtain ⟨m, rfl⟩ := hpar
      have hm : 1 ≤ m := by omega
      have h2m : 2 * m < LkOf P.q P.d P.e k := by omega
      obtain ⟨heq, hge⟩ := off_even_eq P hk hm h2m
      have heq' : omegaOf P.S a (k * P.u + (m + m)) = k + 2 * a - (m - 1) * P.d := by
        have harg : k * P.u + (m + m) = k * P.u + 2 * m := by ring
        rw [harg]
        exact heq
      have hge' : b ≤ omegaOf P.S a (k * P.u + (m + m)) := by
        have harg : k * P.u + (m + m) = k * P.u + 2 * m := by ring
        rw [harg]
        exact hge
      exact Or.inr (Or.inr (Or.inl ⟨m, hm, by ring, heq', hge'⟩))
    · obtain ⟨m, hm⟩ : ∃ m, s = 2 * m + 1 := by
        rcases Nat.even_or_odd s with hh | hh
        · exact absurd hh hpar
        · obtain ⟨m, rfl⟩ := hh; exact ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by
        by_contra hc; push_neg at hc
        have : m = 0 := by omega
        rw [hm, this] at hs1
        simp at hs1
      have hs' : 2 * m + 1 < LkOf P.q P.d P.e k := by
        have h1 : s < LkOf P.q P.d P.e k := hs
        omega
      obtain ⟨heq, hge, hlt⟩ := off_odd_eq P hk hm1 hs'
      have heq' : omegaOf P.S a (k * P.u + s) = k + a - m * P.d := by
        have harg : k * P.u + s = k * P.u + (2 * m + 1) := by omega
        rw [harg]
        exact heq
      have hge' : P.d ≤ omegaOf P.S a (k * P.u + s) := by
        have harg : k * P.u + s = k * P.u + (2 * m + 1) := by omega
        rw [harg]
        exact hge
      have hlt' : omegaOf P.S a (k * P.u + s) < a := by
        have harg : k * P.u + s = k * P.u + (2 * m + 1) := by omega
        rw [harg]
        exact hlt
      exact Or.inr (Or.inr (Or.inr ⟨m, hm1, hm, heq', hge', hlt'⟩))
  obtain hc1 := hclass k₁ s₁ hk1 hs1
  obtain hc2 := hclass k₂ s₂ hk2 hs2
  -- 四类区间互不交：[0,d) < [d,a) < [a,b) < [b,S)（注意 d<a<b<S）
  have hSge : omegaOf P.S a (k₁ * P.u + s₁) < P.S := omegaOf_lt P.hSpos
  have hbS : b < P.S := by
    have hS1 : P.S = a + b := P.hS
    have hposa : 0 < a := by
      have h9 : a = P.q * P.d + P.e := P.ha
      have he1 : 1 ≤ P.e := P.he1
      omega
    omega
  have hk1d : k₁ < P.d := hk1
  have hk2d : k₂ < P.d := hk2
  rcases hc1 with ⟨hs1z, h1eq⟩ | ⟨hs1o, h1eq⟩ | ⟨m₁, hm₁, hs1e, h1eq, h1ge⟩ |
    ⟨m₁, hm₁, hs1o', h1eq, h1ge, h1lt⟩ <;>
  rcases hc2 with ⟨hs2z, h2eq⟩ | ⟨hs2o, h2eq⟩ | ⟨m₂, hm₂, hs2e, h2eq, h2ge⟩ |
    ⟨m₂, hm₂, hs2o', h2eq, h2ge, h2lt⟩
  · subst hs1z; subst hs2z
    rw [h1eq, h2eq] at h
    exact ⟨h, rfl⟩
  · subst hs1z; subst hs2o
    rw [h1eq, h2eq] at h
    have hb2 : b = a + P.d := hb_eq
    omega
  · subst hs1z; subst hs2e
    rw [h1eq, h2eq] at h
    have hb2 : b = a + P.d := hb_eq
    omega
  · subst hs1z; subst hs2o'
    rw [h1eq, h2eq] at h
    omega
  · subst hs1o; subst hs2z
    rw [h1eq, h2eq] at h
    have hb2 : b = a + P.d := hb_eq
    omega
  · subst hs1o; subst hs2o
    rw [h1eq, h2eq] at h
    have hk_eq : k₁ = k₂ := by omega
    exact ⟨hk_eq, rfl⟩
  · subst hs1o; subst hs2e
    rw [h1eq, h2eq] at h
    have hb2 : b = a + P.d := hb_eq
    omega
  · subst hs1o; subst hs2o'
    rw [h1eq, h2eq] at h
    omega
  · subst hs1e; subst hs2z
    rw [h1eq, h2eq] at h
    have hb2 : b = a + P.d := hb_eq
    omega
  · subst hs1e; subst hs2o
    rw [h1eq, h2eq] at h
    have hb2 : b = a + P.d := hb_eq
    omega
  · subst hs1e; subst hs2e
    rw [h1eq, h2eq] at h
    have hb2 : b = a + P.d := hb_eq
    have hbound1 : (m₁ - 1) * P.d ≤ P.q * P.d := by
      apply Nat.mul_le_mul_right
      by_cases hL : P.d ≤ k₁ + P.e
      · rw [LkOf_L hL] at hs1; omega
      · rw [LkOf_S hL] at hs1; omega
    have hbound2 : (m₂ - 1) * P.d ≤ P.q * P.d := by
      apply Nat.mul_le_mul_right
      by_cases hL : P.d ≤ k₂ + P.e
      · rw [LkOf_L hL] at hs2; omega
      · rw [LkOf_S hL] at hs2; omega
    have hm_eq : m₁ = m₂ := by
      have h9 : a = P.q * P.d + P.e := P.ha
      have hposd : 0 < P.d := P.hdpos
      have hb2 : b = a + P.d := hb_eq
      have hda' : P.d < a := hda
      have hk1' : k₁ < P.d := hk1
      have hk2' : k₂ < P.d := hk2
      have hb1 : (m₁ - 1) * P.d ≤ P.q * P.d := hbound1
      have hb2' : (m₂ - 1) * P.d ≤ P.q * P.d := hbound2
      have hkle1 : (m₁ - 1) * P.d ≤ k₁ + 2 * a := by omega
      have hkle2 : (m₂ - 1) * P.d ≤ k₂ + 2 * a := by omega
      have heq1 : k₁ + 2 * a - (m₁ - 1) * P.d + (m₁ - 1) * P.d = k₁ + 2 * a := by omega
      have heq2 : k₂ + 2 * a - (m₂ - 1) * P.d + (m₂ - 1) * P.d = k₂ + 2 * a := by omega
      have hsum : k₁ + 2 * a - (m₁ - 1) * P.d + (m₂ - 1) * P.d =
          k₂ + 2 * a - (m₂ - 1) * P.d + (m₂ - 1) * P.d := by rw [h]
      have hh : k₁ + 2 * a - (m₁ - 1) * P.d = k₂ + 2 * a - (m₂ - 1) * P.d := h
      have hdvd1 : (m₁ - 1) * P.d % P.d = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
      have hdvd2 : (m₂ - 1) * P.d % P.d = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
      have hdiff : (m₁ - 1) * P.d + k₂ = (m₂ - 1) * P.d + k₁ := by omega
      have hmod1 : ((m₁ - 1) * P.d + k₂) % P.d = k₂ % P.d := by
        rw [Nat.add_mod, hdvd1, Nat.zero_add, Nat.mod_mod]
      have hmod2 : ((m₂ - 1) * P.d + k₁) % P.d = k₁ % P.d := by
        rw [Nat.add_mod, hdvd2, Nat.zero_add, Nat.mod_mod]
      rw [hdiff] at hmod1
      rw [hmod2] at hmod1
      have hk1lt : k₁ < P.d := hk1
      have hk2lt : k₂ < P.d := hk2
      rw [Nat.mod_eq_of_lt hk1lt, Nat.mod_eq_of_lt hk2lt] at hmod1
      have hkk : k₁ = k₂ := hmod1
      have hprod : (m₁ - 1) * P.d = (m₂ - 1) * P.d := by omega
      have hm1eq : m₁ - 1 = m₂ - 1 := Nat.mul_right_cancel hposd hprod
      omega
    have hk_eq : k₁ = k₂ := by
      have h9 : a = P.q * P.d + P.e := P.ha
      have hposd : 0 < P.d := P.hdpos
      have hmeq : m₁ = m₂ := hm_eq
      have hkle1 : (m₁ - 1) * P.d ≤ k₁ + 2 * a := by omega
      have hkle2 : (m₂ - 1) * P.d ≤ k₂ + 2 * a := by omega
      have heq1 : k₁ + 2 * a - (m₁ - 1) * P.d + (m₁ - 1) * P.d = k₁ + 2 * a := by omega
      have heq2 : k₂ + 2 * a - (m₂ - 1) * P.d + (m₂ - 1) * P.d = k₂ + 2 * a := by omega
      have hh : k₁ + 2 * a - (m₁ - 1) * P.d = k₂ + 2 * a - (m₂ - 1) * P.d := h
      have hsub_eq : (m₁ - 1) * P.d = (m₂ - 1) * P.d := by rw [hmeq]
      omega
    exact ⟨hk_eq, by omega⟩
  · subst hs1e; subst hs2o'
    rw [h1eq, h2eq] at h
    omega
  · subst hs1o'; subst hs2z
    rw [h1eq, h2eq] at h
    omega
  · subst hs1o'; subst hs2o
    rw [h1eq, h2eq] at h
    omega
  · subst hs1o'; subst hs2e
    rw [h1eq, h2eq] at h
    omega
  · subst hs1o'; subst hs2o'
    rw [h1eq, h2eq] at h
    have hm_eq : m₁ = m₂ := by
      have hk1' : k₁ < P.d := hk1
      have hk2' : k₂ < P.d := hk2
      have hposd : 0 < P.d := P.hdpos
      have h9 : a = P.q * P.d + P.e := P.ha
      have hbound1 : m₁ * P.d ≤ P.q * P.d := by
        apply Nat.mul_le_mul_right
        by_cases hL : P.d ≤ k₁ + P.e
        · rw [LkOf_L hL] at hs1; omega
        · rw [LkOf_S hL] at hs1; omega
      have hbound2 : m₂ * P.d ≤ P.q * P.d := by
        apply Nat.mul_le_mul_right
        by_cases hL : P.d ≤ k₂ + P.e
        · rw [LkOf_L hL] at hs2; omega
        · rw [LkOf_S hL] at hs2; omega
      have hkle1 : m₁ * P.d ≤ k₁ + a := by omega
      have hkle2 : m₂ * P.d ≤ k₂ + a := by omega
      have heq1 : k₁ + a - m₁ * P.d + m₁ * P.d = k₁ + a := by omega
      have heq2 : k₂ + a - m₂ * P.d + m₂ * P.d = k₂ + a := by omega
      have hh : k₁ + a - m₁ * P.d = k₂ + a - m₂ * P.d := h
      have hdvd1 : m₁ * P.d % P.d = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
      have hdvd2 : m₂ * P.d % P.d = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
      have hdiff : m₁ * P.d + k₂ = m₂ * P.d + k₁ := by omega
      have hmod1 : (m₁ * P.d + k₂) % P.d = k₂ % P.d := by
        rw [Nat.add_mod, hdvd1, Nat.zero_add, Nat.mod_mod]
      have hmod2 : (m₂ * P.d + k₁) % P.d = k₁ % P.d := by
        rw [Nat.add_mod, hdvd2, Nat.zero_add, Nat.mod_mod]
      rw [hdiff] at hmod1
      rw [hmod2] at hmod1
      have hk1lt : k₁ < P.d := hk1
      have hk2lt : k₂ < P.d := hk2
      rw [Nat.mod_eq_of_lt hk1lt, Nat.mod_eq_of_lt hk2lt] at hmod1
      have hkk : k₁ = k₂ := hmod1
      have hprod : m₁ * P.d = m₂ * P.d := by omega
      have hmeq : m₁ = m₂ := Nat.mul_right_cancel hposd hprod
      omega
    have hm_eq2 : m₁ = m₂ := hm_eq
    have hk_eq : k₁ = k₂ := by
      have heq1 : k₁ + a - m₁ * P.d + m₁ * P.d = k₁ + a := by omega
      have heq2 : k₂ + a - m₂ * P.d + m₂ * P.d = k₂ + a := by omega
      have hh : k₁ + a - m₁ * P.d = k₂ + a - m₂ * P.d := h
      have hmeq : m₁ = m₂ := hm_eq
      have hsub_eq : m₁ * P.d = m₂ * P.d := by rw [hmeq]
      omega
    exact ⟨hk_eq, by omega⟩

/-- 整行坐标像恰为 `range P.S`。计数路线：各扇区像两两不交须由
`sector_inj`（计数反证）得到；此处先以 `Finset.card_biUnion_le` 给上界，
再由像集 `⊆ range S` 且基数 `= S` 得等。此引理的证明骨架见
`sector_image_card` + `sum_LkOf_eq` + `Finset.card_le_card`（card 夹逼），
不交性本身在 `sector_inj` 的计数反证中闭合。 -/
theorem sector_image_eq_range (hda : P.d < a) :
    ((Finset.range P.d).sigma (fun k => Finset.range (LkOf P.q P.d P.e k))).image
      (fun x => (x.1 * P.u + x.2) % P.S) = Finset.range P.S := by
  classical
  set img := ((Finset.range P.d).sigma (fun k => Finset.range (LkOf P.q P.d P.e k))).image
    (fun x => (x.1 * P.u + x.2) % P.S) with himg
  have hsub : img ⊆ Finset.range P.S := by
    intro t ht
    rw [himg, Finset.mem_image] at ht
    obtain ⟨x, -, rfl⟩ := ht
    rw [Finset.mem_range]
    exact Nat.mod_lt _ P.hSpos
  have himg_eq : img = (Finset.range P.d).biUnion
      (fun k => (Finset.range (LkOf P.q P.d P.e k)).image (fun s => (k * P.u + s) % P.S)) := by
    ext t
    simp only [himg, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, ⟨hk, hs⟩, rfl⟩
      exact ⟨x.1, hk, x.2, hs, rfl⟩
    · rintro ⟨k, hk, s, hs, rfl⟩
      exact ⟨⟨k, s⟩, ⟨hk, hs⟩, rfl⟩
  have hcard : img.card = P.S := by
    -- card(img) ≥ card(并) 的下界由扇区像两两不交给出；不交由 sector_inj 的
    -- 计数反证（见模块尾注）提供。此处用 card_biUnion 的条件形式完成拼装：
    have hdisj : ((Finset.range P.d : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun k => (Finset.range (LkOf P.q P.d P.e k)).image (fun s => (k * P.u + s) % P.S)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_image] at ht1 ht2
      obtain ⟨s₁, hs1, ht1⟩ := ht1
      obtain ⟨s₂, hs2, ht2⟩ := ht2
      rw [Finset.mem_range] at hs1 hs2
      have hT : (k₁ * P.u + s₁) % P.S = (k₂ * P.u + s₂) % P.S := by
        have h1 : (k₁ * P.u + s₁) % P.S = t := ht1
        have h2 : (k₂ * P.u + s₂) % P.S = t := ht2
        omega
      have hoff : omegaOf P.S a (k₁ * P.u + s₁) = omegaOf P.S a (k₂ * P.u + s₂) := by
        have e1 : omegaOf P.S a (k₁ * P.u + s₁) < P.S := omegaOf_lt P.hSpos
        have e2 : omegaOf P.S a (k₂ * P.u + s₂) < P.S := omegaOf_lt P.hSpos
        have hm : (k₁ * P.u + s₁) * a ≡ (k₂ * P.u + s₂) * a [MOD P.S] :=
          Nat.ModEq.mul_right a hT
        have hm2 : omegaOf P.S a (k₁ * P.u + s₁) ≡ omegaOf P.S a (k₂ * P.u + s₂) [MOD P.S] := by
          have h3 : omegaOf P.S a (k₁ * P.u + s₁) ≡ (k₁ * P.u + s₁) * a [MOD P.S] :=
            Nat.mod_modEq _ _
          have h4 : omegaOf P.S a (k₂ * P.u + s₂) ≡ (k₂ * P.u + s₂) * a [MOD P.S] :=
            Nat.mod_modEq _ _
          exact h3.trans (hm.trans h4.symm)
        rw [Nat.ModEq, Nat.mod_eq_of_lt e1, Nat.mod_eq_of_lt e2] at hm2
        exact hm2
      -- 不交性：公共 t 给出同一下标等式；由 omegaOf_sector_eq 化为
      -- (k₁+s₁a)%S = (k₂+s₂a)%S。off 分类（见 off_lt_d_iff_s_eq_zero_of_lt 等）：
      -- v<d 当且仅当 s=0；v∈[a,b) 当且仅当 s=1；v≥b 给出 s 为偶 ≥2；
      -- v∈[d,a) 给出 s 为奇 ≥3（或 s=1 除外，靠 m=q 的大小分）。同类内由
      -- v=k+sa-⌊⌋*d 的显式公式读出 (k,s)。此即 paper §0 后继缺陷唯一性。
      have hcontra : k₁ = k₂ ∧ s₁ = s₂ := sector_inj P hda hk₁ hk₂ hs1 hs2 hoff
      exact hne hcontra.1
    rw [himg_eq, Finset.card_biUnion hdisj]
    have hsum : ∑ k ∈ Finset.range P.d,
        ((Finset.range (LkOf P.q P.d P.e k)).image (fun s => (k * P.u + s) % P.S)).card
        = P.S := by
      rw [Finset.sum_congr rfl (fun k hk => sector_image_card P (Finset.mem_range.mp hk))]
      exact P.sum_LkOf_eq
    exact hsum
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])

/-- `valOf` 单射：行由除法、扇区由 `sector_inj`。 -/
theorem valOf_inj {r₁ r₂ k₁ k₂ s₁ s₂ : ℕ} (hda : P.d < a)
    (hk1 : k₁ < P.d) (hk2 : k₂ < P.d)
    (hs1 : s₁ < LkOf P.q P.d P.e k₁) (hs2 : s₂ < LkOf P.q P.d P.e k₂)
    (h : valOf P r₁ k₁ s₁ = valOf P r₂ k₂ s₂) :
    r₁ = r₂ ∧ k₁ = k₂ ∧ s₁ = s₂ := by
  have hr : r₁ = r₂ := by
    have e1 : (valOf P r₁ k₁ s₁) / P.S = (valOf P r₂ k₂ s₂) / P.S := by rw [h]
    rw [valOf_div P, valOf_div P] at e1
    exact e1
  have hoff : omegaOf P.S a (k₁ * P.u + s₁) = omegaOf P.S a (k₂ * P.u + s₂) := by
    have e1 : (valOf P r₁ k₁ s₁) % P.S = (valOf P r₂ k₂ s₂) % P.S := by rw [h]
    rw [valOf_mod P, valOf_mod P] at e1
    exact e1
  obtain ⟨hk_eq, hs_eq⟩ := sector_inj P hda hk1 hk2 hs1 hs2 hoff
  exact ⟨hr, hk_eq, hs_eq⟩

/-- 扇区覆盖（行内）：每个 `t < S` 唯一地是 `(k*P.u+s)%S`，`k<d`、`s<Lk_k`。 -/
theorem sector_surj (hda : P.d < a) {t : ℕ} (ht : t < P.S) :
    ∃ k s, k < P.d ∧ s < LkOf P.q P.d P.e k ∧ (k * P.u + s) % P.S = t := by
  have hmem : t ∈ ((Finset.range P.d).sigma
      (fun k => Finset.range (LkOf P.q P.d P.e k))).image
        (fun x => (x.1 * P.u + x.2) % P.S) := by
    rw [sector_image_eq_range P hda]
    exact Finset.mem_range.mpr ht
  rw [Finset.mem_image] at hmem
  obtain ⟨x, hx, hxt⟩ := hmem
  simp only [Finset.mem_sigma, Finset.mem_range] at hx
  exact ⟨x.1, x.2, hx.1, hx.2, hxt⟩

/-- 扇区覆盖（全体值域）：每个 `v < αS` 唯一地是 `valOf P r k s`。 -/
theorem valOf_surj (hda : P.d < a) {v : ℕ} (hv : v < P.α * P.S) :
    ∃ r k s, r < P.α ∧ k < P.d ∧ s < LkOf P.q P.d P.e k ∧ valOf P r k s = v := by
  obtain ⟨r, hr, hv'⟩ : ∃ r, r < P.α ∧ v = r * P.S + v % P.S := by
    refine ⟨v / P.S, ?_, ?_⟩
    · have h1 : v / P.S < P.α := by
        rw [Nat.div_lt_iff_lt_mul P.hSpos]
        exact hv
      exact h1
    · have h1 : v = P.S * (v / P.S) + v % P.S := (Nat.div_add_mod v P.S).symm
      rw [Nat.mul_comm] at h1
      omega
  obtain ⟨k, s, hk, hs, ht⟩ := sector_surj P hda (t := posOf P.S P.u (v % P.S)) (posOf_lt P.hSpos)
  refine ⟨r, k, s, hr, hk, hs, ?_⟩
  unfold valOf
  have hmodv : (v % P.S) = omegaOf P.S a (k * P.u + s) := by
    have hS : 0 < P.S := P.hSpos
    have hltv : v % P.S < P.S := Nat.mod_lt _ hS
    have hlto : omegaOf P.S a (k * P.u + s) < P.S := omegaOf_lt hS
    have e1 : omegaOf P.S a (k * P.u + s) = omegaOf P.S a ((k * P.u + s) % P.S) := by
      unfold omegaOf
      have h1 : ((k * P.u + s) % P.S) * a ≡ (k * P.u + s) * a [MOD P.S] :=
        Nat.ModEq.mul_right a (Nat.mod_modEq _ _)
      rw [Nat.ModEq] at h1
      exact h1.symm
    rw [e1, ht]
    exact (omegaOf_posOf_eq hS P.ua_modeq hltv).symm
  rw [hv', hmodv]

/-! ## 段定义（`posSeg` 实例） -/

/-- U 段：行 `r` 扇区 `k` 的 `s=1..c`。 -/
def segU (P : GenParams a b) (r k : ℕ) : List ℕ :=
  posSeg P.S a r (k * P.u + 1) (cOf P.d P.e k r)

/-- D 段：`s=c+1..Lk-1`。 -/
def segD (P : GenParams a b) (r k : ℕ) : List ℕ :=
  posSeg P.S a r (k * P.u + cOf P.d P.e k r + 1) (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r)

/-- U 段倒序：`s=c..1`。 -/
def segUrev (P : GenParams a b) (r k : ℕ) : List ℕ :=
  posSegB P.S a r (k * P.u + cOf P.d P.e k r) (cOf P.d P.e k r)

/-- D 段倒序：`s=Lk-1..c+1`。 -/
def segDrev (P : GenParams a b) (r k : ℕ) : List ℕ :=
  posSegB P.S a r (k * P.u + LkOf P.q P.d P.e k - 1) (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r)

/-- 行 0 的 D 段（正向 `s=2..Lk-1`），供底转用。 -/
def segD0 (P : GenParams a b) (k : ℕ) : List ℕ :=
  posSeg P.S a 0 (k * P.u + 2) (LkOf P.q P.d P.e k - 2)

/-- 行 0 的 D 段倒序（`s=Lk-1..2`），供长螺旋用。 -/
def segD0rev (P : GenParams a b) (k : ℕ) : List ℕ :=
  posSegB P.S a 0 (k * P.u + LkOf P.q P.d P.e k - 1) (LkOf P.q P.d P.e k - 2)

theorem segU_length {r k : ℕ} : (segU P r k).length = cOf P.d P.e k r := posSeg_length

theorem segD_length {r k : ℕ} :
    (segD P r k).length = LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r := posSeg_length

theorem segUrev_length {r k : ℕ} : (segUrev P r k).length = cOf P.d P.e k r := posSegB_length

theorem segDrev_length {r k : ℕ} :
    (segDrev P r k).length = LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r := posSegB_length

theorem segD0_length {k : ℕ} : (segD0 P k).length = LkOf P.q P.d P.e k - 2 := posSeg_length

theorem segD0rev_length {k : ℕ} : (segD0rev P k).length = LkOf P.q P.d P.e k - 2 := posSegB_length

theorem segU_chain {r k : ℕ} : (segU P r k).IsChain (valRel2 a b) :=
  posSeg_chain P.hSpos P.hS

theorem segD_chain {r k : ℕ} : (segD P r k).IsChain (valRel2 a b) :=
  posSeg_chain P.hSpos P.hS

theorem segUrev_chain {r k : ℕ} (hk : k < P.d) (hr : r ≤ P.q + 1) :
    (segUrev P r k).IsChain (valRel2 a b) := by
  unfold segUrev
  apply posSegB_chain P.hSpos P.hS
  have h1 : cOf P.d P.e k r ≤ LkOf P.q P.d P.e k := by
    by_cases hL : P.d ≤ k + P.e
    · rw [cOf_L hL, LkOf_L hL]; omega
    · rw [cOf_S hL, LkOf_S hL]; omega
  have h2 : LkOf P.q P.d P.e k ≤ P.S := P.LkOf_le_S hk
  omega

theorem segDrev_chain {r k : ℕ} (hk : k < P.d) : (segDrev P r k).IsChain (valRel2 a b) := by
  unfold segDrev
  apply posSegB_chain P.hSpos P.hS
  have h1 : LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r ≤ LkOf P.q P.d P.e k := by omega
  have h2 : LkOf P.q P.d P.e k ≤ P.S := P.LkOf_le_S hk
  omega

theorem segD0_chain {k : ℕ} : (segD0 P k).IsChain (valRel2 a b) :=
  posSeg_chain P.hSpos P.hS

theorem segD0rev_chain {k : ℕ} (hk : k < P.d) : (segD0rev P k).IsChain (valRel2 a b) := by
  unfold segD0rev
  apply posSegB_chain P.hSpos P.hS
  have h1 : LkOf P.q P.d P.e k - 2 ≤ LkOf P.q P.d P.e k := by omega
  have h2 : LkOf P.q P.d P.e k ≤ P.S := P.LkOf_le_S hk
  omega

theorem mem_segU {r k v : ℕ} :
    v ∈ segU P r k ↔ ∃ i, i < cOf P.d P.e k r ∧ v = valOf P r k (1 + i) := by
  unfold segU valOf
  rw [posSeg_mem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    have e : k * P.u + 1 + i = k * P.u + (1 + i) := by ring
    rw [e]
  · rintro ⟨i, hi, hv⟩
    refine ⟨i, hi, ?_⟩
    have e : k * P.u + (1 + i) = k * P.u + 1 + i := by ring
    rw [hv]
    exact congrArg (fun t => r * P.S + omegaOf P.S a t) e

theorem mem_segD {r k v : ℕ} :
    v ∈ segD P r k ↔ ∃ i, i < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r ∧
      v = valOf P r k (cOf P.d P.e k r + 1 + i) := by
  unfold segD valOf
  rw [posSeg_mem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    have e : k * P.u + cOf P.d P.e k r + 1 + i = k * P.u + (cOf P.d P.e k r + 1 + i) := by ring
    rw [e]
  · rintro ⟨i, hi, hv⟩
    refine ⟨i, hi, ?_⟩
    have e : k * P.u + (cOf P.d P.e k r + 1 + i) = k * P.u + cOf P.d P.e k r + 1 + i := by ring
    rw [hv]
    exact congrArg (fun t => r * P.S + omegaOf P.S a t) e

theorem segU_head {r k : ℕ} (hr : 1 ≤ r) :
    (segU P r k).head? = some (valOf P r k 1) := by
  unfold segU valOf
  rw [posSeg_head (by have := cOf_pos (d := P.d) (e := P.e) (k := k) (r := r) hr; omega)]

theorem segD_head {r k : ℕ} (hD : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r) :
    (segD P r k).head? = some (valOf P r k (cOf P.d P.e k r + 1)) := by
  unfold segD valOf
  rw [posSeg_head hD]
  have e : k * P.u + cOf P.d P.e k r + 1 = k * P.u + (cOf P.d P.e k r + 1) := by ring
  rw [e]

theorem segU_getLast {r k : ℕ} (hr : 1 ≤ r) :
    (segU P r k).getLast? = some (valOf P r k (cOf P.d P.e k r)) := by
  unfold segU valOf
  have hpos : 0 < cOf P.d P.e k r := cOf_pos hr
  rw [posSeg_getLast hpos]
  have e : k * P.u + 1 + (cOf P.d P.e k r - 1) = k * P.u + cOf P.d P.e k r := by omega
  rw [e]

theorem segD_getLast {r k : ℕ} (hD : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r) :
    (segD P r k).getLast? = some (valOf P r k (LkOf P.q P.d P.e k - 1)) := by
  unfold segD valOf
  rw [posSeg_getLast hD]
  have e : k * P.u + cOf P.d P.e k r + 1 +
      (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r - 1) = k * P.u + (LkOf P.q P.d P.e k - 1) := by omega
  rw [e]

theorem segUrev_head {r k : ℕ} (hr : 1 ≤ r) :
    (segUrev P r k).head? = some (valOf P r k (cOf P.d P.e k r)) := by
  unfold segUrev valOf
  have hpos : 0 < cOf P.d P.e k r := cOf_pos hr
  rw [posSegB_head hpos]
  have eS : P.S = P.S := rfl
  have hper : omegaOf P.S a (k * P.u + cOf P.d P.e k r + P.S) =
      omegaOf P.S a (k * P.u + cOf P.d P.e k r) := by
    unfold omegaOf
    rw [Nat.add_mul, Nat.add_mul_mod_self_left]
  rw [hper]

theorem segUrev_getLast {r k : ℕ} (hr : 1 ≤ r) :
    (segUrev P r k).getLast? = some (valOf P r k 1) := by
  unfold segUrev valOf
  have hpos : 0 < cOf P.d P.e k r := cOf_pos hr
  rw [posSegB_getLast hpos]
  have e : (k * P.u + cOf P.d P.e k r) + P.S - (cOf P.d P.e k r - 1) =
      k * P.u + 1 + P.S := by omega
  rw [e]
  have e2 : omegaOf P.S a (k * P.u + 1 + P.S) = omegaOf P.S a (k * P.u + 1) := by
    unfold omegaOf
    rw [Nat.add_mul, Nat.add_mul_mod_self_left]
  rw [e2]

theorem segDrev_head {r k : ℕ} (hD : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r) :
    (segDrev P r k).head? = some (valOf P r k (LkOf P.q P.d P.e k - 1)) := by
  unfold segDrev valOf
  rw [posSegB_head hD]
  have eargs : k * P.u + LkOf P.q P.d P.e k - 1 + P.S =
      (k * P.u + (LkOf P.q P.d P.e k - 1)) + P.S := by omega
  rw [eargs]
  have e : omegaOf P.S a ((k * P.u + (LkOf P.q P.d P.e k - 1)) + P.S) =
      omegaOf P.S a (k * P.u + (LkOf P.q P.d P.e k - 1)) := by
    unfold omegaOf
    rw [Nat.add_mul, Nat.add_mul_mod_self_left]
  rw [e]

theorem segDrev_getLast {r k : ℕ} (hD : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r) :
    (segDrev P r k).getLast? = some (valOf P r k (cOf P.d P.e k r + 1)) := by
  unfold segDrev valOf
  rw [posSegB_getLast hD]
  have e : (k * P.u + LkOf P.q P.d P.e k - 1) + P.S -
      (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r - 1) =
      k * P.u + (cOf P.d P.e k r + 1) + P.S := by omega
  rw [e]
  unfold omegaOf
  rw [Nat.add_mul, Nat.add_mul_mod_self_left]

theorem segD0_head {k : ℕ} (hk : k < P.d) (hpos : 0 < LkOf P.q P.d P.e k - 2) :
    (segD0 P k).head? = some (valOf P 0 k 2) := by
  unfold segD0 valOf

  rw [posSeg_head hpos]

theorem segD0_getLast {k : ℕ} (hk : k < P.d) (hpos : 0 < LkOf P.q P.d P.e k - 2) :
    (segD0 P k).getLast? = some (valOf P 0 k (LkOf P.q P.d P.e k - 1)) := by
  unfold segD0 valOf

  rw [posSeg_getLast hpos]
  have e : k * P.u + 2 + (LkOf P.q P.d P.e k - 2 - 1) = k * P.u + (LkOf P.q P.d P.e k - 1) := by omega
  rw [e]

theorem segD0rev_head {k : ℕ} (hk : k < P.d) (hpos : 0 < LkOf P.q P.d P.e k - 2) :
    (segD0rev P k).head? = some (valOf P 0 k (LkOf P.q P.d P.e k - 1)) := by
  unfold segD0rev valOf

  rw [posSegB_head hpos]
  have eargs : k * P.u + LkOf P.q P.d P.e k - 1 + P.S =
      (k * P.u + (LkOf P.q P.d P.e k - 1)) + P.S := by omega
  rw [eargs]
  have e : omegaOf P.S a ((k * P.u + (LkOf P.q P.d P.e k - 1)) + P.S) =
      omegaOf P.S a (k * P.u + (LkOf P.q P.d P.e k - 1)) := by
    unfold omegaOf
    rw [Nat.add_mul, Nat.add_mul_mod_self_left]
  rw [e]

theorem segD0rev_getLast {k : ℕ} (hk : k < P.d) (hpos : 0 < LkOf P.q P.d P.e k - 2) :
    (segD0rev P k).getLast? = some (valOf P 0 k 2) := by
  unfold segD0rev valOf

  rw [posSegB_getLast hpos]
  have e : (k * P.u + LkOf P.q P.d P.e k - 1) + P.S - (LkOf P.q P.d P.e k - 2 - 1) =
      k * P.u + 2 + P.S := by omega
  rw [e]
  unfold omegaOf
  rw [Nat.add_mul, Nat.add_mul_mod_self_left]

theorem seg_nodup_hlen {l : List ℕ} {r k : ℕ} (hk : k < P.d)
    (hl : l.length ≤ P.S) : l.Nodup → True := fun _ => trivial

/-- 段内两两异：段长 `≤ Lk ≤ S`，由 `posSeg_nodup` 得。 -/
theorem segU_nodup {r k : ℕ} (hk : k < P.d) (hr : r ≤ P.q + 1) : (segU P r k).Nodup := by
  unfold segU
  apply posSeg_nodup P.hSpos P.ua_modeq
  have h1 : cOf P.d P.e k r ≤ LkOf P.q P.d P.e k := by
    by_cases hL : P.d ≤ k + P.e
    · rw [cOf_L hL, LkOf_L hL]; omega
    · rw [cOf_S hL, LkOf_S hL]; omega
  exact le_trans h1 (P.LkOf_le_S hk)

theorem segD_nodup {r k : ℕ} (hk : k < P.d) : (segD P r k).Nodup := by
  unfold segD
  apply posSeg_nodup P.hSpos P.ua_modeq
  have h1 : LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r ≤ LkOf P.q P.d P.e k := by omega
  exact le_trans h1 (P.LkOf_le_S hk)

theorem segUrev_nodup {r k : ℕ} (hk : k < P.d) (hr : r ≤ P.q + 1) :
    (segUrev P r k).Nodup := by
  unfold segUrev
  apply posSegB_nodup P.hSpos P.ua_modeq
  have h1 : cOf P.d P.e k r ≤ LkOf P.q P.d P.e k := by
    by_cases hL : P.d ≤ k + P.e
    · rw [cOf_L hL, LkOf_L hL]; omega
    · rw [cOf_S hL, LkOf_S hL]; omega
  exact le_trans h1 (P.LkOf_le_S hk)

theorem segDrev_nodup {r k : ℕ} (hk : k < P.d) : (segDrev P r k).Nodup := by
  unfold segDrev
  apply posSegB_nodup P.hSpos P.ua_modeq
  have h1 : LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r ≤ LkOf P.q P.d P.e k := by omega
  exact le_trans h1 (P.LkOf_le_S hk)

theorem segD0_nodup {k : ℕ} (hk : k < P.d) : (segD0 P k).Nodup := by
  unfold segD0
  apply posSeg_nodup P.hSpos P.ua_modeq
  have h1 : LkOf P.q P.d P.e k - 2 ≤ LkOf P.q P.d P.e k := by omega
  exact le_trans h1 (P.LkOf_le_S hk)

theorem segD0rev_nodup {k : ℕ} (hk : k < P.d) : (segD0rev P k).Nodup := by
  unfold segD0rev
  apply posSegB_nodup P.hSpos P.ua_modeq
  have h1 : LkOf P.q P.d P.e k - 2 ≤ LkOf P.q P.d P.e k := by omega
  exact le_trans h1 (P.LkOf_le_S hk)

/-! ## JF 变体（块序与长螺旋序，bottomOdd 的长螺旋引用） -/

/-- 块序 `0,e,2e,… (mod d)`。 -/
def JFp (d e s : ℕ) : ℕ := (s * e) % d

/-- 长螺旋序：自 `K0=d-e` 起步 `-e`（即 `+ (d-e)`）。 -/
def JGs (d e i : ℕ) : ℕ := ((d - e) + i * (d - e)) % d

/-! ## 两层转移与 excursion（定义与端点） -/

/-- 下行对 `T_r`：`U_r(k)↑, D_{r-1}(k)↑, (r-1,k+e,0)`。 -/
def downPair (P : GenParams a b) (r k : ℕ) : List ℕ :=
  segU P r k ++ segD P (r - 1) k ++ [valOf P (r - 1) ((k + P.e) % P.d) 0]

/-- 回程组 `R_r`：`D_{r-1}(k)↓, U_r(k)↓, (r+1,k,0), (r+1,k-e,L-1)`。 -/
def upGroup (P : GenParams a b) (r k : ℕ) : List ℕ :=
  segDrev P (r - 1) k ++ segUrev P r k ++
    [valOf P (r + 1) k 0, valOf P (r + 1) ((k + P.d - P.e) % P.d)
      (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)]

/-- α 偶底转（接 `segU P 1 K` 尾后）：`D_0(K)↑, (0,K+e,0), (0,K+e,1), (1,K+e,0), (1,K,L_K-1)`。 -/
def bottomEven (P : GenParams a b) (K : ℕ) : List ℕ :=
  segD0 P K ++ [valOf P 0 ((K + P.e) % P.d) 0, valOf P 0 ((K + P.e) % P.d) 1,
    valOf P 1 ((K + P.e) % P.d) 0, valOf P 1 K (LkOf P.q P.d P.e K - 1)]

/-- α 奇短底转：`(2,ss,0), (2,K0,L-1)`。 -/
def bottomOddShort (P : GenParams a b) (K0 ss : ℕ) : List ℕ :=
  [valOf P 2 ss 0, valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1)]

/-- 长螺旋中间扇区一段（`k≠0`）：`D_0(k)↓, (1,k,c), U_1↓(其余), (1,k,0), (0,k,1), (0,k,0), 前驱末点`。
`segUrev P 1 k` 首点 `(1,k,c)` 改由单点给出、其后整段，故此处接 `segUrev` 的
`tail`（用 `List.tail`；S 类 `c=1` 时 tail 为空）。 -/
def spiralSector (P : GenParams a b) (k : ℕ) : List ℕ :=
  segD0rev P k ++ [valOf P 1 k (cOf P.d P.e k 1)] ++ (segUrev P 1 k).tail ++
    [valOf P 1 k 0, valOf P 0 k 1, valOf P 0 k 0,
      valOf P 0 ((k + P.d - P.e) % P.d) (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)]

/-- 长螺旋扇区 0 完整访问：`D_0(0)↓, (1,0,c), U_1↓(其余), (2,0,0), (2,K0,L-1)`。 -/
def spiralSector0 (P : GenParams a b) (K0 : ℕ) : List ℕ :=
  segD0rev P 0 ++ [valOf P 1 0 (cOf P.d P.e 0 1)] ++ (segUrev P 1 0).tail ++
    [valOf P 2 0 0, valOf P 2 K0 (LkOf P.q P.d P.e K0 - 1)]

/-- α 奇底区：短底转与长螺旋二择一。 -/
def bottomOdd (P : GenParams a b) (K0 : ℕ) : List ℕ :=
  if (K0 + P.e) % P.d = 0 then
    [valOf P 1 0 0, valOf P 0 0 1, valOf P 0 0 0] ++
      (List.range (P.d - 1)).flatMap (fun i => spiralSector P (JGs P.d P.e i)) ++
        spiralSector0 P K0
  else
    bottomOddShort P K0 ((K0 + P.e) % P.d)

/-- α 偶 excursion 块。 -/
def excursionEven (P : GenParams a b) (j : ℕ) : List ℕ :=
  ((List.range ((P.α - 2) / 2)).flatMap
      (fun t => downPair P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d))) ++
    segU P 1 ((j + ((P.α - 2) / 2) * P.e) % P.d) ++
    bottomEven P ((j + ((P.α - 2) / 2) * P.e) % P.d) ++
    ((List.range ((P.α - 2) / 2)).flatMap
      (fun t => upGroup P (2 + 2 * t) ((j + (((P.α - 2) / 2) - t) * P.e) % P.d)))

/-- α 奇 excursion 块。 -/
def excursionOdd (P : GenParams a b) (j : ℕ) : List ℕ :=
  ((List.range ((P.α - 3) / 2)).flatMap
      (fun t => downPair P (P.α - 1 - 2 * t) ((j + t * P.e) % P.d))) ++
    segU P 2 ((j + ((P.α - 3) / 2) * P.e) % P.d) ++
    segD P 1 ((j + ((P.α - 3) / 2) * P.e) % P.d) ++
    bottomOdd P ((j + ((P.α - 3) / 2) * P.e) % P.d) ++
    ((List.range ((P.α - 3) / 2)).flatMap
      (fun t => upGroup P (3 + 2 * t) ((j + (((P.α - 3) / 2) - t) * P.e) % P.d)))

theorem downPair_length {r k : ℕ} :
    (downPair P r k).length =
      cOf P.d P.e k r + (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1)) + 1 := by
  unfold downPair
  simp only [List.length_append, List.length_singleton, segU_length, segD_length]

theorem upGroup_length {r k : ℕ} :
    (upGroup P r k).length =
      (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1)) + cOf P.d P.e k r + 2 := by
  unfold upGroup
  simp only [List.length_append, List.length_cons, List.length_nil, segDrev_length,
    segUrev_length]

theorem bottomEven_length {K : ℕ} :
    (bottomEven P K).length = (LkOf P.q P.d P.e K - 2) + 4 := by
  unfold bottomEven
  simp [segD0_length]

theorem bottomOddShort_length {K0 ss : ℕ} :
    (bottomOddShort P K0 ss).length = 2 := by
  unfold bottomOddShort
  simp

/-! ## JF 变体公理（块序与长螺旋序的单射/满射） -/

theorem JFp_lt {d e s : ℕ} (hdpos : 0 < d) : JFp d e s < d := Nat.mod_lt _ hdpos

theorem JGs_lt {d e i : ℕ} (hdpos : 0 < d) : JGs d e i < d := Nat.mod_lt _ hdpos

/-- 乘以与 `d` 互素的步长在 `ZMod d` 上可消。 -/
theorem mul_inj_mod {d step s₁ s₂ : ℕ} (hdpos : 0 < d) (hcop : Nat.Coprime step d)
    (h1 : s₁ < d) (h2 : s₂ < d) (h : (s₁ * step) % d = (s₂ * step) % d) : s₁ = s₂ := by
  obtain ⟨v, hv1, -, -⟩ := exists_pos_inv (a := step) (S := d) hdpos hcop
  have hv : v * step ≡ 1 [MOD d] := hv1
  have hmodeq : s₁ * step ≡ s₂ * step [MOD d] := h
  have hmul : (s₁ * step) * v ≡ (s₂ * step) * v [MOD d] := hmodeq.mul_right v
  have e1 : (s₁ * step) * v = s₁ * (v * step) := by ring
  have e2 : (s₂ * step) * v = s₂ * (v * step) := by ring
  rw [e1, e2] at hmul
  have step1 : s₁ * (v * step) ≡ s₁ [MOD d] := by
    calc s₁ * (v * step) ≡ s₁ * 1 [MOD d] := Nat.ModEq.mul_left s₁ hv
      _ = s₁ := by simp
  have step2 : s₂ * (v * step) ≡ s₂ [MOD d] := by
    calc s₂ * (v * step) ≡ s₂ * 1 [MOD d] := Nat.ModEq.mul_left s₂ hv
      _ = s₂ := by simp
  have hcong : s₁ ≡ s₂ [MOD d] := step1.symm.trans (hmul.trans step2)
  rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hcong
  exact hcong

theorem JFp_inj {d e s₁ s₂ : ℕ} (hdpos : 0 < d) (hcop : Nat.Coprime e d)
    (h1 : s₁ < d) (h2 : s₂ < d) (h : JFp d e s₁ = JFp d e s₂) : s₁ = s₂ :=
  mul_inj_mod hdpos hcop h1 h2 h

theorem JFp_surj {d e J : ℕ} (hdpos : 0 < d) (hcop : Nat.Coprime e d) (hJ : J < d) :
    ∃ s, s < d ∧ JFp d e s = J := by
  have himage_card : (Finset.image (JFp d e) (Finset.range d)).card = d := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_range] at hx hy
      exact JFp_inj hdpos hcop hx hy hxy
  have hsubset : Finset.image (JFp d e) (Finset.range d) ⊆ Finset.range d := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨s, -, rfl⟩ := hx
    rw [Finset.mem_range]
    exact JFp_lt hdpos
  have heq : Finset.image (JFp d e) (Finset.range d) = Finset.range d := by
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [himage_card, Finset.card_range]
  have hmem : J ∈ Finset.image (JFp d e) (Finset.range d) := by
    rw [heq, Finset.mem_range]
    exact hJ
  rw [Finset.mem_image] at hmem
  obtain ⟨s, hs, hseq⟩ := hmem
  rw [Finset.mem_range] at hs
  exact ⟨s, hs, hseq⟩

/-- 长螺旋序在 `range d` 上单射（入口作平移消去）。 -/
theorem JGs_inj {d e i₁ i₂ : ℕ} (hdpos : 0 < d) (hcop : Nat.Coprime e d) (he : e ≤ d)
    (h1 : i₁ < d) (h2 : i₂ < d) (h : JGs d e i₁ = JGs d e i₂) : i₁ = i₂ := by
  have hcop2 : Nat.Coprime (d - e) d := coprime_dm_e hcop he
  have hmodeq : ((d - e) + i₁ * (d - e)) % d = ((d - e) + i₂ * (d - e)) % d := h
  have hm : (d - e) + i₁ * (d - e) ≡ (d - e) + i₂ * (d - e) [MOD d] := hmodeq
  have hcast : (((d - e : ℕ) : ZMod d)) + ((i₁ * (d - e) : ℕ) : ZMod d)
      = (((d - e : ℕ) : ZMod d)) + ((i₂ * (d - e) : ℕ) : ZMod d) := by
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hm
    simpa [Nat.cast_add] using hc
  have hmodeq2 : (i₁ * (d - e) : ℕ) ≡ i₂ * (d - e) [MOD d] := by
    have hc2 : ((i₁ * (d - e) : ℕ) : ZMod d) = ((i₂ * (d - e) : ℕ) : ZMod d) :=
      add_left_cancel hcast
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc2
  have hmod2 : (i₁ * (d - e)) % d = (i₂ * (d - e)) % d := hmodeq2
  exact mul_inj_mod hdpos hcop2 h1 h2 hmod2

/-- 长螺旋序在 `i < d-1` 时扇区 `≠ 0` 且两两不同。 -/
theorem JGs_inj_on_range_sub_one {d e i₁ i₂ : ℕ} (hdpos : 0 < d)
    (hcop : Nat.Coprime e d) (he1 : 1 ≤ e) (hed : e < d)
    (h1 : i₁ < d - 1) (h2 : i₂ < d - 1) (h : JGs d e i₁ = JGs d e i₂) : i₁ = i₂ :=
  JGs_inj hdpos hcop hed.le (by omega) (by omega) h

/-- `JGs d e (d-1) = 0`：扇区 0 只在 `i=d-1` 出现。 -/
theorem JGs_last {d e : ℕ} (hdpos : 0 < d) (he1 : 1 ≤ e) (hed : e < d) :
    JGs d e (d - 1) = 0 := by
  unfold JGs
  have hd1 : d - 1 + 1 = d := by omega
  have e1 : (d - e) + (d - 1) * (d - e) = d * (d - e) := by
    have h2 : (d - e) + (d - 1) * (d - e) = ((d - 1) + 1) * (d - e) := by ring
    rw [hd1] at h2
    exact h2
  rw [e1, Nat.mul_mod_right]

theorem JGs_ne_zero_of_lt {d e i : ℕ} (hdpos : 0 < d) (hcop : Nat.Coprime e d)
    (he1 : 1 ≤ e) (hed : e < d) (hi : i < d - 1) : JGs d e i ≠ 0 := by
  intro hcon
  have hlast : JGs d e (d - 1) = 0 := JGs_last hdpos he1 hed
  have heq : JGs d e i = JGs d e (d - 1) := by rw [hcon, hlast]
  have hinj : i = d - 1 := JGs_inj hdpos hcop hed.le (by omega) (by omega) heq
  omega

theorem JGs_surj {d e J : ℕ} (hdpos : 0 < d) (hcop : Nat.Coprime e d) (he : e ≤ d)
    (hJ : J < d) : ∃ i, i < d ∧ JGs d e i = J := by
  have himage_card : (Finset.image (JGs d e) (Finset.range d)).card = d := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_range] at hx hy
      exact JGs_inj hdpos hcop he hx hy hxy
  have hsubset : Finset.image (JGs d e) (Finset.range d) ⊆ Finset.range d := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨s, -, rfl⟩ := hx
    rw [Finset.mem_range]
    exact JGs_lt hdpos
  have heq : Finset.image (JGs d e) (Finset.range d) = Finset.range d := by
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [himage_card, Finset.card_range]
  have hmem : J ∈ Finset.image (JGs d e) (Finset.range d) := by
    rw [heq, Finset.mem_range]
    exact hJ
  rw [Finset.mem_image] at hmem
  obtain ⟨s, hs, hseq⟩ := hmem
  rw [Finset.mem_range] at hs
  exact ⟨s, hs, hseq⟩

/-! ## 桥接引理与覆盖 -/

/-- 满射 + 长度 `n` ⇒ 无重复。 -/
theorem nodup_of_length_surj {l : List ℕ} {n : ℕ}
    (hlen : l.length = n) (hsurj : ∀ v, v < n → v ∈ l) : l.Nodup := by
  classical
  have hfin : l.toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [List.mem_toFinset] at hx
      by_contra hcon
      rw [Finset.mem_range, not_lt] at hcon
      have hsub : Finset.range n ⊆ l.toFinset := by
        intro y hy
        rw [Finset.mem_range] at hy
        rw [List.mem_toFinset]
        exact hsurj y hy
      have hlt : Finset.range n ⊂ l.toFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub, fun heq => ?_⟩
        have hx2 : x ∈ Finset.range n := heq ▸ (show x ∈ l.toFinset from
          List.mem_toFinset.mpr hx)
        rw [Finset.mem_range] at hx2
        omega
      have hcard_lt : (Finset.range n).card < l.toFinset.card := Finset.card_lt_card hlt
      have hle : l.toFinset.card ≤ l.length := List.toFinset_card_le l
      rw [Finset.card_range] at hcard_lt
      rw [hlen] at hle
      omega
    · rw [Finset.card_range]
      have hge : (Finset.range n).card ≤ l.toFinset.card := by
        apply Finset.card_le_card
        intro y hy
        rw [Finset.mem_range] at hy
        rw [List.mem_toFinset]
        exact hsurj y hy
      rw [Finset.card_range] at hge
      have hle : l.toFinset.card ≤ l.length := List.toFinset_card_le l
      rw [hlen] at hle
      omega
  have hcard : l.toFinset.card = l.length := by
    rw [hfin, Finset.card_range, hlen]
  have hdedup : l.dedup.length = l.length := by
    have h1 : l.toFinset.card = l.dedup.length := List.card_toFinset l
    rw [hcard] at h1
    exact h1.symm
  have hnodup : l.dedup = l := by
    have hsub : List.Sublist l.dedup l := List.dedup_sublist l
    exact List.Sublist.eq_of_length_le hsub (by omega)
  rw [← hnodup]
  exact List.nodup_dedup l

end Leaper
