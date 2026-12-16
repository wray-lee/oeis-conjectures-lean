import Proofs.MuDiv_GenSeg
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# α 偶情形：`exists_tour_gen_even`

α 偶时 `q` 奇，`m=(α-2)/2`，`2m+2=α`。excursion 按 seq.py：下行对 ×m、
segU 1、bottomEven、回程组 ×m（去掉 segDrev 首点，seq.py 的 emit 去重在
Lean 侧由 `segDrevT` 承担），再按 JFp 块序拼 `excursionEvenT j ++ [p_{j+e}]`。
链走 `valRel2`：段内边差 a（posSeg/posSegB 链），接缝按类型逐个验
（E1/E2/末行边/h 边/M-P0/virtual 边）。nodup 走 `nodup_of_length_surj`：
长度计数 + 按行归属涂布全点。
-/

namespace Leaper

variable {a b : ℕ} (P : GenParams a b)

/-! ## 环境事实 -/

theorem env_hb : b = a + P.d := by
  have h1 : P.d = b - a := P.hd
  have hpos : 0 < P.d := P.hdpos
  omega

theorem env_hS2 : P.S = 2 * a + P.d := by
  have h1 : P.S = a + b := P.hS
  have h2 : b = a + P.d := env_hb P
  omega

theorem env_hd2 (hP : 2 ≤ b - a) : 2 ≤ P.d := by
  have h1 : P.d = b - a := P.hd
  omega

theorem env_ha : a = P.q * P.d + P.e := P.ha

theorem env_hαform (hαeven : P.α % 2 = 0) :
    ∃ m : ℕ, P.α = 2 * m + 2 ∧ P.q = 2 * m + 1 ∧ (P.α - 2) / 2 = m := by
  have hα1 : P.α = P.q + 1 := P.hα
  have hqeq : P.q = 2 * (P.q / 2) + 1 := by omega
  exact ⟨P.q / 2, by omega, hqeq, by omega⟩

theorem env_hq1 (hαeven : P.α % 2 = 0) : 1 ≤ P.q := by
  obtain ⟨m, -, hq, -⟩ := env_hαform P hαeven
  omega

theorem env_hdlt_a (hαeven : P.α % 2 = 0) : P.d < a := by
  obtain ⟨m, -, hq, -⟩ := env_hαform P hαeven
  have h1 : a = P.q * P.d + P.e := P.ha
  have h2 : 1 ≤ P.e := P.he1
  have h3 : 1 ≤ P.q := by omega
  have hmul : P.d ≤ P.q * P.d := by
    calc P.d = 1 * P.d := by ring
      _ ≤ P.q * P.d := Nat.mul_le_mul_right P.d h3
  omega

/-! ## mod 工具 -/

theorem mod_add_sub_of_le {k : ℕ} (hk : k < P.d) (he : P.e ≤ k) :
    (k + P.d - P.e) % P.d = k - P.e := by
  have h1 : k + P.d - P.e = (k - P.e) + P.d := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - P.e < P.d)]

theorem valOf_zero_val {r k : ℕ} (hk : k < P.d) :
    valOf P r k 0 = r * P.S + k := by
  unfold valOf
  have h1 : k * P.u + 0 = k * P.u := by ring
  rw [h1, omegaOf_sector_base P hk]

theorem valOf_one_val {r k : ℕ} (hk : k < P.d) :
    valOf P r k 1 = r * P.S + (k + a) := by
  unfold valOf
  rw [omegaOf_sector_one P hk]

theorem off_end {k : ℕ} (hk : k < P.d) (hq1 : 1 ≤ P.q) :
    omegaOf P.S a (k * P.u + (LkOf P.q P.d P.e k - 1)) = ((k + P.e) % P.d) + a + P.d := by
  have h1 : omegaOf P.S a (k * P.u + (LkOf P.q P.d P.e k - 1))
      = (k + (LkOf P.q P.d P.e k - 1) * a) % P.S := omegaOf_sector_eq P hk
  have h2 : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S = ((k + P.e) % P.d) + a + P.d := by
    have hstep := sector_step_mod P hk
    have hS1 : P.S = 2 * a + P.d := env_hS2 P
    have he2 : (k + LkOf P.q P.d P.e k * a) % P.S = (k + P.e) % P.d := hstep
    have hlt : (k + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    have hRlt : ((k + P.e) % P.d) + a + P.d < P.S := by
      have hlt2 : (k + P.e) % P.d < P.d := hlt
      have hS2 : P.S = 2 * a + P.d := hS1
      have h1 : a = P.q * P.d + P.e := P.ha
      have h2 : 1 ≤ P.e := P.he1
      have h3 : P.d ≤ P.q * P.d := by
        calc P.d = 1 * P.d := by ring
          _ ≤ P.q * P.d := Nat.mul_le_mul_right P.d hq1
      omega
    have hmodeq : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S ≡ ((k + P.e) % P.d) + a + P.d [MOD P.S] := by
      have h3 : k + (LkOf P.q P.d P.e k - 1) * a + a = k + LkOf P.q P.d P.e k * a := by
        have hLk : 1 ≤ LkOf P.q P.d P.e k := by
          rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with h | h <;> omega
        have e1 : LkOf P.q P.d P.e k = (LkOf P.q P.d P.e k - 1) + 1 := by omega
        conv_rhs => rw [e1]
        ring
      have h5 : k + (LkOf P.q P.d P.e k - 1) * a + a ≡ (k + P.e) % P.d [MOD P.S] := by
        have hstep2 : (k + LkOf P.q P.d P.e k * a) % P.S ≡ (k + P.e) % P.d [MOD P.S] := by
          rw [he2]
        have hstep3 : k + LkOf P.q P.d P.e k * a ≡ (k + P.e) % P.d [MOD P.S] :=
          (Nat.mod_modEq _ _).symm.trans hstep2
        have hstep4 : k + (LkOf P.q P.d P.e k - 1) * a + a = k + LkOf P.q P.d P.e k * a := h3
        rw [hstep4]
        exact hstep3
      have h6 : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a ≡ (k + P.e) % P.d [MOD P.S] :=
        (Nat.ModEq.add_right a (Nat.mod_modEq (k + (LkOf P.q P.d P.e k - 1) * a) P.S)).trans h5
      have h7 : ((k + P.e) % P.d) + a + P.d ≡ (k + (LkOf P.q P.d P.e k - 1) * a) % P.S [MOD P.S] := by
        have hS2 : P.S = 2 * a + P.d := hS1
        have hlt2 : (k + P.e) % P.d < P.d := hlt
        have e2 : ((k + P.e) % P.d) + a + P.d + a ≡ (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a [MOD P.S] := by
          have e1 : ((k + P.e) % P.d) + a + P.d + a = (k + P.e) % P.d + P.S := by
            have hlt3 : (k + P.e) % P.d < P.d := hlt2
            have hS3 : P.S = 2 * a + P.d := hS2
            omega
          have e3 : (k + P.e) % P.d + P.S ≡ (k + P.e) % P.d [MOD P.S] := by
            have h10 : ((k + P.e) % P.d + P.S) % P.S = ((k + P.e) % P.d) % P.S := by
              rw [Nat.add_mod_right]
            exact h10
          have e4 : (k + P.e) % P.d ≡ (k + (LkOf P.q P.d P.e k - 1) * a) % P.S + a [MOD P.S] := h6.symm
          rw [e1]
          exact e3.trans e4
        exact Nat.ModEq.add_right_cancel' a e2
      exact h7.symm
    have hltS : (k + (LkOf P.q P.d P.e k - 1) * a) % P.S < P.S := Nat.mod_lt _ P.hSpos
    rw [Nat.ModEq, Nat.mod_eq_of_lt hltS, Nat.mod_eq_of_lt hRlt] at hmodeq
    exact hmodeq
  rw [h1, h2]

/-! ## 接缝边（valRel2） -/

theorem rel_row_succ {r k s : ℕ} :
    valRel2 a b (valOf P r k s) (valOf P r k (s + 1)) := by
  unfold valOf valRel2
  have hrel := omegaOf_succ_rel (S := P.S) (a := a) (b := b) (t := k * P.u + s) P.hSpos P.hS
  unfold valRel2 at hrel
  have e : k * P.u + (s + 1) = (k * P.u + s) + 1 := by ring
  rw [e]
  rcases hrel with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem rel_E1 {r k : ℕ} (hk : k < P.d) (hr2 : 2 ≤ r) (hrq : r ≤ P.q) :
    valRel2 a b (valOf P (r - 1) k (cOf P.d P.e k (r - 1) + 1)) (valOf P r k (cOf P.d P.e k r)) := by
  have hcs : cOf P.d P.e k r = cOf P.d P.e k (r - 1) + 2 := cOf_succ hr2
  have hS1 : P.S = 2 * a + P.d := env_hS2 P
  have hbk : b = a + P.d := env_hb P
  have hslt : cOf P.d P.e k (r - 1) + 1 < LkOf P.q P.d P.e k := by
    have h1 : cOf P.d P.e k (r - 1) ≤ LkOf P.q P.d P.e k - 2 :=
      cOf_le_LkOf_sub_two (q := P.q) (d := P.d) (e := P.e) (k := k) (r := r - 1) (by omega) (by omega)
    have hq1 : 1 ≤ P.q := by omega
    have hLk2 : 2 ≤ LkOf P.q P.d P.e k - 1 := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with h | h <;> omega
    have hgoal : cOf P.d P.e k (r - 1) + 1 ≤ LkOf P.q P.d P.e k - 1 := by omega
    omega
  have hev : Even (cOf P.d P.e k (r - 1) + 1) := by
    by_cases hL : P.d ≤ k + P.e
    · have hcc : cOf P.d P.e k (r - 1) = 2 * (r - 1) + 1 := cOf_L hL
      refine ⟨r, ?_⟩
      have hgoal : cOf P.d P.e k (r - 1) + 1 = r + r := by
        rw [hcc]
        have hr1 : 1 ≤ r := by omega
        omega
      exact hgoal
    · have hcc : cOf P.d P.e k (r - 1) = 2 * (r - 1) - 1 := cOf_S hL
      refine ⟨r - 1, ?_⟩
      have hr2' : 2 ≤ r := hr2
      have hgoal : cOf P.d P.e k (r - 1) + 1 = (r - 1) + (r - 1) := by
        rw [hcc]
        have h1 : 1 ≤ r - 1 := by omega
        omega
      exact hgoal
  obtain ⟨m, hm⟩ := hev
  have hm_eq : cOf P.d P.e k (r - 1) + 1 = 2 * m := by
    have h2 : cOf P.d P.e k (r - 1) + 1 = m + m := hm
    omega
  have hm1 : 1 ≤ m := by
    have h1 : 1 ≤ cOf P.d P.e k (r - 1) + 1 := by omega
    omega
  have h2m : 2 * m < LkOf P.q P.d P.e k := by omega
  obtain ⟨heq1, hge1⟩ := off_even_eq P hk hm1 h2m
  have hval1 : valOf P (r - 1) k (cOf P.d P.e k (r - 1) + 1)
      = (r - 1) * P.S + (k + 2 * a - (m - 1) * P.d) := by
    unfold valOf
    rw [hm_eq]
    exact congrArg _ heq1
  have hs2 : cOf P.d P.e k r = 2 * m + 1 := by
    have h2 : cOf P.d P.e k (r - 1) + 1 = 2 * m := hm_eq
    omega
  have hval2 : valOf P r k (cOf P.d P.e k r)
      = r * P.S + (k + a - m * P.d) := by
    have hmle : 2 * m + 1 < LkOf P.q P.d P.e k := by
      have hc2 : cOf P.d P.e k r ≤ LkOf P.q P.d P.e k - 2 :=
        cOf_le_LkOf_sub_two (q := P.q) (d := P.d) (e := P.e) (k := k) (r := r) hrq (by omega)
      have hLk2 : 2 ≤ LkOf P.q P.d P.e k := by
        rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with h | h <;> omega
      omega
    obtain ⟨heq2, -, -⟩ := off_odd_eq P hk hm1 hmle
    unfold valOf
    have e1 : k * P.u + cOf P.d P.e k r = k * P.u + (2 * m + 1) := by
      have h2 : cOf P.d P.e k r = 2 * m + 1 := hs2
      omega
    rw [e1]
    exact congrArg _ heq2
  have hsub1 : (m - 1) * P.d ≤ k + 2 * a := by
    have hle : m ≤ P.q + 1 := by
      have h2m' : 2 * m ≤ 2 * P.q + 2 := by
        rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with h | h <;> omega
      omega
    have h2 : (m - 1) * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d (by omega)
    have h3 : a = P.q * P.d + P.e := P.ha
    have h4 : k < P.d := hk
    have h5 : 1 ≤ P.e := P.he1
    have hqd : P.d ≤ P.q * P.d ∨ P.q = 0 := by
      by_cases hq0 : P.q = 0
      · exact Or.inr hq0
      · left
        have hq1 : 1 ≤ P.q := by omega
        calc P.d = 1 * P.d := by ring
          _ ≤ P.q * P.d := Nat.mul_le_mul_right P.d hq1
    omega
  have hsub2 : m * P.d ≤ k + a := by
    have hmq : m ≤ P.q := by
      by_cases hL : P.d ≤ k + P.e
      · have hcc : cOf P.d P.e k (r - 1) = 2 * (r - 1) + 1 := cOf_L hL
        have hLk : LkOf P.q P.d P.e k = 2 * P.q + 3 := LkOf_L hL
        omega
      · have hcc : cOf P.d P.e k (r - 1) = 2 * (r - 1) - 1 := cOf_S hL
        have hLk : LkOf P.q P.d P.e k = 2 * P.q + 1 := LkOf_S hL
        omega
    have h2 : m * P.d ≤ P.q * P.d := Nat.mul_le_mul_right P.d hmq
    have h3 : a = P.q * P.d + P.e := P.ha
    have h4 : k < P.d := hk
    have h5 : 1 ≤ P.e := P.he1
    omega
  have hrow : (r - 1) * P.S + P.S = r * P.S := by
    have e : r = (r - 1) + 1 := by omega
    conv_rhs => rw [e]
    ring
  rw [hval1, hval2]
  unfold valRel2
  refine Or.inl ?_
  have hmd : m * P.d = (m - 1) * P.d + P.d := by
    have e : m = (m - 1) + 1 := by omega
    conv_lhs => rw [e]
    ring
  have hsum : ((r - 1) * P.S + (k + 2 * a - (m - 1) * P.d)) + a
      = r * P.S + (k + a - m * P.d) := by
    have hbk2 : b = a + P.d := hbk
    have hS2 : P.S = 2 * a + P.d := hS1
    have hsub1' : (m - 1) * P.d ≤ k + 2 * a := hsub1
    have hsub2' : m * P.d ≤ k + a := hsub2
    have hrow2 : r * P.S = (r - 1) * P.S + P.S := by
      have e : r = (r - 1) + 1 := by omega
      conv_lhs => rw [e]
      ring
    omega
  exact hsum

theorem rel_symm {x y : ℕ} (h : valRel2 a b x y) : valRel2 a b y x := by
  unfold valRel2 at h ⊢
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem rel_E1_rev {r k : ℕ} (hk : k < P.d) (hr2 : 2 ≤ r) (hrq : r ≤ P.q) :
    valRel2 a b (valOf P r k (cOf P.d P.e k r)) (valOf P (r - 1) k (cOf P.d P.e k (r - 1) + 1)) :=
  rel_symm (rel_E1 P hk hr2 hrq)

theorem rel_E2 {r k : ℕ} (hk : k < P.d) :
    valRel2 a b (valOf P r k 1) (valOf P (r + 1) k 0) := by
  rw [valOf_one_val P hk, valOf_zero_val P hk]
  unfold valRel2
  refine Or.inr (Or.inr (Or.inl ?_))
  have e : (r + 1) * P.S = r * P.S + P.S := by ring
  rw [e]
  have hS1 : P.S = a + b := P.hS
  have hS2 : P.S = 2 * a + P.d := env_hS2 P
  have hgoal : r * P.S + (k + a) + b = r * P.S + P.S + k := by omega
  exact hgoal

theorem rel_h {r k : ℕ} (hk : k < P.d) :
    valRel2 a b (valOf P r k 0) (valOf P r k 1) := by
  rw [valOf_zero_val P hk, valOf_one_val P hk]
  unfold valRel2
  exact Or.inl (by ring)

theorem rel_end {r k : ℕ} (hk : k < P.d) (hq1 : 1 ≤ P.q) :
    valRel2 a b (valOf P r k (LkOf P.q P.d P.e k - 1)) (valOf P r ((k + P.e) % P.d) 0) := by
  have hk2 : (k + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
  rw [valOf_zero_val P hk2]
  unfold valOf valRel2
  rw [off_end P hk hq1]
  refine Or.inr (Or.inr (Or.inr ?_))
  have hbk : b = a + P.d := env_hb P
  omega

theorem rel_end_pred {r k : ℕ} (hk : k < P.d) (hq1 : 1 ≤ P.q) :
    valRel2 a b (valOf P r ((k + P.d - P.e) % P.d) (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1))
      (valOf P r k 0) := by
  have hk2 : (k + P.d - P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
  have h1 : ((k + P.d - P.e) % P.d + P.e) % P.d = k := by
    by_cases he : P.e ≤ k
    · have h2 : (k + P.d - P.e) % P.d = k - P.e := by
        have h5 : k + P.d - P.e = (k - P.e) + P.d := by omega
        rw [h5, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - P.e < P.d)]
      rw [h2]
      have h3 : k - P.e + P.e = k := by
        have hle : P.e ≤ k := he
        omega
      rw [h3, Nat.mod_eq_of_lt hk]
    · have h2 : (k + P.d - P.e) % P.d = k + P.d - P.e := by
        have h6 : k + P.d - P.e < P.d := by omega
        exact Nat.mod_eq_of_lt h6
      rw [h2]
      have h3 : k + P.d - P.e + P.e = k + P.d := by
        have hlt : ¬ P.e ≤ k := he
        have hk' : k < P.d := hk
        have he1 : 1 ≤ P.e := P.he1
        have hed : P.e < P.d := P.hed
        omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have h2 := rel_end P hk2 hq1 (r := r)
  rw [h1] at h2
  exact h2

theorem rel_end_next {r k : ℕ} (hk : k < P.d) (hq1 : 1 ≤ P.q) :
    valRel2 a b (valOf P r k 0)
      (valOf P r ((k + P.d - P.e) % P.d) (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)) :=
  rel_symm (rel_end_pred P hk hq1)

theorem rel_MP0 {k : ℕ} (hk : k < P.d) (hq : 1 ≤ P.q) :
    valRel2 a b (valOf P 0 k 2) (valOf P 1 k (cOf P.d P.e k 1)) := by
  have hS1 : P.S = 2 * a + P.d := env_hS2 P
  have hbk : b = a + P.d := env_hb P
  unfold valRel2 valOf
  by_cases hL : P.d ≤ k + P.e
  · rw [cOf_L hL]
    obtain ⟨heq2, hge, hlt2⟩ := off_odd_eq P hk (m := 1) (by norm_num) (by
      rw [LkOf_L hL]; omega)
    obtain ⟨heq1, hge1⟩ := off_even_eq P hk (m := 1) (by norm_num) (by
      rw [LkOf_L hL]; omega)
    have e2 : k * P.u + (2 * (1 : ℕ) + 1) = k * P.u + 3 := by ring
    have e1 : k * P.u + 2 * (1 : ℕ) = k * P.u + 2 := by ring
    rw [e2] at heq2
    rw [e1] at heq1
    rw [heq2, heq1]
    refine Or.inl ?_
    simp only [Nat.reduceMul, Nat.reduceAdd, mul_one, Nat.sub_self, zero_mul, sub_zero]
    have hS2 : P.S = 2 * a + P.d := hS1
    have hbk2 : b = a + P.d := hbk
    omega
  · rw [cOf_S hL]
    obtain ⟨heq1, hge1⟩ := off_even_eq P hk (m := 1) (by norm_num) (by
      rw [LkOf_S hL]; omega)
    have e1 : k * P.u + 2 * (1 : ℕ) = k * P.u + 2 := by ring
    rw [e1] at heq1
    rw [heq1]
    have hcs : (2 * (1 : ℕ) - 1) = 1 := rfl
    rw [hcs, omegaOf_sector_one P hk]
    refine Or.inr (Or.inr (Or.inl ?_))
    simp only [Nat.reduceMul, Nat.reduceAdd, mul_one, Nat.sub_self, zero_mul, sub_zero, zero_add]
    have hki : k < P.d := hk
    have hS2 : P.S = 2 * a + P.d := hS1
    omega

theorem rel_pB {j : ℕ} (hj : j < P.d) (hq1 : 1 ≤ P.q) :
    valRel2 a b (valOf P (P.α - 1) j (LkOf P.q P.d P.e j - 1)) (P.α * P.S + (j + P.e) % P.d) := by
  unfold valOf valRel2
  rw [off_end P hj hq1]
  have hS1 : P.S = a + b := P.hS
  refine Or.inl ?_
  have e1 : P.α - 1 + 1 = P.α := by
    have hα1 : P.α = P.q + 1 := P.hα
    omega
  have e2 : (P.α - 1) * P.S + P.S = P.α * P.S := by
    conv_rhs => rw [← e1]
    ring
  have hS2 : P.S = a + b := hS1
  have hS3 : P.S = 2 * a + P.d := env_hS2 P
  omega

theorem rel_pA {j : ℕ} (hj : j < P.d) :
    valRel2 a b (P.α * P.S + (j + P.e) % P.d) (valOf P (P.α - 1) ((j + P.e) % P.d) 1) := by
  have hk2 : (j + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
  rw [valOf_one_val P hk2]
  unfold valRel2
  have hS1 : P.S = a + b := P.hS
  refine Or.inr (Or.inr (Or.inr ?_))
  have e1 : P.α - 1 + 1 = P.α := by
    have hα1 : P.α = P.q + 1 := P.hα
    omega
  have e2 : (P.α - 1) * P.S + P.S = P.α * P.S := by
    conv_rhs => rw [← e1]
    ring
  have hS2 : P.S = a + b := hS1
  have hS3 : P.S = 2 * a + P.d := env_hS2 P
  omega

/-! ## segDrevT 与块链 -/

/-- `segDrev` 去首：seq.py emit 去重的 Lean 侧对应。 -/
def segDrevT (P : GenParams a b) (r k : ℕ) : List ℕ := (segDrev P r k).tail

theorem segDrevT_chain {r k : ℕ} (hk : k < P.d) :
    (segDrevT P r k).IsChain (valRel2 a b) :=
  (segDrev_chain P hk).tail

theorem segDrevT_length {r k : ℕ} :
    (segDrevT P r k).length = LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r - 1 := by
  unfold segDrevT
  have hlen : (segDrev P r k).length = LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r :=
    segDrev_length P
  rw [List.length_tail, hlen]

theorem segDrevT_getLast {r k : ℕ} (hD : 1 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r) :
    (segDrevT P r k).getLast? = some (valOf P r k (cOf P.d P.e k r + 1)) := by
  unfold segDrevT
  have hne : segDrev P r k ≠ [] := by
    intro hempty
    have hlen : (segDrev P r k).length = 0 := by rw [hempty]; rfl
    rw [segDrev_length P] at hlen
    omega
  have hget : (segDrev P r k).getLast? = some (valOf P r k (cOf P.d P.e k r + 1)) :=
    segDrev_getLast P (by omega)
  have htail : (segDrev P r k).tail.getLast? = (segDrev P r k).getLast? := by
    cases hseg : segDrev P r k with
    | nil => exact absurd hseg hne
    | cons x xs =>
      cases xs with
      | nil =>
        have hlen1 : (segDrev P r k).length = 1 := by rw [hseg]; rfl
        rw [segDrev_length P] at hlen1
        exfalso; omega
      | cons y ys =>
        have h1 : (x :: y :: ys : List ℕ).tail = y :: ys := rfl
        have h2 : (x :: y :: ys : List ℕ).getLast? = (y :: ys).getLast? := List.getLast?_cons_cons
        rw [h1, h2]
  rw [htail, hget]

theorem range_succ_cons (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_cons, List.length_map, List.length_range] at h1 h2
    cases i with
    | zero => simp
    | succ i =>
      simp [List.getElem_cons_succ]

theorem segDrevT_head {r k : ℕ} (hD : 1 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r) :
    (segDrevT P r k).head? = some (valOf P r k (LkOf P.q P.d P.e k - 2)) := by
  unfold segDrevT segDrev posSegB valOf
  have hmap : ((List.range (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r)).map
      (fun i => r * P.S + omegaOf P.S a (k * P.u + LkOf P.q P.d P.e k - 1 + P.S - i))).tail =
      ((List.range (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r - 1)).map
        (fun i => r * P.S + omegaOf P.S a (k * P.u + LkOf P.q P.d P.e k - 1 + P.S - (i + 1)))) := by
    have hrange : List.range (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r) =
        0 :: (List.range (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r - 1)).map (· + 1) := by
      have hpos : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r := by omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r ≠ 0)
      rw [hn]
      exact range_succ_cons n
    rw [hrange, List.map_cons, List.tail_cons, List.map_map]
    apply List.map_congr_left
    intro i _
    rfl
  rw [hmap]
  rw [List.head?_map]
  have hne : ¬ LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r - 1 = 0 := by omega
  simp [List.head?_range, hne]
  have e2 : k * P.u + LkOf P.q P.d P.e k - 1 + P.S - (0 + 1) = k * P.u + (LkOf P.q P.d P.e k - 2) + P.S := by
    have hge : 2 ≤ LkOf P.q P.d P.e k := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with h | h <;> omega
    omega
  rw [e2]
  have eper : omegaOf P.S a (k * P.u + (LkOf P.q P.d P.e k - 2) + P.S) =
      omegaOf P.S a (k * P.u + (LkOf P.q P.d P.e k - 2)) := by
    unfold omegaOf
    rw [Nat.add_mul, Nat.add_mul_mod_self_left]
  rw [eper]

/-- 回程组（去掉 segDrev 首点）：`D_{r-1}(k)↓去首, U_r(k)↓, (r+1,k,0), (r+1,k-e,L-1)`。 -/
def upGroupT (P : GenParams a b) (r k : ℕ) : List ℕ :=
  segDrevT P (r - 1) k ++ segUrev P r k ++
    [valOf P (r + 1) k 0, valOf P (r + 1) ((k + P.d - P.e) % P.d)
      (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)]

theorem downPair_chain {r k : ℕ} (hk : k < P.d) (hr2 : 2 ≤ r) (hrq : r ≤ P.q)
    (hq1 : 1 ≤ P.q) :
    (downPair P r k).IsChain (valRel2 a b) := by
  unfold downPair
  have hDpos : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1) := by
    have h1 : cOf P.d P.e k (r - 1) ≤ LkOf P.q P.d P.e k - 2 :=
      cOf_le_LkOf_sub_two (q := P.q) (d := P.d) (e := P.e) (k := k) (r := r - 1) (by omega) (by omega)
    have hLk2 : 2 ≤ LkOf P.q P.d P.e k := LkOf_ge_two hq1
    omega
  have hstep1 : ((segU P r k) ++ (segD P (r - 1) k)).IsChain (valRel2 a b) := by
    apply chain_append2 (segU_chain P) (segD_chain P)
    intro x hx y hy
    rw [segU_getLast P (by omega : 1 ≤ r)] at hx
    rw [segD_head P hDpos] at hy
    simp only [Option.mem_some_iff] at hx hy
    rw [← hx, ← hy]
    exact rel_E1_rev P hk hr2 hrq
  have hstep2 : ((segU P r k ++ segD P (r - 1) k) ++
      [valOf P (r - 1) ((k + P.e) % P.d) 0]).IsChain (valRel2 a b) := by
    apply chain_append2 hstep1 (List.isChain_singleton _)
    intro x hx y hy
    have hgl : ((segU P r k) ++ (segD P (r - 1) k)).getLast? =
        some (valOf P (r - 1) k (LkOf P.q P.d P.e k - 1)) := by
      rw [List.getLast?_append_of_ne_nil]
      · exact segD_getLast P hDpos
      · intro hempty
        have hlen : (segD P (r - 1) k).length = 0 := by rw [hempty]; rfl
        rw [segD_length P] at hlen
        omega
    rw [hgl] at hx
    simp only [Option.mem_some_iff] at hx
    simp only [List.head?_singleton, Option.mem_some_iff] at hy
    rw [← hx, ← hy]
    exact rel_end P hk hq1
  exact hstep2

theorem downPair_head {r k : ℕ} (hr : 1 ≤ r) :
    (downPair P r k).head? = some (valOf P r k 1) := by
  unfold downPair
  have hne1 : segU P r k ++ segD P (r - 1) k ≠ [] := by
    intro hempty
    rw [List.append_eq_nil_iff] at hempty
    have hlen : (segU P r k).length = 0 := by rw [hempty.1]; rfl
    rw [segU_length P] at hlen
    have hpos : 0 < cOf P.d P.e k r := cOf_pos hr
    omega
  have hne2 : segU P r k ≠ [] := by
    intro hemptyU
    have hlen : (segU P r k).length = 0 := by rw [hemptyU]; rfl
    rw [segU_length P] at hlen
    have hpos : 0 < cOf P.d P.e k r := cOf_pos hr
    omega
  rw [List.head?_append_of_ne_nil _ hne1, List.head?_append_of_ne_nil _ hne2]
  exact segU_head P hr

theorem downPair_getLast {r k : ℕ} :
    (downPair P r k).getLast? = some (valOf P (r - 1) ((k + P.e) % P.d) 0) := by
  unfold downPair
  rw [List.getLast?_append_of_ne_nil]
  · simp
  · simp

theorem upGroupT_chain {r k : ℕ} (hk : k < P.d) (hr2 : 2 ≤ r) (hrq : r ≤ P.q)
    (hq1 : 1 ≤ P.q) :
    (upGroupT P r k).IsChain (valRel2 a b) := by
  unfold upGroupT
  have hDpos : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1) := by
    have h1 : cOf P.d P.e k (r - 1) ≤ LkOf P.q P.d P.e k - 2 :=
      cOf_le_LkOf_sub_two (q := P.q) (d := P.d) (e := P.e) (k := k) (r := r - 1) (by omega) (by omega)
    have hLk2 : 2 ≤ LkOf P.q P.d P.e k := LkOf_ge_two hq1
    omega
  have hDpos2 : 1 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1) := by
    have hr1q : r - 1 ≤ P.q - 1 := by omega
    have hle : cOf P.d P.e k (r - 1) ≤ LkOf P.q P.d P.e k - 3 := by
      by_cases hL : P.d ≤ k + P.e
      · have hcc : cOf P.d P.e k (r - 1) = 2 * (r - 1) + 1 := cOf_L hL
        have hLk : LkOf P.q P.d P.e k = 2 * P.q + 3 := LkOf_L hL
        omega
      · have hcc : cOf P.d P.e k (r - 1) = 2 * (r - 1) - 1 := cOf_S hL
        have hLk : LkOf P.q P.d P.e k = 2 * P.q + 1 := LkOf_S hL
        omega
    have hLk2 : 3 ≤ LkOf P.q P.d P.e k := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with h | h <;> omega
    omega
  have hstepU : (segUrev P r k).IsChain (valRel2 a b) :=
    segUrev_chain P hk (by omega)
  have hstep1 : ((segDrevT P (r - 1) k) ++ (segUrev P r k)).IsChain (valRel2 a b) := by
    apply chain_append2 (segDrevT_chain P hk) hstepU
    intro x hx y hy
    rw [segDrevT_getLast P hDpos2] at hx
    rw [segUrev_head P (by omega : 1 ≤ r)] at hy
    simp only [Option.mem_some_iff] at hx hy
    rw [← hx, ← hy]
    have hcc : cOf P.d P.e k r = cOf P.d P.e k (r - 1) + 2 := cOf_succ hr2
    exact rel_E1 P hk hr2 hrq
  have hstep2 : (((segDrevT P (r - 1) k) ++ (segUrev P r k)) ++
      [valOf P (r + 1) k 0, valOf P (r + 1) ((k + P.d - P.e) % P.d)
        (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)]).IsChain (valRel2 a b) := by
    have htailchain : ([valOf P (r + 1) k 0, valOf P (r + 1) ((k + P.d - P.e) % P.d)
        (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)] : List ℕ).IsChain (valRel2 a b) := by
      rw [List.isChain_pair]
      have hk' : (k + P.d - P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
      have hrel : valRel2 a b (valOf P (r + 1) ((k + P.d - P.e) % P.d)
          (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)) (valOf P (r + 1) k 0) :=
        rel_end_pred P hk hq1
      unfold valRel2 at hrel ⊢
      rcases hrel with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    apply chain_append2 hstep1 htailchain
    intro x hx y hy
    have hgl : (((segDrevT P (r - 1) k)) ++ (segUrev P r k)).getLast? =
        some (valOf P r k 1) := by
      rw [List.getLast?_append_of_ne_nil]
      · exact segUrev_getLast P (by omega : 1 ≤ r)
      · intro hempty
        have hlen : (segUrev P r k).length = 0 := by rw [hempty]; rfl
        rw [segUrev_length P] at hlen
        have hpos : 0 < cOf P.d P.e k r := cOf_pos (by omega : 1 ≤ r)
        omega
    rw [hgl] at hx
    simp only [Option.mem_some_iff] at hx
    have hhead : ([valOf P (r + 1) k 0, valOf P (r + 1) ((k + P.d - P.e) % P.d)
        (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)] : List ℕ).head? =
        some (valOf P (r + 1) k 0) := rfl
    rw [hhead] at hy
    simp only [Option.mem_some_iff] at hy
    rw [← hx, ← hy]
    exact rel_E2 P hk
  exact hstep2

theorem upGroupT_head {r k : ℕ} (hD : 1 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1)) :
    (upGroupT P r k).head? =
      some (valOf P (r - 1) k (LkOf P.q P.d P.e k - 2)) := by
  unfold upGroupT
  have hne : segDrevT P (r - 1) k ≠ [] := by
    intro hempty
    have hlen : (segDrevT P (r - 1) k).length = 0 := by rw [hempty]; rfl
    rw [segDrevT_length P] at hlen
    omega
  have hne' : segDrevT P (r - 1) k ++ segUrev P r k ≠ [] := by
    intro hempty
    apply hne
    rw [List.append_eq_nil_iff] at hempty
    exact hempty.1
  rw [List.head?_append_of_ne_nil _ hne', List.head?_append_of_ne_nil _ hne]
  exact segDrevT_head P hD

theorem upGroupT_getLast {r k : ℕ} :
    (upGroupT P r k).getLast? =
      some (valOf P (r + 1) ((k + P.d - P.e) % P.d)
        (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)) := by
  unfold upGroupT
  rw [List.getLast?_append_of_ne_nil]
  · simp
  · simp

theorem bottomEven_chain {K : ℕ} (hK : K < P.d) (hq1 : 1 ≤ P.q) :
    (bottomEven P K).IsChain (valRel2 a b) := by
  unfold bottomEven
  have hD0pos : 0 < LkOf P.q P.d P.e K - 2 := by
    rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := K) with h | h <;> omega
  have hKs : (K + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
  have hstep1 : ((segD0 P K) ++ [valOf P 0 ((K + P.e) % P.d) 0, valOf P 0 ((K + P.e) % P.d) 1,
      valOf P 1 ((K + P.e) % P.d) 0, valOf P 1 K (LkOf P.q P.d P.e K - 1)]).IsChain
      (valRel2 a b) := by
    apply chain_append2 (segD0_chain P)
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_cons, List.length_singleton, List.length_nil] at hi
      have hi3 : i < 3 := by omega
      interval_cases i
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_singleton]
        exact rel_h P hKs
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_singleton]
        have h1 : valOf P 0 ((K + P.e) % P.d) 1 = valOf P 0 ((K + P.e) % P.d) 1 := rfl
        exact rel_E2 P hKs
      · simp only [List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_cons_zero]
        have hks : (K + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
        have h1 : (((K + P.e) % P.d) + P.d - P.e) % P.d = K := by
          have hhd : 0 < P.d := P.hdpos
          have hKs2 : (K + P.e) % P.d < P.d := hks
          have hmodeq : (((K + P.e) % P.d) + P.d - P.e) ≡ K [MOD P.d] := by
            have hm : (K + P.e) % P.d ≡ K + P.e [MOD P.d] := Nat.mod_modEq _ _
            have he1' : 1 ≤ P.e := P.he1
            have hed' : P.e < P.d := P.hed
            have htmp : ((K + P.e) % P.d) + P.d - P.e = ((K + P.e) % P.d) + (P.d - P.e) := by omega
            have htmp2 : (K + P.e) + P.d - P.e = (K + P.e) + (P.d - P.e) := by omega
            have t1 : ((K + P.e) % P.d) + (P.d - P.e) ≡ (K + P.e) + (P.d - P.e) [MOD P.d] :=
              hm.add_right _
            have t2 : K + P.e + (P.d - P.e) = K + P.d := by omega
            have t3 : K + P.d ≡ K [MOD P.d] := by
              rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt hK]
            rw [t2] at t1
            have hgoal : ((K + P.e) % P.d) + P.d - P.e ≡ K [MOD P.d] := by
              rw [htmp]
              exact t1.trans t3
            exact hgoal
          rw [Nat.ModEq] at hmodeq
          have hlt1 : (((K + P.e) % P.d) + P.d - P.e) % P.d < P.d := Nat.mod_lt _ hhd
          rw [Nat.mod_eq_of_lt hK] at hmodeq
          exact hmodeq
        have hrel := rel_end_next P hks hq1 (r := 1)
        rw [h1] at hrel
        exact hrel
    · intro x hx y hy
      have hgl : (segD0 P K).getLast? = some (valOf P 0 K (LkOf P.q P.d P.e K - 1)) :=
        segD0_getLast P hK hD0pos
      rw [hgl] at hx
      simp only [Option.mem_some_iff] at hx
      have hhead : ([valOf P 0 ((K + P.e) % P.d) 0, valOf P 0 ((K + P.e) % P.d) 1,
          valOf P 1 ((K + P.e) % P.d) 0, valOf P 1 K (LkOf P.q P.d P.e K - 1)] : List ℕ).head? =
          some (valOf P 0 ((K + P.e) % P.d) 0) := rfl
      rw [hhead] at hy
      simp only [Option.mem_some_iff] at hy
      rw [← hx, ← hy]
      exact rel_end P hK hq1
  exact hstep1

theorem bottomEven_head {K : ℕ} (hK : K < P.d) (hpos : 0 < LkOf P.q P.d P.e K - 2) :
    (bottomEven P K).head? = some (valOf P 0 K 2) := by
  unfold bottomEven
  rw [List.head?_append_of_ne_nil]
  · exact segD0_head P hK hpos
  · intro hempty
    have hlen : (segD0 P K).length = 0 := by rw [hempty]; rfl
    rw [segD0_length P] at hlen
    omega

theorem bottomEven_getLast {K : ℕ} :
    (bottomEven P K).getLast? = some (valOf P 1 K (LkOf P.q P.d P.e K - 1)) := by
  unfold bottomEven
  rw [List.getLast?_append_of_ne_nil]
  · simp
  · simp


/-! ## excursionEvenT（第三段） -/

/-- α 偶 excursion（去重版）：下行对 ×m、segU 1 K0、bottomEven K0、回程组（segDrevT）×m。
`m=(α-2)/2`，`K0=(j+m*e)%d`。 -/
def excursionEvenT (P : GenParams a b) (j m : ℕ) : List ℕ :=
  ((List.range m).flatMap
      (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d))) ++
    segU P 1 ((j + m * P.e) % P.d) ++
    bottomEven P ((j + m * P.e) % P.d) ++
    ((List.range m).flatMap
      (fun t => upGroupT P (2 + 2 * t) ((j + (m - t) * P.e) % P.d)))

/-- 平坦表（`range m`）首块非空时的 head?：取首块 head?。 -/
theorem flatMap_head_aux {f : ℕ → List ℕ} (hf0 : f 0 ≠ []) :
    ∀ m, 0 < m → ((List.range m).flatMap f).head? = (f 0).head? := by
  intro m hm
  cases m with
  | zero => omega
  | succ m' =>
    have hrw : List.range (m' + 1) = 0 :: (List.range m').map (· + 1) := range_succ_cons m'
    rw [hrw]
    simp only [List.flatMap_cons, List.map_flatMap]
    rw [List.head?_append_of_ne_nil _ hf0]

/-- 平坦表（`range m`）末块非空时的 getLast?：取末块 getLast?。 -/
theorem flatMap_getLast_aux {f : ℕ → List ℕ} :
    ∀ m, 0 < m → (∀ t, t < m → f t ≠ []) →
      ((List.range m).flatMap f).getLast? = (f (m - 1)).getLast? := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ hf
    by_cases hm0 : m = 0
    · subst hm0
      rw [show List.range 1 = [0] from rfl]
      simp
    · rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_singleton]
      rw [List.getLast?_append_of_ne_nil _ (hf m (by omega))]
      have e1 : m + 1 - 1 = m := by omega
      rw [e1]

/-- 平坦表 chain：逐块 chain + 相邻接缝 valRel2。 -/
theorem flatMap_chain_aux {f : ℕ → List ℕ} :
    ∀ m, (∀ t, t < m → f t ≠ []) → (∀ t, t < m → (f t).IsChain (valRel2 a b)) →
      (∀ t, t + 1 < m → ∀ x ∈ (f t).getLast?, ∀ y ∈ (f (t + 1)).head?, valRel2 a b x y) →
      ((List.range m).flatMap f).IsChain (valRel2 a b) := by
  intro m
  induction m with
  | zero => intro _ _ _; simp
  | succ m ih =>
    intro hne hf hj
    by_cases hm0 : m = 0
    · subst hm0
      show ((List.range 1).flatMap f).IsChain (valRel2 a b)
      rw [List.range_one, List.flatMap_singleton]
      exact hf 0 (by omega)
    · rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_singleton]
      have hprev := ih (fun t ht => hne t (by omega)) (fun t ht => hf t (by omega))
        (fun t ht => hj t (by omega))
      have hlast := hf m (by omega)
      refine chain_append2 hprev hlast ?_
      intro x hx y hy
      have hgl : ((List.range m).flatMap f).getLast? = (f (m - 1)).getLast? :=
        flatMap_getLast_aux m (by omega) (fun t ht => hne t (by omega))
      rw [hgl] at hx
      have hm1 : m - 1 + 1 = m := by omega
      have hj' := hj (m - 1) (by omega)
      rw [hm1] at hj'
      exact hj' x hx y hy


/-! ## downFlat / upFlat 与 excursion 拼装 -/

/-- 下行块 `f(t)=downPair(2m+1-2t, (j+t*e)%d)` 非空（segU 长 ≥1 给首块非空经 head?）。
实际上只须 f t ≠ []，由长度：downPair 长度 ≥1。 -/
theorem downBlock_ne {m j t : ℕ} (ht : t < m) (hq1 : 1 ≤ P.q) :
    downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d) ≠ [] := by
  intro hempty
  have hlen : (downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d)).length = 0 := by
    rw [hempty]; rfl
  rw [downPair_length P] at hlen
  have hpos : 1 ≤ cOf P.d P.e ((j + t * P.e) % P.d) (2 * m + 1 - 2 * t) := by
    apply cOf_pos
    omega
  omega

theorem upBlockT_ne {m j t : ℕ} (ht : t < m) :
    upGroupT P (2 + 2 * t) ((j + (m - t) * P.e) % P.d) ≠ [] := by
  intro hempty
  have hlen : (upGroupT P (2 + 2 * t) ((j + (m - t) * P.e) % P.d)).length = 0 := by
    rw [hempty]; rfl
  unfold upGroupT at hlen
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  omega

/-- 下行平坦链。 -/
theorem downFlat_chain {j m : ℕ} (hj : j < P.d) (hq1 : 1 ≤ P.q) (hmq : 2 * m + 1 ≤ P.q) :
    (((List.range m).flatMap
      (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d)))).IsChain
      (valRel2 a b) := by
  refine flatMap_chain_aux m (fun t ht => downBlock_ne P ht hq1) ?_ ?_
  · intro t ht
    have hk : (j + t * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    have hr2 : 2 ≤ 2 * m + 1 - 2 * t := by omega
    have hrq : 2 * m + 1 - 2 * t ≤ P.q := by omega
    exact downPair_chain P hk hr2 hrq hq1
  · intro t ht x hx y hy
    have hk1 : (j + t * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    have hk2 : (j + (t + 1) * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    rw [downPair_getLast P] at hx
    have hhead : (downPair P (2 * m + 1 - 2 * (t + 1)) ((j + (t + 1) * P.e) % P.d)).head?
        = some (valOf P (2 * m + 1 - 2 * (t + 1)) ((j + (t + 1) * P.e) % P.d) 1) :=
      downPair_head P (by omega)
    rw [hhead] at hy
    simp only [Option.mem_some_iff] at hx hy
    rw [← hx, ← hy]
    have hks : ((j + t * P.e) % P.d + P.e) % P.d = (j + (t + 1) * P.e) % P.d := by
      have e1 : (j + t * P.e) % P.d + P.e ≡ j + (t + 1) * P.e [MOD P.d] := by
        have h1 : (j + t * P.e) % P.d ≡ j + t * P.e [MOD P.d] := Nat.mod_modEq _ _
        have h2 : (j + t * P.e) % P.d + P.e ≡ (j + t * P.e) + P.e [MOD P.d] := h1.add_right _
        have e2 : j + t * P.e + P.e = j + (t + 1) * P.e := by ring
        rw [e2] at h2
        exact h2
      have hlt1 : ((j + t * P.e) % P.d + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
      have hlt2 : (j + (t + 1) * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
      rw [Nat.ModEq] at e1
      exact e1
    rw [hks]
    have hr : 2 * m + 1 - 2 * t - 1 = (2 * m + 1 - 2 * (t + 1)) + 1 := by omega
    rw [show (2 * m + 1 - 2 * t - 1) = (2 * m + 1 - 2 * (t + 1)) + 1 from by omega]
    exact rel_symm (rel_E2 P (r := 2 * m + 1 - 2 * (t + 1)) (k := (j + (t + 1) * P.e) % P.d) hk2)

/-- 回程平坦链。 -/
theorem upFlat_chain {j m : ℕ} (hj : j < P.d) (hq1 : 1 ≤ P.q) (hmq : 2 * m ≤ P.q) :
    (((List.range m).flatMap
      (fun t => upGroupT P (2 + 2 * t) ((j + (m - t) * P.e) % P.d)))).IsChain
      (valRel2 a b) := by
  refine flatMap_chain_aux m (fun t ht => upBlockT_ne P ht) ?_ ?_
  · intro t ht
    have hk : (j + (m - t) * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    exact upGroupT_chain P hk (by omega) (by omega) hq1
  · intro t ht x hx y hy
    have hk1 : (j + (m - t) * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    have hk2 : (j + (m - (t + 1)) * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    rw [upGroupT_getLast P] at hx
    have hDpos2 : 1 < LkOf P.q P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) - 1
        - cOf P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) (2 + 2 * (t + 1) - 1) := by
      have hr1q : 2 + 2 * (t + 1) - 1 ≤ P.q - 1 := by omega
      have hle : cOf P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) (2 + 2 * (t + 1) - 1)
          ≤ LkOf P.q P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) - 3 := by
        by_cases hL : P.d ≤ (j + (m - (t + 1)) * P.e) % P.d + P.e
        · have hcc : cOf P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) (2 + 2 * (t + 1) - 1)
              = 2 * (2 + 2 * (t + 1) - 1) + 1 := cOf_L hL
          have hLk : LkOf P.q P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) = 2 * P.q + 3 := LkOf_L hL
          omega
        · have hcc : cOf P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) (2 + 2 * (t + 1) - 1)
              = 2 * (2 + 2 * (t + 1) - 1) - 1 := cOf_S hL
          have hLk : LkOf P.q P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) = 2 * P.q + 1 := LkOf_S hL
          omega
      have hLk2 : 3 ≤ LkOf P.q P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) := by
        rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e)
          (k := (j + (m - (t + 1)) * P.e) % P.d) with h | h <;> omega
      omega
    have hhead : (upGroupT P (2 + 2 * (t + 1)) ((j + (m - (t + 1)) * P.e) % P.d)).head?
        = some (valOf P (2 + 2 * (t + 1) - 1) ((j + (m - (t + 1)) * P.e) % P.d)
            (LkOf P.q P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) - 2)) :=
      upGroupT_head P hDpos2
    rw [hhead] at hy
    simp only [Option.mem_some_iff] at hx hy
    rw [← hx, ← hy]
    -- 接缝: (3+2t, ks_t, L-1) -> (2+2t, ks_t, L-2), 同行同扇区相邻, rel_row_succ 翻向
    have hks : ((j + (m - t) * P.e) % P.d + P.d - P.e) % P.d = (j + (m - (t + 1)) * P.e) % P.d := by
      have e1 : ((j + (m - t) * P.e) % P.d) + P.d - P.e ≡ j + (m - (t + 1)) * P.e [MOD P.d] := by
        have hm1 : (j + (m - t) * P.e) % P.d ≡ j + (m - t) * P.e [MOD P.d] := Nat.mod_modEq _ _
        have htmp : ((j + (m - t) * P.e) % P.d) + P.d - P.e
            = ((j + (m - t) * P.e) % P.d) + (P.d - P.e) := by
          have he1' : 1 ≤ P.e := P.he1
          have hed' : P.e < P.d := P.hed
          omega
        have htmp2 : (j + (m - t) * P.e) + (P.d - P.e) = j + (m - (t + 1)) * P.e + P.d := by
          have hm2 : m - t = (m - (t + 1)) + 1 := by omega
          have hpe : P.e ≤ P.d := P.hed.le
          have e1 : (j + (m - t) * P.e) + (P.d - P.e) = j + (m - t) * P.e + P.d - P.e := by omega
          rw [e1, hm2]
          have e2 : j + ((m - (t + 1)) + 1) * P.e + P.d - P.e = j + (m - (t + 1)) * P.e + P.d := by
            have hmul : ((m - (t + 1)) + 1) * P.e = (m - (t + 1)) * P.e + P.e := by ring
            rw [hmul]
            omega
          exact e2
        have t1 : ((j + (m - t) * P.e) % P.d) + (P.d - P.e)
            ≡ (j + (m - t) * P.e) + (P.d - P.e) [MOD P.d] := hm1.add_right _
        rw [htmp2] at t1
        have t3 : j + (m - (t + 1)) * P.e + P.d ≡ j + (m - (t + 1)) * P.e [MOD P.d] := by
          rw [Nat.ModEq, Nat.add_mod_right]
        have := t1.trans t3
        rwa [← htmp] at this
      have hlt1 : (((j + (m - t) * P.e) % P.d) + P.d - P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
      have hlt2 : (j + (m - (t + 1)) * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
      rw [Nat.ModEq] at e1
      exact e1
    rw [hks]
    have hr1 : 2 + 2 * (t + 1) - 1 = 2 + 2 * t + 1 := by omega
    rw [hr1]
    have hs : LkOf P.q P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) - 2 + 1
        = LkOf P.q P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) - 1 := by
      have hge : 2 ≤ LkOf P.q P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) := LkOf_ge_two hq1
      omega
    rw [← hs]
    exact rel_symm (rel_row_succ P (r := 2 + 2 * t + 1) (k := (j + (m - (t + 1)) * P.e) % P.d)
      (s := LkOf P.q P.d P.e ((j + (m - (t + 1)) * P.e) % P.d) - 2))


/-! ## excursionEvenT 拼装（第三段续） -/

theorem segU1_ne {K : ℕ} : segU P 1 K ≠ [] := by
  intro hempty
  have hlen : (segU P 1 K).length = 0 := by rw [hempty]; rfl
  rw [segU_length P] at hlen
  have hpos : 0 < cOf P.d P.e K 1 := cOf_pos (by omega)
  omega

theorem bottomEven_ne {K : ℕ} : bottomEven P K ≠ [] := by
  intro hempty
  have hlen : (bottomEven P K).length = 0 := by rw [hempty]; rfl
  rw [bottomEven_length P] at hlen
  omega

theorem downFlat_ne {j m : ℕ} (hm : 0 < m) (hq1 : 1 ≤ P.q) :
    ((List.range m).flatMap
      (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d))) ≠ [] := by
  intro hempty
  have hlen : ((List.range m).flatMap
      (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d))).length = 0 := by
    rw [hempty]; rfl
  have h0 : downPair P (2 * m + 1 - 2 * 0) ((j + 0 * P.e) % P.d) ≠ [] := downBlock_ne P hm hq1
  have hmem : ∀ v ∈ downPair P (2 * m + 1 - 2 * 0) ((j + 0 * P.e) % P.d),
      v ∈ (List.range m).flatMap (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d)) := by
    intro v hv
    rw [List.mem_flatMap]
    exact ⟨0, List.mem_range.mpr hm, hv⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∈ downPair P (2 * m + 1 - 2 * 0) ((j + 0 * P.e) % P.d) := by
    cases hlist : downPair P (2 * m + 1 - 2 * 0) ((j + 0 * P.e) % P.d) with
    | nil => exact absurd hlist h0
    | cons w ws => exact ⟨w, List.mem_cons_self⟩
  rw [hempty] at hmem
  have := hmem v hv
  simp at this

theorem upFlat_ne {j m : ℕ} (hm : 0 < m) :
    ((List.range m).flatMap
      (fun t => upGroupT P (2 + 2 * t) ((j + (m - t) * P.e) % P.d))) ≠ [] := by
  intro hempty
  have h0 : upGroupT P (2 + 2 * 0) ((j + (m - 0) * P.e) % P.d) ≠ [] := upBlockT_ne P hm
  obtain ⟨v, hv⟩ : ∃ v, v ∈ upGroupT P (2 + 2 * 0) ((j + (m - 0) * P.e) % P.d) := by
    cases hlist : upGroupT P (2 + 2 * 0) ((j + (m - 0) * P.e) % P.d) with
    | nil => exact absurd hlist h0
    | cons w ws => exact ⟨w, List.mem_cons_self⟩
  have hmem : v ∈ (List.range m).flatMap (fun t => upGroupT P (2 + 2 * t) ((j + (m - t) * P.e) % P.d)) := by
    rw [List.mem_flatMap]
    exact ⟨0, List.mem_range.mpr hm, hv⟩
  rw [hempty] at hmem
  simp at hmem

/-- m=0 时 excursion = segU ++ bottomEven；m>0 时下行平坦非空。excursion 头。 -/
theorem excursionEvenT_head {j m : ℕ} (hj : j < P.d) (hq1 : 1 ≤ P.q) :
    (excursionEvenT P j m).head? = some (valOf P (2 * m + 1) j 1) := by
  unfold excursionEvenT
  by_cases hm : m = 0
  · subst hm
    simp only [List.range_zero, List.flatMap_nil, List.nil_append, Nat.zero_mul, add_zero,
      List.append_nil]
    have e1 : j % P.d = j := Nat.mod_eq_of_lt hj
    rw [e1, List.head?_append_of_ne_nil _ (segU1_ne P)]
    exact segU_head P (r := 1) (k := j) (by omega)
  · have hmpos : 0 < m := by omega
    have hne : ((List.range m).flatMap
        (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d))) ≠ [] :=
      downFlat_ne P hmpos hq1
    have hne' : ((List.range m).flatMap
        (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d))) ++
        segU P 1 ((j + m * P.e) % P.d) ++ bottomEven P ((j + m * P.e) % P.d) ≠ [] := by
      intro hempty
      apply hne
      rw [List.append_eq_nil_iff] at hempty
      rw [List.append_eq_nil_iff] at hempty
      exact hempty.1.1
    have hne'' : ((List.range m).flatMap
        (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d))) ++
        segU P 1 ((j + m * P.e) % P.d) ≠ [] := by
      intro hempty
      apply hne
      rw [List.append_eq_nil_iff] at hempty
      exact hempty.1
    rw [List.head?_append_of_ne_nil _ hne', List.head?_append_of_ne_nil _ hne'',
      List.head?_append_of_ne_nil _ hne]
    have hf0 : downPair P (2 * m + 1 - 2 * 0) ((j + 0 * P.e) % P.d) ≠ [] :=
      downBlock_ne P hmpos hq1
    rw [flatMap_head_aux hf0 m hmpos]
    have h := downPair_head P (r := 2 * m + 1 - 2 * 0) (k := (j + 0 * P.e) % P.d) (by omega)
    have e1 : (j + 0 * P.e) % P.d = j := by simp [Nat.mod_eq_of_lt hj]
    rw [e1] at h
    have e2 : 2 * m + 1 - 2 * 0 = 2 * m + 1 := by omega
    rw [e2] at h
    have hgoal : (downPair P (2 * m + 1 - 2 * 0) ((j + 0 * P.e) % P.d)).head?
        = some (valOf P (2 * m + 1) j 1) := by
      rw [e1, e2]
      exact h
    exact hgoal

theorem excursionEvenT_getLast {j m : ℕ} (hj : j < P.d) (hq1 : 1 ≤ P.q) :
    (excursionEvenT P j m).getLast? =
      some (valOf P (2 * m + 1) j (LkOf P.q P.d P.e j - 1)) := by
  unfold excursionEvenT
  by_cases hm : m = 0
  · subst hm
    simp only [List.range_zero, List.flatMap_nil, List.nil_append, Nat.zero_mul, add_zero,
      List.append_nil]
    have e1 : j % P.d = j := Nat.mod_eq_of_lt hj
    rw [e1, List.getLast?_append_of_ne_nil _ (bottomEven_ne P)]
    exact bottomEven_getLast P (K := j)
  · have hmpos : 0 < m := by omega
    rw [List.getLast?_append_of_ne_nil _ (upFlat_ne P hmpos)]
    have hf : ∀ t, t < m →
        upGroupT P (2 + 2 * t) ((j + (m - t) * P.e) % P.d) ≠ [] :=
      fun t ht => upBlockT_ne P ht
    rw [flatMap_getLast_aux m hmpos hf]
    have h := upGroupT_getLast P (r := 2 + 2 * (m - 1)) (k := (j + (m - (m - 1)) * P.e) % P.d)
    have hr : 2 + 2 * (m - 1) + 1 = 2 * m + 1 := by omega
    have hkpred : (((j + (m - (m - 1)) * P.e) % P.d) + P.d - P.e) % P.d = j := by
      have e2 : m - (m - 1) = 1 := by omega
      rw [e2]
      have hhd : 0 < P.d := P.hdpos
      have hje : (j + 1 * P.e) % P.d < P.d := Nat.mod_lt _ hhd
      have hmodeq : (((j + 1 * P.e) % P.d) + P.d - P.e) ≡ j [MOD P.d] := by
        have hm : (j + 1 * P.e) % P.d ≡ j + 1 * P.e [MOD P.d] := Nat.mod_modEq _ _
        have he1' : 1 ≤ P.e := P.he1
        have hed' : P.e < P.d := P.hed
        have htmp : ((j + 1 * P.e) % P.d) + P.d - P.e = ((j + 1 * P.e) % P.d) + (P.d - P.e) := by omega
        have htmp2 : (j + 1 * P.e) + P.d - P.e = (j + 1 * P.e) + (P.d - P.e) := by omega
        have t1 : ((j + 1 * P.e) % P.d) + (P.d - P.e) ≡ (j + 1 * P.e) + (P.d - P.e) [MOD P.d] :=
          hm.add_right _
        have t2 : j + 1 * P.e + (P.d - P.e) = j + P.d := by omega
        have t3 : j + P.d ≡ j [MOD P.d] := by
          rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        rw [t2] at t1
        have hgoal : ((j + 1 * P.e) % P.d) + P.d - P.e ≡ j [MOD P.d] := by
          rw [htmp]
          exact t1.trans t3
        exact hgoal
      rw [Nat.ModEq] at hmodeq
      rw [Nat.mod_eq_of_lt hj] at hmodeq
      exact hmodeq
    rw [hkpred, hr] at h
    exact h


/-! ## excursion chain 与长度 -/

theorem excursionEvenT_chain {j m : ℕ} (hj : j < P.d) (hq1 : 1 ≤ P.q)
    (hmq : 2 * m + 1 ≤ P.q) :
    (excursionEvenT P j m).IsChain (valRel2 a b) := by
  unfold excursionEvenT
  have hK : (j + m * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
  have hdown : (((List.range m).flatMap
      (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d)))).IsChain
      (valRel2 a b) := downFlat_chain P hj hq1 hmq
  have hsegU : (segU P 1 ((j + m * P.e) % P.d)).IsChain (valRel2 a b) := segU_chain P
  have hbot : (bottomEven P ((j + m * P.e) % P.d)).IsChain (valRel2 a b) :=
    bottomEven_chain P hK hq1
  have hup : (((List.range m).flatMap
      (fun t => upGroupT P (2 + 2 * t) ((j + (m - t) * P.e) % P.d)))).IsChain
      (valRel2 a b) := upFlat_chain P hj hq1 (by omega)
  -- step1: downFlat ++ segU
  have hstep1 : ((((List.range m).flatMap
        (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d))) ++
      segU P 1 ((j + m * P.e) % P.d))).IsChain (valRel2 a b) := by
    by_cases hm0 : m = 0
    · subst hm0
      simp only [List.range_zero, List.flatMap_nil, List.nil_append]
      exact hsegU
    · have hmpos : 0 < m := by omega
      refine chain_append2 hdown hsegU ?_
      intro x hx y hy
      have hgl : (((List.range m).flatMap
          (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d)))).getLast?
          = (downPair P (2 * m + 1 - 2 * (m - 1)) ((j + (m - 1) * P.e) % P.d)).getLast? :=
        flatMap_getLast_aux m hmpos (fun t ht => downBlock_ne P ht hq1)
      rw [hgl, downPair_getLast P] at hx
      rw [segU_head P (by omega : 1 ≤ 1)] at hy
      simp only [Option.mem_some_iff] at hx hy
      rw [← hx, ← hy]
      -- x = (2, K0, 0) [尾行 2m+1-2(m-1)-1=2, 扇区 ((j+(m-1)e)%d+e)%d=K0], y=(1,K0,1): rel_E2 翻向? rel_E2(r=1): (1,K0,1)->(2,K0,0); rel_symm
      have hks : (((j + (m - 1) * P.e) % P.d) + P.e) % P.d = (j + m * P.e) % P.d := by
        have e1 : ((j + (m - 1) * P.e) % P.d) + P.e ≡ j + m * P.e [MOD P.d] := by
          have h1 : (j + (m - 1) * P.e) % P.d ≡ j + (m - 1) * P.e [MOD P.d] := Nat.mod_modEq _ _
          have h2 : (j + (m - 1) * P.e) % P.d + P.e ≡ (j + (m - 1) * P.e) + P.e [MOD P.d] :=
            h1.add_right _
          have e2 : j + (m - 1) * P.e + P.e = j + m * P.e := by
            have hm1 : m - 1 + 1 = m := by omega
            have hmul : (m - 1) * P.e + P.e = m * P.e := by
              have e3 : m * P.e = (m - 1 + 1) * P.e := by rw [hm1]
              rw [e3]; ring
            omega
          rw [e2] at h2
          exact h2
        rw [Nat.ModEq] at e1
        exact e1
      rw [hks]
      have hr : 2 * m + 1 - 2 * (m - 1) - 1 = 2 := by omega
      rw [hr]
      exact rel_symm (rel_E2 P (r := 1) (k := (j + m * P.e) % P.d) hK)
  -- step2: ++ bottomEven (接缝 rel_MP0)
  have hstep2 : ((((List.range m).flatMap
        (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d))) ++
      segU P 1 ((j + m * P.e) % P.d)) ++
    bottomEven P ((j + m * P.e) % P.d)).IsChain (valRel2 a b) := by
    refine chain_append2 hstep1 hbot ?_
    intro x hx y hy
    have hgl : ((((List.range m).flatMap
        (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d))) ++
      segU P 1 ((j + m * P.e) % P.d))).getLast?
        = (segU P 1 ((j + m * P.e) % P.d)).getLast? := by
      rw [List.getLast?_append_of_ne_nil _ (segU1_ne P)]
    rw [hgl, segU_getLast P (by omega : 1 ≤ 1)] at hx
    have hD0pos : 0 < LkOf P.q P.d P.e ((j + m * P.e) % P.d) - 2 := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := (j + m * P.e) % P.d) with h | h <;> omega
    rw [bottomEven_head P hK hD0pos] at hy
    simp only [Option.mem_some_iff] at hx hy
    rw [← hx, ← hy]
    exact rel_symm (rel_MP0 P hK hq1)
  -- step3: ++ upFlat (接缝: bottom 尾 (1,K0,L-1) -> up 首 (1,K0,L-2): rel_row_succ 翻向; m=0 时 upFlat 空跳过)
  by_cases hm0 : m = 0
  · subst hm0
    simp only [List.range_zero, List.flatMap_nil, List.append_nil] at hstep2 ⊢
    exact hstep2
  · have hmpos : 0 < m := by omega
    refine chain_append2 hstep2 hup ?_
    intro x hx y hy
    have hbotlast : (((((List.range m).flatMap
        (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d))) ++
      segU P 1 ((j + m * P.e) % P.d)) ++
    bottomEven P ((j + m * P.e) % P.d))).getLast?
        = (bottomEven P ((j + m * P.e) % P.d)).getLast? := by
      rw [List.getLast?_append_of_ne_nil _ (bottomEven_ne P)]
    rw [hbotlast, bottomEven_getLast P] at hx
    have hDpos2 : 1 < LkOf P.q P.d P.e ((j + m * P.e) % P.d) - 1
        - cOf P.d P.e ((j + m * P.e) % P.d) (2 + 2 * 0 - 1) := by
      have hle : cOf P.d P.e ((j + m * P.e) % P.d) (2 + 2 * 0 - 1)
          ≤ LkOf P.q P.d P.e ((j + m * P.e) % P.d) - 3 := by
        by_cases hL : P.d ≤ (j + m * P.e) % P.d + P.e
        · have hcc : cOf P.d P.e ((j + m * P.e) % P.d) (2 + 2 * 0 - 1)
              = 2 * (2 + 2 * 0 - 1) + 1 := cOf_L hL
          have hLk : LkOf P.q P.d P.e ((j + m * P.e) % P.d) = 2 * P.q + 3 := LkOf_L hL
          omega
        · have hcc : cOf P.d P.e ((j + m * P.e) % P.d) (2 + 2 * 0 - 1)
              = 2 * (2 + 2 * 0 - 1) - 1 := cOf_S hL
          have hLk : LkOf P.q P.d P.e ((j + m * P.e) % P.d) = 2 * P.q + 1 := LkOf_S hL
          omega
      have hLk2 : 3 ≤ LkOf P.q P.d P.e ((j + m * P.e) % P.d) := by
        rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := (j + m * P.e) % P.d) with h | h <;> omega
      omega
    have hhead : (((List.range m).flatMap
        (fun t => upGroupT P (2 + 2 * t) ((j + (m - t) * P.e) % P.d)))).head?
        = (upGroupT P (2 + 2 * 0) ((j + (m - 0) * P.e) % P.d)).head? :=
      flatMap_head_aux (upBlockT_ne P hmpos) m hmpos
    have e0 : m - 0 = m := by omega
    rw [e0] at hhead
    rw [hhead, upGroupT_head P hDpos2] at hy
    simp only [Option.mem_some_iff] at hx hy
    rw [← hx, ← hy]
    have hs : LkOf P.q P.d P.e ((j + m * P.e) % P.d) - 2 + 1
        = LkOf P.q P.d P.e ((j + m * P.e) % P.d) - 1 := by
      have hge : 2 ≤ LkOf P.q P.d P.e ((j + m * P.e) % P.d) := LkOf_ge_two hq1
      omega
    rw [← hs]
    have hr : 2 + 2 * 0 - 1 = 1 := by omega
    rw [hr]
    exact rel_symm (rel_row_succ P (r := 1) (k := (j + m * P.e) % P.d)
      (s := LkOf P.q P.d P.e ((j + m * P.e) % P.d) - 2))

theorem upGroupT_length {r k : ℕ} :
    (upGroupT P r k).length =
      (LkOf P.q P.d P.e k - 1 - cOf P.d P.e k (r - 1) - 1) + cOf P.d P.e k r + 2 := by
  unfold upGroupT
  simp only [List.length_append, List.length_cons, List.length_nil, segDrevT_length,
    segUrev_length]

theorem flatMap_length_aux {f : ℕ → List ℕ} :
    ∀ m, ((List.range m).flatMap f).length = ((List.range m).map (fun t => (f t).length)).sum := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append]
    simp [ih]

theorem permute_inj (c : ℕ) : Set.InjOn (fun j => (j + c * P.e) % P.d)
    ((Finset.range P.d : Set ℕ)) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  have hmodeq : x + c * P.e ≡ y + c * P.e [MOD P.d] := hxy
  have hcong : x ≡ y [MOD P.d] := Nat.ModEq.add_right_cancel' _ hmodeq
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hcong
  exact hcong

theorem permute_sum_Lk (c : ℕ) :
    ∑ j ∈ Finset.range P.d, LkOf P.q P.d P.e ((j + c * P.e) % P.d) = P.S := by
  have hbij : (Finset.range P.d).image (fun j => (j + c * P.e) % P.d) = Finset.range P.d := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ P.hdpos)
    · rw [Finset.card_range, Finset.card_image_of_injOn (permute_inj P c)]
      simp
  have h1 : ∑ j ∈ Finset.range P.d, LkOf P.q P.d P.e ((j + c * P.e) % P.d)
      = ∑ k ∈ (Finset.range P.d).image (fun j => (j + c * P.e) % P.d), LkOf P.q P.d P.e k := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact permute_inj P c hx hy hxy
  rw [h1, hbij]
  exact P.sum_LkOf_eq

/-- `∑ k, cOf(k,1) = d + 2e`。 -/
theorem sum_cOf_one : ∑ k ∈ Finset.range P.d, cOf P.d P.e k 1 = P.d + 2 * P.e := by
  have he1 : 1 ≤ P.e := P.he1
  have hed : P.e < P.d := P.hed
  have hterm : ∀ k : ℕ, cOf P.d P.e k 1 = 1 + (if P.d - P.e ≤ k then 2 else 0) := by
    intro k
    by_cases hL : P.d - P.e ≤ k
    · have hd : P.d ≤ k + P.e := by omega
      rw [cOf_L hd, if_pos hL]
    · have hd : ¬ P.d ≤ k + P.e := by omega
      rw [cOf_S hd, if_neg hL]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
  have hconst : (∑ _k ∈ Finset.range P.d, (1 : ℕ)) = P.d := by simp
  have hbool : (∑ k ∈ Finset.range P.d, (if P.d - P.e ≤ k then (2 : ℕ) else 0)) = 2 * P.e := by
    have h1 : ∀ k : ℕ, (if P.d - P.e ≤ k then (2 : ℕ) else 0)
        = (if P.d - P.e ≤ k then 1 else 0) * 2 := by
      intro k; by_cases h : P.d - P.e ≤ k <;> simp [h]
    rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.sum_mul]
    have h2 : (∑ k ∈ Finset.range P.d, (if P.d - P.e ≤ k then (1 : ℕ) else 0)) = P.e := by
      rw [Finset.sum_boole]
      have hfilter : (Finset.range P.d).filter (fun k => P.d - P.e ≤ k) = Finset.Ico (P.d - P.e) P.d := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hfilter, Nat.card_Ico]
      have hsub : P.d - (P.d - P.e) = P.e := by omega
      have : (↑(P.d - (P.d - P.e)) : ℕ) = P.e := by exact_mod_cast hsub
      omega
    rw [h2, Nat.mul_comm]
  rw [hconst, hbool]

theorem permute_sum_c1 (hc : ℕ) :
    ∑ j ∈ Finset.range P.d, cOf P.d P.e ((j + hc * P.e) % P.d) 1 = P.d + 2 * P.e := by
  have hbij : (Finset.range P.d).image (fun j => (j + hc * P.e) % P.d) = Finset.range P.d := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ P.hdpos)
    · rw [Finset.card_range, Finset.card_image_of_injOn (permute_inj P hc)]
      simp
  have h1 : ∑ j ∈ Finset.range P.d, cOf P.d P.e ((j + hc * P.e) % P.d) 1
      = ∑ k ∈ (Finset.range P.d).image (fun j => (j + hc * P.e) % P.d), cOf P.d P.e k 1 := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact permute_inj P hc hx hy hxy
  rw [h1, hbij]
  exact sum_cOf_one P

/-- downPair 长度化简：`L_k + 2`（下行需要 `r ≥ 2`）。 -/
theorem downPair_length' {r k : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ P.q) (hk : k < P.d) (hq1 : 1 ≤ P.q) :
    (downPair P r k).length = LkOf P.q P.d P.e k + 2 := by
  rw [downPair_length P]
  have hcs : cOf P.d P.e k r = cOf P.d P.e k (r - 1) + 2 := cOf_succ hr2
  rw [hcs]
  have hle : cOf P.d P.e k (r - 1) + 1 ≤ LkOf P.q P.d P.e k := by
    have h1 : cOf P.d P.e k (r - 1) ≤ LkOf P.q P.d P.e k - 2 :=
      cOf_le_LkOf_sub_two (q := P.q) (d := P.d) (e := P.e) (k := k) (r := r - 1) (by omega) (by omega)
    have hLk2 : 2 ≤ LkOf P.q P.d P.e k := LkOf_ge_two hq1
    omega
  omega

theorem upGroupT_length' {r k : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ P.q) (hk : k < P.d) (hq1 : 1 ≤ P.q) :
    (upGroupT P r k).length = LkOf P.q P.d P.e k + 2 := by
  rw [upGroupT_length P]
  have hcs : cOf P.d P.e k r = cOf P.d P.e k (r - 1) + 2 := cOf_succ hr2
  rw [hcs]
  have hle : cOf P.d P.e k (r - 1) + 2 ≤ LkOf P.q P.d P.e k := by
    have h1 : cOf P.d P.e k (r - 1) ≤ LkOf P.q P.d P.e k - 3 := by
      by_cases hL : P.d ≤ k + P.e
      · have hcc : cOf P.d P.e k (r - 1) = 2 * (r - 1) + 1 := cOf_L hL
        have hLk : LkOf P.q P.d P.e k = 2 * P.q + 3 := LkOf_L hL
        omega
      · have hcc : cOf P.d P.e k (r - 1) = 2 * (r - 1) - 1 := cOf_S hL
        have hLk : LkOf P.q P.d P.e k = 2 * P.q + 1 := LkOf_S hL
        omega
    have hLk2 : 3 ≤ LkOf P.q P.d P.e k := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with h | h <;> omega
    omega
  omega

theorem list_sum_range_finset {f : ℕ → ℕ} :
    ∀ m, ((List.range m).map f).sum = ∑ t ∈ Finset.range m, f t := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih, Finset.sum_range_succ]

theorem excursionEvenT_length {j m : ℕ} (hj : j < P.d) (hq1 : 1 ≤ P.q)
    (hmq : 2 * m + 1 ≤ P.q) :
    (excursionEvenT P j m).length =
      (∑ t ∈ Finset.range m, LkOf P.q P.d P.e ((j + t * P.e) % P.d)) + 2 * m
      + (∑ t ∈ Finset.range m, LkOf P.q P.d P.e ((j + (m - t) * P.e) % P.d)) + 2 * m
      + (cOf P.d P.e ((j + m * P.e) % P.d) 1 + LkOf P.q P.d P.e ((j + m * P.e) % P.d) + 2) := by
  unfold excursionEvenT
  rw [List.length_append, List.length_append, List.length_append]
  have hdownlen : ((List.range m).flatMap
      (fun t => downPair P (2 * m + 1 - 2 * t) ((j + t * P.e) % P.d))).length
      = ((List.range m).map (fun t => LkOf P.q P.d P.e ((j + t * P.e) % P.d) + 2)).sum := by
    rw [flatMap_length_aux]
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have hk : (j + t * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    have hr2 : 2 ≤ 2 * m + 1 - 2 * t := by omega
    have hrq : 2 * m + 1 - 2 * t ≤ P.q := by omega
    exact downPair_length' P hr2 hrq hk hq1
  have huplen : ((List.range m).flatMap
      (fun t => upGroupT P (2 + 2 * t) ((j + (m - t) * P.e) % P.d))).length
      = ((List.range m).map (fun t => LkOf P.q P.d P.e ((j + (m - t) * P.e) % P.d) + 2)).sum := by
    rw [flatMap_length_aux]
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have hk : (j + (m - t) * P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    have hr2 : 2 ≤ 2 + 2 * t := by omega
    have hrq : 2 + 2 * t ≤ P.q := by omega
    exact upGroupT_length' P hr2 hrq hk hq1
  have hsegUlen : (segU P 1 ((j + m * P.e) % P.d)).length
      = cOf P.d P.e ((j + m * P.e) % P.d) 1 := segU_length P
  have hbotlen : (bottomEven P ((j + m * P.e) % P.d)).length
      = (LkOf P.q P.d P.e ((j + m * P.e) % P.d) - 2) + 4 := bottomEven_length P
  rw [hdownlen, huplen, hsegUlen, hbotlen]
  rw [List.sum_map_add, List.sum_map_add]
  have hconst : ((List.range m).map (fun _ => (2 : ℕ))).sum = 2 * m := by simp [Nat.mul_comm]
  rw [hconst]
  have hge : 2 ≤ LkOf P.q P.d P.e ((j + m * P.e) % P.d) := LkOf_ge_two hq1
  have hsum_eq1 : ((List.range m).map (fun t => LkOf P.q P.d P.e ((j + t * P.e) % P.d))).sum
      = ∑ t ∈ Finset.range m, LkOf P.q P.d P.e ((j + t * P.e) % P.d) :=
    list_sum_range_finset m
  have hsum_eq2 : ((List.range m).map (fun t => LkOf P.q P.d P.e ((j + (m - t) * P.e) % P.d))).sum
      = ∑ t ∈ Finset.range m, LkOf P.q P.d P.e ((j + (m - t) * P.e) % P.d) :=
    list_sum_range_finset m
  rw [hsum_eq1, hsum_eq2]
  omega

theorem excursionEvenT_length_sum {m : ℕ} (hq1 : 1 ≤ P.q) (hmq : 2 * m + 1 ≤ P.q)
    (hα : P.α = 2 * m + 2) :
    ((List.range P.d).map (fun j => (excursionEvenT P j m).length)).sum = P.α * P.S := by
  have hSc : P.S = (2 * P.q + 1) * P.d + 2 * P.e := P.hS_closed
  have hα1 : P.α = P.q + 1 := P.hα
  have hqeq : P.q = 2 * m + 1 := by omega
  have hbridge : ((List.range P.d).map (fun j => (excursionEvenT P j m).length)).sum
      = ∑ j ∈ Finset.range P.d, (excursionEvenT P j m).length :=
    list_sum_range_finset P.d
  rw [hbridge]
  rw [Finset.sum_congr rfl (fun j hj => excursionEvenT_length P (Finset.mem_range.mp hj) hq1 hmq)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∀ t, t < m →
      (∑ j ∈ Finset.range P.d, LkOf P.q P.d P.e ((j + t * P.e) % P.d)) = P.S :=
    fun t _ => permute_sum_Lk P t
  have hB : ∀ t, t < m →
      (∑ j ∈ Finset.range P.d, LkOf P.q P.d P.e ((j + (m - t) * P.e) % P.d)) = P.S :=
    fun t _ => permute_sum_Lk P (m - t)
  have hsumA : (∑ j ∈ Finset.range P.d, ∑ t ∈ Finset.range m, LkOf P.q P.d P.e ((j + t * P.e) % P.d))
      = m * P.S := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun t ht => hA t (Finset.mem_range.mp ht))]
    simp
  have hsumB : (∑ j ∈ Finset.range P.d, ∑ t ∈ Finset.range m, LkOf P.q P.d P.e ((j + (m - t) * P.e) % P.d))
      = m * P.S := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun t ht => hB t (Finset.mem_range.mp ht))]
    simp
  have hsumC : (∑ j ∈ Finset.range P.d, cOf P.d P.e ((j + m * P.e) % P.d) 1) = P.d + 2 * P.e :=
    permute_sum_c1 P m
  have hsumD : (∑ j ∈ Finset.range P.d, LkOf P.q P.d P.e ((j + m * P.e) % P.d)) = P.S :=
    permute_sum_Lk P m
  have hsumE : (∑ j ∈ Finset.range P.d, (cOf P.d P.e ((j + m * P.e) % P.d) 1
        + LkOf P.q P.d P.e ((j + m * P.e) % P.d) + 2)) = P.d + 2 * P.e + P.S + 2 * P.d := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumC, hsumD]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  rw [hsumA, hsumB, hsumE]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have eα : P.α * P.S = (2 * m + 2) * P.S := by rw [hα]
  rw [eα, hSc, hqeq]
  ring


/-! ## tourEvenVals（第四段） -/

/-- 整圈点列：按 JFp 块序拼 `excursion ++ [p_{j+e}]`。 -/
def tourBlock (P : GenParams a b) (m s : ℕ) : List ℕ :=
  excursionEvenT P (JFp P.d P.e s) m ++ [P.α * P.S + (JFp P.d P.e s + P.e) % P.d]

def tourEvenVals (P : GenParams a b) (m : ℕ) : List ℕ :=
  (List.range P.d).flatMap (fun s => tourBlock P m s)

/-- tourEvenVals 长度。 -/
theorem tourEvenVals_length {m : ℕ} (hq1 : 1 ≤ P.q) (hmq : 2 * m + 1 ≤ P.q)
    (hα : P.α = 2 * m + 2) :
    (tourEvenVals P m).length = P.α * P.S + P.d := by
  unfold tourEvenVals tourBlock
  rw [flatMap_length_aux]
  have h1 : (((List.range P.d).map
      (fun s => ((excursionEvenT P (JFp P.d P.e s) m) ++
        [P.α * P.S + (JFp P.d P.e s + P.e) % P.d]).length)).sum)
      = ((List.range P.d).map (fun s => (excursionEvenT P (JFp P.d P.e s) m).length)).sum + P.d := by
    have h2 : ∀ s, ((excursionEvenT P (JFp P.d P.e s) m) ++
        [P.α * P.S + (JFp P.d P.e s + P.e) % P.d]).length
        = (excursionEvenT P (JFp P.d P.e s) m).length + 1 := by
      intro s; simp
    rw [List.map_congr_left (fun s _ => h2 s)]
    rw [List.sum_map_add]
    simp
  rw [h1]
  have hbij : ∀ (f : ℕ → ℕ), ((List.range P.d).map (fun s => f (JFp P.d P.e s))).sum
      = ((List.range P.d).map f).sum := by
    intro f
    have hinj : Set.InjOn (JFp P.d P.e) ((Finset.range P.d : Set ℕ)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_range, Set.mem_Iio] at hx hy
      exact JFp_inj P.hdpos P.hcop_ed hx hy hxy
    have himage : (Finset.range P.d).image (JFp P.d P.e) = Finset.range P.d := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨t, -, rfl⟩ := hx
        exact Finset.mem_range.mpr (JFp_lt P.hdpos)
      · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
        simp
    have hsum : ∑ x ∈ Finset.range P.d, f x = ∑ x ∈ (Finset.range P.d).image (JFp P.d P.e), f x := by
      rw [himage]
    rw [list_sum_range_finset P.d (f := fun s => f (JFp P.d P.e s)),
      list_sum_range_finset P.d (f := f)]
    have himg_sum : (∑ t ∈ Finset.range P.d, f (JFp P.d P.e t))
        = ∑ x ∈ (Finset.range P.d).image (JFp P.d P.e), f x := by
      rw [Finset.sum_image]
      exact hinj
    rw [himg_sum, himage]
  rw [hbij (fun j => (excursionEvenT P j m).length)]
  have h2 := excursionEvenT_length_sum P hq1 hmq hα
  omega


/-! ## tour bound / chain / close -/

theorem tourBlock_chain {s m : ℕ} (hs : s < P.d) (hq1 : 1 ≤ P.q) (hmq : 2 * m + 1 ≤ P.q)
    (hα : P.α = 2 * m + 2) :
    (tourBlock P m s).IsChain (valRel2 a b) := by
  unfold tourBlock
  have hj : JFp P.d P.e s < P.d := JFp_lt P.hdpos
  refine chain_append2 (excursionEvenT_chain P hj hq1 hmq) (List.isChain_singleton _) ?_
  intro x hx y hy
  rw [excursionEvenT_getLast P hj hq1] at hx
  simp only [List.head?_singleton, Option.mem_some_iff] at hy
  simp only [Option.mem_some_iff] at hx
  rw [← hx, ← hy]
  have hr : P.α - 1 = 2 * m + 1 := by omega
  have hrel := rel_pB P hj hq1
  rw [hr] at hrel
  exact hrel

theorem tourBlock_ne {s m : ℕ} (hs : s < P.d) (hq1 : 1 ≤ P.q) (hmq : 2 * m + 1 ≤ P.q) :
    tourBlock P m s ≠ [] := by
  intro hempty
  have hlen : (tourBlock P m s).length = 0 := by rw [hempty]; rfl
  unfold tourBlock at hlen
  simp only [List.length_append, List.length_singleton] at hlen
  omega

theorem tourBlock_head {s m : ℕ} (hs : s < P.d) (hq1 : 1 ≤ P.q) (hmq : 2 * m + 1 ≤ P.q) :
    (tourBlock P m s).head? = some (valOf P (2 * m + 1) (JFp P.d P.e s) 1) := by
  unfold tourBlock
  have hj : JFp P.d P.e s < P.d := JFp_lt P.hdpos
  have hne : excursionEvenT P (JFp P.d P.e s) m ≠ [] := by
    intro hempty
    have hlen : (excursionEvenT P (JFp P.d P.e s) m).length = 0 := by rw [hempty]; rfl
    rw [excursionEvenT_length P hj hq1 hmq] at hlen
    have hpos : 0 < LkOf P.q P.d P.e ((JFp P.d P.e s + m * P.e) % P.d) := by
      rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := (JFp P.d P.e s + m * P.e) % P.d) with h | h <;> omega
    omega
  rw [List.head?_append_of_ne_nil _ hne]
  exact excursionEvenT_head P hj hq1

theorem tourBlock_getLast {s m : ℕ} :
    (tourBlock P m s).getLast? = some (P.α * P.S + (JFp P.d P.e s + P.e) % P.d) := by
  unfold tourBlock
  rw [List.getLast?_append_of_ne_nil]
  · simp
  · simp

theorem JFp_succ {s : ℕ} (hs : s + 1 < P.d) :
    JFp P.d P.e (s + 1) = (JFp P.d P.e s + P.e) % P.d := by
  unfold JFp
  have e1 : ((s + 1) * P.e) % P.d = ((s * P.e) % P.d + P.e) % P.d := by
    have h1 : (s + 1) * P.e ≡ (s * P.e) % P.d + P.e [MOD P.d] := by
      have hm : s * P.e ≡ (s * P.e) % P.d [MOD P.d] := (Nat.mod_modEq _ _).symm
      have h2 : s * P.e + P.e ≡ (s * P.e) % P.d + P.e [MOD P.d] := hm.add_right _
      have e2 : (s + 1) * P.e = s * P.e + P.e := by ring
      rw [e2]
      exact h2
    rw [Nat.ModEq] at h1
    exact h1
  exact e1

theorem tourBlock_junction {s m : ℕ} (hs : s + 1 < P.d) (hq1 : 1 ≤ P.q)
    (hmq : 2 * m + 1 ≤ P.q) (hα : P.α = 2 * m + 2) :
    ∀ x ∈ (tourBlock P m s).getLast?, ∀ y ∈ (tourBlock P m (s + 1)).head?,
      valRel2 a b x y := by
  intro x hx y hy
  rw [tourBlock_getLast P] at hx
  rw [tourBlock_head P (by omega : s + 1 < P.d) hq1 hmq] at hy
  simp only [Option.mem_some_iff] at hx hy
  rw [← hx, ← hy]
  have hj : JFp P.d P.e s < P.d := JFp_lt P.hdpos
  have hr : P.α - 1 = 2 * m + 1 := by omega
  have hsucc := JFp_succ P hs
  rw [hsucc]
  have hrel := rel_pA P hj
  rw [hr] at hrel
  exact hrel

theorem tourEvenVals_chain {m : ℕ} (hq1 : 1 ≤ P.q) (hmq : 2 * m + 1 ≤ P.q)
    (hα : P.α = 2 * m + 2) :
    (tourEvenVals P m).IsChain (valRel2 a b) := by
  unfold tourEvenVals
  refine flatMap_chain_aux P.d ?_ ?_ ?_
  · intro t ht
    exact tourBlock_ne P ht hq1 hmq
  · intro t ht
    exact tourBlock_chain P ht hq1 hmq hα
  · intro t ht
    exact tourBlock_junction P ht hq1 hmq hα

theorem tourEvenVals_head {m : ℕ} (hq1 : 1 ≤ P.q) (hmq : 2 * m + 1 ≤ P.q) :
    (tourEvenVals P m).head? = some (valOf P (2 * m + 1) 0 1) := by
  unfold tourEvenVals
  have hdpos : 0 < P.d := P.hdpos
  have hf0 : tourBlock P m 0 ≠ [] := tourBlock_ne P hdpos hq1 hmq
  rw [flatMap_head_aux hf0 P.d hdpos, tourBlock_head P hdpos hq1 hmq]
  simp [JFp]

theorem tourEvenVals_getLast {m : ℕ} (hq1 : 1 ≤ P.q) (hmq : 2 * m + 1 ≤ P.q) :
    (tourEvenVals P m).getLast? = some (P.α * P.S + 0) := by
  unfold tourEvenVals
  have hdpos : 0 < P.d := P.hdpos
  rw [flatMap_getLast_aux P.d hdpos (fun t ht => tourBlock_ne P ht hq1 hmq),
    tourBlock_getLast P]
  have hlast : JFp P.d P.e (P.d - 1) = (P.d - P.e) % P.d := by
    unfold JFp
    have e1 : (P.d - 1) * P.e ≡ P.d - P.e [MOD P.d] := by
      have he1' : 1 ≤ P.e := P.he1
      have hed' : P.e < P.d := P.hed
      have e2 : (P.d - 1) * P.e = P.d * P.e - P.e := by
        have hdp : 1 ≤ P.d := hdpos
        have hmul : (P.d - 1) * P.e + P.e = P.d * P.e := by
          have e3 : ((P.d - 1) + 1) * P.e = P.d * P.e := by
            have e4 : (P.d - 1) + 1 = P.d := by omega
            rw [e4]
          rw [← e3]
          ring
        omega
      rw [e2]
      have h3 : P.d * P.e - P.e ≡ P.d - P.e [MOD P.d] := by
        rw [Nat.ModEq]
        have hmod : (P.d * P.e - P.e) % P.d = (P.d - P.e) % P.d := by
          have e4 : P.d * P.e - P.e = (P.e - 1) * P.d + (P.d - P.e) := by
            have hpe : P.e ≤ P.d := P.hed.le
            have he1'' : 1 ≤ P.e := P.he1
            have hmul2 : P.d * P.e = P.e * P.d := Nat.mul_comm _ _
            have hmul3 : (P.e - 1) * P.d = P.e * P.d - P.d := by
              have e5 : ((P.e - 1) + 1) * P.d = P.e * P.d := by
                have e6 : (P.e - 1) + 1 = P.e := by omega
                rw [e6]
              have e7 : ((P.e - 1) + 1) * P.d = (P.e - 1) * P.d + P.d := by ring
              have hge : P.d ≤ P.e * P.d := by
                calc P.d = 1 * P.d := by ring
                  _ ≤ P.e * P.d := Nat.mul_le_mul_right P.d he1''
              omega
            have hge2 : P.e ≤ P.e * P.d := by
              calc P.e = P.e * 1 := by ring
                _ ≤ P.e * P.d := Nat.mul_le_mul_left P.e (by omega)
            have hge3 : P.d ≤ P.e * P.d := by
              calc P.d = 1 * P.d := by ring
                _ ≤ P.e * P.d := Nat.mul_le_mul_right P.d he1''
            rw [hmul2, hmul3]
            have h1 : P.e * P.d - P.e - (P.e * P.d - P.d) = P.d - P.e := by omega
            omega
          rw [e4]; simp [Nat.add_mod, Nat.mul_mod_right]
        exact hmod
      exact h3
    rw [Nat.ModEq] at e1
    exact e1
  rw [hlast]
  have h0 : ((P.d - P.e) % P.d + P.e) % P.d = 0 := by
    have hpe : P.e ≤ P.d := P.hed.le
    have hd1 : P.d - P.e + P.e = P.d := by omega
    have hmodeq : ((P.d - P.e) % P.d + P.e) ≡ 0 [MOD P.d] := by
      have hm : (P.d - P.e) % P.d ≡ P.d - P.e [MOD P.d] := Nat.mod_modEq _ _
      have h2 : (P.d - P.e) % P.d + P.e ≡ (P.d - P.e) + P.e [MOD P.d] := hm.add_right _
      rw [hd1] at h2
      have h3 : P.d ≡ 0 [MOD P.d] := by rw [Nat.ModEq, Nat.mod_self, Nat.zero_mod]
      exact h2.trans h3
    rw [Nat.ModEq, Nat.zero_mod] at hmodeq
    exact hmodeq
  rw [h0]

theorem tourEvenVals_close {m : ℕ} (hq1 : 1 ≤ P.q) (hmq : 2 * m + 1 ≤ P.q)
    (hα : P.α = 2 * m + 2) :
    valRel2 a b (P.α * P.S + 0) (valOf P (2 * m + 1) 0 1) := by
  have hα1 : P.α = P.q + 1 := P.hα
  have he1'' : 1 ≤ P.e := P.he1
  have hdpos' : 0 < P.d := P.hdpos
  have hj : P.d - P.e < P.d := by omega
  have hr : P.α - 1 = 2 * m + 1 := by omega
  have h0 : ((P.d - P.e) + P.e) % P.d = 0 := by
    have hpe : P.e ≤ P.d := P.hed.le
    have hd1 : P.d - P.e + P.e = P.d := by omega
    rw [hd1, Nat.mod_self]
  have hrel := rel_pA P (j := P.d - P.e) hj
  rw [hr, h0] at hrel
  have e1 : valOf P (2 * m + 1) 0 1 = valOf P (2 * m + 1) 0 1 := rfl
  exact hrel


/-! ## bound 与 cover -/

theorem mem_segU' {r k : ℕ} {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ cOf P.d P.e k r) :
    valOf P r k s ∈ segU P r k := by
  rw [mem_segU P]
  exact ⟨s - 1, by omega, by rw [show 1 + (s - 1) = s from by omega]⟩

theorem mem_segD' {r k : ℕ} {s : ℕ} (hs1 : cOf P.d P.e k r + 1 ≤ s)
    (hs2 : s ≤ LkOf P.q P.d P.e k - 1) :
    valOf P r k s ∈ segD P r k := by
  rw [mem_segD P]
  exact ⟨s - (cOf P.d P.e k r + 1), by omega, by
    rw [show cOf P.d P.e k r + 1 + (s - (cOf P.d P.e k r + 1)) = s from by omega]⟩

theorem mem_segUrev' {r k : ℕ} {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ cOf P.d P.e k r) :
    valOf P r k s ∈ segUrev P r k := by
  unfold segUrev valOf
  rw [posSegB_mem]
  exact ⟨cOf P.d P.e k r - s, by omega, by
    have hper : omegaOf P.S a (k * P.u + cOf P.d P.e k r + P.S - (cOf P.d P.e k r - s))
        = omegaOf P.S a (k * P.u + s) := by
      have e1 : k * P.u + cOf P.d P.e k r + P.S - (cOf P.d P.e k r - s) = (k * P.u + s) + P.S := by omega
      rw [e1]
      unfold omegaOf
      rw [Nat.add_mul, Nat.add_mul_mod_self_left]
    rw [hper]⟩

theorem mem_segDrev' {r k : ℕ} {s : ℕ} (hs1 : cOf P.d P.e k r + 1 ≤ s)
    (hs2 : s ≤ LkOf P.q P.d P.e k - 1) :
    valOf P r k s ∈ segDrev P r k := by
  unfold segDrev valOf
  rw [posSegB_mem]
  exact ⟨(LkOf P.q P.d P.e k - 1) - s, by omega, by
    have hper : omegaOf P.S a (k * P.u + LkOf P.q P.d P.e k - 1 + P.S - ((LkOf P.q P.d P.e k - 1) - s))
        = omegaOf P.S a (k * P.u + s) := by
      have e1 : k * P.u + LkOf P.q P.d P.e k - 1 + P.S - ((LkOf P.q P.d P.e k - 1) - s)
          = (k * P.u + s) + P.S := by omega
      rw [e1]
      unfold omegaOf
      rw [Nat.add_mul, Nat.add_mul_mod_self_left]
    rw [hper]⟩

theorem mem_segD0' {k : ℕ} {s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ LkOf P.q P.d P.e k - 1) :
    valOf P 0 k s ∈ segD0 P k := by
  unfold segD0 valOf
  rw [posSeg_mem]
  exact ⟨s - 2, by omega, by rw [show k * P.u + 2 + (s - 2) = k * P.u + s from by omega]⟩

theorem mem_segDrevT' {r k : ℕ} {s : ℕ} (hda : P.d < a) (hk : k < P.d)
    (hs : s < LkOf P.q P.d P.e k) (hs1 : cOf P.d P.e k r + 1 ≤ s)
    (hs2 : s ≤ LkOf P.q P.d P.e k - 2) :
    valOf P r k s ∈ segDrevT P r k := by
  unfold segDrevT
  have hmem := mem_segDrev' P hs1 (by omega)
  have hne : segDrev P r k ≠ [] := by
    intro hempty
    rw [hempty] at hmem
    simp at hmem
  have htail : ∀ v ∈ segDrev P r k, v = valOf P r k (LkOf P.q P.d P.e k - 1) ∨ v ∈ (segDrev P r k).tail := by
    intro v hv
    cases hlist : segDrev P r k with
    | nil => exact absurd hlist hne
    | cons w ws =>
      rw [hlist] at hv
      rw [List.mem_cons] at hv
      rcases hv with rfl | hv
      · left
        have hpos : 0 < LkOf P.q P.d P.e k - 1 - cOf P.d P.e k r := by omega
        have hhead := segDrev_head P hpos
        rw [hlist] at hhead
        simp only [List.head?_cons] at hhead
        exact Option.some.inj hhead
      · right
        exact hv
  rcases htail (valOf P r k s) hmem with h | h
  · have hs_eq : s = LkOf P.q P.d P.e k - 1 := by
      have hinj := (valOf_inj P hda hk hk hs (by
        have hge : 2 ≤ LkOf P.q P.d P.e k := by
          rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with hh | hh <;> omega
        omega) h).2.2
      exact hinj
    omega
  · exact h


/-! ## bound -/

theorem segU_mem_bound {r k : ℕ} (hr : r < P.α) {v : ℕ} (hv : v ∈ segU P r k) :
    v < P.α * P.S := by
  rw [mem_segU P] at hv
  obtain ⟨i, -, rfl⟩ := hv
  exact valOf_lt P hr

theorem segD_mem_bound {r k : ℕ} (hr : r < P.α) {v : ℕ} (hv : v ∈ segD P r k) :
    v < P.α * P.S := by
  rw [mem_segD P] at hv
  obtain ⟨i, -, rfl⟩ := hv
  exact valOf_lt P hr

theorem segUrev_mem_bound {r k : ℕ} (hr : r < P.α) {v : ℕ} (hv : v ∈ segUrev P r k) :
    v < P.α * P.S := by
  unfold segUrev at hv
  rw [posSegB_mem] at hv
  obtain ⟨i, -, rfl⟩ := hv
  have h1 : omegaOf P.S a (k * P.u + cOf P.d P.e k r + P.S - i) < P.S := omegaOf_lt P.hSpos
  have h2 : (r + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by omega)
  have hexp : (r + 1) * P.S = r * P.S + P.S := by ring
  omega

theorem segDrev_mem_bound {r k : ℕ} (hr : r < P.α) {v : ℕ} (hv : v ∈ segDrev P r k) :
    v < P.α * P.S := by
  unfold segDrev at hv
  rw [posSegB_mem] at hv
  obtain ⟨i, -, rfl⟩ := hv
  have h1 : omegaOf P.S a (k * P.u + LkOf P.q P.d P.e k - 1 + P.S - i) < P.S := omegaOf_lt P.hSpos
  have h2 : (r + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by omega)
  have hexp : (r + 1) * P.S = r * P.S + P.S := by ring
  omega

theorem segD0_mem_bound {k : ℕ} {v : ℕ} (hv : v ∈ segD0 P k) :
    v < P.α * P.S := by
  have hα1 : P.α = P.q + 1 := P.hα
  unfold segD0 at hv
  rw [posSeg_mem] at hv
  obtain ⟨i, -, rfl⟩ := hv
  have h1 : omegaOf P.S a (k * P.u + 2 + i) < P.S := omegaOf_lt P.hSpos
  have hS1 : P.S ≤ P.α * P.S := by
    calc P.S = 1 * P.S := by ring
      _ ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by omega)
  omega

theorem excursionEvenT_mem_bound {j m : ℕ} (hα : P.α = 2 * m + 2) {v : ℕ}
    (hv : v ∈ excursionEvenT P j m) : v < P.α * P.S := by
  unfold excursionEvenT at hv
  rw [List.mem_append, List.mem_append, List.mem_append] at hv
  rcases hv with ((hv | hv) | hv) | hv
  · rw [List.mem_flatMap] at hv
    obtain ⟨t, ht, hv⟩ := hv
    rw [List.mem_range] at ht
    unfold downPair at hv
    rw [List.mem_append, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact segU_mem_bound P (by omega) hv
    · exact segD_mem_bound P (by omega) hv
    · simp only [List.mem_singleton] at hv
      rw [hv]
      exact valOf_lt P (by omega)
  · exact segU_mem_bound P (by omega) hv
  · unfold bottomEven at hv
    rw [List.mem_append] at hv
    rcases hv with hv | hv
    · exact segD0_mem_bound P hv
    · rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hv
      rcases hv with h | h | h | h
      · rw [h]; exact valOf_lt P (by omega)
      · rw [h]; exact valOf_lt P (by omega)
      · rw [h]; exact valOf_lt P (by omega)
      · rw [h]; exact valOf_lt P (by omega)
  · rw [List.mem_flatMap] at hv
    obtain ⟨t, ht, hv⟩ := hv
    rw [List.mem_range] at ht
    unfold upGroupT at hv
    rw [List.mem_append, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · have hv2 : v ∈ segDrev P (2 + 2 * t - 1) ((j + (m - t) * P.e) % P.d) :=
        List.mem_of_mem_tail hv
      exact segDrev_mem_bound P (by omega) hv2
    · exact segUrev_mem_bound P (by omega) hv
    · rw [List.mem_cons, List.mem_singleton] at hv
      rcases hv with h | h
      · rw [h]; exact valOf_lt P (by omega)
      · rw [h]; exact valOf_lt P (by omega)

theorem tourEvenVals_bound {m : ℕ} (hα : P.α = 2 * m + 2) :
    ∀ v ∈ tourEvenVals P m, v < P.α * P.S + P.d := by
  intro v hv
  unfold tourEvenVals tourBlock at hv
  rw [List.mem_flatMap] at hv
  obtain ⟨s, -, hv⟩ := hv
  rw [List.mem_append] at hv
  rcases hv with hv | hv
  · have := excursionEvenT_mem_bound P hα hv
    omega
  · simp only [List.mem_singleton] at hv
    rw [hv]
    have hmod : (JFp P.d P.e s + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    omega


/-! ## cover -/

/-- 解 `(j + c*e) % d = kk`：取 `j0 = (kk + (d - c%d)*e) % d`。 -/
theorem solve_sector {c kk : ℕ} (hkk : kk < P.d) :
    ∃ j0, j0 < P.d ∧ (j0 + c * P.e) % P.d = kk := by
  have hdpos : 0 < P.d := P.hdpos
  have hmodeq : (kk + (P.d - c % P.d) * P.e) + c * P.e ≡ kk [MOD P.d] := by
    have hcle : c % P.d ≤ P.d := (Nat.mod_lt _ hdpos).le
    have hmul : (P.d - c % P.d) * P.e = P.d * P.e - (c % P.d) * P.e := by
      have h1 : (c % P.d) * P.e + (P.d - c % P.d) * P.e = P.d * P.e := by
        rw [← Nat.add_mul]
        have e3 : (c % P.d) + (P.d - c % P.d) = P.d := by omega
        rw [e3]
      have hge : (c % P.d) * P.e ≤ P.d * P.e := by
        have h2 : c % P.d ≤ P.d := hcle
        exact Nat.mul_le_mul_right P.e h2
      omega
    have e2 : kk + (P.d - c % P.d) * P.e + c * P.e = kk + P.d * P.e + (c * P.e - (c % P.d) * P.e) := by
      rw [hmul]
      have hge : (c % P.d) * P.e ≤ P.d * P.e := by
        exact Nat.mul_le_mul_right P.e hcle
      have hge2 : (c % P.d) * P.e ≤ c * P.e := Nat.mul_le_mul_right P.e (Nat.mod_le _ _)
      omega
    rw [e2]
    have hdvd : P.d ∣ (c - c % P.d) * P.e := by
      have hdvd3 : P.d ∣ c - c % P.d := by
        have hdiv : P.d * (c / P.d) + c % P.d = c := Nat.div_add_mod c P.d
        exact ⟨c / P.d, by omega⟩
      exact Dvd.dvd.mul_right hdvd3 _
    have hceq : c * P.e - (c % P.d) * P.e = (c - c % P.d) * P.e := by rw [Nat.sub_mul]
    rw [hceq]
    obtain ⟨w, hw⟩ := hdvd
    have h5 : (kk + P.d * P.e) + w * P.d ≡ kk [MOD P.d] := by
      rw [Nat.ModEq]
      simp [Nat.add_mod, Nat.mul_mod_right]
    have h7 : kk + P.d * P.e ≡ kk [MOD P.d] := by
      rw [Nat.ModEq, Nat.add_mod]
      have hmod1 : (P.d * P.e) % P.d = 0 := by rw [Nat.mul_mod_right]
      simp [hmod1, Nat.mod_eq_of_lt hkk]
    rw [hw]
    have h6 : kk + P.d * P.e + P.d * w = kk + P.d * P.e + w * P.d := by ring
    rw [h6]
    exact h5
  refine ⟨(kk + (P.d - c % P.d) * P.e) % P.d, Nat.mod_lt _ hdpos, ?_⟩
  have hm : ((kk + (P.d - c % P.d) * P.e) % P.d + c * P.e) ≡ kk [MOD P.d] := by
    have h1 : (kk + (P.d - c % P.d) * P.e) % P.d ≡ kk + (P.d - c % P.d) * P.e [MOD P.d] :=
      Nat.mod_modEq _ _
    have h2 := h1.add_right (c * P.e)
    exact h2.trans hmodeq
  rw [Nat.ModEq, Nat.mod_eq_of_lt hkk] at hm
  exact hm

theorem mem_of_excursion {m j0 : ℕ} {v : ℕ} (hj0 : j0 < P.d)
    (hv : v ∈ excursionEvenT P j0 m) :
    v ∈ tourEvenVals P m := by
  obtain ⟨s0, hs0lt, hs0⟩ := JFp_surj P.hdpos P.hcop_ed hj0
  unfold tourEvenVals
  rw [List.mem_flatMap]
  refine ⟨s0, List.mem_range.mpr hs0lt, ?_⟩
  unfold tourBlock
  rw [hs0]
  exact List.mem_append_left _ hv

theorem pred_sector {k : ℕ} (hk : k < P.d) :
    ((k + P.d - P.e) % P.d + P.e) % P.d = k := by
  by_cases he : P.e ≤ k
  · have h2 : (k + P.d - P.e) % P.d = k - P.e := by
      have h5 : k + P.d - P.e = (k - P.e) + P.d := by omega
      rw [h5, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - P.e < P.d)]
    rw [h2]
    have h3 : k - P.e + P.e = k := by omega
    rw [h3, Nat.mod_eq_of_lt hk]
  · have h2 : (k + P.d - P.e) % P.d = k + P.d - P.e := by
      have h6 : k + P.d - P.e < P.d := by omega
      exact Nat.mod_eq_of_lt h6
    rw [h2]
    have h3 : k + P.d - P.e + P.e = k + P.d := by have hh := P.hed; omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

theorem mem_tourBlock {m : ℕ} (hq1 : 1 ≤ P.q) (hmq : 2 * m + 1 ≤ P.q)
    (hα : P.α = 2 * m + 2) (hda : P.d < a)
    {v : ℕ} (hv : v < P.α * P.S + P.d) :
    v ∈ tourEvenVals P m := by
  have hqeq : P.q = 2 * m + 1 := by have hh := P.hα; omega
  by_cases hvp : P.α * P.S ≤ v
  · -- p 点：取 j0=(w+d-e)%d 使 (j0+e)%d=w，JFp_surj 取块序
    have hvlt : v - P.α * P.S < P.d := by omega
    have hw : v - P.α * P.S < P.d := hvlt
    have hj0lt : (v - P.α * P.S + P.d - P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
    obtain ⟨s0, hs0lt, hs0eq⟩ := JFp_surj P.hdpos P.hcop_ed hj0lt
    unfold tourEvenVals
    rw [List.mem_flatMap]
    refine ⟨s0, List.mem_range.mpr hs0lt, ?_⟩
    unfold tourBlock
    apply List.mem_append_right
    simp only [List.mem_singleton]
    rw [hs0eq]
    have hsucc : (((v - P.α * P.S + P.d - P.e) % P.d) + P.e) % P.d = v - P.α * P.S := by
      have hmodeq : (((v - P.α * P.S + P.d - P.e) % P.d) + P.e) ≡ v - P.α * P.S [MOD P.d] := by
        have hdpos : 0 < P.d := P.hdpos
        have he1' : 1 ≤ P.e := P.he1
        have hed' : P.e < P.d := P.hed
        have hm : (v - P.α * P.S + P.d - P.e) % P.d ≡ v - P.α * P.S + P.d - P.e [MOD P.d] :=
          Nat.mod_modEq _ _
        have htmp : (v - P.α * P.S + P.d - P.e) % P.d + P.e
            = (v - P.α * P.S + P.d - P.e) % P.d + P.e := rfl
        have h2 : (v - P.α * P.S + P.d - P.e) % P.d + P.e
            ≡ (v - P.α * P.S + P.d - P.e) + P.e [MOD P.d] := hm.add_right _
        have e2 : (v - P.α * P.S + P.d - P.e) + P.e = (v - P.α * P.S) + P.d := by omega
        rw [e2] at h2
        have h3 : (v - P.α * P.S) + P.d ≡ v - P.α * P.S [MOD P.d] := by
          rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt hvlt]
        exact h2.trans h3
      rw [Nat.ModEq] at hmodeq
      rw [Nat.mod_eq_of_lt hvlt] at hmodeq
      exact hmodeq
    rw [hsucc]
    omega
  · obtain ⟨r, k, s, hr, hk, hs, rfl⟩ := valOf_surj P hda (v := v) (by omega)
    have hαeq : P.α = 2 * m + 2 := hα
    by_cases hr0 : r = 0
    · subst hr0
      by_cases hs01 : s ≤ 1
      · -- s=0,1: bottom 四点前两点, (K0+e)%d=k
        obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m + 1) (kk := k) hk
        refine mem_of_excursion P hj0 ?_
        unfold excursionEvenT
        apply List.mem_append_left
        apply List.mem_append_right
        unfold bottomEven
        apply List.mem_append_right
        have hK0e : ((j0 + m * P.e) % P.d + P.e) % P.d = k := by
          have h1 : (j0 + m * P.e) % P.d + P.e ≡ j0 + (m + 1) * P.e [MOD P.d] := by
            have hm : (j0 + m * P.e) % P.d ≡ j0 + m * P.e [MOD P.d] := Nat.mod_modEq _ _
            have h2 := hm.add_right P.e
            have e1 : j0 + m * P.e + P.e = j0 + (m + 1) * P.e := by ring
            rw [e1] at h2
            exact h2
          have h2 : j0 + (m + 1) * P.e ≡ k [MOD P.d] := by
            have h3 : (j0 + (m + 1) * P.e) % P.d ≡ k [MOD P.d] := by rw [hj0eq]
            have h4 : (j0 + (m + 1) * P.e) ≡ (j0 + (m + 1) * P.e) % P.d [MOD P.d] :=
              (Nat.mod_modEq _ _).symm
            exact h4.trans h3
          have hmodeq := h1.trans h2
          rw [Nat.ModEq] at hmodeq
          rw [Nat.mod_eq_of_lt hk] at hmodeq
          exact hmodeq
        rw [hK0e]
        by_cases hs0 : s = 0
        · subst hs0
          exact List.mem_cons_self
        · have hs1 : s = 1 := by omega
          subst hs1
          exact List.mem_cons_of_mem _ List.mem_cons_self
      · -- r=0, s>=2: segD0 (K0=k)
        obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m) (kk := k) hk
        refine mem_of_excursion P hj0 ?_
        unfold excursionEvenT
        apply List.mem_append_left
        apply List.mem_append_right
        unfold bottomEven
        apply List.mem_append_left
        rw [hj0eq]
        exact mem_segD0' P (by omega) (by omega)
    · -- r>=1
      by_cases hr1 : r = 1
      · subst hr1
        by_cases hs0 : s = 0
        · subst hs0
          obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m + 1) (kk := k) hk
          refine mem_of_excursion P hj0 ?_
          unfold excursionEvenT
          apply List.mem_append_left
          apply List.mem_append_right
          unfold bottomEven
          apply List.mem_append_right
          have hK0e : ((j0 + m * P.e) % P.d + P.e) % P.d = k := by
            have h1 : (j0 + m * P.e) % P.d + P.e ≡ j0 + (m + 1) * P.e [MOD P.d] := by
              have hm : (j0 + m * P.e) % P.d ≡ j0 + m * P.e [MOD P.d] := Nat.mod_modEq _ _
              have h2 := hm.add_right P.e
              have e1 : j0 + m * P.e + P.e = j0 + (m + 1) * P.e := by ring
              rw [e1] at h2
              exact h2
            have h2 : j0 + (m + 1) * P.e ≡ k [MOD P.d] := by
              have h3 : (j0 + (m + 1) * P.e) % P.d ≡ k [MOD P.d] := by rw [hj0eq]
              have h4 : (j0 + (m + 1) * P.e) ≡ (j0 + (m + 1) * P.e) % P.d [MOD P.d] :=
                (Nat.mod_modEq _ _).symm
              exact h4.trans h3
            have hmodeq := h1.trans h2
            rw [Nat.ModEq] at hmodeq
            rw [Nat.mod_eq_of_lt hk] at hmodeq
            exact hmodeq
          rw [hK0e]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · by_cases hsc : s ≤ cOf P.d P.e k 1
          · obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m) (kk := k) hk
            refine mem_of_excursion P hj0 ?_
            unfold excursionEvenT
            apply List.mem_append_left
            apply List.mem_append_left
            apply List.mem_append_right
            rw [hj0eq]
            exact mem_segU' P (by omega) hsc
          · by_cases hsL : s = LkOf P.q P.d P.e k - 1
            · obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m) (kk := k) hk
              refine mem_of_excursion P hj0 ?_
              unfold excursionEvenT
              apply List.mem_append_left
              apply List.mem_append_right
              unfold bottomEven
              apply List.mem_append_right
              rw [hj0eq, hsL]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_self)))
            · -- c < s < L-1: up t=0 segDrevT(1,k)
              obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m) (kk := k) hk
              refine mem_of_excursion P hj0 ?_
              unfold excursionEvenT
              apply List.mem_append_right
              rw [List.mem_flatMap]
              have hm1 : 0 < m := by
                by_contra hm0
                have hm0' : m = 0 := by omega
                subst hm0'
                have hq1' : P.q = 1 := by have hh := P.hα; omega
                have hctop : cOf P.d P.e k 1 = LkOf P.q P.d P.e k - 2 := by
                  rw [← hq1']; exact cOf_top (q := P.q) hq1
                omega
              refine ⟨0, List.mem_range.mpr hm1, ?_⟩
              unfold upGroupT
              have e1 : (2 + 2 * 0 - 1) = 1 := rfl
              rw [Nat.sub_zero] at *
              rw [e1, hj0eq]
              exact List.mem_append_left _ (List.mem_append_left _ (mem_segDrevT' P hda hk hs (by omega) (by omega)))
      · -- r ≥ 2
        by_cases hrodd : r % 2 = 1
        · -- r odd ≥ 3: r = 2t'+1, t' ≥ 1
          have hr3 : 3 ≤ r := by omega
          have hrq : r ≤ P.q := by
            have hrα : r < P.α := hr
            omega
          obtain ⟨t', ht'⟩ : ∃ t', r = 2 * t' + 1 := ⟨r / 2, by omega⟩
          have ht'1 : 1 ≤ t' := by omega
          have ht'm : t' ≤ m := by omega
          have hm1 : 0 < m := by omega
          subst ht'
          by_cases hs0 : s = 0
          · subst hs0
            obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m + 1 - t') (kk := k) hk
            refine mem_of_excursion P hj0 ?_
            unfold excursionEvenT
            apply List.mem_append_right
            rw [List.mem_flatMap]
            refine ⟨t' - 1, List.mem_range.mpr (by omega), ?_⟩
            unfold upGroupT
            have hrow : 2 + 2 * (t' - 1) + 1 = 2 * t' + 1 := by omega
            have hcoef : m - (t' - 1) = m + 1 - t' := by omega
            rw [hrow, hcoef, hj0eq]
            exact List.mem_append_right _ List.mem_cons_self
          · by_cases hsc : s ≤ cOf P.d P.e k (2 * t' + 1)
            · obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m - t') (kk := k) hk
              refine mem_of_excursion P hj0 ?_
              unfold excursionEvenT
              apply List.mem_append_left
              apply List.mem_append_left
              apply List.mem_append_left
              rw [List.mem_flatMap]
              refine ⟨m - t', List.mem_range.mpr (by omega), ?_⟩
              unfold downPair
              have hrow : 2 * m + 1 - 2 * (m - t') = 2 * t' + 1 := by omega
              rw [hrow, hj0eq]
              exact List.mem_append_left _ (List.mem_append_left _ (mem_segU' P (by omega) hsc))
            · by_cases hsL : s = LkOf P.q P.d P.e k - 1
              · subst hsL
                have hkk : (k + P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
                obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m + 1 - t') (kk := (k + P.e) % P.d) hkk
                refine mem_of_excursion P hj0 ?_
                unfold excursionEvenT
                apply List.mem_append_right
                rw [List.mem_flatMap]
                refine ⟨t' - 1, List.mem_range.mpr (by omega), ?_⟩
                unfold upGroupT
                have hrow : 2 + 2 * (t' - 1) + 1 = 2 * t' + 1 := by omega
                have hcoef : m - (t' - 1) = m + 1 - t' := by omega
                rw [hrow, hcoef, hj0eq]
                have hpred : ((k + P.e) % P.d + P.d - P.e) % P.d = k := by
                  have hh := P.hed
                  by_cases he : k + P.e < P.d
                  · rw [Nat.mod_eq_of_lt he]
                    have h3 : k + P.e + P.d - P.e = k + P.d := by omega
                    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
                  · have h1 : (k + P.e) % P.d = k + P.e - P.d := by
                      rw [Nat.mod_eq_sub_mod (by omega : P.d ≤ k + P.e),
                        Nat.mod_eq_of_lt (by omega : k + P.e - P.d < P.d)]
                    rw [h1]
                    have h4 : k + P.e - P.d + P.d - P.e = k := by omega
                    rw [h4, Nat.mod_eq_of_lt hk]
                rw [hpred]
                apply List.mem_append_right
                apply List.mem_cons_of_mem
                exact List.mem_cons_self
              · have ht'm' : t' < m := by
                  by_contra hcon
                  have ht'eq : t' = m := by omega
                  have hctop : cOf P.d P.e k (2 * m + 1) = LkOf P.q P.d P.e k - 2 := by
                    rw [← hqeq]; exact cOf_top (q := P.q) hq1
                  rw [← ht'eq] at hctop
                  omega
                obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m - t') (kk := k) hk
                refine mem_of_excursion P hj0 ?_
                unfold excursionEvenT
                apply List.mem_append_right
                rw [List.mem_flatMap]
                refine ⟨t', List.mem_range.mpr ht'm', ?_⟩
                unfold upGroupT
                have hrow : 2 + 2 * t' - 1 = 2 * t' + 1 := by omega
                rw [hrow, hj0eq]
                have hcs : cOf P.d P.e k (2 * t' + 1) + 1 ≤ s := by omega
                have hs2 : s ≤ LkOf P.q P.d P.e k - 2 := by omega
                exact List.mem_append_left _ (List.mem_append_left _ (mem_segDrevT' P hda hk hs hcs hs2))
        · -- r even ≥ 2: r = 2t', t' ∈ [1,m]
          have hr2 : 2 ≤ r := by omega
          have hrq : r ≤ P.q := by
            have hrα : r < P.α := hr
            omega
          obtain ⟨t', ht'⟩ : ∃ t', r = 2 * t' := ⟨r / 2, by omega⟩
          have ht'1 : 1 ≤ t' := by omega
          have ht'm : t' ≤ m := by omega
          subst ht'
          by_cases hs0 : s = 0
          · subst hs0
            have hkk : (k + P.d - P.e) % P.d < P.d := Nat.mod_lt _ P.hdpos
            obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m - t') (kk := (k + P.d - P.e) % P.d) hkk
            refine mem_of_excursion P hj0 ?_
            unfold excursionEvenT
            apply List.mem_append_left
            apply List.mem_append_left
            apply List.mem_append_left
            rw [List.mem_flatMap]
            refine ⟨m - t', List.mem_range.mpr (by omega), ?_⟩
            unfold downPair
            have hrow : 2 * m + 1 - 2 * (m - t') - 1 = 2 * t' := by omega
            rw [hrow, hj0eq]
            have hpred : ((k + P.d - P.e) % P.d + P.e) % P.d = k := pred_sector P hk
            rw [hpred]
            exact List.mem_append_right _ List.mem_cons_self
          · by_cases hsc : s ≤ cOf P.d P.e k (2 * t')
            · obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m + 1 - t') (kk := k) hk
              refine mem_of_excursion P hj0 ?_
              unfold excursionEvenT
              apply List.mem_append_right
              rw [List.mem_flatMap]
              refine ⟨t' - 1, List.mem_range.mpr (by omega), ?_⟩
              unfold upGroupT
              have hrow : 2 + 2 * (t' - 1) = 2 * t' := by omega
              have hcoef : m - (t' - 1) = m + 1 - t' := by omega
              rw [hrow, hcoef, hj0eq]
              have hs1 : 1 ≤ s := by omega
              apply List.mem_append_left
              apply List.mem_append_right
              exact mem_segUrev' P hs1 hsc
            · obtain ⟨j0, hj0, hj0eq⟩ := solve_sector P (c := m - t') (kk := k) hk
              refine mem_of_excursion P hj0 ?_
              unfold excursionEvenT
              apply List.mem_append_left
              apply List.mem_append_left
              apply List.mem_append_left
              rw [List.mem_flatMap]
              refine ⟨m - t', List.mem_range.mpr (by omega), ?_⟩
              unfold downPair
              have hrow : 2 * m + 1 - 2 * (m - t') = 2 * t' + 1 := by omega
              have hrow2 : 2 * t' + 1 - 1 = 2 * t' := by omega
              rw [hrow, hrow2, hj0eq]
              have hcs : cOf P.d P.e k (2 * t') + 1 ≤ s := by omega
              have hs2 : s ≤ LkOf P.q P.d P.e k - 1 := by omega
              apply List.mem_append_left
              apply List.mem_append_right
              exact mem_segD' P hcs hs2


theorem exists_tour_gen_even (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) (hev : b / (b - a) % 2 = 0) :
    ∃ E : Finset (Sym2 (Fin (b / (b - a) * (a + b) + (b - a)))),
      IsTour (piGraph a b (b / (b - a) * (a + b) + (b - a))) E := by
  obtain ⟨P⟩ := gen_facts hab hb2 hcop hd
  have hαeven : P.α % 2 = 0 := by
    have h1 : P.α = b / (b - a) := P.hα_eq_div
    rw [h1]; exact hev
  obtain ⟨m, hαeq, hqeq, -⟩ := env_hαform P hαeven
  have hq1 : 1 ≤ P.q := by omega
  have hmq : 2 * m + 1 ≤ P.q := by omega
  have hda : P.d < a := env_hdlt_a P hαeven
  have hbound : ∀ v ∈ tourEvenVals P m, v < P.α * P.S + P.d := tourEvenVals_bound P hαeq
  have hlen : (tourEvenVals P m).length = P.α * P.S + P.d :=
    tourEvenVals_length P hq1 hmq hαeq
  have hne : tourEvenVals P m ≠ [] := by
    intro hempty
    rw [hempty] at hlen
    simp at hlen
    have hSpos : 0 < P.S := P.hSpos
    have hdpos : 0 < P.d := P.hdpos
    omega
  have hnodup : (tourEvenVals P m).Nodup :=
    nodup_of_length_surj hlen (fun v hv => mem_tourBlock P hq1 hmq hαeq hda hv)
  set tourList : List (Fin (P.α * P.S + P.d)) :=
    (tourEvenVals P m).pmap (fun v hv => (⟨v, hv⟩ : Fin (P.α * P.S + P.d))) hbound with hlist
  have hne_list : tourList ≠ [] := by
    intro hempty
    have hln := congrArg List.length hempty
    simp only [hlist, List.length_pmap, List.length_nil] at hln
    rw [hlen] at hln
    have hSpos : 0 < P.S := P.hSpos
    have hdpos : 0 < P.d := P.hdpos
    omega
  have hchain_list : tourList.IsChain (piGraph a b (P.α * P.S + P.d)).Adj :=
    chain_pmap_fin_gen2 (by omega) hab (tourEvenVals_chain P hq1 hmq hαeq) hbound
  have hgl : (tourEvenVals P m).getLast hne = P.α * P.S + 0 := by
    have h1' := List.getLast?_eq_some_getLast hne
    rw [tourEvenVals_getLast P hq1 hmq] at h1'
    exact Option.some.inj h1'.symm
  have hhd : (tourEvenVals P m).head hne = valOf P (2 * m + 1) 0 1 := by
    have h2' := List.head?_eq_some_head hne
    rw [tourEvenVals_head P hq1 hmq] at h2'
    exact Option.some.inj h2'.symm
  have hclose_list : (piGraph a b (P.α * P.S + P.d)).Adj
      (tourList.getLast hne_list) (tourList.head hne_list) := by
    refine adj_of_valRel2_gen ?_ ?_
    · have h1 := getLast_pmap_fin_val_gen (tourEvenVals P m) hbound hne hne_list
      have h2 := head_pmap_fin_val_gen (tourEvenVals P m) hbound hne hne_list
      rw [hgl] at h1
      rw [hhd] at h2
      rw [h1, h2]
      exact tourEvenVals_close P hq1 hmq hαeq
    · have h1 := getLast_pmap_fin_val_gen (tourEvenVals P m) hbound hne hne_list
      have h2 := head_pmap_fin_val_gen (tourEvenVals P m) hbound hne hne_list
      rw [hgl] at h1
      rw [hhd] at h2
      rw [h1, h2]
      intro heq
      have hlt : valOf P (2 * m + 1) 0 1 < P.α * P.S := valOf_lt P (by omega)
      omega
  have hnodup_list : tourList.Nodup := nodup_pmap_fin_gen hnodup hbound
  have hlen_list : tourList.length = P.α * P.S + P.d := by
    rw [hlist, List.length_pmap]
    exact hlen
  have hn3 : 3 ≤ P.α * P.S + P.d := by
    have hSpos : 0 < P.S := P.hSpos
    have hd2 : 2 ≤ P.d := by have hh := P.hd; omega
    have hα2 : 2 ≤ P.α := by omega
    have hprod : 2 * 1 ≤ P.α * P.S := Nat.mul_le_mul hα2 hSpos
    omega
  have htour : IsTour (piGraph a b (P.α * P.S + P.d))
      (cycleEdges tourList hne_list hchain_list hclose_list) :=
    isTour_of_listCycle hne_list hchain_list hclose_list hnodup_list hlen_list hn3
  rw [← P.nstar_eq]
  exact ⟨_, htour⟩

end Leaper
