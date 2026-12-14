import Proofs.NCTD_CardDefs

/-!
# r41 NCTD 计数：`eNCTD_eq`
-/

namespace NCTD

open EJC28P12

/-- 子句 1 的第三分量：`sT = t0 ⟺ L1 = 1`。由 `st_eq_t0_iff`（等价于 `K0 < Q1`）
与 `K0 < Q1 ⟺ L1 = 1`（下界用 `K0 ≠ Q1`，否则 `k = b`）。 -/
lemma ce_sT_eq_t0_iff (b k : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) :
    sT b k = (k / Bpart b k) * (b - 1) / b ↔ L1nc b k = 1 := by
  have hkpos := hkpos_of b k hk1
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hQ1pos : 0 < b / Bpart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hk3) hBpos
  have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
  have hne : k / Bpart b k ≠ b / Bpart b k := by
    intro hh
    have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
    have hb_eq : Bpart b k * (b / Bpart b k) = b := Nat.mul_div_cancel' hk3
    rw [hh] at hk_eq
    have hkb : k = b := by omega
    exact hk1 ⟨1, by simp [hkb]⟩
  have hKlt_iff : k / Bpart b k < b / Bpart b k ↔ L1nc b k = 1 := by
    constructor
    · intro hlt
      rw [hL1def b k]
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    · intro hL1
      have hdm := Nat.div_add_mod (k / Bpart b k + b / Bpart b k - 1) (b / Bpart b k)
      have hmodlt := Nat.mod_lt (k / Bpart b k + b / Bpart b k - 1) hQ1pos
      have hq : (k / Bpart b k + b / Bpart b k - 1) / (b / Bpart b k) = 1 := by
        rw [← hL1def b k]
        exact hL1
      rw [hq] at hdm
      omega
  have h1 := st_eq_t0_iff b k hb hk1 hk2 hk3
  constructor
  · intro hh
    exact hKlt_iff.1 (h1.1 hh)
  · intro hL1
    exact h1.2 (hKlt_iff.2 hL1)

/-- `t` 的商与余：`t / K0 = B-1`，`t % K0 = sT`。 -/
lemma ce_tdiv (b k : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) :
    TD.thresh b k / (k / Bpart b k) = Bpart b k - 1 ∧
      TD.thresh b k % (k / Bpart b k) = sT b k := by
  have hkpos := hkpos_of b k hk1
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
  obtain ⟨hL1pos, hL1leK0⟩ := L1_bounds b k hb hk1 hk2 hk3
  have hsT : sT b k = k / Bpart b k - L1nc b k := rfl
  have hsTlt : sT b k < k / Bpart b k := by omega
  have hmod : ((Bpart b k - 1) * (k / Bpart b k) + sT b k) % (k / Bpart b k) = sT b k := by
    rw [Nat.mul_comm (Bpart b k - 1) (k / Bpart b k), Nat.add_comm,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsTlt]
  have hdiv : ((Bpart b k - 1) * (k / Bpart b k) + sT b k) / (k / Bpart b k) =
      Bpart b k - 1 := by
    apply Nat.div_eq_of_lt_le
    · exact Nat.le_add_right _ _
    · have e : (Bpart b k - 1 + 1) * (k / Bpart b k) =
          (Bpart b k - 1) * (k / Bpart b k) + (k / Bpart b k) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  rw [t_decomp b k hb hk1 hk2 hk3]
  exact ⟨hdiv, hmod⟩

/-- 子句 1 条件 `(α = B-1 ∧ r = t ∧ s = t0)` 等价于 `(r = t ∧ L1 = 1)`。 -/
lemma ce_clause1_iff (b k r : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) :
    (r / (k / Bpart b k) = Bpart b k - 1 ∧ r = TD.thresh b k ∧
        r % (k / Bpart b k) = (k / Bpart b k) * (b - 1) / b) ↔
      (r = TD.thresh b k ∧ L1nc b k = 1) := by
  obtain ⟨hdiv, hmod⟩ := ce_tdiv b k hb hk1 hk2 hk3
  have hst := ce_sT_eq_t0_iff b k hb hk1 hk2 hk3
  constructor
  · rintro ⟨-, hr, hs⟩
    rw [hr, hmod] at hs
    exact ⟨hr, hst.1 hs⟩
  · rintro ⟨hr, hL1⟩
    refine ⟨?_, hr, ?_⟩
    · rw [hr]
      exact hdiv
    · rw [hr, hmod]
      exact hst.2 hL1

/-- 子句 2 的 dip 与 sStar 的恒等式：`K0 - ⌈K0/(b*Q1)⌉ = K0 - L2`，
其中 `⌈K0/(b*Q1)⌉ = ⌈⌈K0/Q1⌉/b⌉`。 -/
lemma ce_dip_eq_sStar (b k : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) :
    k / Bpart b k -
        ((k / Bpart b k) + b * (b / Bpart b k) - 1) / (b * (b / Bpart b k)) =
      sStar b k := by
  have hkpos := hkpos_of b k hk1
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hQ1pos : 0 < b / Bpart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hk3) hBpos
  have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
  have hdm1 := Nat.div_add_mod (k / Bpart b k + b / Bpart b k - 1) (b / Bpart b k)
  have hmod1 := Nat.mod_lt (k / Bpart b k + b / Bpart b k - 1) hQ1pos
  have hL1mul : (b / Bpart b k) * L1nc b k =
      (b / Bpart b k) * ((k / Bpart b k + b / Bpart b k - 1) / (b / Bpart b k)) := by
    rw [hL1def b k]
  have hceil_lo : k / Bpart b k ≤ (b / Bpart b k) * L1nc b k := by omega
  have hceil_hi : (b / Bpart b k) * L1nc b k ≤ k / Bpart b k + b / Bpart b k - 1 := by
    have hle := Nat.mul_div_le (k / Bpart b k + b / Bpart b k - 1) (b / Bpart b k)
    have hcomm : ((k / Bpart b k + b / Bpart b k - 1) / (b / Bpart b k)) * (b / Bpart b k) =
        (b / Bpart b k) * L1nc b k := by
      rw [hL1def b k]
      exact Nat.mul_comm _ _
    omega
  have hL2lo : b * L2nc b k ≤ L1nc b k + b - 1 := Nat.mul_div_le _ _
  have hL2hi : L1nc b k + b ≤ (L2nc b k + 1) * b := by
    have hdm := Nat.div_add_mod (L1nc b k + b - 1) b
    have hmodlt := Nat.mod_lt (L1nc b k + b - 1) (by omega : 0 < b)
    have e : (L2nc b k + 1) * b = b * L2nc b k + b := by ring
    have e2 : b * L2nc b k = b * ((L1nc b k + b - 1) / b) := rfl
    omega
  have hsub : L1nc b k + b - 1 = L1nc b k + (b - 1) := by omega
  have hbbb : (b / Bpart b k) * (b - 1) + (b / Bpart b k) = b * (b / Bpart b k) := by
    calc (b / Bpart b k) * (b - 1) + (b / Bpart b k)
        = (b / Bpart b k) * ((b - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = (b / Bpart b k) * b := by rw [show b - 1 + 1 = b by omega]
      _ = b * (b / Bpart b k) := Nat.mul_comm _ _
  have hquot : ((k / Bpart b k) + b * (b / Bpart b k) - 1) / (b * (b / Bpart b k)) =
      L2nc b k := by
    apply Nat.div_eq_of_lt_le
    · have eA : L2nc b k * (b * (b / Bpart b k)) =
          (b / Bpart b k) * (b * L2nc b k) := by ring
      have hleA : (b / Bpart b k) * (b * L2nc b k) ≤
          (b / Bpart b k) * (L1nc b k + b - 1) := Nat.mul_le_mul_left _ hL2lo
      have eB : (b / Bpart b k) * (L1nc b k + b - 1) =
          (b / Bpart b k) * L1nc b k + (b / Bpart b k) * (b - 1) := by
        rw [hsub, Nat.mul_add]
      omega
    · have eC : (L2nc b k + 1) * (b * (b / Bpart b k)) =
          (b / Bpart b k) * ((L2nc b k + 1) * b) := by ring
      have hleB : (b / Bpart b k) * (L1nc b k + b) ≤
          (b / Bpart b k) * ((L2nc b k + 1) * b) := Nat.mul_le_mul_left _ hL2hi
      have eE : (b / Bpart b k) * (L1nc b k + b) =
          (b / Bpart b k) * L1nc b k + b * (b / Bpart b k) := by ring
      omega
  exact congrArg (fun x : ℕ => k / Bpart b k - x) hquot

/-- 子句 3 的 `s2 = t + 1 - (B-1)*K0` 化为 `sT + 1`。 -/
lemma ce_s2eq (b k : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) :
    TD.thresh b k + 1 - (Bpart b k - 1) * (k / Bpart b k) = sT b k + 1 := by
  have h := t_decomp b k hb hk1 hk2 hk3
  omega

/-- `eNCTD` 的四条子句展开（`NCTD_Defs` 定义的字面替换）。 -/
lemma ce_eNCTD_eqn (b k r : ℕ) :
    eNCTD b k r =
      (if r / (k / Bpart b k) = Bpart b k - 1 ∧ r = TD.thresh b k ∧
            r % (k / Bpart b k) = (k / Bpart b k) * (b - 1) / b then 0
       else if Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
            r % (k / Bpart b k) =
              k / Bpart b k - ((k / Bpart b k) + b * (b / Bpart b k) - 1) /
                (b * (b / Bpart b k)) then 0
       else if r / (k / Bpart b k) = Bpart b k - 1 then
         (if TD.thresh b k < r ∧
              (if TD.thresh b k + 1 - (Bpart b k - 1) * (k / Bpart b k) < k / Bpart b k then
                TD.thresh b k + 1 - (Bpart b k - 1) * (k / Bpart b k) +
                  (k / Bpart b k -
                    (TD.thresh b k + 1 - (Bpart b k - 1) * (k / Bpart b k))) % b
               else k / Bpart b k) < k / Bpart b k ∧
              (if TD.thresh b k + 1 - (Bpart b k - 1) * (k / Bpart b k) < k / Bpart b k then
                TD.thresh b k + 1 - (Bpart b k - 1) * (k / Bpart b k) +
                  (k / Bpart b k -
                    (TD.thresh b k + 1 - (Bpart b k - 1) * (k / Bpart b k))) % b
               else k / Bpart b k) ≤ r % (k / Bpart b k) then 4
          else if TD.thresh b k < r then 2
          else 1)
       else 1) := rfl

lemma eNCTD_eq (b k r : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k) :
    eNCTD b k r =
      (if r = TD.thresh b k ∧ L1nc b k = 1 then 0
       else if Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ r % (k / Bpart b k) = sStar b k then 0
       else if TD.thresh b k < r then
         (if Bpart b k - 1 ≤ r / (k / Bpart b k) ∧
             (if sT b k + 1 < k / Bpart b k then
               sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
              else k / Bpart b k) ≤ r % (k / Bpart b k) ∧
             (if sT b k + 1 < k / Bpart b k then
               sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
              else k / Bpart b k) < k / Bpart b k then 4 else 2)
        else 1) := by
  have hcl1 := ce_clause1_iff b k r hb hk1 hk2 hk3
  have hhcl1 : (r = TD.thresh b k ∧ L1nc b k = 1) ↔
      (r / (k / Bpart b k) = Bpart b k - 1 ∧ r = TD.thresh b k ∧
        r % (k / Bpart b k) = (k / Bpart b k) * (b - 1) / b) := hcl1.symm
  have hdip : k / Bpart b k -
      ((k / Bpart b k) + b * (b / Bpart b k) - 1) / (b * (b / Bpart b k)) =
      sStar b k := ce_dip_eq_sStar b k hb hk1 hk2 hk3
  have hs2 := ce_s2eq b k hb hk1 hk2 hk3
  have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hαlt : r / (k / Bpart b k) < Bpart b k := by
    rw [Nat.div_lt_iff_lt_mul hK0pos]
    omega
  obtain ⟨hdivt, -⟩ := ce_tdiv b k hb hk1 hk2 hk3
  show eNCTD b k r = _
  rw [ce_eNCTD_eqn]
  rw [hdip, hs2]
  by_cases h1 : r = TD.thresh b k ∧ L1nc b k = 1
  · rw [if_pos h1]
    have h1' : r = TD.thresh b k ∧ L1nc b k = 1 := h1
    obtain ⟨hr, -⟩ := h1'
    rw [if_pos (hhcl1.1 h1)]
  · rw [if_neg h1]
    rw [if_neg (by
      rintro h
      exact h1 (hhcl1.2 h))]
    by_cases h2 : Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
        r % (k / Bpart b k) = sStar b k
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      by_cases hα : r / (k / Bpart b k) = Bpart b k - 1
      · have hαge : Bpart b k - 1 ≤ r / (k / Bpart b k) := by omega
        rw [if_pos hα]
        by_cases h3 : TD.thresh b k < r
        · rw [if_pos h3]
          have hinner : (TD.thresh b k < r ∧
              (if sT b k + 1 < k / Bpart b k then
                sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
               else k / Bpart b k) < k / Bpart b k ∧
              (if sT b k + 1 < k / Bpart b k then
                sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
               else k / Bpart b k) ≤ r % (k / Bpart b k)) ↔
              (Bpart b k - 1 ≤ r / (k / Bpart b k) ∧
                (if sT b k + 1 < k / Bpart b k then
                  sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
                 else k / Bpart b k) ≤ r % (k / Bpart b k) ∧
                (if sT b k + 1 < k / Bpart b k then
                  sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
                 else k / Bpart b k) < k / Bpart b k) := by
            constructor
            · rintro ⟨h3', hlt, hle⟩
              exact ⟨hαge, hle, hlt⟩
            · rintro ⟨-, hle, hlt⟩
              exact ⟨h3, hlt, hle⟩
          by_cases h4 : Bpart b k - 1 ≤ r / (k / Bpart b k) ∧
              (if sT b k + 1 < k / Bpart b k then
                sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
               else k / Bpart b k) ≤ r % (k / Bpart b k) ∧
              (if sT b k + 1 < k / Bpart b k then
                sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
               else k / Bpart b k) < k / Bpart b k
          · rw [if_pos h4, if_pos (hinner.2 h4)]
            rw [if_pos h3]
          · rw [if_neg h4, if_neg (fun h => h4 (hinner.1 h))]
            rw [if_pos h3]
        · rw [if_neg h3]
          have hge : ¬ (TD.thresh b k < r ∧
              (if sT b k + 1 < k / Bpart b k then
                sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
               else k / Bpart b k) < k / Bpart b k ∧
              (if sT b k + 1 < k / Bpart b k then
                sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
               else k / Bpart b k) ≤ r % (k / Bpart b k)) := by
            rintro ⟨h3', -, -⟩
            exact h3 h3'
          rw [if_neg hge, if_neg h3]
      · rw [if_neg hα]
        have hα' : ¬ (r / (k / Bpart b k) = Bpart b k - 1) := hα
        have hnot : ¬ (TD.thresh b k < r) := by
          intro hgt
          have hdm := Nat.div_add_mod r (k / Bpart b k)
          have hmodlt := Nat.mod_lt r hK0pos
          have htd := t_decomp b k hb hk1 hk2 hk3
          have htle := cd_t_add_L1 b k hb hk1 hk2 hk3
          obtain ⟨hL1pos, hL1leK0⟩ := L1_bounds b k hb hk1 hk2 hk3
          have hsTL1 : sT b k + L1nc b k = k / Bpart b k := by
            have h1 : sT b k = k / Bpart b k - L1nc b k := rfl
            omega
          have ht1le : TD.thresh b k + 1 ≤ Bpart b k * (k / Bpart b k) := by
            have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb (hkpos_of b k hk1) hk2
            have hK0le : k / Bpart b k ≤ Bpart b k * (k / Bpart b k) :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
          have eB : (Bpart b k - 1) * (k / Bpart b k) + (k / Bpart b k) =
              Bpart b k * (k / Bpart b k) := by
            have hBge : 2 ≤ Bpart b k := two_le_B b k hb (hkpos_of b k hk1) hk2
            have h1 : Bpart b k - 1 + 1 = Bpart b k := by omega
            calc (Bpart b k - 1) * (k / Bpart b k) + (k / Bpart b k)
                = ((Bpart b k - 1) + 1) * (k / Bpart b k) := by ring
              _ = Bpart b k * (k / Bpart b k) := by rw [h1]
          have hle2 : Bpart b k - 1 ≤ r / (k / Bpart b k) := by
            by_contra hlt
            push_neg at hlt
            have hmul2 : (k / Bpart b k) * (r / (k / Bpart b k)) <
                (k / Bpart b k) * (Bpart b k - 1) :=
              Nat.mul_lt_mul_of_pos_left hlt hK0pos
            have hcomm : (k / Bpart b k) * (Bpart b k - 1) =
                (Bpart b k - 1) * (k / Bpart b k) := Nat.mul_comm _ _
            have hmul3 : (k / Bpart b k) * (r / (k / Bpart b k) + 1) ≤
                (k / Bpart b k) * (Bpart b k - 1) :=
              Nat.mul_le_mul_left _ (by omega)
            have hexp : (k / Bpart b k) * (r / (k / Bpart b k) + 1) =
                (k / Bpart b k) * (r / (k / Bpart b k)) + (k / Bpart b k) := by ring
            omega
          omega
        rw [if_neg hnot]


end NCTD
