import Proofs.EJC_28_3_P12_NcA_F2Aux
import Mathlib.Data.Nat.Digits.Defs

namespace EJC28P12

/-- 层位移(一般形)：`a0` 有档 `s0` 时，层值 `res = a0 / b^ℓ`(`ℓ ≥ 1`、`res ≥ 1`)
有档 `s` 必有 `s = s0 + ℓ`。 -/
lemma f2_layer_tier_shift (b k a0 s0 ℓ s : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
  (ha01 : 1 ≤ a0) (ha0k : a0 < k) (hres1 : 1 ≤ a0 / b ^ ℓ)
  (ht0l : (a0 + 1) * b ^ s0 ≤ k) (ht0r : k ≤ a0 * b ^ (s0 + 1))
  (htl : (a0 / b ^ ℓ + 1) * b ^ s ≤ k) (htr : k ≤ (a0 / b ^ ℓ) * b ^ (s + 1)) :
  s = s0 + ℓ := by
    have hb0 : 0 < b := by omega
    set res := a0 / b ^ ℓ with hresdef
    have hpowpos : 0 < b ^ ℓ := pow_pos hb0 ℓ
    have hle1 : res * b ^ ℓ ≤ a0 := Nat.div_mul_le_self a0 (b ^ ℓ)
    have hlt2 : a0 < (res + 1) * b ^ ℓ := by
      have h3 : b ^ ℓ * (a0 / b ^ ℓ) + a0 % b ^ ℓ = a0 := Nat.div_add_mod a0 (b ^ ℓ)
      have h4 : a0 % b ^ ℓ < b ^ ℓ := Nat.mod_lt _ hpowpos
      have e : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
      have hreseq : res * b ^ ℓ = b ^ ℓ * (a0 / b ^ ℓ) := by rw [hresdef]; ring
      omega
    have hresk : res < k := lt_of_le_of_lt (Nat.div_le_self _ _) ha0k
    -- 上界 s ≤ s0 + ℓ：k ≤ a0 * b^(s0+1) < (res+1) * b^(ℓ+s0+1)，档左式给 s < ℓ+s0+1
    have hup : s ≤ s0 + ℓ := by
      by_contra hc
      push_neg at hc
      have h1 : (res + 1) * b ^ (s0 + ℓ + 1) ≤ (res + 1) * b ^ s :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 (by omega))
      have h2 : k < (res + 1) * b ^ (s0 + ℓ + 1) := by
        have e1 : (res + 1) * b ^ (s0 + ℓ + 1) = ((res + 1) * b ^ ℓ) * b ^ (s0 + 1) := by
          rw [pow_add]
          ring
        have e2 : a0 * b ^ (s0 + 1) < ((res + 1) * b ^ ℓ) * b ^ (s0 + 1) := by
          apply Nat.mul_lt_mul_right (pow_pos hb0 (s0 + 1)) |>.mpr
          exact hlt2
        omega
      omega
    -- 下界 s ≥ s0 + ℓ：若 s + 1 ≤ s0 + ℓ 则 res·b^(s+1) ≤ res·b^(s0+ℓ) = (res·b^ℓ)·b^s0 ≤ a0·b^s0 < k
    have hdown : s0 + ℓ ≤ s := by
      by_contra hc
      push_neg at hc
      have h1 : k ≤ res * b ^ (s + 1) := htr
      have h2 : res * b ^ (s + 1) ≤ res * b ^ (s0 + ℓ) := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right hb0 (by omega)
      have e1 : res * b ^ (s0 + ℓ) = (res * b ^ ℓ) * b ^ s0 := by
        rw [pow_add]
        ring
      have h3 : (res * b ^ ℓ) * b ^ s0 ≤ a0 * b ^ s0 :=
        Nat.mul_le_mul_right _ hle1
      have h4 : a0 * b ^ s0 < (a0 + 1) * b ^ s0 := by
        apply Nat.mul_lt_mul_right (pow_pos hb0 s0) |>.mpr
        omega
      omega
    omega


/-- `R ≠ 0` 结算恒等式(§3.4)：`Eβ − ε0 + [Spec] = 1`(ℤ 中)。
`ε0 = 1` 当且仅当 `BlkPf ℓ=0`(`a0` 有档且 `(−s−R)%M=0`)；
`[Spec]` 为 `baseH_Lge2_int` 的 decide 或形。
支结构(proof.md §3.4 (a0)(i)(ii)(iii)(iv))：
- `ε0=1` 时 `Eβ=1`((i)：`β0=β*` 蕴 c 无档或 B=2 中点 s=0 与 `−R≡0` 矛盾；
故 `β0≠β*` 或第二项成立)，且 `eCountH≥1` 给 `[Spec]=1`；
- `ε0=0` 时无 ℓ≥1 阻挡(层位移 `f2_layer_tier_shift` 或无档前缀全无档)，
故 `eCountH=0`；此时 `[Spec]=1` ⟺ `Eβ=0`(`a0=c` 第一项或 `a0=c+K0`
第二项，恰 `Eβ=0` 的两子情形；其余 `Eβ=1` 给 `[Spec]=0`)。
中间恒等式：`Eβ − ε0 + [Spec] = 1`。 -/
lemma f2_Rne_settle (b M R k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k)
    (hL : 2 ≤ (Nat.digits b k).length) (hR0 : R ≠ 0) :
    ((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then (1 : ℤ) else 0) +
    (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0)) -
    (if BlkPf b M R k a0 0 then (1 : ℤ) else 0) +
    (if (decide (a0 = k / b) ||
    (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
    decide (a0 = k / b + k / bPart b k)) ||
  decide (1 ≤ eCountH b M R k a0)) then (1 : ℤ) else 0) = 1 := by
    have hb0 : 0 < b := by omega
    have hM0 : 0 < M := by omega
    obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
    have hBpos : 0 < bPart b k := by omega
    set B := bPart b k with hBdef
    set K0 := k / B with hK0def
    set u1 := b / B with hu1def
    set βs := (K0 - 1) / u1 with hβsdef
    have hβs_eq : βs = (k / bPart b k - 1) / (b / bPart b k) := by
      rw [hβsdef, hK0def, hu1def, hBdef]
    have hceq : k / b = βs := by
      have h := nc_c_eq_beta_star b k hb hk hbk hgcd hB
      rw [← hβs_eq] at h
      exact h
    have ha0' : a0 = α0 * K0 + β0 := ha0_eq
    -- Spec 三项的 Prop 形
    have hspec_iff : ((decide (a0 = k / b) ||
      (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
      decide (a0 = k / b + k / bPart b k)) ||
      decide (1 ≤ eCountH b M R k a0)) = true) ↔
      (a0 = k / b ∨ (bPart b k = 2 ∧ k / b + k / bPart b k < k ∧ a0 = k / b + k / bPart b k) ∨
      1 ≤ eCountH b M R k a0) := by
      simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
      tauto
    have hcpos : 1 ≤ k / b := by
      have h2 : b ^ 1 ≤ k := by
        by_contra hc
        push Not at hc
        have h3 : (Nat.digits b k).length ≤ 1 :=
          (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr (by simpa using hc)
        omega
      have h := Nat.div_pos h2 (pow_pos hb0 1)
      rwa [pow_one] at h

    have hapos : ∀ {s : ℕ}, (a0 + 1) * b ^ s ≤ k → k ≤ a0 * b ^ (s + 1) → 1 ≤ a0 →
        stairH b a0 k = some s := by
      intro s hl hr h1
      exact (stairH_eq_some_iff b a0 k s hb h1 ha0).mpr ⟨hl, hr⟩
    -- ε0=1 分支
    by_cases hε : BlkPf b M R k a0 0
    · have hεkeep := hε
      obtain ⟨h1le, s0, hs0le, hl, hr, hmod⟩ := hε
      simp only [pow_zero, Nat.div_one] at hl hr h1le
      have hl' : (a0 + 1) * b ^ s0 ≤ k := hl
      have hr' : k ≤ a0 * b ^ (s0 + 1) := hr
      rw [if_neg hR0] at hmod
      simp only [Nat.cast_zero, zero_sub] at hmod
      have hsome : stairH b a0 k = some s0 := hapos hl' hr' h1le
      -- Eβ = 1 与 eCountH ≥ 1
      have hEage1 : 1 ≤ eCountH b M R k a0 := by
        rw [eCountH_eq_card b M R k a0 hb hk]
        have hmem : (0 : ℕ) ∈ (Finset.range ((Nat.digits b k).length - 1)).filter
          (fun ell : ℕ => let res := a0 / b ^ ell
          1 ≤ res ∧ ∃ s ≤ k, (res + 1) * b ^ s ≤ k ∧ k ≤ res * b ^ (s + 1) ∧
          (if R = 0 then ((ell : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0
          else ((ell : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0)) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only
          simp only [pow_zero, Nat.div_one]
          exact ⟨h1le, s0, hs0le, hl, hr, by rw [if_neg hR0]; simpa using hmod⟩



        have hcard := Finset.card_pos.mpr ⟨0, hmem⟩
        omega
      have hspec1 : (if (decide (a0 = k / b) ||
          (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
          decide (a0 = k / b + k / bPart b k)) ||
          decide (1 ≤ eCountH b M R k a0)) then (1 : ℤ) else 0) = 1 := by
              rw [if_pos (hspec_iff.mpr (Or.inr (Or.inr hEage1)))]
      rw [hspec1]
      have hEβ : (if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then (1 : ℤ) else 0) +
                  (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0) = 1 := by
                      rw [← hβs_eq]
                      by_cases hβne : β0 ≠ βs
                      · rw [if_pos hβne, if_neg (by omega)]
                        norm_num
                      · have hβeq : β0 = βs := by omega
                        have hα0ge : 1 ≤ α0 := by
                          by_contra hc
                          have hα0eq : α0 = 0 := by omega
                          have ha0c : a0 = k / b := by
                              rw [ha0', hα0eq, zero_mul, zero_add, hβeq, ← hceq]
                          have hnone : stairH b (k / b) k = none := by
                              have hlt : (Nat.digits b k).length > 1 := by omega
                              have h := stairH_prefix_none b k 1 hb hbk (by omega) hlt (by simpa using hcpos)
                              simpa using h
                          rw [← ha0c, hsome] at hnone
                          simp at hnone
                        have hB3 : 3 ≤ B := by
                            by_contra hc
                            have hB2eq : bPart b k = 2 := by omega
                            have hα01 : α0 = 1 := by omega
                            have ha0mid : a0 = k / b + k / bPart b k := by
                                have hK0eq : (k / bPart b k) = K0 := rfl
                                rw [ha0', hα01, hβeq, ← hceq, ← hK0eq]
                                simp only [one_mul]
                                ring
                            have hsmid : stairH b a0 k = some 0 :=
                                nc_midpoint_tier_zero b k a0 hb hk hbk hgcd hB hB2eq ha0mid
                            have hs0eq : s0 = 0 := by
                                rw [hsome] at hsmid
                                exact Option.some.inj hsmid
                            subst hs0eq
                            have hmod' : (-(R : ℤ)) % (M : ℤ) = 0 := by
                                have := hmod
                                simpa using this
                            have hRlt : (R : ℤ) < (M : ℤ) := by exact_mod_cast hR
                            have hRpos : (0 : ℤ) < (R : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero hR0)
                            have hne : (-(R : ℤ)) % (M : ℤ) = (M : ℤ) - (R : ℤ) := by
                                rw [Int.neg_emod, if_neg (by
                                    intro hd
                                    obtain ⟨c, hc⟩ := hd
                                    have hcpos : 0 < c := by
                                        by_contra hcc
                                        push_neg at hcc
                                        nlinarith [show (0 : ℤ) < (M : ℤ) by exact_mod_cast hM0]
                                    have hle : (M : ℤ) ≤ (R : ℤ) := by
                                        calc (M : ℤ) = (M : ℤ) * 1 := by ring
                                        _ ≤ (M : ℤ) * c := by
                                            apply mul_le_mul_of_nonneg_left _ (by omega)
                                            exact_mod_cast hcpos
                                        _ = (R : ℤ) := by rw [← hc]
                                    omega), Int.emod_eq_of_lt (by omega) hRlt]
                                simp
                            rw [hne] at hmod'
                            omega
                        rw [if_neg (by omega), if_pos ⟨hβeq, hα0ge, hB3⟩]
                        norm_num
      rw [hEβ]
      rw [if_pos hεkeep]
      norm_num
    · -- ε0=0 分支：eCountH = 0
      have hblk0 : ¬ BlkPf b M R k a0 0 := hε
      have hnoBlk : ∀ ℓ : ℕ, ℓ < (Nat.digits b k).length - 1 → ¬ BlkPf b M R k a0 ℓ := by
          intro ℓ hℓrange hblk
          rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
          · subst h0
            exact hblk0 hblk
          ·
            by_cases ha0t : stairH b a0 k = none
            · -- a0 无档：a0 = k/b^t 前缀；层值 k/b^(t+ℓ) 亦前缀无档(或 0)
              have ha01 : 1 ≤ a0 := hblk.1.trans (by
                      have h1 : a0 / b ^ ℓ ≤ a0 := Nat.div_le_self _ _
                      omega)
              obtain ⟨t, ht1, htL, ha0eq⟩ :=
                  (stairH_none_iff_prefix b k a0 hb hbk ha01 ha0).mp ha0t
              obtain ⟨hrespos, s, -, hl, hr, hmod⟩ := hblk
              have hresk : a0 / b ^ ℓ < k := lt_of_le_of_lt (Nat.div_le_self _ _) ha0
              have hsome : stairH b (a0 / b ^ ℓ) k = some s :=
                  (stairH_eq_some_iff b _ k s hb hrespos hresk).mpr ⟨hl, hr⟩
              by_cases hge : (Nat.digits b k).length ≤ t + ℓ
              · have hres0 : a0 / b ^ ℓ = 0 := by
                  rw [ha0eq]
                  have h1 : k < b ^ (t + ℓ) := by
                      have h2 : (Nat.digits b k).length ≤ t + ℓ := hge
                      have h3 : k < b ^ ((Nat.digits b k).length) :=
                          Nat.lt_base_pow_length_digits (show 1 < b by omega)
                      have h4 : b ^ ((Nat.digits b k).length) ≤ b ^ (t + ℓ) :=
                          Nat.pow_le_pow_right hb0 h2
                      omega
                  have h2 : k / b ^ t < b ^ ℓ := by
                          rw [Nat.div_lt_iff_lt_mul (pow_pos hb0 t)]
                          calc k < b ^ (t + ℓ) := h1
                          _ = b ^ ℓ * b ^ t := by rw [pow_add]; ring
                  exact Nat.div_eq_of_lt h2
                omega
              · push_neg at hge
                have hnone2 : stairH b (a0 / b ^ ℓ) k = none := by
                    have hres_eq : a0 / b ^ ℓ = k / b ^ (t + ℓ) := by
                        rw [ha0eq, pow_add, Nat.div_div_eq_div_mul]
                    rw [hres_eq]
                    exact stairH_prefix_none b k (t + ℓ) hb hbk (by omega) hge (by
                            rw [← hres_eq]
                            exact hrespos)
                rw [hnone2] at hsome
                cases hsome
            · obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp ha0t
              have hs0le : s0 ≤ k := by
                    have ha01' : 1 ≤ a0 := by
                        have hdivle : a0 / b ^ ℓ ≤ a0 := Nat.div_le_self _ _
                        have hres1' : 1 ≤ a0 / b ^ ℓ := hblk.1
                        omega
                    have ht0 := (stairH_eq_some_iff b a0 k s0 hb ha01' ha0).mp hs0
                    have h1 : 2 ^ s0 ≤ (a0 + 1) * b ^ s0 :=
                    le_trans (Nat.pow_le_pow_left hb s0) (Nat.le_mul_of_pos_left _ (by omega))
                    have h2 : s0 < 2 ^ s0 := Nat.lt_two_pow_self
                    omega
              obtain ⟨hres1, s, -, hl, hr, hmod⟩ := hblk
              rw [if_neg hR0] at hmod
              have hsome : stairH b (a0 / b ^ ℓ) k = some s :=
                  (stairH_eq_some_iff b _ k s hb hres1 (lt_of_le_of_lt (Nat.div_le_self _ _) ha0)).mpr ⟨hl, hr⟩
              have ha01 : 1 ≤ a0 := by
                  have hdivle : a0 / b ^ ℓ ≤ a0 := Nat.div_le_self _ _
                  omega
              have ht0l : (a0 + 1) * b ^ s0 ≤ k ∧ k ≤ a0 * b ^ (s0 + 1) :=
                  (stairH_eq_some_iff b a0 k s0 hb ha01 ha0).mp hs0
              have hshift : s = s0 + ℓ :=
                  f2_layer_tier_shift b k a0 s0 ℓ s hb hk ha01 ha0 hres1 ht0l.1 ht0l.2 hl hr
              have hblk0' : BlkPf b M R k a0 0 := by
                  refine ⟨?_, s0, hs0le, by simpa using ht0l.1, by simpa using ht0l.2, ?_⟩
                  · simpa using ha01
                  · rw [if_neg hR0]
                    simp only [Nat.cast_zero, zero_sub]
                    have hmod' : ((ℓ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0 := hmod
                    rw [hshift] at hmod'
                    have e : ((ℓ : ℤ) - ((s0 + ℓ : ℕ) : ℤ) - (R : ℤ)) = (-(s0 : ℤ) - (R : ℤ) : ℤ) := by
                      push_cast
                      ring
                    rw [e] at hmod'
                    exact hmod'
              exact hblk0 hblk0'
      have he0 : eCountH b M R k a0 = 0 := by
          rw [eCountH_eq_card b M R k a0 hb hk]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ℓ hℓ
          rw [Finset.mem_range] at hℓ
          have hnb := hnoBlk ℓ hℓ
          dsimp only
          intro hcon
          exact hnb ⟨hcon.1, hcon.2⟩
      rw [if_neg hε]
      rw [he0]
      have hspec0 : (if (decide (a0 = k / b) ||
          (decide (B = 2) && decide (k / b + K0 < k) &&
          decide (a0 = k / b + K0)) ||
          decide (1 ≤ 0)) then (1 : ℤ) else 0) =
          (if a0 = k / b ∨ (B = 2 ∧ k / b + K0 < k ∧
          a0 = k / b + K0) then (1 : ℤ) else 0) := by
              by_cases h1 : a0 = k / b ∨ (B = 2 ∧ k / b + K0 < k ∧ a0 = k / b + K0)
              · have hd : (decide (a0 = k / b) ||
                  (decide (B = 2) && decide (k / b + K0 < k) &&
                  decide (a0 = k / b + K0)) ||
                  decide (1 ≤ 0)) = true := by
                      simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
                      rcases h1 with h | h
                      · exact Or.inl (Or.inl h)
                      · exact Or.inl (Or.inr ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
                rw [if_pos hd, if_pos h1]
              · have hd : ¬ ((decide (a0 = k / b) ||
                  (decide (B = 2) && decide (k / b + K0 < k) &&
                  decide (a0 = k / b + K0)) ||
                  decide (1 ≤ 0)) = true) := by
                      intro hf
                      simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true] at hf
                      rcases hf with (h | ⟨⟨hB2eq, hlt⟩, heq⟩) | h
                      · exact h1 (Or.inl h)
                      · exact h1 (Or.inr ⟨hB2eq, hlt, heq⟩)
                      · omega
                rw [if_neg hd, if_neg h1]
      rw [hspec0]
      -- Eβ - 0 + [Spec] = 1：经 f2_Ebeta_complement 的两析取结算
      have hK0e2 : k / bPart b k = K0 := rfl
      have hcK0 : k / b < K0 := by
        have hle : k / b ≤ K0 := Nat.div_le_div_left (Nat.le_of_dvd hb0 hB) hBpos
        have hne : k / b ≠ K0 := by
          intro hc
          have hBKB : K0 * B = k := by rw [Nat.mul_comm]; exact hmul
          have h1 : (k / b) * B = k := by rw [hc]; exact hBKB
          obtain ⟨u1, hu1⟩ := hB
          have hu1ge : 1 ≤ u1 := by
            rcases Nat.eq_zero_or_pos u1 with h0 | hpos
            · rw [h0, Nat.mul_zero] at hu1; omega
            · exact hpos
          have h2 : (k / b) * b = (k / b) * B * u1 := by
            have hcc := congrArg (fun x => (k / b) * x) hu1
            simpa [mul_assoc] using hcc
          have h3 : (k / b) * b ≤ k := Nat.div_mul_le_self k b
          have h6 : (k / b) * B * u1 = k * u1 := by rw [h1]
          have hle1 : k * u1 ≤ k * 1 := by omega
          have hu1le : u1 ≤ 1 := Nat.le_of_mul_le_mul_left hle1 hk
          have hu1eq : u1 = 1 := by omega
          rw [hu1eq] at hu1
          simp only [Nat.mul_one] at hu1
          have hBl2 : bPart b k ≤ b := by
            have h1' : bPart b k * 1 ≤ b := by omega
            simpa using h1'
          have hBltb : bPart b k < b := by
            obtain ⟨-, h3, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd (show bPart b k ∣ b from ⟨1, by simpa using hu1⟩)
            exact h3
          omega
        exact lt_of_le_of_ne hle hne
      have hcomp := f2_Ebeta_complement b k a0 α0 β0 hb hk hbk hgcd hB ha0 ha0_eq hβ0 hα0
      rw [← hBdef, ← hβs_eq] at hcomp
      have hcond : (if a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k) then (1 : ℤ) else 0)
        = (if a0 = k / b ∨ (B = 2 ∧ k / b + K0 < k ∧ a0 = k / b + K0) then (1 : ℤ) else 0) := by
        by_cases h1 : a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)
        · rw [if_pos h1, if_pos (by
          rcases h1 with h | ⟨hB2eq, heq⟩
          · exact Or.inl h
          · refine Or.inr ⟨hB2eq, by have heq' : a0 = k / b + K0 := heq; omega, heq⟩
          )]


        · rw [if_neg h1, if_neg (by
          rintro (h | ⟨hB2eq, -, heq⟩)
          · exact h1 (Or.inl h)
          · exact h1 (Or.inr ⟨hB2eq, heq⟩))]
      by_cases hsp : a0 = k / b ∨ (B = 2 ∧ k / b + K0 < k ∧ a0 = k / b + K0)
      · rw [if_pos hsp]
        have hcl : (if a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k) then (1 : ℤ) else 0) = 1 := by
          rw [hcond, if_pos hsp]
        rcases hcomp with h | h
        · omega
        · -- 第一项 = 1 与 hsp 给 β0 = βs 矛盾
          have hβeq : β0 = βs := by
            rcases hsp with hsp1 | ⟨hB2eq, -, hmid⟩
            · have hα0eq : α0 = 0 := by
                by_contra hc
                have hge : 1 ≤ α0 := by omega
                have h1 : K0 ≤ α0 * K0 := by
                  rw [Nat.mul_comm]
                  exact Nat.le_mul_of_pos_right K0 hge
                have h2 : a0 = k / b := hsp1
                omega
              have hβa0 : β0 = a0 := by
                rw [ha0', hα0eq]
                simp
              rw [hβa0, hsp1]
              exact hceq
            · have hα01 : α0 = 1 := by
                have h1 : α0 * K0 + β0 = a0 := ha0'.symm
                have hβ0K : β0 < K0 := hβ0
                have hcle : k / b < K0 := hcK0
                have h2 : α0 < 2 := by
                  by_contra hc2
                  push Not at hc2
                  have h3 : 2 * K0 ≤ α0 * K0 := Nat.mul_le_mul_right K0 hc2
                  omega
                have hα0ge : 1 ≤ α0 := by
                    by_contra hc
                    have hα00 : α0 = 0 := by omega
                    rw [hα00, zero_mul, zero_add] at h1
                    have hmid2 : a0 = k / b + K0 := hmid
                    omega
                omega
              have hβ1 : β0 = k / b := by
                  rw [hα01] at ha0'
                  simp only [one_mul] at ha0'
                  have hmid' : a0 = k / b + K0 := hmid
                  omega
              rw [hβ1]
              exact hceq
          rw [if_neg (by omega : ¬ β0 ≠ βs)] at h
          norm_num at h
      · rw [if_neg hsp]
        have hcl : (if a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k) then (1 : ℤ) else 0) = 0 := by
          rw [hcond, if_neg hsp]
        rcases hcomp with h | h
        · omega
        · have hne : β0 ≠ βs := by
            by_contra hc
            rw [if_neg (by omega : ¬ β0 ≠ βs)] at h
            norm_num at h
          rw [if_pos hne, if_neg (by omega)]
          norm_num

/-- `eCountH` 按 `ℓ = 0` 切分(ℕ 等式)：`eCountH = ε0 + E_R^{≥1}`(`L ≥ 2`)。 -/
lemma f2_eCount_split (b M R k a0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hk : 0 < k)
    (hL : 2 ≤ (Nat.digits b k).length) :
    eCountH b M R k a0 =
    (if BlkPf b M R k a0 0 then 1 else 0) +
    ((Finset.range ((Nat.digits b k).length - 1)).filter
    (fun ℓ => BlkPf b M R k a0 ℓ ∧ 1 ≤ ℓ)).card := by
    classical
    have hb0 : 0 < b := by omega
    rw [eCountH_eq_card b M R k a0 hb hk]
    have hpred : ∀ ℓ : ℕ, (fun (ell : ℕ) =>
      let res := a0 / b ^ ell
      1 ≤ res ∧ ∃ s ≤ k, (res + 1) * b ^ s ≤ k ∧ k ≤ res * b ^ (s + 1) ∧
      (if R = 0 then ((ell : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0
      else ((ell : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0)) ℓ ↔ BlkPf b M R k a0 ℓ := by
      intro ℓ
      rfl
    rw [Finset.filter_congr (fun ℓ _ => hpred ℓ)]
    have hpos : 1 ≤ (Nat.digits b k).length - 1 := by omega
    set N := (Nat.digits b k).length - 1 with hNdef
    have hU : Finset.range N = {0} ∪ Finset.Ico 1 N := by
      ext ℓ
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    rw [hU, Finset.filter_union]
    have hdisj : Disjoint (({0} : Finset ℕ).filter (fun ℓ => BlkPf b M R k a0 ℓ))
      (((Finset.Ico 1 N)).filter (fun ℓ => BlkPf b M R k a0 ℓ)) := by
        rw [Finset.disjoint_left]
        intro ℓ hℓ0 hℓ1
        obtain ⟨hZ, -⟩ := Finset.mem_filter.mp hℓ0
        obtain ⟨hI, -⟩ := Finset.mem_filter.mp hℓ1
        simp only [Finset.mem_Ico, Finset.mem_singleton] at hI hZ
        omega
    rw [Finset.card_union_of_disjoint hdisj]
    have hz : (({0} : Finset ℕ).filter (fun ℓ => BlkPf b M R k a0 ℓ)).card =
      (if BlkPf b M R k a0 0 then 1 else 0) := by
      by_cases h0 : BlkPf b M R k a0 0
      · have hset : (({0} : Finset ℕ).filter (fun ℓ => BlkPf b M R k a0 ℓ)) = {0} := by
          rw [Finset.filter_true_of_mem]
          intro ℓ hℓ
          simp only [Finset.mem_singleton] at hℓ
          subst hℓ
          exact h0
        rw [hset, if_pos h0]
        simp
      · have hset : (({0} : Finset ℕ).filter (fun ℓ => BlkPf b M R k a0 ℓ)) = ∅ := by
          rw [Finset.filter_false_of_mem]
          intro ℓ hℓ
          simp only [Finset.mem_singleton] at hℓ
          subst hℓ
          exact h0
        rw [hset, if_neg h0]
        simp
    have hIco : ((Finset.Ico 1 N).filter (fun ℓ => BlkPf b M R k a0 ℓ)) =
      ((Finset.range N).filter (fun ℓ => BlkPf b M R k a0 ℓ ∧ 1 ≤ ℓ)) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h2, h3, h1⟩
      · rintro ⟨h2, h3, h4⟩
        exact ⟨⟨h4, h2⟩, h3⟩
    rw [hz, hIco]
    have hRr : Finset.range N = ({0} ∪ Finset.Ico 1 N) := hU
    rw [← hRr]

/-- L=1 τ₀ 分离(一般候选形)：`res2 % K0 = 0` 时 `qT 0 ≠ qT (b ^ x * k + res2)`。
μ≥1 支复制 `f2_fail_zero_mu` 的桥与选 ℓ 收尾(正文不依赖 L≥2)；
μ=0 支用大 ℓ 扫描(`f2_fail_L1` 第一分量一般化到任意 x)。 -/
lemma f2_fail_zero_L1 (b M R k a0 res2 x : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres2 : res2 < k) (hx : x < M)
    (hβ0 : res2 % (k / bPart b k) = 0)
  (hq : qT b 0 M R k a0 0 = qT b 0 M R k a0 (b ^ x * k + res2)) : False := by
    have hb0 : 0 < b := by omega
    have hM0 : 0 < M := by omega
    obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
    have hBpos : 0 < bPart b k := by omega
    set μ := res2 / (k / bPart b k) with hμdef
    have hres2eq : res2 = 0 + μ * (k / bPart b k) := by
      have e1 : (k / bPart b k) * (res2 / (k / bPart b k)) + res2 % (k / bPart b k) = res2 :=
        Nat.div_add_mod res2 _
      rw [hβ0] at e1
      rw [← e1, hμdef]
      ring
    have hμpos : 1 ≤ μ := by
      by_contra hc
      have hμ0 : μ = 0 := Nat.eq_zero_of_not_pos hc
      rw [hμ0] at hres2eq
      simp only [zero_mul, add_zero] at hres2eq
      have hall0 := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
      rw [hres2eq] at hall0
      have hT0 : (if R = 0 then 1 else R) < M := by split_ifs <;> omega
      obtain ⟨c, hc⟩ := exists_add_mod_eq M x (if R = 0 then 1 else R) hT0
      have hℓmod : (x + (c + M * (a0 + 1))) % M = (if R = 0 then 1 else R) := by
        have e : x + (c + M * (a0 + 1)) = (x + c) + M * (a0 + 1) := by ring
        rw [e]
        have hmod : ((x + c) + M * (a0 + 1)) % M = (x + c) % M := by
          rw [Nat.add_mul_mod_self_left]
        rw [hmod, hc]
      have hbig : a0 < b ^ (c + M * (a0 + 1)) := by
        have h1 : a0 < c + M * (a0 + 1) := by
          have h2 : a0 + 1 ≤ M * (a0 + 1) := Nat.le_mul_of_pos_left _ (by omega)
          omega
        exact lt_trans h1 (Nat.lt_pow_self (by omega))
      have h := hall0 (c + M * (a0 + 1)) a0 hbig
      have hchibx : chi b 0 M (b ^ x) = x := by
        rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
      rw [mem_main_iff b M R k a0 0 (b ^ x) _ a0 hb hk hk (pow_pos hb0 x) hbig] at h
      simp only [inT, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt ha0,
        Nat.div_eq_of_lt ha0, chi_zero, Nat.digits_zero, List.length_nil, Nat.sub_zero,
        Nat.add_zero, hchibx, true_and] at h
      by_cases hR0 : R = 0
      · subst hR0
        simp only [ite_true] at hℓmod
        have h3 := h.mp rfl
        omega
      · simp only [hR0, ↓reduceIte] at hℓmod
        exact hR0 (h.mpr hℓmod).symm
    have hμB : μ < bPart b k := by
      have h1 : μ * (k / bPart b k) ≤ res2 := by rw [hres2eq]; omega
      have h2 : (k / bPart b k) * bPart b k = k := by
        rw [Nat.mul_comm]; exact hmul
      by_contra hc
      push_neg at hc
      have h3 : bPart b k * (k / bPart b k) ≤ μ * (k / bPart b k) :=
        Nat.mul_le_mul_right _ hc
      omega
    have hu1pos : 1 ≤ b / bPart b k :=
      Nat.div_pos (Nat.le_of_dvd hb0 hB) (by omega)
    have hμu1 : 1 ≤ μ * (b / bPart b k) ∧ μ * (b / bPart b k) < b := by
      refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
      have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
      have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) :=
        Nat.mul_lt_mul_right hu1pos |>.mpr hμB
      omega
    have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
    have hchix : chi b 0 M (b ^ x) = x := by
      rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
      -- 候选侧桥：∀ ℓ≥1, a0<b^ℓ ⟹ (inT 候选 ↔ ((x:ℤ)+(ℓ:ℤ)-1)%M = R)
    have hbridge : ∀ ℓ : ℕ, 1 ≤ ℓ → a0 < b ^ ℓ →
      (inT b 0 M R k a0 ((b ^ x * k + res2) * b ^ ℓ + a0) ↔
        ((x : ℤ) + (ℓ : ℤ) - 1) % (M : ℤ) = (R : ℤ)) := by
      intro ℓ hℓ1 hlt
      have hu0 : (0 * b ^ ℓ + a0) / k = 0 := by
        simp only [zero_mul, zero_add]
        exact Nat.div_eq_of_lt ha0
      obtain ⟨-, hu2eq, hpadzD, hlenD⟩ :=
        f2_short_u2 b k 0 ℓ a0 μ hb hk hbk hgcd hB hk hℓ1 hμpos hμu1 hu0
      rw [← hres2eq] at hu2eq
      have hcong : res2 % (k / bPart b k) = 0 % (k / bPart b k) := by
        rw [hβ0, Nat.zero_mod]
      have hmods : (res2 * b ^ ℓ + a0) % k = a0 := by
        have h3 := f2_mod_same b k 0 res2 ℓ a0 hb hk hbk hgcd hB hℓ1 hcong
        rw [h3]
        simp [Nat.mod_eq_of_lt ha0]
      rw [mem_main_iff b M R k a0 res2 (b ^ x) ℓ a0 hb hk hres2 (pow_pos hb0 x) hlt,
        hchix, hu2eq, hmods]
      simp only [true_and]
      have hDlt : μ * (b / bPart b k) * b ^ (ℓ - 1) < b ^ ℓ := by
        have hpow : b ^ ℓ = b * b ^ (ℓ - 1) := by
          obtain ⟨n, hn⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
          rw [hn, pow_succ']
          simp
        rw [hpow]
        exact Nat.mul_lt_mul_right (pow_pos hb0 _) |>.mpr hμu1.2
      have hbr := f2_chi_padz b M ℓ (μ * (b / bPart b k) * b ^ (ℓ - 1)) hb hM0 hDlt
      have hcountD : ((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).count 0 : ℤ) =
          (ℓ : ℤ) - 1 := by
        unfold padz at hpadzD
        rw [hlenD] at hpadzD
        omega
      have hx'mod : (x : ℤ) % (M : ℤ) = (x : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx)
      have hmod_emod : ((((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
          (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
          ((ℓ : ℤ) - 1) % (M : ℤ) := by
        have h1 : ((((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
            (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
            (((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℤ)) % (M : ℤ) := by
          rw [hbr, Int.emod_emod]
        rw [h1, hcountD, hlenD]
        congr 1
        ring
      have hsplit : ((x : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
          ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) % (M : ℤ) =
          ((x : ℤ) % (M : ℤ) + (((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
            (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ) % (M : ℤ)) % (M : ℤ) := by
        rw [show (x : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
            ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ) =
            (x : ℤ) + ((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
              ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) from by ring,
          Int.add_emod]
        congr 2
        rw [Int.natCast_mod, Int.natCast_add, Int.emod_emod]
      constructor
      · intro hacc
        have hcc : (((x + chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
            (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ) =
            (R : ℤ) := by exact_mod_cast hacc
        rw [Int.natCast_mod] at hcc
        push_cast at hcc
        rw [hsplit, hx'mod, hmod_emod] at hcc
        rw [show ((x : ℤ) + (ℓ : ℤ) - 1) = (x : ℤ) + ((ℓ : ℤ) - 1) by ring,
          Int.add_emod, hx'mod]
        exact hcc
      · intro hcc
        have hsp : ((x : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
            ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) % (M : ℤ) =
            (R : ℤ) := by
          rw [show (x : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
              ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ) =
              (x : ℤ) + ((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
                ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) from by ring,
            Int.add_emod, hx'mod]
          have h2 : ((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
              ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) % (M : ℤ) =
              ((ℓ : ℤ) - 1) % (M : ℤ) := by
            have hh := hmod_emod
            rw [Int.natCast_mod, Int.emod_emod] at hh
            push_cast at hh
            exact hh
          rw [h2]
          have h3 : ((x : ℤ) + ((ℓ : ℤ) - 1)) % (M : ℤ) = (R : ℤ) := by
            have hh := hcc
            rwa [show (x : ℤ) + (ℓ : ℤ) - 1 = (x : ℤ) + ((ℓ : ℤ) - 1) by ring] at hh
          nth_rewrite 1 [← hx'mod]
          rw [← Int.add_emod]
          exact h3
        have hcast : (((x + chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
            (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ) =
            (R : ℤ) := by
          rw [Int.natCast_mod]
          push_cast
          exact hsp
        exact_mod_cast hcast
      -- τ 侧成员 ⟺ R=0（e=a0、u=0）
    have htau : ∀ ℓ : ℕ, a0 < b ^ ℓ →
      (inT b 0 M R k a0 (0 * b ^ ℓ + a0) ↔ R = 0) := by
      intro ℓ hlt
      rw [mem_transient_iff]
      simp only [zero_mul, zero_add, Nat.mod_eq_of_lt ha0, Nat.div_eq_of_lt ha0, chi_zero]
      exact ⟨fun h => h.2.symm, fun h => by simp [h]⟩
      -- 选 ℓ
    have hT0 : (if R = 0 then 0 else (R + 1) % M) < M := by
      split_ifs with hRz
      · omega
      · exact Nat.mod_lt _ hM0
    obtain ⟨T, hT⟩ := exists_add_mod_eq M x (if R = 0 then 0 else (R + 1) % M) hT0
    set ℓ := T + M * (a0 + 1) with hℓdef
    have hℓ1 : 1 ≤ ℓ := by
      have h1 : 0 < M * (a0 + 1) := Nat.mul_pos hM0 (by omega)
      omega
    have hbig : a0 < b ^ ℓ := by
      have h1 : a0 + 1 ≤ M * (a0 + 1) := Nat.le_mul_of_pos_left _ hM0
      have h2 : ℓ < a0 + 1 + M * (a0 + 1) ∨ a0 + 1 ≤ ℓ := by omega
      have h3 : (2:ℕ) ^ (a0 + 1) ≤ b ^ (a0 + 1) := Nat.pow_le_pow_left hb _
      have h4 : a0 + 1 < 2 ^ (a0 + 1) := Nat.lt_two_pow_self
      have h5 : b ^ (a0 + 1) ≤ b ^ ℓ := Nat.pow_le_pow_right hb0 (by omega)
      omega
    have hℓmod : (x + ℓ) % M = (if R = 0 then 0 else (R + 1) % M) := by
      rw [hℓdef, ← Nat.add_assoc, Nat.add_mul_mod_self_left, hT]
    have hmem := hall ℓ a0 hbig
    rw [htau ℓ hbig, hbridge ℓ hℓ1 hbig] at hmem
    by_cases hR0 : R = 0
    · subst hR0
      simp only [ite_true] at hℓmod
      have hMT := hmem.mp rfl
      -- hMT: ((x:ℤ)+(ℓ:ℤ)-1)%M = 0；hℓmod: (x+ℓ)%M=0 ⟹ -1 ≡ 0 ⟹ 1 ≡ 0 [ZMOD M]，M≥2 矛盾
      have h1 : (((x : ℤ) + (ℓ : ℤ) - 1)) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := hMT
      have hcast : ((x : ℤ) + (ℓ : ℤ)) % (M : ℤ) = (0 : ℤ) := by
        have h1n : (((x + ℓ : ℕ) : ℤ)) % (M : ℤ) = 0 := by
          rw [← Int.natCast_mod, hℓmod]
          simp
        push_cast at h1n
        exact h1n
      have h2 : ((x : ℤ) + (ℓ : ℤ)) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := hcast
      have h3 := Int.ModEq.sub h2 h1
      have e : ((x : ℤ) + (ℓ : ℤ)) - ((x : ℤ) + (ℓ : ℤ) - 1) = (1 : ℤ) := by ring
      rw [e] at h3
      have h4 : ((1 : ℤ)) % (M : ℤ) = (0 : ℤ) := h3
      have h5 : (1 : ℤ) % (M : ℤ) = 1 :=
        Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < M))
      omega
    · simp only [hR0, ↓reduceIte] at hℓmod
      have hτF : ¬ (R = 0) := hR0
      have hMF : ¬ (((x : ℤ) + (ℓ : ℤ) - 1) % (M : ℤ) = (R : ℤ)) :=
        fun h => hτF (hmem.mpr h)
      apply hMF
      -- (x+ℓ)%M=(R+1)%M ⟹ (x+ℓ)≡R+1 ⟹ (x+ℓ-1)≡R
      have hcast : ((x : ℤ) + (ℓ : ℤ)) ≡ ((R : ℤ) + 1) [ZMOD (M : ℤ)] := by
        have h1n : ((x + ℓ : ℕ) : ℤ) % (M : ℤ) = (((R + 1) % M : ℕ) : ℤ) := by
          rw [← Int.natCast_mod, hℓmod]
        show (((x : ℤ) + (ℓ : ℤ)) % (M : ℤ)) = (((R : ℤ) + 1) % (M : ℤ))
        rw [← Nat.cast_add, h1n, Int.natCast_mod, Int.natCast_add, Int.natCast_one]
      have h2 := Int.ModEq.sub_right (1 : ℤ) hcast
      have e : ((x : ℤ) + (ℓ : ℤ)) - 1 ≡ ((R : ℤ) + 1) - 1 [ZMOD (M : ℤ)] := h2
      have e2 : ((R : ℤ) + 1) - 1 = (R : ℤ) := by ring
      rw [e2] at e
      have hRmodZ : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
        Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
      rw [Int.ModEq, hRmodZ] at e
      have e3 : ((x : ℤ) + (ℓ : ℤ) - 1) = ((x : ℤ) + (ℓ : ℤ)) - 1 := by ring
      rw [e3]
      exact e
        
        

/-- L=1 同层合并(一般化 `f2_fail_L1` 第二分量)：res≥1 时 `qT res = qT (b ^ 0 * k + res)`。 -/
lemma f2_merge_L1 (b M R k a0 res : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres1 : 1 ≤ res)
    (hL1 : (Nat.digits b k).length = 1) :
    qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ 0 * k + res) := by
  classical
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  -- res 的档位在 L=1 下必为 0
  have hstair : stairH b res k = some 0 := by
    have hsome : stairH b res k ≠ none := by
      intro hn
      obtain ⟨t, ht1, htL, hreq⟩ :=
        (stairH_none_iff_prefix b k res hb hbk hres1 hres).mp hn
      rw [hL1] at htL
      omega
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hsome
    obtain ⟨hl, hr⟩ := (stairH_eq_some_iff b res k s hb hres1 hres).mp hs
    have hs0 : s = 0 := by
      by_contra hsne
      have hs1 : 1 ≤ s := by omega
      have hbs : b ≤ b ^ s := by
        calc b = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ s := Nat.pow_le_pow_right hb0 hs1
      have h1 : 2 * b ≤ (res + 1) * b ^ s := by
        calc 2 * b ≤ (res + 1) * b := Nat.mul_le_mul_right b (by omega)
          _ ≤ (res + 1) * b ^ s := Nat.mul_le_mul_left _ hbs
      have hkb : k < b := by
        have h1 : k < b ^ 1 := by
          by_contra hc
          push_neg at hc
          have h2 : 2 ≤ (Nat.digits b k).length := by
            by_contra hh
            push_neg at hh
            have hle : (Nat.digits b k).length ≤ 1 := by omega
            have hlt : k < b ^ 1 := (Nat.digits_length_le_iff (show 1 < b by omega) k).mp hle
            simp at hlt
            simp only [pow_one] at hc
            omega
          omega
        simpa using h1
      omega
    rw [hs0] at hs
    exact hs
  obtain ⟨ht1, ht2⟩ := (stairH_eq_some_iff b res k 0 hb hres1 hres).mp hstair
  rw [qT_eq_iff b 0 M R k a0 _ _ hb]
  intro ℓ e he
  rcases Nat.lt_or_ge 0 ℓ with hlong | hshort
  · exact f2_long b M R k a0 res 0 0 ℓ e hb hM0 hk ha0 hres ht1 ht2 (by simp) (by omega) hlong he
  · have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    have he0 : e = 0 := by simpa using he
    subst he0
    simp only [pow_zero, Nat.mul_one, Nat.add_zero, Nat.one_mul]
    obtain ⟨hT, hMn⟩ := f2_ell0 b M R k a0 res res 0 hb hk hres hres (by omega)
    simp only [pow_zero, Nat.one_mul] at hMn
    rw [hT, hMn]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.symm⟩

/-- R≠0 下两过滤器相等桥(ℕ 基数)：`(R≠0→1≤ℓ)` 在 R≠0 时蕴含 `1≤ℓ`，反之显然。 -/
lemma f2_Ege_eq_of_Rne (b M R k a0 : ℕ) (hR0 : R ≠ 0) :
    ((Finset.range ((Nat.digits b k).length - 1)).filter
    (fun ℓ => BlkPf b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ))).card =
    ((Finset.range ((Nat.digits b k).length - 1)).filter
    (fun ℓ => BlkPf b M R k a0 ℓ ∧ 1 ≤ ℓ)).card := by
  classical
  congr 1
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3 hR0⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun _ => h3⟩

/-- c 支蕴含 `β0 = β*`（单向桥）：`a0 = k/b` 或 `B=2 ∧ a0 = k/b+K0` 时 `β0 = β*`。
（反向假：`B≥3, α0=2` 时 `β0=β*` 但无 c 支，由互补引理第二项覆盖。） -/
lemma f2_beta_eq_of_cspec (b M R k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k) :
    (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)) →
    β0 = (k / bPart b k - 1) / (b / bPart b k) := by
  obtain ⟨-, -, -, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hK0pos : 0 < k / bPart b k := hK0ge
  have hceq : k / b = (k / bPart b k - 1) / (b / bPart b k) :=
    nc_c_eq_beta_star b k hb hk hbk hgcd hB
  have hcK0 : k / b < k / bPart b k := by
    have hle : k / b ≤ k / bPart b k := Nat.div_le_div_left (Nat.le_of_dvd (by omega) hB) (by omega)
    have hne : k / b ≠ k / bPart b k := by
      intro hc
      have hBKB : (k / bPart b k) * bPart b k = k := by
        rw [Nat.mul_comm]; exact hmul
      have h1 : (k / b) * bPart b k = k := by rw [hc]; exact hBKB
      obtain ⟨u1, hu1⟩ := hB
      have hu1ge : 1 ≤ u1 := by
        rcases Nat.eq_zero_or_pos u1 with h0 | hpos
        · rw [h0, Nat.mul_zero] at hu1; omega
        · exact hpos
      have h2 : (k / b) * b = (k / b) * bPart b k * u1 := by
        have hcc := congrArg (fun x => (k / b) * x) hu1
        simpa [mul_assoc] using hcc
      have h3 : (k / b) * b ≤ k := Nat.div_mul_le_self k b
      have h6 : (k / b) * bPart b k * u1 = k * u1 := by rw [h1]
      have hle : k * u1 ≤ k * 1 := by
        have e1 : k * u1 = (k / b) * b := h6.symm.trans h2.symm
        omega
      have hu1le : u1 ≤ 1 := Nat.le_of_mul_le_mul_left hle hk
      have hu1eq : u1 = 1 := by omega
      rw [hu1eq] at hu1
      simp only [Nat.mul_one] at hu1
      have hBl2 : bPart b k ≤ b := by
        omega
      have hBltb : bPart b k < b := by
        obtain ⟨-, h3, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd (show bPart b k ∣ b from ⟨1, by simpa using hu1⟩)
        exact h3
      omega
    exact lt_of_le_of_ne hle hne
  intro hsp
  have hβeq2 : β0 = k / b := by
    rcases hsp with h1 | ⟨hB2eq, h1⟩
    · have hα0z : α0 = 0 := by
        rcases Nat.eq_zero_or_pos α0 with h0 | hpos
        · exact h0
        · have hsum : α0 * (k / bPart b k) + β0 = a0 := ha0_eq.symm
          have hge : (k / bPart b k) ≤ α0 * (k / bPart b k) := by
            have h := Nat.mul_le_mul_right (k / bPart b k) hpos
            simpa using h
          omega
      rw [ha0_eq, hα0z, zero_mul, zero_add] at h1
      exact h1
    · have hα1 : α0 = 1 := by
        have hsum : α0 * (k / bPart b k) + β0 = a0 := ha0_eq.symm
        have hge : α0 * (k / bPart b k) ≤ a0 := by omega
        have hlt2 : a0 < (k / bPart b k) * 2 := by
          rw [h1]
          omega
        have hαge1 : 1 ≤ α0 := by
          by_contra hc
          have hα0z : α0 = 0 := by omega
          rw [hα0z, zero_mul, zero_add] at hsum
          have hge : k / bPart b k ≤ a0 := by rw [h1]; exact Nat.le_add_left _ _
          omega
        have hαlt2 : α0 < 2 := by
          by_contra hc2
          have hc2' : 2 ≤ α0 := by omega
          have hge2 : (k / bPart b k) * 2 ≤ α0 * (k / bPart b k) := by
            have h := Nat.mul_le_mul_right (k / bPart b k) hc2'
            rwa [Nat.mul_comm 2 (k / bPart b k)] at h
          omega
        omega
      rw [ha0_eq, hα1, one_mul] at h1
      have h2 : (k / bPart b k) + β0 = (k / b) + (k / bPart b k) := h1
      omega
  rw [hβeq2]
  exact hceq

lemma f2_main_L1_le2 (b M R k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k)
    (hL1 : (Nat.digits b k).length = 1) :
    Nat.card (Set.range (fun p : Fin k × Fin M =>
      qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val))) ≤
    M * (k / bPart b k + 1) + (if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) ∨ (1 ≤ α0 ∧ 3 ≤ bPart b k) then 1 else 0) := by
  have hb0 : 0 < b := by omega
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set u1 := b / B with hu1def
  set βs := (K0 - 1) / u1 with hβsdef
  have hβs_eq : βs = (k / bPart b k - 1) / (b / bPart b k) := by
    rw [hβsdef, hK0def, hu1def, hBdef]
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < B := by omega
  have hM0 : 0 < M := by omega
  have hK0pos : 0 < K0 := by omega
  have hk_eq : k = B * K0 := hmul.symm
  have hK0lek : K0 ≤ k := by
    rw [hk_eq]; exact Nat.le_mul_of_pos_left K0 hBpos
  have hbk_le : ¬ b ≤ k := by
    intro hle
    have h1 : k < b ^ 1 := by
      by_contra hc
      push_neg at hc
      have h2 : 2 ≤ (Nat.digits b k).length := by
        by_contra hh
        push_neg at hh
        have hlen : (Nat.digits b k).length ≤ 1 := by omega
        have hlt : k < b ^ 1 := (Nat.digits_length_le_iff (show 1 < b by omega) k).mp hlen
        simp at hlt
        simp only [pow_one] at hc
        omega
      omega
    simp at h1
    omega
  have hk_lt_b : k < b := by
    have h1 : k < b ^ 1 := by
      by_contra hc
      push_neg at hc
      have h2 : 2 ≤ (Nat.digits b k).length := by
        by_contra hh
        push_neg at hh
        have hle : (Nat.digits b k).length ≤ 1 := by omega
        have hlt : k < b ^ 1 := (Nat.digits_length_le_iff (show 1 < b by omega) k).mp hle
        simp at hlt
        simp only [pow_one] at hc
        omega
      omega
    simpa using h1
  have hK0_lt_u1 : K0 < u1 := by
    have h1 : B * K0 < B * u1 := by
      have hb_eq2 : b = B * u1 := (Nat.mul_div_cancel' hB).symm
      omega
    exact (Nat.mul_lt_mul_left hBpos).mp h1
  have hβs0 : βs = 0 := by
    rw [hβsdef]
    exact Nat.div_eq_of_lt (by omega)
  have hβsK0 : βs < K0 := by
    have hu1pos : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
    have h1 : βs * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
    have h2 : βs ≤ βs * u1 := Nat.le_mul_of_pos_right βs (by omega)
    omega
  set α1 : ℕ := if α0 = 1 then 0 else 1 with hα1def
  have hα1B : α1 < B := by
    rw [hα1def]; split_ifs <;> omega
  have hα1ne : α1 ≠ α0 := by
    rw [hα1def]; split_ifs with h <;> omega
  set astar : ℕ := if α0 = 1 ∧ 3 ≤ B then 2 else 1 with hastardef
  have hastarB : astar + 1 ≤ B := by
    rw [hastardef]; split_ifs with h
    · omega
    · omega
  have hres_lt : ∀ α β : ℕ, α < B → β < K0 → α * K0 + β < k := by
    intro α β hα hβ
    have h1 : α * K0 + β < (α + 1) * K0 := by
      have e : (α + 1) * K0 = α * K0 + K0 := by ring
      rw [e]; omega
    have h2 : (α + 1) * K0 ≤ B * K0 := Nat.mul_le_mul_right K0 (by omega)
    rw [hk_eq]; exact lt_of_lt_of_le h1 h2
  have hres_mod : ∀ α β : ℕ, β < K0 → (α * K0 + β) % K0 = β := by
    intro α β hβ
    rw [show α * K0 + β = β + K0 * α by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
  -- arep 与 res1
  set arep : ℕ → ℕ := fun β => if β = βs then 0 else if β = β0 then α1 else 1 with harepdef
  have harepB : ∀ β, β < K0 → arep β < B := by
    intro β hβ
    rw [harepdef]; simp only
    split_ifs <;> omega
  set res1 : Fin K0 × Fin M → ℕ := fun p => arep p.1.val * K0 + p.1.val with hres1def
  have hres1_lt : ∀ p : Fin K0 × Fin M, res1 p < k := by
    intro p
    exact hres_lt _ _ (harepB _ p.1.isLt) p.1.isLt
  have hres1_mod : ∀ p : Fin K0 × Fin M, (res1 p) % K0 = p.1.val := by
    intro p
    exact hres_mod _ _ p.1.isLt
  -- Ψ 标签与满射
  classical
  set cond : Prop := β0 ≠ βs ∨ (1 ≤ α0 ∧ 3 ≤ B) with hconddef
  set gβ : ℕ → ℕ := fun β => β * b / k with hgβdef
  have hgβ_mem : ∀ β : ℕ, β < K0 → gβ β ∈ layerI b k β := by
    intro β hβ
    rw [layerI, Finset.mem_Icc]
    constructor
    · exact le_refl _
    · apply Nat.div_le_div_right
      omega
  set xv : Fin K0 × Fin M → ℕ := fun p =>
    (p.2.val + 2 * M - (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat) % M with hxvdef
  have hxvlt : ∀ p : Fin K0 × Fin M, xv p < M := fun p => Nat.mod_lt _ hM0
  set resS : Fin M → ℕ := fun v => astar * K0 + βs with hresSdef
  have hresS_lt : ∀ v : Fin M, resS v < k := fun v => hres_lt astar βs (by omega) hβsK0
  have hresS_mod : ∀ v : Fin M, (resS v) % K0 = βs := fun v => hres_mod astar βs hβsK0
  -- Smain 与 Ψ
  set Smain : Set (Set (List (Fin b))) := Set.range (fun p : Fin k × Fin M =>
    qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) with hSdef
  set T := (Fin K0 × Fin M) ⊕ Fin M ⊕ (if cond then Unit else PEmpty) with hTdef
  haveI : Fintype T := by
    rw [hTdef]
    split_ifs <;> infer_instance
  set Ψv : (Fin K0 × Fin M) → ℕ := fun p => b ^ (xv p) * k + res1 p with hΨ1def
  set Ψ : T → Smain := fun t => match t with
    | Sum.inl p => ⟨qT b 0 M R k a0 (Ψv p),
        ⟨(⟨res1 p, hres1_lt p⟩, ⟨xv p, hxvlt p⟩), by rw [hΨ1def]⟩⟩
    | Sum.inr (Sum.inl v) => ⟨qT b 0 M R k a0 (b ^ v.val * k + resS v),
        ⟨(⟨resS v, hresS_lt v⟩, ⟨v.val, v.isLt⟩), rfl⟩⟩
    | Sum.inr (Sum.inr u) => if h : cond then
        ⟨qT b 0 M R k a0 (b ^ R * k + a0),
          ⟨(⟨a0, ha0⟩, ⟨R, hR⟩), rfl⟩⟩
      else (by rw [if_neg h] at u; exact PEmpty.elim u) with hΨdef
  -- win 值表在本件的实例
  have hu1ge : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  have hb_eq : b = B * u1 := (Nat.mul_div_cancel' hB).symm
  have hwin_L1 : ∀ (β α' g : ℕ), β < K0 → α' < B → g ∈ layerI b k β →
      padz b (α' * u1 + g) = (if α' = 0 ∧ g = 0 then (1 : ℤ) else 0) := by
    intro β α' g hβ hα' hg
    obtain ⟨hg_lo, hg_hi⟩ := Finset.mem_Icc.mp hg
    exact f2_L1_window_const b k B K0 u1 α' β g hb hBpos hk_eq hb_eq hα' hβ hu1ge hg_lo hg_hi
  have hwin_hi : ∀ (β α' g : ℕ), βs < β → β < K0 → α' < B → g ∈ layerI b k β →
      padz b (α' * u1 + g) = 0 := by
    intro β α' g hgt hβ hα' hg
    have h := hwin_L1 β α' g hβ hα' hg
    have hg1 : 1 ≤ g := by
      have h1 : β * b / k ≤ g := (Finset.mem_Icc.mp hg).1
      have h2 : 1 ≤ β * b / k := by
        rw [hβs0] at hgt
        have h3 : k ≤ β * b := by
          calc k ≤ b := hk_lt_b.le
            _ = 1 * b := (Nat.one_mul b).symm
            _ ≤ β * b := Nat.mul_le_mul_right b (by omega)
        exact Nat.div_pos h3 hk
      omega
    simp only [show ¬ (α' = 0 ∧ g = 0) by omega, ↓reduceIte] at h
    exact h
  have hwin_star : ∀ (α' g : ℕ), α' < B → g ∈ layerI b k βs →
      padz b (α' * u1 + g) = if (α' = 0 ∧ g = 0) then 1 else 0 := by
    intro α' g hα' hg
    exact hwin_L1 βs α' g hβsK0 hα' hg
  have hI_lo : ∀ β : ℕ, β < βs → ∀ g ∈ layerI b k β, g = 0 := by
    intro β hβlt g hg
    rw [hβs0] at hβlt
    omega
  have hgβ_star : gβ βs = 0 := by
    rw [hgβdef]
    simp only
    apply Nat.div_eq_of_lt
    have h1 : βs * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
    have h2 : βs * b ≤ βs * u1 * B := by
      have hBu1 : B * u1 = b := Nat.mul_div_cancel' hB
      have e : βs * b = (βs * u1) * B := by rw [← hBu1]; ring
      rw [e]
    have h3 : βs * b < k := by
      rw [hβs0]
      simp [hk]
    exact h3
  -- xv 首分量：(xv + padz(arep·u1+gβ))%M = v
  have hxv_win : ∀ p : Fin K0 × Fin M,
      (((xv p : ℕ) : ℤ) + padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) =
        (p.2.val : ℤ) := by
    intro p
    have htab := hwin_L1 p.1.val (arep p.1.val) (gβ p.1.val) p.1.isLt (harepB _ p.1.isLt) (hgβ_mem _ p.1.isLt)
    have hpad01 : padz b (arep p.1.val * u1 + gβ p.1.val) = 0 ∨
        padz b (arep p.1.val * u1 + gβ p.1.val) = 1 := by
      by_cases hc : arep p.1.val = 0 ∧ gβ p.1.val = 0
      · rw [htab, if_pos hc]; exact Or.inr rfl
      · rw [htab, if_neg hc]; exact Or.inl rfl
    have htcast : ((padz b (arep p.1.val * u1 + gβ p.1.val)).toNat : ℤ) =
        padz b (arep p.1.val * u1 + gβ p.1.val) := by
      rcases hpad01 with h | h <;> rw [h] <;> simp
    have hxvlt' : xv p < M := hxvlt p
    have h1 : (((xv p : ℕ) : ℤ)) % (M : ℤ) = ((p.2.val : ℤ) + 2 * (M : ℤ) -
        padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      simp only [hxvdef]
      rw [Int.natCast_mod]
      have h2 : (((p.2.val + 2 * M - (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat) : ℕ) : ℤ) =
          (p.2.val : ℤ) + 2 * (M : ℤ) - ((padz b (arep p.1.val * u1 + gβ p.1.val)).toNat : ℤ) := by
        have hle : (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat ≤ p.2.val + 2 * M := by
          rw [← htcast]
          have h3 : (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat ≤ 1 := by
            rcases hpad01 with h | h <;> rw [h] <;> simp
          omega
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [h2, htcast, Int.emod_emod]
    have h2 : ((xv p : ℤ)) % (M : ℤ) =
        ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      rw [h1]
      have h3 : (2 * (M : ℤ)) % (M : ℤ) = 0 := by simp
      have h4 : ((p.2.val : ℤ) + 2 * (M : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) =
          ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) + 2 * (M : ℤ) := by ring
      rw [h4, Int.add_emod, h3]
      simp
    have h3 : (((xv p : ℕ) : ℤ) + padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) =
        ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val) +
          padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      rw [Int.add_emod, h2, ← Int.add_emod]
    have h4 : (p.2.val : ℤ) % (M : ℤ) = (p.2.val : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast p.2.isLt)
    rw [h3]
    have h5 : (p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val) +
        padz b (arep p.1.val * u1 + gβ p.1.val) = (p.2.val : ℤ) := by ring
    rw [h5, h4]
  -- xv 的 ℕ 模算：padz=1 支 ((v+2M-1)%M) 的值
  have hxv_eq : ∀ (v t : ℕ), t ≤ 1 → v < M →
      ((v + 2 * M - t) % M) = (v + M - t) % M := by
    intro v t ht hv
    rw [show v + 2 * M - t = (v + M - t) + M by omega, Nat.add_mod_right]
  -- 满射
  have hsurj : ∀ y : Smain, ∃ t, Ψ t = y := by
    rintro ⟨y, ⟨⟨rres, hresr⟩, ⟨xr, hxr⟩⟩, rfl⟩
    -- Ψval 解包需要res/xr形：y = qT (b^xr·k+rres)
    by_cases hacc : rres = a0 ∧ xr = R
    · obtain ⟨hr0, hx0⟩ := hacc
      simp only [hr0, hx0]
      by_cases hcond : cond
      · refine ⟨Sum.inr (Sum.inr (if_pos hcond ▸ ())), ?_⟩
        apply Subtype.ext
        simp only [hΨdef, hcond, ↓reduceIte]
        rfl
      · -- ¬cond：α0=0∧β0=βs 或 (α0≥1∧B=2∧β0=βs)
        rw [hconddef] at hcond
        push Not at hcond
        obtain ⟨hβ0eq, hαB⟩ := hcond
        by_cases hα00 : α0 = 0
        · subst hα00
          have hβ0s : β0 = βs := hβ0eq
          subst hβ0s
          refine ⟨Sum.inl (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩), ?_⟩
          have hxvp : xv (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩) = R := by
            have h1 : xv (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩) =
                ((R + 1) % M + 2 * M - 1) % M := by
              rw [hxvdef]
              simp only [hgβ_star, harepdef, ↓reduceIte, zero_mul, zero_add, nc_padz_zero b hb]
              simp
            rw [h1, hxv_eq ((R + 1) % M) 1 (by omega) (Nat.mod_lt _ hM0)]
            by_cases hlt : R + 1 < M
            · rw [Nat.mod_eq_of_lt hlt,
                show R + 1 + M - 1 = (R + 1 - 1) + M by omega,
                Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_eq_of_lt hR]
            · have hReq : R + 1 = M := by omega
              have h3 : (R + 1) % M = 0 := by rw [hReq, Nat.mod_self]
              rw [h3]
              have e : 0 + M - 1 = R := by omega
              rw [e, Nat.mod_eq_of_lt (by omega)]
          have hres1p : res1 (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩) = βs := by
            simp [hres1def, harepdef]
          apply Subtype.ext
          simp only [hΨdef, hΨ1def, hxvp, hres1p, ha0_eq]
          simp
        · -- α0≥1、B=2、β0=βs、astar=1=α0
          have hα01ge : 1 ≤ α0 := by omega
          have hB2 : B = 2 := by omega
          have hα01 : α0 = 1 := by omega
          have hβ0s : β0 = βs := by omega
          subst hα01
          subst hβ0s
          refine ⟨Sum.inr (Sum.inl ⟨R, hR⟩), ?_⟩
          apply Subtype.ext
          show qT b 0 M R k a0 (b ^ R * k + resS ⟨R, hR⟩) =
            qT b 0 M R k a0 (b ^ R * k + a0)
          simp only [hresSdef, hastardef]
          rw [if_neg (by omega : ¬ (True ∧ 3 ≤ B))]
          simp [ha0_eq]
    · -- 非 acc
      set β := rres % K0 with hβdef
      set α := rres / K0 with hαdef
      have hK0eq : (k / bPart b k) = K0 := rfl
      have hrres : rres = α * K0 + β := by
        have h := (Nat.div_add_mod rres K0).symm
        rw [Nat.mul_comm] at h
        exact h
      have hβlt : β < K0 := Nat.mod_lt _ hK0pos
      have hαB : α < B := by
        have h1 : α * K0 ≤ rres := by rw [hrres]; omega
        have h2 : K0 * B = k := by
          rw [Nat.mul_comm]
          exact hmul
        by_contra hc
        push Not at hc
        have h3 : B * K0 ≤ α * K0 := Nat.mul_le_mul_right _ hc
        omega
      by_cases hβs : β = βs
      · rw [hβs] at hrres
        by_cases hα0 : α = 0
        · rw [hα0] at hrres
          -- F1 (βs, (x+1)%M)
          refine ⟨Sum.inl (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩), ?_⟩
          have hxvp : xv (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩) = xr := by
            have h1 : xv (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩) =
                ((xr + 1) % M + 2 * M - 1) % M := by
              rw [hxvdef]
              simp only [hgβ_star, harepdef, ↓reduceIte, zero_mul, zero_add, nc_padz_zero b hb]
              simp
            rw [h1, hxv_eq ((xr + 1) % M) 1 (by omega) (Nat.mod_lt _ hM0)]
            by_cases hlt : xr + 1 < M
            · rw [Nat.mod_eq_of_lt hlt,
                show xr + 1 + M - 1 = (xr + 1 - 1) + M by omega,
                Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_eq_of_lt hxr]
            · have hReq : xr + 1 = M := by omega
              have h3 : (xr + 1) % M = 0 := by rw [hReq, Nat.mod_self]
              rw [h3]
              have e : 0 + M - 1 = xr := by omega
              rw [e, Nat.mod_eq_of_lt hxr]
          have hres1p : res1 (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩) = βs := by
            simp [hres1def, harepdef]
          apply Subtype.ext
          simp only [hΨdef, hΨ1def, hxvp, hres1p]
          rw [hrres]
          simp
        · -- FS (xr)
          have hα1' : 1 ≤ α := Nat.pos_of_ne_zero hα0
          refine ⟨Sum.inr (Sum.inl ⟨xr, hxr⟩), ?_⟩
          apply Subtype.ext
          simp only [hΨdef, hresSdef]
          -- 目标 qT 等：经 nc_window_eq_iff（win 两分量 padz=0、acc 同假或同元）
          rw [nc_window_eq_iff_qT_eq_main b M R k a0 (astar * K0 + βs) rres xr xr astar α βs βs
            hb hM hR hk hbk hgcd hB ha0 (hres_lt astar βs (Nat.lt_of_succ_le hastarB) hβsK0) hresr hxr hxr
            rfl hrres hβsK0 hβsK0 (Nat.lt_of_succ_le hastarB) hαB]
          refine ⟨rfl, ?_, ?_⟩
          · intro g hg
            rw [hwin_star astar g (Nat.lt_of_succ_le hastarB) hg, hwin_star α g hαB hg,
              if_neg (by rw [hastardef]; split_ifs <;> simp : ¬ (astar = 0 ∧ g = 0)),
              if_neg (by omega : ¬ (α = 0 ∧ g = 0))]
          · -- acc 同：目标非 acc；Ψ 元 astar·K0+βs：=a0 仅当不可达支
            constructor
            · rintro ⟨h1, h2⟩
              exfalso
              apply hacc
              have h3 : β0 = βs := by
                have h4 : (astar * K0 + βs) % K0 = a0 % K0 := by rw [h1]
                rw [hres_mod astar βs hβsK0, ha0_eq, hres_mod α0 β0 hβ0] at h4
                exact h4.symm
              have h5 : astar = α0 := by
                have h6 : astar * K0 = α0 * K0 := by
                  have e1 : a0 = α0 * K0 + βs := by rw [ha0_eq, h3]
                  omega
                exact Nat.mul_right_cancel hK0pos h6
              have hB2ge : 2 ≤ B := hB2
              have hα01 : α0 = 1 := by
                rw [hastardef] at h5
                split_ifs at h5 with hc
                · exact hc.1
                · omega
              have hB2 : B = 2 := by
                by_cases hc : α0 = 1 ∧ 3 ≤ B
                · exfalso
                  rw [hastardef, if_pos hc] at h5
                  have hα01' : α0 = 1 := hc.1
                  omega
                · have hα01 : α0 = 1 := by
                    rw [hastardef, if_neg hc] at h5
                    exact h5.symm
                  have hB3 : B < 3 := by
                    by_contra hc3
                    exact hc ⟨hα01, by omega⟩
                  omega
              have hα2 : α < 2 := by
                rw [hB2] at hαB
                exact hαB
              have hα1 : α = 1 := by omega
              have hαeq : α = α0 := hα1.trans hα01.symm
              refine ⟨?_, h2⟩
              rw [hrres, ha0_eq, hαeq, ← h3]
            · rintro ⟨h1, h2⟩
              exact absurd ⟨h1, h2⟩ hacc
      · -- β ≠ βs：F1 (β, v)
        set v := (xr + (padz b (α * u1 + gβ β)).toNat) % M with hvdef
        have hvlt : v < M := Nat.mod_lt _ hM0
        refine ⟨Sum.inl (⟨β, hβlt⟩, ⟨v, hvlt⟩), ?_⟩
        have hres1p : res1 (⟨β, hβlt⟩, ⟨v, hvlt⟩) = arep β * K0 + β := rfl
        apply Subtype.ext
        simp only [hΨdef, hΨ1def, hres1p]
        rw [nc_window_eq_iff_qT_eq_main b M R k a0 (arep β * K0 + β) rres
          (xv (⟨β, hβlt⟩, ⟨v, hvlt⟩)) xr (arep β) α β β
          hb hM hR hk hbk hgcd hB ha0 (hres_lt _ _ (harepB _ hβlt) hβlt) hresr
          (hxvlt _) hxr rfl hrres hβlt hβlt (harepB _ hβlt) hαB]
        refine ⟨rfl, ?_, ?_⟩
        · intro g hg
          -- ((xv:ℤ)+padz(arep·u1+g))%M = ((xr:ℤ)+padz(α·u1+g))%M 分 β>βs / β<βs
          rcases lt_or_gt_of_ne hβs with hlt | hgt
          · rw [hβs0] at hlt
            omega
          · -- β > βs：padz 全 0
            rw [hwin_hi β (arep β) g hgt hβlt (harepB _ hβlt) hg,
              hwin_hi β α g hgt hβlt hαB hg]
            simp only [add_zero]
            have h1 := hxv_win (⟨β, hβlt⟩, ⟨v, hvlt⟩)
            rw [hwin_hi β (arep β) (gβ β) hgt hβlt (harepB _ hβlt) (hgβ_mem β hβlt)] at h1
            simp only [add_zero] at h1
            have h2 : ((xr : ℤ)) = (v : ℤ) := by
              have hvxr : v = xr := by
                rw [hvdef, hwin_hi β α (gβ β) hgt hβlt hαB (hgβ_mem β hβlt)]
                simp [Nat.mod_eq_of_lt hxr]
              rw [hvxr]
            rw [h1, h2, Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le v)
              (by exact_mod_cast hvlt)]
        · -- acc 同假
          constructor
          · rintro ⟨h1, h2⟩
            exfalso
            apply hacc
            have h3 : β0 = β := by
              have h4 : (arep β * K0 + β) % K0 = a0 % K0 := by rw [h1]
              rw [hres_mod (arep β) β hβlt, ha0_eq, hres_mod α0 β0 hβ0] at h4
              exact h4.symm
            have h4 : arep β = α0 := by
              have h5 : (arep β * K0 + β) = α0 * K0 + β0 := by rw [h1, ha0_eq, h3]
              rw [h3] at h5
              exact Nat.mul_right_cancel hK0pos (Nat.add_right_cancel h5)
            have h6 : arep β ≠ α0 ∨ β ≠ β0 := by
              by_cases hbe : β = β0
              · subst hbe
                left
                rw [harepdef]
                simp only []
                rw [if_neg hβs, if_true]
                exact hα1ne
              · right
                exact hbe
            rcases h6 with hne | hne
            · exact absurd h4 hne
            · exact absurd h3.symm hne
          · rintro ⟨h1, h2⟩
            exact absurd ⟨h1, h2⟩ hacc
  -- 基数
  have hcard : Nat.card Smain ≤ Nat.card T :=
    Nat.card_le_card_of_surjective Ψ hsurj
  have hK0e : k / bPart b k = K0 := rfl
  have hTcard : Nat.card T ≤ M * (k / bPart b k + 1) + (if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) ∨ (1 ≤ α0 ∧ 3 ≤ bPart b k) then 1 else 0) := by
    have hK0e' : k / bPart b k = K0 := rfl
    rw [hK0e']
    have hcardT : Nat.card T = K0 * M + M + (if cond then 1 else 0) := by
      rw [Nat.card_eq_fintype_card]
      by_cases hc : cond
      · simp only [hTdef, hc, ↓reduceIte, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
        ring
      · simp only [hTdef, hc, ↓reduceIte, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_empty]
        simp [if_neg hc]
    rw [hcardT]
    have e : M * (K0 + 1) = K0 * M + M := by ring
    rw [e]

  exact le_trans hcard hTcard
/-- 底块组装(`nc_base_sc` 的 Aux 复制)：`sc (L b 0 M R k a0) = baseH b M R k a0`。
L≥2：`sc = |主像| + |失败像|`，主像基数 `M(K0+1)+Eβ`、失败像基数经
`f2_fail_cardset`；`R=0` 时经互补恒等式(`f2_Ebeta_complement` 左支)，
`R≠0` 时经 `f2_count_arith` + `f2_Rne_settle`。
L=1：全范围 = 主像 ∪ {qT 0}，主像基数 `M(K0+1)+ind` 由 L1 双界钳定
(`f2_main_L1_ge` 下界 + acc 主像元缺失排除上界多余点)。 -/
lemma f2_base_sc (b M R k a0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) :
    sc (L b 0 M R k a0) = baseH b M R k a0 := by
  classical
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  rw [sc_eq_card_qT b 0 M R k a0 hb (by omega) ha0]
  set K0 := k / bPart b k with hK0def
  set α0 := a0 / K0 with hα0def
  set β0 := a0 % K0 with hβ0def
  have hK0pos : 0 < K0 := by
    obtain ⟨-, -, -, hK0ge, -⟩ := bPart_basic b k hb hk hbk hgcd hB
    rw [hK0def]
    exact hK0ge
  have ha0_eq : a0 = α0 * (k / bPart b k) + β0 := by
    have e1 : (k / bPart b k) * (a0 / (k / bPart b k)) + a0 % (k / bPart b k) = a0 :=
      Nat.div_add_mod a0 _
    rw [hα0def, hβ0def, hK0def, Nat.mul_comm]
    exact e1.symm
  have hβ0lt : β0 < k / bPart b k := by
    rw [hβ0def, hK0def]
    exact Nat.mod_lt _ hK0pos
  have hα0B : α0 < bPart b k := by
    obtain ⟨-, -, -, -, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
    by_contra hc
    push_neg at hc
    have hKw : bPart b k * (k / bPart b k) = k := hmul
    have hge : bPart b k * (k / bPart b k) ≤ α0 * (k / bPart b k) :=
      Nat.mul_le_mul_right _ hc
    omega
  set Smain := Set.range (fun p : Fin k × Fin M =>
    qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) with hSmaindef
  haveI : Finite Smain := Set.finite_range _
  by_cases hL1 : (Nat.digits b k).length = 1
  · -- L=1 分支
    have hmain_ge := f2_main_L1_ge b M R k a0 α0 β0 hb hM hR hk hbk hgcd hB ha0 ha0_eq hβ0lt hα0B hL1
    have hmain_le := f2_main_L1_le2 b M R k a0 α0 β0 hb hM hR hk hbk hgcd hB ha0 ha0_eq hβ0lt hα0B hL1
    have hsplit : Set.range (qT b 0 M R k a0) = Smain ∪ {qT b 0 M R k a0 0} := by
      ext q
      constructor
      · rintro ⟨N, rfl⟩
        rcases nc_piZ_cases b M k N hk hM0 with hmain | htrans
        · obtain ⟨res, x, hres, hx, hpi⟩ := hmain
          left
          rw [hSmaindef]
          have hq : qT b 0 M R k a0 N = qT b 0 M R k a0 (b ^ x * k + res) :=
            qT_eq_of_piZ_eq b M R k a0 N (b ^ x * k + res) hb hk ha0 (by
              rw [hpi, piZ_main_rep b M k res x hb hk hres hx])
          rw [hq]
          exact ⟨⟨⟨res, hres⟩, ⟨x, hx⟩⟩, rfl⟩
        · obtain ⟨res, hres, hpi⟩ := htrans
          by_cases hres0 : res = 0
          · subst hres0
            right
            have hq : qT b 0 M R k a0 N = qT b 0 M R k a0 0 :=
              qT_eq_of_piZ_eq b M R k a0 N 0 hb hk ha0 (by
                rw [hpi]
                unfold piZ
                rw [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, chi_zero]
                simp [hk])
            rw [hq]
            simp
          · left
            rw [hSmaindef]
            have hq : qT b 0 M R k a0 N = qT b 0 M R k a0 (b ^ 0 * k + res) := by
              have h1 : qT b 0 M R k a0 N = qT b 0 M R k a0 res :=
                qT_eq_of_piZ_eq b M R k a0 N res hb hk ha0 (by
                  rw [hpi]
                  unfold piZ
                  rw [Nat.mod_eq_of_lt hres, Nat.div_eq_of_lt hres, chi_zero]
                  simp [hres])
              rw [h1]
              exact f2_merge_L1 b M R k a0 res hb hM hR hk hbk hgcd hB ha0 hres (by omega) hL1
            rw [hq]
            exact ⟨⟨⟨res, hres⟩, ⟨0, hM0⟩⟩, rfl⟩
      · rintro (h | hq)
        · obtain ⟨p, hp⟩ := h
          exact ⟨b ^ p.2.val * k + p.1.val, hp⟩
        · simp only [Set.mem_singleton_iff] at hq
          exact ⟨0, hq.symm⟩
    have hnotmem : qT b 0 M R k a0 0 ∉ Smain := by
      rintro ⟨p, hp⟩
      have hq : qT b 0 M R k a0 0 = qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val) := hp.symm
      have hβcase : p.1.val % (k / bPart b k) = 0 := by
        by_contra hc
        have hne : (0 : ℕ) % (k / bPart b k) ≠ p.1.val % (k / bPart b k) := by
          rw [Nat.zero_mod]
          exact fun h => hc h.symm
        exact (nc_beta_separate b M R k a0 0 p.1.val hb hM hR hk hbk hgcd hB ha0 hk p.1.isLt hne).2.1
          p.2.val p.2.isLt hq
      exact f2_fail_zero_L1 b M R k a0 p.1.val p.2.val hb hM hR hk hbk hgcd hB ha0 p.1.isLt p.2.isLt hβcase hq
    have hfin_main : Finite Smain := Set.finite_range _
    have hcard : Nat.card (Set.range (qT b 0 M R k a0)) = Nat.card Smain + 1 := by
      haveI : Finite Smain := hfin_main
      have hfin : Finite ↑(Smain ∪ {qT b 0 M R k a0 0}) :=
        Set.Finite.union hfin_main (Set.finite_singleton _)
      haveI : Finite ↑(Smain ∪ {qT b 0 M R k a0 0}) := hfin
      rw [hsplit]
      rw [Nat.card_coe_set_eq, Set.ncard_union_eq (by
        rw [Set.disjoint_singleton_right]
        exact hnotmem)]
      have hsing : ({qT b 0 M R k a0 0} : Set _).ncard = 1 := Set.ncard_singleton _
      rw [hsing, Nat.card_coe_set_eq]
    have hbase := baseH_L1_int b M R k a0 hb hM hk hbk hgcd hB hL1
    have hindN : (if a0 = 0 then 0 else if bPart b k = 2 ∧ 2 * a0 = k then 0 else 1) +
        (if a0 = 0 then 1 else 0) + (if bPart b k = 2 ∧ 2 * a0 = k then 1 else 0) = 1 := by
      by_cases h1 : a0 = 0
      · have h2 : ¬ (bPart b k = 2 ∧ 2 * a0 = k) := by
          rw [h1]
          obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
          omega
        rw [if_pos h1, if_neg h2, if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : bPart b k = 2 ∧ 2 * a0 = k
        · rw [if_pos h2, if_neg h1, if_pos h2]
        · rw [if_neg h2, if_neg h1, if_neg h2]
    have hint_le : (if a0 = 0 then 0 else if bPart b k = 2 ∧ 2 * a0 = k then 0 else 1) ≤ 1 := by
      split_ifs <;> omega
    have hscZ : (Nat.card (Set.range (qT b 0 M R k a0)) : ℤ) =
        (baseH b M R k a0 : ℤ) := by
      rw [hbase, hcard]
      have h1 : ((Nat.card Smain + 1 : ℕ) : ℤ) = (Nat.card Smain : ℤ) + 1 := by push_cast; ring
      rw [h1]
      have hindZ : ((if a0 = 0 then 0 else if bPart b k = 2 ∧ 2 * a0 = k then 0 else 1 : ℕ) : ℤ) +
          ((if a0 = 0 then (1 : ℤ) else 0) + (if bPart b k = 2 ∧ 2 * a0 = k then (1 : ℤ) else 0)) = 1 := by
        have h2Z : (((if a0 = 0 then 0 else if bPart b k = 2 ∧ 2 * a0 = k then 0 else 1) +
            (if a0 = 0 then 1 else 0) + (if bPart b k = 2 ∧ 2 * a0 = k then 1 else 0) : ℕ) : ℤ) = (1 : ℤ) := by
          exact_mod_cast hindN
        push_cast at h2Z
        by_cases h1 : a0 = 0
        · have h2 : ¬ (bPart b k = 2 ∧ 2 * a0 = k) := by
            rw [h1]
            obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
            omega
          simp [h1, h2] at h2Z ⊢
          exact h2Z
        · by_cases h2 : bPart b k = 2 ∧ 2 * a0 = k <;> simp [h1, h2] at h2Z ⊢ <;> exact h2Z
      have hSm_eq : Nat.card Smain = M * (k / bPart b k + 1) +
          (if a0 = 0 then 0 else if bPart b k = 2 ∧ 2 * a0 = k then 0 else 1) := by
        have hcard_eq : Nat.card Smain = Nat.card (Set.range (fun p : Fin k × Fin M => qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val))) := by rw [hSmaindef]
        have hge := hmain_ge
        have hle1 := hmain_le
        rw [hcard_eq]
        have hα0e : α0 = a0 / (k / bPart b k) := rfl
        have hβ0e : β0 = a0 % (k / bPart b k) := rfl
        simp only [hα0e, hβ0e] at hle1 ha0_eq hβ0lt ⊢
        have hBKB : (k / bPart b k) * bPart b k = k := by
          obtain ⟨-, -, -, -, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
          rw [Nat.mul_comm]; exact hmul
        have hβs0 : (k / bPart b k - 1) / (b / bPart b k) = 0 := by
          have hkb : k < b := by
            have h1 : k < b ^ 1 := by
              by_contra hc
              push_neg at hc
              have h2 : 2 ≤ (Nat.digits b k).length := by
                by_contra hh
                push_neg at hh
                have hle : (Nat.digits b k).length ≤ 1 := by omega
                have hlt : k < b ^ 1 := (Nat.digits_length_le_iff (show 1 < b by omega) k).mp hle
                simp at hlt
                simp only [pow_one] at hc
                omega
              omega
            simpa using h1
          have hK0lt : k / bPart b k < b / bPart b k := by
            have hBle : bPart b k * (k / bPart b k) < bPart b k * (b / bPart b k) := by
              have e1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
              have e2 : bPart b k * (k / bPart b k) = k := by rw [Nat.mul_comm]; exact hBKB
              omega
            have hBpos : 0 < bPart b k := by
              obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
              omega
            exact (Nat.mul_lt_mul_left hBpos).mp hBle
          have hu1ge : 1 ≤ b / bPart b k := Nat.div_pos (Nat.le_of_dvd hb0 hB) (by obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB; omega)
          have h1 : (k / bPart b k - 1) / (b / bPart b k) * (b / bPart b k) ≤ k / bPart b k - 1 := Nat.div_mul_le_self _ _
          have h2 : (k / bPart b k - 1) / (b / bPart b k) ≤ (k / bPart b k - 1) / (b / bPart b k) * (b / bPart b k) := Nat.le_mul_of_pos_right _ hu1ge
          exact Nat.div_eq_of_lt (by omega)
        by_cases ha0z : a0 = 0
        · rw [if_pos ha0z] at hge ⊢
          have hα0z : a0 / (k / bPart b k) = 0 := by simp [ha0z]
          have hβ0z : a0 % (k / bPart b k) = 0 := by simp [ha0z]
          rw [if_neg (by omega : ¬ (a0 % (k / bPart b k) ≠ (k / bPart b k - 1) / (b / bPart b k) ∨ (1 ≤ a0 / (k / bPart b k) ∧ 3 ≤ bPart b k)))] at hle1
          omega
        · by_cases hmid : bPart b k = 2 ∧ 2 * a0 = k
          · rw [if_neg ha0z, if_pos hmid] at hge ⊢
            obtain ⟨hBeq, h2a0⟩ := hmid
            have hβ0z : a0 % (k / bPart b k) = 0 := by
              have hag : a0 = k / bPart b k := by
                have hBk2 : (k / bPart b k) * 2 = k := by
                  rw [← hBeq]; exact hBKB
                omega
              rw [hag]; exact Nat.mod_self _
            rw [if_neg (by omega : ¬ (a0 % (k / bPart b k) ≠ (k / bPart b k - 1) / (b / bPart b k) ∨ (1 ≤ a0 / (k / bPart b k) ∧ 3 ≤ bPart b k)))] at hle1
            omega
          · rw [if_neg ha0z, if_neg hmid] at hge ⊢
            have hcond : a0 % (k / bPart b k) ≠ (k / bPart b k - 1) / (b / bPart b k) ∨ (1 ≤ a0 / (k / bPart b k) ∧ 3 ≤ bPart b k) := by
              by_cases hb0 : a0 % (k / bPart b k) = 0
              · right
                have hα1 : (1 : ℕ) ≤ a0 / (k / bPart b k) := by
                  by_contra hc
                  have hα0z : a0 / (k / bPart b k) = 0 := Nat.le_zero.mp (by omega : a0 / (k / bPart b k) ≤ 0)
                  have hdm := Nat.div_add_mod a0 (k / bPart b k)
                  rw [hα0z, hb0] at hdm
                  simp at hdm
                  omega
                have hBge : 3 ≤ bPart b k := by
                  by_contra hc
                  have hBle : bPart b k ≤ 2 := by omega
                  obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
                  have hBeq : bPart b k = 2 := by omega
                  have hα0B' : a0 / (k / bPart b k) < bPart b k := by rw [← hα0e]; exact hα0B
                  have hαeq : a0 / (k / bPart b k) = 1 := by omega
                  rw [hαeq, hb0] at ha0_eq
                  rw [hBeq] at hBKB
                  simp at ha0_eq
                  exact hmid ⟨hBeq, by rw [ha0_eq, hαeq, hb0] at *; simp_all; omega⟩
                exact ⟨hα1, hBge⟩
              · left
                omega
            rw [if_pos hcond] at hle1
            omega
      rw [hSm_eq]
      push_cast
      push_cast at hindZ
      linarith [hindZ]
    exact_mod_cast hscZ
  · -- L ≥ 2 分支
    have hL2 : 2 ≤ (Nat.digits b k).length := by
      have hpos : 0 < (Nat.digits b k).length := by
        rw [Nat.length_digits b k (by omega) hk.ne']; omega
      omega
    have hmain_ge := f2_main_Lge b M R k a0 α0 β0 hb hM hR hk hbk hgcd hB ha0 ha0_eq hβ0lt hα0B hL2
    have hmain_le := f2_main_count_le b M R k a0 α0 β0 hb hM hR hk hbk hgcd hB ha0 ha0_eq hβ0lt hα0B hL2
    have hEβ : Nat.card Smain = M * (k / bPart b k + 1) +
        ((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
        (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0)) := by
      rw [hSmaindef]
      rw [hα0def, hβ0def] at hmain_ge hmain_le ⊢
      omega
    have hfailcard := f2_fail_image_card b M R k a0 hb hM hR hk hbk hgcd hB ha0 hL2
    have hfailset := f2_fail_cardset b M R k a0 hb hM hR hk hbk hgcd hB ha0 hL2
    have hesplit := f2_eCount_split b M R k a0 hb hM hk hL2
    have hrange := f2_range_card b M R k a0 hb hM hR hk hbk hgcd hB ha0 hL2
    have hbase := baseH_Lge2_int b M R k a0 hb hM hk hbk hgcd hB (by omega)
    have hscN : Nat.card (Set.range (qT b 0 M R k a0)) =
        M * (k / bPart b k + 1) + ((Nat.digits b k).length - 1) +
        ((Finset.range ((Nat.digits b k).length - 1)).filter (fun ℓ =>
          BlkPf b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ))).card +
        ((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
        (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0)) +
        (if R = 0 ∧ (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)) then 1 else 0) := by
      rw [hrange, hEβ, hfailcard, hfailset]
      omega
    have hL1le : 1 ≤ (Nat.digits b k).length := by omega
    have harith := f2_count_arith M (k / bPart b k) (Nat.digits b k).length
      (((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
      (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0)))
      (((Finset.range ((Nat.digits b k).length - 1)).filter
      (fun ℓ => BlkPf b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ))).card)
      (if BlkPf b M R k a0 0 then 1 else 0)
      (if (decide (a0 = k / b) ||
      (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
        decide (a0 = k / b + k / bPart b k)) ||
      decide (1 ≤ eCountH b M R k a0)) then 1 else 0)
      hL1le
    have hesplitZ : (eCountH b M R k a0 : ℤ) =
        ((if BlkPf b M R k a0 0 then 1 else 0 : ℕ) : ℤ) +
        (((Finset.range ((Nat.digits b k).length - 1)).filter
        (fun ℓ => BlkPf b M R k a0 ℓ ∧ 1 ≤ ℓ)).card : ℤ) := by
      rw [hesplit]
      push_cast
      ring
    by_cases hR0 : R = 0
    · -- R = 0：过滤器相等(R≠0→ 在 R=0 时平凡)，Eβ + condIf = 1
      have hsplitcard : ((Finset.range ((Nat.digits b k).length - 1)).filter (fun ℓ => BlkPf b M R k a0 ℓ)).card =
          (if BlkPf b M R k a0 0 then 1 else 0) + ((Finset.range ((Nat.digits b k).length - 1)).filter (fun ℓ => BlkPf b M R k a0 ℓ ∧ 1 ≤ ℓ)).card := by
        have hU : Finset.range ((Nat.digits b k).length - 1) = {0} ∪ Finset.Ico 1 ((Nat.digits b k).length - 1) := by
          ext ℓ
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
          omega
        rw [hU, Finset.filter_union]
        have hdisj : Disjoint (({0} : Finset ℕ).filter (fun ℓ => BlkPf b M R k a0 ℓ)) ((Finset.Ico 1 ((Nat.digits b k).length - 1)).filter (fun ℓ => BlkPf b M R k a0 ℓ)) := by
          rw [Finset.disjoint_left]
          intro ℓ hℓ0 hℓ1
          obtain ⟨hZ, -⟩ := Finset.mem_filter.mp hℓ0
          obtain ⟨hI, -⟩ := Finset.mem_filter.mp hℓ1
          simp only [Finset.mem_Ico, Finset.mem_singleton] at hI hZ
          omega
        rw [Finset.card_union_of_disjoint hdisj]
        have hz : (({0} : Finset ℕ).filter (fun ℓ => BlkPf b M R k a0 ℓ)).card = (if BlkPf b M R k a0 0 then 1 else 0) := by
          by_cases h0 : BlkPf b M R k a0 0
          · have hs : (({0} : Finset ℕ).filter (fun ℓ => BlkPf b M R k a0 ℓ)) = {0} := by
              ext x
              constructor
              · intro hx; exact (Finset.mem_filter.mp hx).1
              · intro h
                rw [Finset.mem_singleton] at h
                subst h
                exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self 0, h0⟩
            rw [hs, if_pos h0]; exact Finset.card_singleton 0
          · have hs : (({0} : Finset ℕ).filter (fun ℓ => BlkPf b M R k a0 ℓ)) = ∅ := by
              ext x
              constructor
              · intro hx
                obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
                rw [Finset.mem_singleton] at h1
                subst h1
                exact (h0 h2).elim
              · intro h; exact absurd h (Finset.notMem_empty x)
            rw [hs]; simp [h0]
        have hIco : ((Finset.Ico 1 ((Nat.digits b k).length - 1)).filter (fun ℓ => BlkPf b M R k a0 ℓ)) = ((Finset.range ((Nat.digits b k).length - 1)).filter (fun ℓ => BlkPf b M R k a0 ℓ ∧ 1 ≤ ℓ)) := by
          ext ℓ
          simp only [Finset.mem_Ico, Finset.mem_range, Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1.2, h2, h1.1⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h3, h1⟩, h2⟩
        rw [hz, hIco]
        congr 1
        rw [hU, Finset.filter_union]
      have hEgeZ : (((Finset.range ((Nat.digits b k).length - 1)).filter (fun ℓ => BlkPf b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ))).card : ℤ) = (eCountH b M R k a0 : ℤ) := by
        have hf : (Finset.range ((Nat.digits b k).length - 1)).filter (fun ℓ => BlkPf b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ)) = (Finset.range ((Nat.digits b k).length - 1)).filter (fun ℓ => BlkPf b M R k a0 ℓ) := by
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun h => absurd hR0 h⟩
        have hN : ((Finset.range ((Nat.digits b k).length - 1)).filter (fun ℓ => BlkPf b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ))).card = eCountH b M R k a0 := by
          rw [hf, hsplitcard, hesplit]
        exact_mod_cast hN
      have hcompI : ((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then (1 : ℤ) else 0) +
          (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0)) +
          (if a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k) then (1 : ℤ) else 0) = 1 := by
        have hcomp := f2_Ebeta_complement b k a0 α0 β0 hb hk hbk hgcd hB ha0 ha0_eq hβ0lt hα0B
        rcases hcomp with h | h
        · have hZ : ((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then (1 : ℤ) else 0) +
            (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0) +
            (if a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k) then 1 else 0)) = 1 := by
            exact_mod_cast h
          linarith
        ·
          have hβne : β0 ≠ (k / bPart b k - 1) / (b / bPart b k) := by
            by_contra hc
            have heq : β0 = (k / bPart b k - 1) / (b / bPart b k) := hc
            rw [if_neg (fun hh2 => hh2 heq)] at h
            omega
          have hiff := f2_beta_eq_of_cspec b M R k a0 α0 β0 hb hM hR hk hbk hgcd hB ha0 ha0_eq hβ0lt hα0B
          have hcondneg : ¬ (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)) := fun hc2 => hβne (hiff hc2)
          rw [if_pos hβne, if_neg (by omega : ¬ (β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k)), if_neg hcondneg]
          norm_num
      have hbaseR : (baseH b M R k a0 : ℤ) =
        (M : ℤ) * ((k / bPart b k : ℕ) + 1) + ((Nat.digits b k).length : ℤ) +
        (eCountH b M R k a0 : ℤ) := by
        rw [hbase, if_pos hR0]
      have hscZ : (Nat.card (Set.range (qT b 0 M R k a0)) : ℤ) =
        (baseH b M R k a0 : ℤ) := by
        rw [hbaseR]
        have h1 : (Nat.card (Set.range (qT b 0 M R k a0)) : ℤ) =
            (M : ℤ) * ((k / bPart b k : ℕ) + 1) +
            (((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
            (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0) : ℕ) : ℤ) +
            (((Nat.digits b k).length - 1 : ℕ) : ℤ) +
            (((Finset.range ((Nat.digits b k).length - 1)).filter (fun ℓ =>
              BlkPf b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ))).card : ℤ) +
            ((if R = 0 ∧ (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)) then 1 else 0 : ℕ) : ℤ) := by
          rw [hscN]
          push_cast
          ring
        have hLcast : (((Nat.digits b k).length - 1 : ℕ) : ℤ) =
            ((Nat.digits b k).length : ℤ) - 1 := by
          rw [Nat.cast_sub hL1le]
          simp
        have hEβZ : (((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
            (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0) : ℕ) : ℤ) =
            ((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then (1 : ℤ) else 0) +
            (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0)) := by
          by_cases ha : β0 ≠ (k / bPart b k - 1) / (b / bPart b k) <;>
          by_cases hb2 : β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k <;>
          simp [ha, hb2]
        have hcondZ : ((if R = 0 ∧ (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)) then 1 else 0 : ℕ) : ℤ) =
            (if a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k) then (1 : ℤ) else 0) := by
          by_cases hc : a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)
          · rw [if_pos ⟨hR0, hc⟩, if_pos hc]
            simp
          · rw [if_neg (by rintro ⟨-, h⟩; exact hc h), if_neg hc]
            simp
        have hεZ : ((if BlkPf b M R k a0 0 then 1 else 0 : ℕ) : ℤ) =
            (if BlkPf b M R k a0 0 then (1 : ℤ) else 0) := by
          by_cases h : BlkPf b M R k a0 0 <;> simp [h]
        rw [h1, hLcast, hEβZ, hcondZ, hEgeZ]
        rw [hesplitZ, hεZ]
        linarith [hcompI]
      exact_mod_cast hscZ
    · -- R ≠ 0：经 f2_count_arith + f2_Rne_settle
      have hc0 : (if R = 0 ∧ (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)) then 1 else 0) = 0 := by
        rw [if_neg (fun h => hR0 h.1)]
      have hsettle := f2_Rne_settle b M R k a0 α0 β0 hb hM hR hk hbk hgcd hB ha0 ha0_eq hβ0lt hα0B hL2 hR0
      have hEge_eq := f2_Ege_eq_of_Rne b M R k a0 hR0
      have hbaseR : (baseH b M R k a0 : ℤ) =
        (M : ℤ) * ((k / bPart b k : ℕ) + 1) + ((Nat.digits b k).length : ℤ) +
        (eCountH b M R k a0 : ℤ) -
        (if (decide (a0 = k / b) ||
        (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
          decide (a0 = k / b + k / bPart b k)) ||
        decide (1 ≤ eCountH b M R k a0)) then (1 : ℤ) else 0) := by
        rw [hbase, if_neg hR0]
      have hscZ : (Nat.card (Set.range (qT b 0 M R k a0)) : ℤ) =
        (baseH b M R k a0 : ℤ) := by
        rw [hbaseR]
        have h1 : (Nat.card (Set.range (qT b 0 M R k a0)) : ℤ) =
            (M : ℤ) * ((k / bPart b k : ℕ) + 1) +
            (((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
            (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0) : ℕ) : ℤ) +
            (((Nat.digits b k).length - 1 : ℕ) : ℤ) +
            (((Finset.range ((Nat.digits b k).length - 1)).filter (fun ℓ =>
              BlkPf b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ))).card : ℤ) +
            ((if R = 0 ∧ (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)) then 1 else 0 : ℕ) : ℤ) := by
          rw [hscN]
          push_cast
          ring
        have hLcast : (((Nat.digits b k).length - 1 : ℕ) : ℤ) =
            ((Nat.digits b k).length : ℤ) - 1 := by
          rw [Nat.cast_sub hL1le]
          simp
        have hEβZ : (((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
            (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0) : ℕ) : ℤ) =
            ((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then (1 : ℤ) else 0) +
            (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k then 1 else 0)) := by
          by_cases ha : β0 ≠ (k / bPart b k - 1) / (b / bPart b k) <;>
          by_cases hb2 : β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k <;>
          simp [ha, hb2]
        have hspecZ : (((if (decide (a0 = k / b) ||
          (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
            decide (a0 = k / b + k / bPart b k)) ||
          decide (1 ≤ eCountH b M R k a0)) then 1 else 0 : ℕ) : ℤ)) =
            (if (decide (a0 = k / b) ||
          (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
            decide (a0 = k / b + k / bPart b k)) ||
          decide (1 ≤ eCountH b M R k a0)) then (1 : ℤ) else 0) := by
          by_cases h : (decide (a0 = k / b) ||
          (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
            decide (a0 = k / b + k / bPart b k)) ||
          decide (1 ≤ eCountH b M R k a0)) = true <;> simp [h]
        have hεZ : ((if BlkPf b M R k a0 0 then 1 else 0 : ℕ) : ℤ) =
            (if BlkPf b M R k a0 0 then (1 : ℤ) else 0) := by
          by_cases h : BlkPf b M R k a0 0 <;> simp [h]
        rw [hc0] at h1
        rw [h1, hLcast, hEβZ, hEge_eq]
        rw [hesplitZ, hεZ]
        push_cast at harith ⊢
        linarith [harith, hsettle]
      exact_mod_cast hscZ

end EJC28P12

