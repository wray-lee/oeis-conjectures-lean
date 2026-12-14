import Proofs.NCTD_Top

/-!
# r41 NCTD 计数：族定义与已编译的小引理（拆自计数 agent 的 NCTD_CardAux，12-14 主会话）
-/

namespace NCTD

open EJC28P12

/-- merged 族：`(s,0,ν,acc,0)`，dip 时 ν=R 的键 acc=1（子句 2）。 -/
def mfKeys (b M R k r s : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range M).image fun ν =>
    (s, 0, ν, (if Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ r % (k / Bpart b k) = s ∧
        s = sStar b k ∧ ν = R then 1 else 0), 0)

/-- s* 隔离族（L1>1，s=sStar）：tag 4 的 M 个 acc=0 键，加 r 顶层时的 2 个 acc=1 键。 -/
def isoKeys (b M R k r s : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  if 1 < L1nc b k ∧ s = sStar b k then
    ((Finset.range M).image fun ν => ((s, 4, ν, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) ∪
      (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s
        then {(s, 4, R, 1, 0), (s, 4, (R + 1) % M, 1, 0)} else ∅)
  else ∅

/-- t 孤儿族（L1>1，s=sT）：tag 3，acc 已在像内（r=t 时 μ=R 的键 acc=1）。 -/
def orphKeys (b M R k r s : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  if 1 < L1nc b k ∧ s = sT b k then
    (Finset.range M).image fun μ =>
      ((s, 3, μ, (if TD.thresh b k = r ∧ μ = R then 1 else 0), 0) :
        ℕ × ℕ × ℕ × ℕ × ℕ)
  else ∅

/-- t 全分裂族（L1=1，s=sT）：tag 2 的 2M 个键，acc/nxt 按 μ 定。 -/
def fullKeys (b M R k r s : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  if L1nc b k = 1 ∧ s = sT b k then
    (Finset.range 2 ×ˢ Finset.range M).image fun p =>
      ((s, 2, p.1 * M + p.2, (if TD.thresh b k = r ∧ p.2 = R then 1 else 0),
        (if sStar b k < s ∧ succHits b k r s = true
          then (if p.2 = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ)
  else ∅

/-- acc 分裂键：r<t 一般情形 1 个、r=t 且 L1>1 时 1 个、r>t 时 2 个（merged/crossed 形）。 -/
def accKeys (b M R k r s : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (if r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
      ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
        r % (k / Bpart b k) = s)
    then {(s, 0, R, 1, if sStar b k < s ∧ succHits b k r s = true then 1 else 0)}
    else ∅) ∪
  (if r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k
    then {(s, 0, R, 1, 0)} else ∅) ∪
  (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧ ¬ (1 < L1nc b k ∧ s = sStar b k)
    then (if sStar b k < s
      then {(s, 0, (R + 1) % M, 1, if succHits b k r s = true then 1 else 0),
            (s, 0, (R + 2) % M, 1,
              if succHits b k r s = true then (if (R + 1) % M = R then 1 else 0) else 0)}
      else {(s, 0, R, 1, 0), (s, 0, (R + 1) % M, 1, 0)})
    else ∅)

/-- nxt 分裂键：s∈C_r 时的 2 个（partner 的 ν=R 与 top 的 ν=R+1）。 -/
def nxtKeys (b M R k r s : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  if sStar b k < s ∧ succHits b k r s = true
  then {(s, 0, R, 0, 1), (s, 0, (R + 1) % M, 0, 1)}
  else ∅

/-- 预测键集：按 s 分组后的全键集。 -/
def predKeys (b M R k r s : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  mfKeys b M R k r s ∪ isoKeys b M R k r s ∪ orphKeys b M R k r s ∪
    fullKeys b M R k r s ∪ accKeys b M R k r s ∪ nxtKeys b M R k r s

lemma hkpos_of (b k : ℕ) (hk1 : ¬ b ∣ k) : 0 < k := by
  by_contra h
  push_neg at h
  have hk0 : k = 0 := by omega
  subst hk0
  exact hk1 (dvd_zero b)

lemma hL1def (b k : ℕ) :
    L1nc b k = (k / Bpart b k + b / Bpart b k - 1) / (b / Bpart b k) := rfl

lemma L1_bounds (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    1 ≤ L1nc b k ∧ L1nc b k ≤ k / Bpart b k := by
  obtain ⟨-, h1, h2⟩ := t_eq b k hb hk1 hk2 hk3
  rw [← hL1def b k] at h1 h2
  exact ⟨h1, h2⟩

lemma t_decomp (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    TD.thresh b k = (Bpart b k - 1) * (k / Bpart b k) + sT b k := by
  obtain ⟨hf, -, -⟩ := t_eq b k hb hk1 hk2 hk3
  rw [← hL1def b k] at hf
  have hB1 : Bpart b k - 1 + 1 = Bpart b k := by
    have hkpos := hkpos_of b k hk1
    have hBpos : 0 < Bpart b k := by
      unfold Bpart
      exact Nat.gcd_pos_of_pos_left _ hkpos
    omega
  have e1 : Bpart b k * (k / Bpart b k) =
      (Bpart b k - 1) * (k / Bpart b k) + (k / Bpart b k) := by
    calc Bpart b k * (k / Bpart b k)
        = (Bpart b k - 1 + 1) * (k / Bpart b k) := by rw [hB1]
      _ = (Bpart b k - 1) * (k / Bpart b k) + (k / Bpart b k) := by ring
  have hsT : sT b k = k / Bpart b k - L1nc b k := rfl
  obtain ⟨hL1pos, hL1leK0⟩ := L1_bounds b k hb hk1 hk2 hk3
  rw [hsT]
  omega

lemma cd_t_add_L1 (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    TD.thresh b k + L1nc b k = k := by
  obtain ⟨hf, -, -⟩ := t_eq b k hb hk1 hk2 hk3
  rw [← hL1def b k] at hf
  have hkpos := hkpos_of b k hk1
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  obtain ⟨hL1pos, hL1leK0⟩ := L1_bounds b k hb hk1 hk2 hk3
  have hK0pos : 0 < k / Bpart b k := by
    have hBpos : 0 < Bpart b k := by
      unfold Bpart
      exact Nat.gcd_pos_of_pos_left _ hkpos
    exact Nat.div_pos (Nat.le_of_dvd hkpos hBdk) hBpos
  have hL1le : L1nc b k ≤ Bpart b k * (k / Bpart b k) := by
    have h1 : L1nc b k ≤ k / Bpart b k := hL1leK0
    calc L1nc b k ≤ k / Bpart b k := h1
      _ ≤ Bpart b k * (k / Bpart b k) := Nat.le_mul_of_pos_left _ (by
          unfold Bpart
          exact Nat.gcd_pos_of_pos_left _ hkpos)
  omega

lemma L2_pred_eq (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    L2nc b k - 1 = (L1nc b k - 1) / b := by
  obtain ⟨hL1pos, -⟩ := L1_bounds b k hb hk1 hk2 hk3
  have hn : (L1nc b k + b - 1) = (L1nc b k - 1) + b := by omega
  have hstep : ((L1nc b k - 1) + b) / b = (L1nc b k - 1) / b + 1 := by
    have hcomm2 : (L1nc b k - 1) + b = b * 1 + (L1nc b k - 1) := by ring
    rw [hcomm2, Nat.add_comm (b * 1) _, Nat.add_mul_div_left _ _ (by omega : 0 < b)]
  have hn2 : (L1nc b k + b - 1) / b = (L1nc b k - 1) / b + 1 := by
    have h1 : (L1nc b k + b - 1) / b = ((L1nc b k - 1) + b) / b :=
      congrArg (fun x : ℕ => x / b) hn
    rw [h1]; exact hstep
  have hL2r : L2nc b k = (L1nc b k + b - 1) / b := rfl
  rw [hL2r, hn2, Nat.add_sub_cancel]

lemma L2_bounds (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    1 ≤ L2nc b k ∧ L2nc b k ≤ L1nc b k := by
  obtain ⟨hL1pos, hL1leK0⟩ := L1_bounds b k hb hk1 hk2 hk3
  have hL2pos : 0 < L2nc b k := by
    have h1 : L2nc b k = (L1nc b k + b - 1) / b := rfl
    rw [h1]
    exact Nat.div_pos (by omega) (by omega)
  have hle : L2nc b k ≤ L1nc b k := by
    have h1 : L2nc b k = (L1nc b k + b - 1) / b := rfl
    rw [h1]
    apply Nat.div_le_of_le_mul
    have hge : 2 ≤ b := by omega
    have e1 : b * L1nc b k = L1nc b k + (b - 1) * L1nc b k := by
      have hq : b - 1 + 1 = b := by omega
      calc b * L1nc b k = ((b - 1) + 1) * L1nc b k := by rw [hq]
        _ = L1nc b k + (b - 1) * L1nc b k := by ring
    have e2 : b - 1 ≤ (b - 1) * L1nc b k := Nat.le_mul_of_pos_right _ hL1pos
    omega
  exact ⟨hL2pos, hle⟩

lemma L2_lt_L1_of_gt (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hL1 : 1 < L1nc b k) : L2nc b k < L1nc b k := by
  have h := L2_pred_eq b k hb hk1 hk2 hk3
  have hlt : (L1nc b k - 1) / b < L1nc b k - 1 :=
    Nat.div_lt_self (by omega) (by omega)
  omega

lemma sT_lt_sStar_of_gt (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hL1 : 1 < L1nc b k) : sT b k < sStar b k := by
  have h := L2_lt_L1_of_gt b k hb hk1 hk2 hk3 hL1
  have h1 : sT b k = k / Bpart b k - L1nc b k := rfl
  have h2 : sStar b k = k / Bpart b k - L2nc b k := rfl
  obtain ⟨-, hL1leK0⟩ := L1_bounds b k hb hk1 hk2 hk3
  omega

lemma sStar_eq (b k : ℕ) : sStar b k = k / Bpart b k - L2nc b k := rfl

lemma sT_eq_of_L1eq1 (b k : ℕ) (hL1 : L1nc b k = 1) : sT b k = k / Bpart b k - 1 := by
  have h1 : sT b k = k / Bpart b k - L1nc b k := rfl
  rw [h1, hL1]

lemma sStar_eq_of_L1eq1 (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hL1 : L1nc b k = 1) : sStar b k = k / Bpart b k - 1 := by
  have hL2 : L2nc b k = 1 := by
    have h1 : L2nc b k = (L1nc b k + b - 1) / b := rfl
    rw [h1, hL1]
    have h2 : (1 + b - 1) = b := by omega
    rw [h2]
    exact Nat.div_self (by omega)
  rw [sStar_eq, hL2]

lemma t_mod (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    TD.thresh b k % (k / Bpart b k) = sT b k := by
  have hkpos := hkpos_of b k hk1
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hK0pos : 0 < k / Bpart b k := Nat.div_pos (Nat.le_of_dvd hkpos hBdk) hBpos
  obtain ⟨hL1pos, hL1leK0⟩ := L1_bounds b k hb hk1 hk2 hk3
  have hsTlt : sT b k < k / Bpart b k := by
    have h1 : sT b k = k / Bpart b k - L1nc b k := rfl
    omega
  rw [t_decomp b k hb hk1 hk2 hk3, Nat.mul_comm (Bpart b k - 1) _, Nat.add_comm,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsTlt]


lemma mf_inj (b M R k r s : ℕ) :
    Function.Injective (fun ν => ((s, 0, ν, (if Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
        r % (k / Bpart b k) = s ∧ s = sStar b k ∧ ν = R then 1 else 0), 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
  intro ν₁ ν₂ hEq
  have h1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq
  exact h1

lemma card_mfKeys (b M R k r s : ℕ) : (mfKeys b M R k r s).card = M := by
  unfold mfKeys
  rw [Finset.card_image_of_injective _ (mf_inj b M R k r s), Finset.card_range]

lemma mf_mem_iff (b M R k r s : ℕ) (y : ℕ × ℕ × ℕ × ℕ × ℕ) :
    y ∈ mfKeys b M R k r s ↔ y.1 = s ∧ y.2.1 = 0 ∧ y.2.2.2.2 = 0 ∧ y.2.2.1 < M ∧
      y.2.2.2.1 = (if Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ r % (k / Bpart b k) = s ∧
        s = sStar b k ∧ y.2.2.1 = R then 1 else 0) := by
  constructor
  · intro hy
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_range] at hν
    refine ⟨rfl, rfl, rfl, hν, rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨a, b2, c, d, e⟩ := y
    simp only [Prod.fst, Prod.snd] at h1 h2 h3 h4 h5
    subst h1; subst h2; subst h3
    unfold mfKeys
    rw [Finset.mem_image]
    exact ⟨c, Finset.mem_range.2 h4, by rw [← h5]⟩

lemma mod_succ_ne_self (M R : ℕ) (hM : 2 ≤ M) (hR : R < M) : (R + 1) % M ≠ R := by
  by_cases h : R + 1 < M
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show R + 1 = M by omega, Nat.mod_self]; omega

lemma mod_succ_succ_ne (M R : ℕ) (hM : 2 ≤ M) (hR : R < M) : (R + 1) % M ≠ (R + 2) % M := by
  intro hcon
  have h1 : ((R + 1) % M + 1) % M = (R + 2) % M := succ_succ_mod M R
  rw [← h1] at hcon
  by_cases h2 : R + 1 < M
  · rw [Nat.mod_eq_of_lt h2] at hcon
    by_cases h3 : R + 2 < M
    · rw [Nat.mod_eq_of_lt h3] at hcon; omega
    · have hRM : R + 2 = M := by omega
      rw [hRM, Nat.mod_self] at hcon; omega
  · have hRM : R + 1 = M := by omega
    have he : (R + 1) % M = 0 := by rw [hRM, Nat.mod_self]
    rw [he] at hcon
    simp only [Nat.zero_add] at hcon
    rw [Nat.mod_eq_of_lt (by omega : 1 < M)] at hcon
    omega

lemma card_pair_ne (M R : ℕ) (hM : 2 ≤ M) (hR : R < M)
    (u v : ℕ × ℕ × ℕ × ℕ × ℕ) (hu : u.2.2.1 < M) (hv : v.2.2.1 < M)
    (hne : u.2.2.1 ≠ v.2.2.1) : ({u, v} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)).card = 2 := by
  rw [Finset.card_pair]
  intro hcon
  have h2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hcon
  exact hne h2

lemma card_isoKeys (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    (isoKeys b M R k r s).card =
      (if 1 < L1nc b k ∧ s = sStar b k then M +
        (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s then 2 else 0) else 0) := by
  have hM0 : 0 < M := by omega
  unfold isoKeys
  by_cases hcond : 1 < L1nc b k ∧ s = sStar b k
  · rw [if_pos hcond, if_pos hcond]
    by_cases hacc : TD.thresh b k < r ∧ r % (k / Bpart b k) = s
    · rw [if_pos hacc, if_pos hacc]
      have hdisj : Disjoint ((Finset.range M).image
          (fun ν => ((s, 4, ν, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ)))
          ({(s, 4, R, 1, 0), (s, 4, (R + 1) % M, 1, 0)} :
            Finset (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨ν, -, rfl⟩ := Finset.mem_image.1 hy1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
        rcases hy2 with h | h <;> simp at h
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun ν₁ ν₂ hEq =>
          congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq),
        card_pair_ne M R hM hR _ _ hR (Nat.mod_lt _ hM0) (Ne.symm (mod_succ_ne_self M R hM hR))]
      simp [Finset.card_range]
    · rw [if_neg hacc, if_neg hacc]
      simp only [Finset.union_empty, Finset.card_empty, add_zero]
      rw [Finset.card_image_of_injective _ (fun (ν₁ ν₂ : ℕ)
          (hEq : ((s, 4, ν₁, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ) =
            ((s, 4, ν₂, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) =>
        congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq), Finset.card_range]
  · rw [if_neg hcond, if_neg hcond]
    simp

lemma card_orphKeys (b M R k r s : ℕ) (hM : 2 ≤ M) (hR : R < M) :
    (orphKeys b M R k r s).card =
      (if 1 < L1nc b k ∧ s = sT b k then M else 0) := by
  unfold orphKeys
  by_cases hcond : 1 < L1nc b k ∧ s = sT b k
  · rw [if_pos hcond, if_pos hcond]
    rw [Finset.card_image_of_injective _ (fun μ₁ μ₂ hEq =>
      congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq), Finset.card_range]
  · rw [if_neg hcond, if_neg hcond]
    simp

lemma card_fullKeys (b M R k r s : ℕ) (hM : 2 ≤ M) (hR : R < M) :
    (fullKeys b M R k r s).card =
      (if L1nc b k = 1 ∧ s = sT b k then 2 * M else 0) := by
  have hM0 : 0 < M := by omega
  unfold fullKeys
  by_cases hcond : L1nc b k = 1 ∧ s = sT b k
  · rw [if_pos hcond, if_pos hcond]
    rw [Finset.card_image_of_injOn]
    · simp [Finset.card_product, Nat.mul_comm]
    · intro p hp q hq heq
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨hq1, hq2⟩ := hq
      have hv := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) heq
      simp only [] at hv
      have hμeq : p.2 = q.2 := by
        have e1 : (p.1 * M + p.2) % M = p.2 := by
          rw [Nat.mul_comm p.1 M, Nat.add_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hp2]
        have e2 : (q.1 * M + q.2) % M = q.2 := by
          rw [Nat.mul_comm q.1 M, Nat.add_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hq2]
        have := congrArg (fun n : ℕ => n % M) hv
        rw [e1, e2] at this
        exact this
      have hℓeq : p.1 = q.1 := by
        have h2 : p.1 * M = q.1 * M := by omega
        exact Nat.mul_right_cancel hM0 h2
      exact Prod.ext hℓeq hμeq
  · rw [if_neg hcond, if_neg hcond]
    simp


lemma accPair_card (M R s v : ℕ) (acc nx y1 y0 : ℕ) (hM : 2 ≤ M) (hR : R < M)
    (hv1 : v < M) (hne : R ≠ v) (h1 : (R + 1) % M ≠ (R + 2) % M) :
    ({(s, 0, R, acc, nx), (s, 0, v, y1, y0)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)).card = 2 := by
  rw [Finset.card_pair]
  intro hcon
  have h2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hcon
  exact hne h2

lemma accPair_card_rev (M R s v : ℕ) (acc nx y1 y0 : ℕ) (hM : 2 ≤ M) (hR : R < M)
    (hv1 : v < M) (hne : R ≠ v) (h1 : (R + 1) % M ≠ (R + 2) % M) :
    ({(s, 0, v, y1, y0), (s, 0, R, acc, nx)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)).card = 2 := by
  rw [Finset.pair_comm]; exact accPair_card M R s v acc nx y1 y0 hM hR hv1 hne h1


lemma card_accKeys (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k) :
    (accKeys b M R k r s).card =
      (if r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
          ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
            r % (k / Bpart b k) = s) then 1 else 0) +
      (if r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k then 1 else 0) +
      (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧ ¬ (1 < L1nc b k ∧ s = sStar b k)
        then 2 else 0) := by
  have hc1 : 2 ≤ k := by
    have hkpos := hkpos_of b k hk1
    have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
    have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
    have hle := Nat.le_of_dvd hkpos hBdk
    omega
  by_cases hA : (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
      ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
        r % (k / Bpart b k) = s))
  · obtain ⟨hsr, hrlt, hdip⟩ := hA
    have hB : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k) := by omega
    have hC : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
        ¬ (1 < L1nc b k ∧ s = sStar b k)) := by omega
    unfold accKeys
    have hA' : r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
        ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
          r % (k / Bpart b k) = s) := ⟨hsr, hrlt, hdip⟩
    have e1 : (if r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
        ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
          r % (k / Bpart b k) = s) then (1 : ℕ) else 0) = 1 := if_pos ⟨hsr, hrlt, hdip⟩
    have e2 : (if r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k then (1 : ℕ) else 0) = 0 := if_neg hB
    have e3 : (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
        ¬ (1 < L1nc b k ∧ s = sStar b k) then (2 : ℕ) else 0) = 0 := if_neg hC
    rw [if_pos hA', if_neg hB, if_neg hC]
    rw [e1, e2, e3]; simp
  · by_cases hB2 : r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k
    · obtain ⟨hr2, hL1gt, hss⟩ := hB2
      have hA2 : (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
          ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
            r % (k / Bpart b k) = s)) = False := by
        simp only [hr2]
        have htm : TD.thresh b k % (k / Bpart b k) = sT b k := t_mod b k hb hk1 hk2 hk3
        exact propext (by simp [hA])
      have hC : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
          ¬ (1 < L1nc b k ∧ s = sStar b k)) := by
        rw [hr2]
        exact not_lt.mpr le_rfl ∘ fun h => h.1
      unfold accKeys
      simp only [hA, hr2, hL1gt, hss, hC, ↓reduceIte, ↓reduceCtorEq]
      have h1 : (if r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
          ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
            r % (k / Bpart b k) = s) then 1 else 0) = 0 := if_neg hA
      have h2 : (if r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k then 1 else 0) = 1 :=
        if_pos ⟨hr2, hL1gt, hss⟩
      have h3 : (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
            ¬ (1 < L1nc b k ∧ s = sStar b k) then 2 else 0) = 0 := if_neg (by omega)
      simp [h1, h2, h3]
    · by_cases hC2 : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
          ¬ (1 < L1nc b k ∧ s = sStar b k)
      obtain ⟨hgt, hsr3, hnot⟩ := hC2
      have hnrlt : ¬ r < TD.thresh b k := by omega
      have hA0 : ¬ (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
          ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
            r % (k / Bpart b k) = s)) := hA
      have hpair1 : ({(s, 0, (R + 1) % M, 1, if succHits b k r s = true then 1 else 0), (s, 0, (R + 2) % M, 1, if succHits b k r s = true then (if (R + 1) % M = R then 1 else 0) else 0)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)).card = 2 :=
        card_pair_ne M R hM hR _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
          (mod_succ_succ_ne M R hM hR)
      have hpair2 : ({(s, 0, R, 1, 0), (s, 0, (R + 1) % M, 1, 0)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)).card = 2 :=
        card_pair_ne M R hM hR _ _ hR (Nat.mod_lt _ (by omega))
          (Ne.symm (mod_succ_ne_self M R hM hR))
      unfold accKeys
      simp only [hA0, hB2, hnrlt, hgt, hsr3, hnot, ↓reduceIte]
      by_cases hcross : sStar b k < s
      · simp only [hcross, ↓reduceIte]; simp_all [hpair1]
      · simp only [hcross, ↓reduceIte]; simp_all [hpair2]
      · unfold accKeys
        simp only [hA, hB2, hC2, ↓reduceIte]
        simp [hA, hB2, hC2]

lemma card_nxtKeys (b M R k r s : ℕ) (hM : 2 ≤ M) (hR : R < M) :
    (nxtKeys b M R k r s).card =
      (if sStar b k < s ∧ succHits b k r s = true then 2 else 0) := by
  unfold nxtKeys
  by_cases h : sStar b k < s ∧ succHits b k r s = true
  · simp only [h, ↓reduceIte]
    exact card_pair_ne M R hM hR _ _ hR (Nat.mod_lt _ (by omega))
      (Ne.symm (mod_succ_ne_self M R hM hR))
  · simp only [h, ↓reduceIte]
    simp


lemma srt_eq_sT_of (b k r : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (h : r = TD.thresh b k) : r % (k / Bpart b k) = sT b k := by
  simp_all
  exact t_mod b k hb hk1 hk2 hk3


lemma rep_beta (b k s : ℕ) (hs : s < k / Bpart b k) (α : ℕ) (hα : α < Bpart b k) :
    (α * (k / Bpart b k) + s) % (k / Bpart b k) = s := by
  have hk0pos : 0 < k / Bpart b k := by omega
  rw [Nat.mul_comm α (k / Bpart b k), Nat.add_comm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hs]
lemma mkPartner (b M R k r s α : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) (hα : α < Bpart b k) (hαlt : α < Bpart b k - 1) :
    α * (k / Bpart b k) + s < TD.thresh b k := by
  have h := t_decomp b k hb hk1 hk2 hk3
  have hle : (α + 1) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
    Nat.mul_le_mul_right _ (by omega)
  have hslt : s < k / Bpart b k := hs
  have hle2 : (α + 1) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) := hle
  have hprod : (α + 1) * (k / Bpart b k) = α * (k / Bpart b k) + (k / Bpart b k) := by ring
  have hK0le : (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) := by
    have hB1 : 1 ≤ Bpart b k - 1 := by
      have h1 : 1 < Bpart b k := by omega
      omega
    calc k / Bpart b k = 1 * (k / Bpart b k) := by rw [Nat.one_mul]
      _ ≤ (Bpart b k - 1) * (k / Bpart b k) := Nat.mul_le_mul_right _ hB1
  omega

lemma top_beta_gt (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) (hs2 : sT b k < s) :
    TD.thresh b k < (Bpart b k - 1) * (k / Bpart b k) + s := by
  have h := t_decomp b k hb hk1 hk2 hk3
  have hst : sT b k = k / Bpart b k - L1nc b k := rfl
  have hL1pos : 1 ≤ L1nc b k := (L1_bounds b k hb hk1 hk2 hk3).1
  have hL1leK0 : L1nc b k ≤ k / Bpart b k := (L1_bounds b k hb hk1 hk2 hk3).2
  omega

lemma top_beta_mod (b k s : ℕ) (hs : s < k / Bpart b k) :
    ((Bpart b k - 1) * (k / Bpart b k) + s) % (k / Bpart b k) = s := by
  apply rep_beta b k s hs (Bpart b k - 1)
  have hK0 : 0 < k / Bpart b k := by omega
  have hB : 0 < Bpart b k := by
    by_contra hB0
    push_neg at hB0
    have hz : Bpart b k = 0 := by omega
    rw [hz] at hK0
    simp at hK0
  omega
lemma K0pos_of (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    0 < k / Bpart b k := by
  have hkpos := hkpos_of b k hk1
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  exact Nat.div_pos (Nat.le_of_dvd hkpos (Nat.gcd_dvd_left _ _)) hBpos


/-- 同 s 的各层键之并（`s_eq_keys` 的左边）。 -/
def sLayers (b M R k r s : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range k).filter (fun β => β % (k / Bpart b k) = s)).biUnion
    (layerKeysNC b M R k r)

end NCTD
