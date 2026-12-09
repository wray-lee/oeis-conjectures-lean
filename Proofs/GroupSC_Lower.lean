import Proofs.GroupSC_Upper

/-!
# GroupSC 第一阶段：下界（t = 1）

对应纸面稿 §3（代表与下界）。照已发表 EJC_28_3_P12_General 的 exists_repA、
exists_repB、mem_famG_word、mem_famG_P、famG_lower 骨架改写:
chi … % M = R 换成 Phi … ∈ Utar/S，Fin M 换成商类型 H ⧸ K'，
chi_pad 换成 exists_pad。

坐标类分离所需的后缀构造（纸面稿 §3.3，exists_suffix_Phi）：给定 m = k * b^z、
r < m、y ∈ U、a ∈ H、j < m，取 Q = b^(|H|-1)、s = 2 * m * Q + 2 * m、
B = b^s。由 exists_block 取 λ₀ 使 j * B ≤ m * λ₀ < j * B + m；由窗口引理取 D 使
λ₀ ≤ D < λ₀ + 2 * Q 且 Φ(D) = y - a。置 u = m * D + r - j * B，则 j * B ≤ m * D + r
故 u ≥ 0，且由 D < λ₀ + 2Q 与 m * λ₀ < j * B + m 得
u ≤ m * D + r - j * B < 2 * m * Q + m + r < 2 * m * Q + 2 * m = s < B。
于是 j * B + u = m * D + r，模 m 为 r、商为 D，即所需后缀（长度 s、值 u）。
t = 1 时在 famG_lower 的坐标类分离中取 y = a₀（U = a₀ +ᵥ K 的代表）、
a = Φ(NB(j,x)/k)：该后缀使 Φ(NB/k) + Φ(D) = a₀ ∈ U，故被 (j, x) 接受；
若也被 (j', x') 接受，模 k 并约去 b^s（gcd(k, b) = 1）得 j' = j，
再由 U 的 t = 1 刻画得 Φ(NB'/k) - Φ(NB/k) ∈ K，即 x' = x。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Finite G]

/-! ### 坐标类分离的后缀（纸面稿 §3.3 的具体构造） -/

/-- 对任意 j < m、y ∈ U、a ∈ H，存在长度 s ≥ m 的后缀值 u，
使 j * b^s + u ≡ r [MOD m] 且 Φ((j * b^s + u) / m) = y - a。 -/
lemma exists_suffix_Phi (b : ℕ) (φ : ℕ → G) (S : Set G) (m r : ℕ) (a y : G)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hm : 0 < m) (hr : r < m)
    (hy : y ∈ Utar b φ S) (ha : a ∈ Hgen b φ) (j : ℕ) (hj : j < m) :
    ∃ s u, u < b ^ s ∧ (j * b ^ s + u) % m = r ∧
      Phi b φ ((j * b ^ s + u) / m) = y - a ∧ m ≤ s := by
  have hh : y - a ∈ Hgen b φ := (Hgen b φ).sub_mem (Utar_subset_Hgen b φ S hy) ha
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * (m * b ^ (Nat.card (Hgen b φ) - 1)) + 2 * m := ⟨_, rfl⟩
  obtain ⟨lo, hlo1, hlo2⟩ := exists_block (j * b ^ s) m hm
  obtain ⟨D, hloD, hdlt, hdPhi⟩ := window_Phi b φ hb hφ0 lo (y - a) hh
  obtain ⟨u, hu⟩ : ∃ u, u = m * D + r - j * b ^ s := ⟨_, rfl⟩
  have hle1 : m * (D + 1) ≤ m * (lo + 2 * b ^ (Nat.card (Hgen b φ) - 1)) :=
    Nat.mul_le_mul_left m (by omega)
  have e1 : m * (D + 1) = m * D + m := by ring
  have e2 : m * (lo + 2 * b ^ (Nat.card (Hgen b φ) - 1)) =
      m * lo + 2 * (m * b ^ (Nat.card (Hgen b φ) - 1)) := by ring
  have huS : u < s := by omega
  have hsltb : s < b ^ s := Nat.lt_pow_self (by omega)
  have hjB : j * b ^ s ≤ m * D + r := by
    have hle : m * lo ≤ m * D := Nat.mul_le_mul_left m hloD
    omega
  have hsum : j * b ^ s + u = m * D + r := by omega
  refine ⟨s, u, lt_trans huS hsltb, ?_, ?_, by omega⟩
  · rw [hsum, Nat.add_comm (m * D) r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · rw [hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
    exact hdPhi

/-! ### 代表元 -/

/-- 短词类 α < z 的代表：P 在 α 成立、在其下不成立（t = 1 时取
U 的代表 a₀ 补齐商的状态）。 -/
lemma exists_repA (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r α : ℕ) (a₀ : G)
    (ha₀U : a₀ ∈ Utar b φ S) (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k)
    (hr : r < k * b ^ z) (hα : α < z) :
    ∃ N, P b φ S k z r N α ∧ ∀ β < α, ¬ P b φ S k z r N β := by
  have hz : b ^ z = b ^ (z - α) * b ^ α := by rw [← pow_add, Nat.sub_add_cancel hα.le]
  have hK : 0 < k * b ^ (z - α) := Nat.mul_pos hk (pow_pos (by omega) _)
  have ho : r / b ^ α < k * b ^ (z - α) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) α)]
    calc r < k * b ^ z := hr
      _ = k * b ^ (z - α) * b ^ α := by rw [hz]; ring
  obtain ⟨τ, hτ, hav⟩ := avoid b α (k * b ^ (z - α)) (r / b ^ α) hb hK (fun β => r / b ^ β)
  obtain ⟨A, hA⟩ := exists_pad b φ hb hφ0 α τ a₀ hτ (Utar_subset_Hgen b φ S ha₀U)
  refine ⟨k * b ^ (z - α) * (A * b ^ α + τ) + r / b ^ α, ?_, ?_⟩
  · have hm : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos (by omega) z)
    have e2 : b ^ α * (r / b ^ α) + r % b ^ α = r := Nat.div_add_mod r (b ^ α)
    have hval : (k * b ^ (z - α) * (A * b ^ α + τ) + r / b ^ α) * b ^ α + r % b ^ α =
        k * b ^ z * (A * b ^ α + τ) + r := by
      have h' : (k * b ^ (z - α) * (A * b ^ α + τ) + r / b ^ α) * b ^ α + r % b ^ α =
          k * (b ^ (z - α) * b ^ α) * (A * b ^ α + τ) + (b ^ α * (r / b ^ α) + r % b ^ α) := by
        ring
      rw [h', e2, ← hz]
    unfold P inTG
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hm, Nat.div_eq_of_lt hr,
      add_zero, hA]
    exact ⟨rfl, ha₀U.1⟩
  · intro β hβ hPβ
    have h1 := modP b φ S k z r _ β hb hk (by omega) hPβ
    have hsplit : k * b ^ (z - β) = k * b ^ (z - α) * b ^ (α - β) := by
      rw [Nat.mul_assoc, ← pow_add]; congr 2; omega
    rw [hsplit, mod_mul_add _ _ _ _ (pow_pos (by omega) _) ho, mod_low b A τ α β hβ.le] at h1
    exact hav β hβ h1

/-- 坐标类 (j, x) 的代表：键为 (j, x) 且 z 以下无 P。 -/
lemma exists_repB (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r j : ℕ)
    (x : ↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ))
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hj : j < k) :
    ∃ N, N % k = j ∧ kappa b φ S hb (N / k) = x ∧ ∀ β < z, ¬ P b φ S k z r N β := by
  obtain ⟨aH, haH⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨τ, hτ, hav⟩ := avoid b z k j hb hk (fun β => r / b ^ β)
  obtain ⟨A, hA⟩ := exists_pad b φ hb hφ0 z τ (aH : G) hτ aH.2
  refine ⟨k * (A * b ^ z + τ) + j, ?_, ?_, ?_⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  · have hdiv : (k * (A * b ^ z + τ) + j) / k = A * b ^ z + τ := by
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hj, add_zero]
    have hPhiH : PhiH b φ hb (A * b ^ z + τ) = aH := Subtype.ext hA
    rw [hdiv]
    unfold kappa
    rw [hPhiH]
    exact haH
  · intro β hβ hPβ
    have h1 := modP b φ S k z r _ β hb hk hβ.le hPβ
    rw [mod_mul_add _ _ _ _ (pow_pos (by omega) _) hj, mod_low b A τ z β hβ.le] at h1
    exact hav β hβ h1

/-! ### 左商族的词形式 -/

lemma mem_famG_word (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r N s u : ℕ) (hb : 2 ≤ b)
    (hk : 0 < k) (hr : r < k * b ^ z) (hu : u < b ^ s) :
    wordOfLen hb s u ∈ famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb N) ↔
      inTG b φ S (k * b ^ z) r (N * b ^ s + u) := by
  rw [mem_famOf_LG b φ S k z r hb hk hr, val_wordOfNat, wordOfLen_length hb hu, val_wordOfLen]

lemma mem_famG_P (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r N α : ℕ) (hb : 2 ≤ b)
    (hk : 0 < k) (hr : r < k * b ^ z) :
    wordOfLen hb α (r % b ^ α) ∈ famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb N) ↔
      P b φ S k z r N α :=
  mem_famG_word b φ S k z r N α _ hb hk hr (Nat.mod_lt _ (pow_pos (by omega) α))

/-! ### 下界 -/

/-- 下界：z + k * c 个左商两两不同（t = 1）。 -/
lemma famG_lower (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k * b ^ z)
    (ht : tCnt b φ S = 1)
    (hfin : Finite (Set.range (famOf (LG b φ S (k * b ^ z) r)))) :
    z + k * cIdx b φ S ≤ Nat.card (Set.range (famOf (LG b φ S (k * b ^ z) r))) := by
  haveI := hfin
  have hm : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos (by omega) z)
  obtain ⟨a₀, hU⟩ := (tCnt_eq_one_iff b φ S).1 ht
  have ha₀U : a₀ ∈ Utar b φ S := by
    rw [hU, Set.mem_vadd_set]
    exact ⟨0, (Kstab b φ S).zero_mem, by simp⟩
  choose NA hNA using fun α : Fin z =>
    exists_repA b φ S k z r α.val a₀ ha₀U hb hφ0 hk hr α.isLt
  choose NB hNB using fun p : Fin k ×
        (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) =>
    exists_repB b φ S k z r p.1.val p.2 hb hφ0 hk p.1.isLt
  let rep : Fin z ⊕ (Fin k × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ))) → ℕ :=
    fun i => Sum.elim NA NB i
  let F : Fin z ⊕ (Fin k × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ))) →
      Set.range (famOf (LG b φ S (k * b ^ z) r)) :=
    fun i => ⟨famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (rep i)), _, rfl⟩
  have hF : Function.Injective F := by
    intro i i' hii
    have hfam : famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (rep i)) =
        famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (rep i')) := congrArg Subtype.val hii
    -- the short separating word for class α
    have sep : ∀ (α : Fin z) (i'' : Fin z ⊕
          (Fin k × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)))),
        famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (NA α)) =
          famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (rep i'')) →
        P b φ S k z r (rep i'') α.val := by
      intro α i'' h
      rw [← mem_famG_P b φ S k z r _ _ hb hk hr, ← h, mem_famG_P b φ S k z r _ _ hb hk hr]
      exact (hNA α).1
    rcases i with α | ⟨j, x⟩ <;> rcases i' with α' | ⟨j', x'⟩
    · have h1 := sep α (Sum.inl α') hfam
      have h2 := sep α' (Sum.inl α) hfam.symm
      have h1' := (hNA α').2 α.val
      have h2' := (hNA α).2 α'.val
      congr 1
      apply Fin.ext
      rcases lt_trichotomy α.val α'.val with h | h | h
      · exact absurd h1 (h1' h)
      · exact h
      · exact absurd h2 (h2' h)
    · exact absurd (sep α (Sum.inr (j', x')) hfam) ((hNB (j', x')).2.2 α.val α.isLt)
    · exact absurd (sep α' (Sum.inr (j, x)) hfam.symm) ((hNB (j, x)).2.2 α'.val α'.isLt)
    · obtain ⟨s, u, hu, hmod, hPhiD, hms⟩ :=
        exists_suffix_Phi b φ S (k * b ^ z) r (Phi b φ (NB (j, x) / k)) a₀ hb hφ0 hm hr ha₀U
          (Phi_mem_Hgen b φ _ hb) j.val
          (lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_right k (pow_pos (by omega) z)))
      have hzs : z ≤ s := by
        have h1 : z < b ^ z := Nat.lt_pow_self (by omega)
        have h2 : b ^ z ≤ k * b ^ z := Nat.le_mul_of_pos_left _ hk
        omega
      have hmemB : ∀ p : Fin k × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)),
          wordOfLen hb s u ∈ famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (NB p)) ↔
            (p.1.val * b ^ s + u) % (k * b ^ z) = r ∧
            Phi b φ (NB p / k) + Phi b φ ((p.1.val * b ^ s + u) / (k * b ^ z)) ∈ Utar b φ S := by
        intro p
        rw [mem_famG_word b φ S k z r _ s u hb hk hr hu,
          long_iff b φ S k z r _ s u hb hφ0 hk hzs hu, (hNB p).1]
      have hacc : Phi b φ (NB (j, x) / k) +
          Phi b φ ((j.val * b ^ s + u) / (k * b ^ z)) ∈ Utar b φ S := by
        rw [hPhiD]
        have e : Phi b φ (NB (j, x) / k) + (a₀ - Phi b φ (NB (j, x) / k)) = a₀ := by abel
        rw [e]
        exact ha₀U
      have hP : wordOfLen hb s u ∈ famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (NB (j, x))) :=
        (hmemB (j, x)).2 ⟨hmod, hacc⟩
      have hQ : wordOfLen hb s u ∈ famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (NB (j', x'))) := by
        have : rep (Sum.inr (j, x)) = NB (j, x) := rfl
        have : rep (Sum.inr (j', x')) = NB (j', x') := rfl
        change wordOfLen hb s u ∈ famOf (LG b φ S (k * b ^ z) r)
          (wordOfNat hb (rep (Sum.inr (j', x'))))
        rw [← hfam]; exact hP
      obtain ⟨hmodQ, haccQ⟩ := (hmemB (j', x')).1 hQ
      have hjj : j.val = j'.val := by
        have e1 := Nat.mod_mul_right_mod (j.val * b ^ s + u) k (b ^ z)
        have e2 := Nat.mod_mul_right_mod (j'.val * b ^ s + u) k (b ^ z)
        rw [hmod] at e1; rw [hmodQ] at e2
        exact eq_of_mod_eq k (b ^ s) u j.val j'.val (r % k) hk (Nat.Coprime.pow_right s hkb)
          j.isLt j'.isLt e1.symm e2.symm
      rw [← hjj] at haccQ
      rw [hPhiD] at haccQ
      have hKmem : Phi b φ (NB (j', x') / k) - Phi b φ (NB (j, x) / k) ∈ Kstab b φ S := by
        have h2 := (mem_Utar_iff_t1 b φ S a₀ hU _).1 haccQ
        have e : (Phi b φ (NB (j', x') / k) + (a₀ - Phi b φ (NB (j, x) / k))) - a₀ =
            Phi b φ (NB (j', x') / k) - Phi b φ (NB (j, x) / k) := by abel
        rwa [e] at h2
      have hkap : kappa b φ S hb (NB (j', x') / k) = kappa b φ S hb (NB (j, x) / k) :=
        (kappa_eq_iff b φ S hb _ _).2 hKmem
      rw [(hNB (j', x')).2.1, (hNB (j, x)).2.1] at hkap
      congr 1
      exact Prod.ext (Fin.ext hjj) hkap.symm
  have h := Nat.card_le_card_of_injective F hF
  have hc : cIdx b φ S =
      Nat.card (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) := rfl
  rw [hc]
  simpa [Nat.card_sum, Nat.card_prod] using h

end GroupSC
