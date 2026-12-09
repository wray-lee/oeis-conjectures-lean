import Proofs.GroupSC_AlignedUp
import Proofs.GroupSC_Lower

/-!
# GroupSC 第二阶段：一般 t 的下界与 aligned formula

对应纸面稿 §3（代表与下界）与定理 A（一般 t）。

* `exists_repA_gen`、`exists_repA_lam`：短类 `(α, λ)` 的代表（§3.2）。与第一阶段 Lower 的 `exists_repA`
  同一构造，但取 `Φ(Y) = a₀` 的 `a₀ ∈ U` 由 `λ ∈ U/K` 给出，并多交付 `κ(Y) = λ`。
* `lam_sep`：同一 `α`、不同 `λ` 的两个短类，用 Suffix 的 `exists_suffix_sep`（(3.4) 与引理 4 的合成）分离（§3.3）。
* `coord_eq_of_famOf_eq`：坐标类 `(j, x)` 的分离（§3.3 最后两段）：左商相等推出 `N % k = N' % k` 与
  `κ(N/k) = κ(N'/k)`。第一坐标用任意 `y ∈ U`（要求 `U ≠ ∅`）与 Lower 的 `exists_suffix_Phi`，
  第二坐标再用 (3.4) 选出 `y`。
* `famG_lower_gen`：`z * t + k * c` 个左商两两不同。
* `sc_LG_aligned`：定理 A（一般 `t`），上界来自 AlignedUp 的 `famG_upper_gen`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Finite G]

/-! ### 短类代表（纸面稿 §3.2） -/

/-- 短词类 `α < z` 的代表：`P` 在 `α` 成立、在其下不成立，且 `Φ(Y) = a₀`（`a₀ ∈ U` 任取）。 -/
lemma exists_repA_gen (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r α : ℕ) (a₀ : G)
    (ha₀U : a₀ ∈ Utar b φ S) (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k)
    (hr : r < k * b ^ z) (hα : α < z) :
    ∃ N, P b φ S k z r N α ∧ (∀ β < α, ¬ P b φ S k z r N β) ∧
      Phi b φ (Yq b k z r N α) = a₀ := by
  have hz : b ^ z = b ^ (z - α) * b ^ α := by rw [← pow_add, Nat.sub_add_cancel hα.le]
  have hK : 0 < k * b ^ (z - α) := Nat.mul_pos hk (pow_pos (by omega) _)
  have ho : r / b ^ α < k * b ^ (z - α) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) α)]
    calc r < k * b ^ z := hr
      _ = k * b ^ (z - α) * b ^ α := by rw [hz]; ring
  obtain ⟨τ, hτ, hav⟩ := avoid b α (k * b ^ (z - α)) (r / b ^ α) hb hK (fun β => r / b ^ β)
  obtain ⟨A, hA⟩ := exists_pad b φ hb hφ0 α τ a₀ hτ (Utar_subset_Hgen b φ S ha₀U)
  have hm : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos (by omega) z)
  have e2 : b ^ α * (r / b ^ α) + r % b ^ α = r := Nat.div_add_mod r (b ^ α)
  have hval : (k * b ^ (z - α) * (A * b ^ α + τ) + r / b ^ α) * b ^ α + r % b ^ α =
      k * b ^ z * (A * b ^ α + τ) + r := by
    have h' : (k * b ^ (z - α) * (A * b ^ α + τ) + r / b ^ α) * b ^ α + r % b ^ α =
        k * (b ^ (z - α) * b ^ α) * (A * b ^ α + τ) + (b ^ α * (r / b ^ α) + r % b ^ α) := by
      ring
    rw [h', e2, ← hz]
  refine ⟨k * b ^ (z - α) * (A * b ^ α + τ) + r / b ^ α, ?_, ?_, ?_⟩
  · unfold P inTG
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hm, Nat.div_eq_of_lt hr,
      add_zero, hA]
    exact ⟨rfl, ha₀U.1⟩
  · intro β hβ hPβ
    have h1 := modP b φ S k z r _ β hb hk (by omega) hPβ
    have hsplit : k * b ^ (z - β) = k * b ^ (z - α) * b ^ (α - β) := by
      rw [Nat.mul_assoc, ← pow_add]; congr 2; omega
    rw [hsplit, mod_mul_add _ _ _ _ (pow_pos (by omega) _) ho, mod_low b A τ α β hβ.le] at h1
    exact hav β hβ h1
  · unfold Yq
    rw [hval, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
    exact hA

/-- 短类 `(α, λ)` 的代表：`λ ∈ U/K` 时取 `a₀ ∈ U` 代表 `λ`，使 `κ(Y) = λ`。 -/
lemma exists_repA_lam (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r α : ℕ) (lam : ↥(UK b φ S))
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hr : r < k * b ^ z) (hα : α < z) :
    ∃ N, P b φ S k z r N α ∧ (∀ β < α, ¬ P b φ S k z r N β) ∧
      kappa b φ S hb (Yq b k z r N α) = lam.1 := by
  obtain ⟨u, huU, hu⟩ := lam.2
  obtain ⟨N, h1, h2, h3⟩ := exists_repA_gen b φ S k z r α (u : G) huU hb hφ0 hk hr hα
  refine ⟨N, h1, h2, ?_⟩
  have hY : PhiH b φ hb (Yq b k z r N α) = u := Subtype.ext h3
  unfold kappa
  rw [hY]
  exact hu

/-! ### 分离 -/

/-- 同一短词长度 `α`、不同 `λ`（纸面稿 §3.3）：两个前缀的左商不同。 -/
lemma lam_sep (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r N N' α : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hk : 0 < k) (hr : r < k * b ^ z) (hαz : α ≤ z)
    (hP : P b φ S k z r N α) (hP' : P b φ S k z r N' α)
    (hne : kappa b φ S hb (Yq b k z r N α) ≠ kappa b φ S hb (Yq b k z r N' α)) :
    famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb N) ≠
      famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb N') := by
  intro hfam
  have hm : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos (by omega) z)
  obtain ⟨ℓ0, hℓ0⟩ := exists_suffix_sep b φ S (k * b ^ z) r (r / b ^ α)
    (PhiH b φ hb (Yq b k z r N α)) (PhiH b φ hb (Yq b k z r N' α)) hb hφ0 hm hr hne
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = max ℓ0 α := ⟨_, rfl⟩
  obtain ⟨e, he, hmod, hacc, hrej⟩ := hℓ0 ℓ (hℓ ▸ le_max_left _ _)
  have hαl : α ≤ ℓ := hℓ ▸ le_max_right _ _
  have hmem : ∀ n, P b φ S k z r n α →
      (wordOfLen hb ℓ e ∈ famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb n) ↔
        ((r / b ^ α) * b ^ ℓ + e) % (k * b ^ z) = r ∧
        Phi b φ (Yq b k z r n α) + Phi b φ (((r / b ^ α) * b ^ ℓ + e) / (k * b ^ z)) ∈
          Utar b φ S) := fun n hn => by
    rw [mem_famG_word b φ S k z r n ℓ e hb hk hr he,
      alpha_iff b φ S k z r n α ℓ e hb hφ0 hk hr hαz hαl he hn]
  have h1 : wordOfLen hb ℓ e ∈ famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb N) :=
    (hmem N hP).2 ⟨hmod, hacc⟩
  rw [hfam] at h1
  exact hrej ((hmem N' hP').1 h1).2

/-- 坐标类（纸面稿 §3.3 最后两段）：两个前缀的左商相等，则 `N % k = N' % k`
且 `κ(N/k) = κ(N'/k)`。需要 `U ≠ ∅`（第一坐标要有可接受的后缀）。 -/
lemma coord_eq_of_famOf_eq (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k * b ^ z)
    (hU : (Utar b φ S).Nonempty) (N N' : ℕ)
    (hfam : famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb N) =
      famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb N')) :
    N % k = N' % k ∧ kappa b φ S hb (N / k) = kappa b φ S hb (N' / k) := by
  have hm : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos (by omega) z)
  have key : ∀ y ∈ Utar b φ S, N % k = N' % k ∧
      Phi b φ (N' / k) + (y - Phi b φ (N / k)) ∈ Utar b φ S := by
    intro y hy
    obtain ⟨s, u, hu, hmod, hPhiD, hms⟩ :=
      exists_suffix_Phi b φ S (k * b ^ z) r (Phi b φ (N / k)) y hb hφ0 hm hr hy
        (Phi_mem_Hgen b φ _ hb) (N % k)
        (lt_of_lt_of_le (Nat.mod_lt _ hk) (Nat.le_mul_of_pos_right k (pow_pos (by omega) z)))
    have hzs : z ≤ s := by
      have h1 : z < b ^ z := Nat.lt_pow_self (by omega)
      have h2 : b ^ z ≤ k * b ^ z := Nat.le_mul_of_pos_left _ hk
      omega
    have hmem : ∀ n, wordOfLen hb s u ∈ famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb n) ↔
        ((n % k) * b ^ s + u) % (k * b ^ z) = r ∧
        Phi b φ (n / k) + Phi b φ (((n % k) * b ^ s + u) / (k * b ^ z)) ∈ Utar b φ S := by
      intro n
      rw [mem_famG_word b φ S k z r n s u hb hk hr hu,
        long_iff b φ S k z r n s u hb hφ0 hk hzs hu]
    have hP : wordOfLen hb s u ∈ famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb N) := by
      refine (hmem N).2 ⟨hmod, ?_⟩
      rw [hPhiD, show Phi b φ (N / k) + (y - Phi b φ (N / k)) = y by abel]
      exact hy
    rw [hfam] at hP
    obtain ⟨hmodQ, haccQ⟩ := (hmem N').1 hP
    have hjj : N % k = N' % k := by
      have e1 := Nat.mod_mul_right_mod ((N % k) * b ^ s + u) k (b ^ z)
      have e2 := Nat.mod_mul_right_mod ((N' % k) * b ^ s + u) k (b ^ z)
      rw [hmod] at e1
      rw [hmodQ] at e2
      exact eq_of_mod_eq k (b ^ s) u (N % k) (N' % k) (r % k) hk (Nat.Coprime.pow_right s hkb)
        (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) e1.symm e2.symm
    refine ⟨hjj, ?_⟩
    rw [← hjj, hPhiD] at haccQ
    exact haccQ
  obtain ⟨y0, hy0⟩ := hU
  refine ⟨(key y0 hy0).1, ?_⟩
  by_contra hne
  obtain ⟨y, hy, hyδ⟩ := exists_sep_of_mk_ne b φ S (PhiH b φ hb (N / k)) (PhiH b φ hb (N' / k)) hne
  apply hyδ
  have e : y + ((PhiH b φ hb (N' / k) : G) - PhiH b φ hb (N / k)) =
      Phi b φ (N' / k) + (y - Phi b φ (N / k)) := by
    change y + (Phi b φ (N' / k) - Phi b φ (N / k)) = _
    abel
  rw [e]
  exact (key y hy).2

/-! ### 下界 -/

/-- 下界：`z * t + k * c` 个左商两两不同（纸面稿 §3）。 -/
lemma famG_lower_gen (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k * b ^ z)
    (hU : (Utar b φ S).Nonempty)
    (hfin : Finite (Set.range (famOf (LG b φ S (k * b ^ z) r)))) :
    z * tCnt b φ S + k * cIdx b φ S ≤
      Nat.card (Set.range (famOf (LG b φ S (k * b ^ z) r))) := by
  have := hfin
  choose NA hNA using fun p : Fin z × ↥(UK b φ S) =>
    exists_repA_lam b φ S k z r p.1.val p.2 hb hφ0 hk hr p.1.isLt
  choose NB hNB using fun p : Fin k ×
        (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) =>
    exists_repB b φ S k z r p.1.val p.2 hb hφ0 hk p.1.isLt
  let rep : (Fin z × ↥(UK b φ S)) ⊕
      (Fin k × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ))) → ℕ :=
    fun i => Sum.elim NA NB i
  let F : (Fin z × ↥(UK b φ S)) ⊕
      (Fin k × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ))) →
      Set.range (famOf (LG b φ S (k * b ^ z) r)) :=
    fun i => ⟨famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (rep i)), _, rfl⟩
  have hF : Function.Injective F := by
    intro i i' hii
    have hfam : famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (rep i)) =
        famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (rep i')) := congrArg Subtype.val hii
    -- the short separating word for class (α, λ)
    have sep : ∀ (p : Fin z × ↥(UK b φ S)) (i'' : (Fin z × ↥(UK b φ S)) ⊕
          (Fin k × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)))),
        famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (NA p)) =
          famOf (LG b φ S (k * b ^ z) r) (wordOfNat hb (rep i'')) →
        P b φ S k z r (rep i'') p.1.val := by
      intro p i'' h
      rw [← mem_famG_P b φ S k z r _ _ hb hk hr, ← h, mem_famG_P b φ S k z r _ _ hb hk hr]
      exact (hNA p).1
    rcases i with ⟨α, lam⟩ | ⟨j, x⟩ <;> rcases i' with ⟨α', lam'⟩ | ⟨j', x'⟩
    · have h1 := sep (α, lam) (Sum.inl (α', lam')) hfam
      have h2 := sep (α', lam') (Sum.inl (α, lam)) hfam.symm
      have h1' := (hNA (α', lam')).2.1 α.val
      have h2' := (hNA (α, lam)).2.1 α'.val
      have hαα : α = α' := by
        apply Fin.ext
        rcases lt_trichotomy α.val α'.val with h | h | h
        · exact absurd h1 (h1' h)
        · exact h
        · exact absurd h2 (h2' h)
      subst hαα
      have hlam : lam = lam' := by
        by_contra hne
        have e1 : kappa b φ S hb (Yq b k z r (NA (α, lam)) α.val) = lam.1 := (hNA (α, lam)).2.2
        have e2 : kappa b φ S hb (Yq b k z r (NA (α, lam')) α.val) = lam'.1 :=
          (hNA (α, lam')).2.2
        refine lam_sep b φ S k z r _ _ α.val hb hφ0 hk hr α.isLt.le (hNA (α, lam)).1
          (hNA (α, lam')).1 ?_ hfam
        rw [e1, e2]
        exact fun h => hne (Subtype.ext h)
      subst hlam
      rfl
    · exact absurd (sep (α, lam) (Sum.inr (j', x')) hfam) ((hNB (j', x')).2.2 α.val α.isLt)
    · exact absurd (sep (α', lam') (Sum.inr (j, x)) hfam.symm) ((hNB (j, x)).2.2 α'.val α'.isLt)
    · have hc := coord_eq_of_famOf_eq b φ S k z r hb hφ0 hk hkb hr hU (NB (j, x)) (NB (j', x'))
        hfam
      have hj1 : NB (j, x) % k = j.val := (hNB (j, x)).1
      have hj2 : NB (j', x') % k = j'.val := (hNB (j', x')).1
      have hjj : j = j' := Fin.ext (by rw [← hj1, ← hj2]; exact hc.1)
      have e1 : kappa b φ S hb (NB (j, x) / k) = x := (hNB (j, x)).2.1
      have e2 : kappa b φ S hb (NB (j', x') / k) = x' := (hNB (j', x')).2.1
      have hxx : x = x' := e1.symm.trans (hc.2.trans e2)
      subst hjj
      subst hxx
      rfl
  have h := Nat.card_le_card_of_injective F hF
  have hc : cIdx b φ S =
      Nat.card (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) := rfl
  rw [hc, ← card_UK_eq_tCnt b φ S]
  simpa [Nat.card_sum, Nat.card_prod] using h

/-! ### 定理 A（一般 t） -/

/-- 定理 A，一般 `t`。 -/
theorem sc_LG_aligned (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (hU : (Utar b φ S).Nonempty) :
    sc (LG b φ S (k * b ^ z) r) = k * cIdx b φ S + z * tCnt b φ S := by
  obtain ⟨hfin, hup⟩ := famG_upper_gen b φ S k z r hb hφ0 hk hr
  have hlow := famG_lower_gen b φ S k z r hb hφ0 hk hkb hr hU hfin
  rw [sc_eq_card_famOf]
  have heq : k * cIdx b φ S + z * tCnt b φ S = z * tCnt b φ S + k * cIdx b φ S := by ring
  rw [heq]
  exact le_antisymm hup hlow

end GroupSC
