import Proofs.PermSC_ZUpper

/-!
# PermSC M5b：aligned formula 的 z = 0 下界

每个长标签 `(j, β)` 都有代表；不同标签由行为区分后缀或接受后缀分离。
由此得到 `sc_LP_coprime`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PermSC

open EJC28P12

variable {σ : Type*} [Finite σ]

/-- 每个长标签都有代表。 -/
lemma exists_rep_label {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (k : ℕ) (hk : 0 < k)
    (p : Fin k × Cmin b δ c0 F) :
    ∃ N, label b δ c0 F k hk N = p := by
  obtain ⟨Y, hY⟩ := p.2.2
  change beh b δ F (run b δ Y c0) = (p.2 : Set ℕ) at hY
  refine ⟨k * Y + p.1.val, ?_⟩
  have hmod : (k * Y + p.1.val) % k = p.1.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.isLt]
  have hdiv : (k * Y + p.1.val) / k = Y := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt p.1.isLt, add_zero]
  apply Prod.ext
  · apply Fin.ext
    exact hmod
  · apply Subtype.ext
    change beh b δ F (run b δ ((k * Y + p.1.val) / k) c0) = (p.2 : Set ℕ)
    rw [hdiv, hY]

/-- 固定长度后缀的左商判据。 -/
lemma mem_famOf_LP_word {b : ℕ} (hb : 2 ≤ b) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (m r N ℓ e : ℕ) (hm : 0 < m) (hr : r < m) (he : e < b ^ ℓ) :
    wordOfLen hb ℓ e ∈ famOf (LP b δ c0 F m r) (wordOfNat hb N) ↔
      inTP b δ c0 F m r (N * b ^ ℓ + e) := by
  rw [mem_famOf_LP b δ c0 F m r hm hr, val_wordOfNat,
    wordOfLen_length hb he, val_wordOfLen]

/-- 左商相等强制长标签相等。不同行为用区分后缀，不同余数用接受后缀。 -/
lemma label_sep {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (k r N N' : ℕ) (hk : 0 < k) (hr : r < k)
    (hkb : Nat.Coprime k b) (hacc : 0 < accP b δ c0 F)
    (hfam : famOf (LP b δ c0 F k r) (wordOfNat hb N) =
      famOf (LP b δ c0 F k r) (wordOfNat hb N')) :
    label b δ c0 F k hk N = label b δ c0 F k hk N' := by
  have hmod_eq : N % k = N' % k := by
    by_contra hmod
    have hβ : (beh b δ F (run b δ (N / k) c0)).Nonempty :=
      beh_nonempty hb hδ0 c0 F hacc (β := beh b δ F (run b δ (N / k) c0)) ⟨N / k, rfl⟩
    obtain ⟨ℓ0, hℓ0⟩ := exists_suffix_acc hb hδ0 F k r (N % k) hk hr hβ
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = max ℓ0 1 := ⟨_, rfl⟩
    obtain ⟨e, he, hmodr, haccN⟩ := hℓ0 ℓ (hℓ ▸ le_max_left _ _)
    have hmem : ∀ X : ℕ,
        wordOfLen hb ℓ e ∈ famOf (LP b δ c0 F k r) (wordOfNat hb X) ↔
          ((X % k) * b ^ ℓ + e) % k = r ∧
            run b δ (((X % k) * b ^ ℓ + e) / k) (run b δ (X / k) c0) ∈ F := by
      intro X
      rw [mem_famOf_LP_word hb δ c0 F k r X ℓ e hk hr he,
        inTP_prefix hb hδ0 c0 F k r X ℓ e hk he]
    have hN : wordOfLen hb ℓ e ∈ famOf (LP b δ c0 F k r) (wordOfNat hb N) :=
      (hmem N).2 ⟨hmodr, haccN⟩
    rw [hfam] at hN
    obtain ⟨hmodN', _⟩ := (hmem N').1 hN
    have e1 := Nat.mod_mul_right_mod ((N % k) * b ^ ℓ + e) k 1
    have e2 := Nat.mod_mul_right_mod ((N' % k) * b ^ ℓ + e) k 1
    rw [hmodr] at e1
    rw [hmodN'] at e2
    exact hmod (eq_of_mod_eq k (b ^ ℓ) e (N % k) (N' % k) (r % k) hk
      (Nat.Coprime.pow_right ℓ hkb) (Nat.mod_lt _ hk) (Nat.mod_lt _ hk)
      (by simpa only [Nat.mul_one, Nat.mod_eq_of_lt hr, Nat.mod_mod, eq_comm] using e1.symm)
      (by simpa only [Nat.mul_one, Nat.mod_eq_of_lt hr, Nat.mod_mod, eq_comm] using e2.symm))
  apply Prod.ext
  · exact Fin.ext hmod_eq
  · apply Subtype.ext
    by_contra hbeh
    have hbeh' : beh b δ F (run b δ (N / k) c0) ≠ beh b δ F (run b δ (N' / k) c0) := hbeh
    obtain ⟨ℓ0, hℓ0⟩ := exists_suffix_sep hb hδ0 F k r (N % k) hk hr hbeh'
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = max ℓ0 1 := ⟨_, rfl⟩
    obtain ⟨e, he, hmodr, hsep⟩ := hℓ0 ℓ (hℓ ▸ le_max_left _ _)
    have hmem : ∀ X : ℕ,
        wordOfLen hb ℓ e ∈ famOf (LP b δ c0 F k r) (wordOfNat hb X) ↔
          ((X % k) * b ^ ℓ + e) % k = r ∧
            run b δ (((X % k) * b ^ ℓ + e) / k) (run b δ (X / k) c0) ∈ F := by
      intro X
      rw [mem_famOf_LP_word hb δ c0 F k r X ℓ e hk hr he,
        inTP_prefix hb hδ0 c0 F k r X ℓ e hk he]
    have hN : wordOfLen hb ℓ e ∈ famOf (LP b δ c0 F k r) (wordOfNat hb N) := by
      by_contra hN
      have hnotP : run b δ ((N % k * b ^ ℓ + e) / k) (run b δ (N / k) c0) ∉ F := by
        intro hP
        exact hN ((hmem N).2 ⟨hmodr, hP⟩)
      have hQ : run b δ ((N % k * b ^ ℓ + e) / k) (run b δ (N' / k) c0) ∈ F :=
        not_not.mp (hsep.not.mp hnotP)
      have hN' : wordOfLen hb ℓ e ∈ famOf (LP b δ c0 F k r) (wordOfNat hb N) := by
        rw [hfam]
        exact (hmem N').2 ⟨by simpa only [hmod_eq] using hmodr, by simpa only [hmod_eq] using hQ⟩
      exact hN hN'
    have hP := ((hmem N).1 hN).2
    rw [hfam] at hN
    have hQ := ((hmem N').1 hN).2
    exact (hsep.mp hP) (by simpa only [hmod_eq] using hQ)

/-- z = 0 的下界。 -/
lemma sc_LP_coprime_ge {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (k r : ℕ) (hk : 0 < k) (hr : r < k)
    (hkb : Nat.Coprime k b) (hacc : 0 < accP b δ c0 F) :
    k * Nat.card (Cmin b δ c0 F) ≤ sc (LP b δ c0 F k r) := by
  classical
  letI := Cmin_finite b δ c0 F
  letI := qT_finite hb hδ0 c0 F k r hk
  choose rep hrep using fun p : Fin k × Cmin b δ c0 F =>
    exists_rep_label hb hδ0 c0 F k hk p
  let f : Fin k × Cmin b δ c0 F → Set.range (qT b δ c0 F k r) := fun p =>
    ⟨qT b δ c0 F k r (rep p), ⟨rep p, rfl⟩⟩
  have hf : Function.Injective f := by
    intro p p' hpp'
    have hqT : qT b δ c0 F k r (rep p) = qT b δ c0 F k r (rep p') := congrArg Subtype.val hpp'
    have hfam : famOf (LP b δ c0 F k r) (wordOfNat hb (rep p)) =
        famOf (LP b δ c0 F k r) (wordOfNat hb (rep p')) := by
      have hqTfam : qT b δ c0 F k r (rep p) = qT b δ c0 F k r (rep p') := hqT
      have hwN : famOf (LP b δ c0 F k r) (wordOfNat hb (rep p)) = qT b δ c0 F k r (rep p) := by
        ext v
        rw [mem_famOf_LP b δ c0 F k r hk hr, val_wordOfNat]
        rfl
      have hwN' : famOf (LP b δ c0 F k r) (wordOfNat hb (rep p')) = qT b δ c0 F k r (rep p') := by
        ext v
        rw [mem_famOf_LP b δ c0 F k r hk hr, val_wordOfNat]
        rfl
      rw [hwN, hwN', hqTfam]
    have hsep := label_sep hb hδ0 c0 F k r (rep p) (rep p') hk hr hkb hacc hfam
    rw [hrep p, hrep p'] at hsep
    exact hsep
  have h := Nat.card_le_card_of_injective f hf
  rw [sc_eq_card_qT b δ c0 F k r hb hk hr]
  simpa [Nat.card_prod] using h

/-- z = 0 的 aligned formula。 -/
theorem sc_LP_coprime {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (k r : ℕ) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k) (hacc : 0 < accP b δ c0 F) :
    sc (LP b δ c0 F k r) = k * sc (LP b δ c0 F 1 0) := by
  rw [sc_one_eq_card_Cmin hb hδ0 c0 F]
  exact le_antisymm (sc_LP_coprime_le hb hδ0 c0 F k r hk hr)
    (sc_LP_coprime_ge hb hδ0 c0 F k r hk hr hkb hacc)

end PermSC
