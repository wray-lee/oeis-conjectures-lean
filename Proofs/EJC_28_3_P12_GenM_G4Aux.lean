import Proofs.EJC_28_3_P12_GenM_BpBridge

namespace EJC28P12

/-- `k / b^t` 在 `1 ≤ t < L` 上单射：`t` 由 `eKLow` 唯一定出。 -/
lemma g4_div_injOn (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hkb : Nat.Coprime k b) :
    Set.InjOn (fun t : ℕ => k / b ^ t)
      {t : ℕ | 1 ≤ t ∧ t < (Nat.digits b k).length} := by
  have hb0 : 0 < b := by omega
  intro t1 ht1 t2 ht2 heq
  obtain ⟨ht11, ht1L⟩ := ht1
  obtain ⟨ht21, ht2L⟩ := ht2
  simp only [] at heq
  have h1le : ∀ t : ℕ, t < (Nat.digits b k).length → 1 ≤ k / b ^ t := by
    intro t htL
    have h1 : b ^ t ≤ b ^ ((Nat.digits b k).length - 1) :=
      Nat.pow_le_pow_right hb0 (by omega)
    exact (Nat.one_le_div_iff (pow_pos hb0 t)).mpr
      (le_trans h1 (pow_len_pred_le hb hk))
  have hlt : ∀ t : ℕ, 1 ≤ t → k / b ^ t < k := by
    intro t ht1
    have hble : b ≤ b ^ t := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ t := Nat.pow_le_pow_right hb0 ht1
    exact Nat.div_lt_self hk (by omega)
  have hne_self : ∀ t : ℕ, 1 ≤ t → k / b ^ t * b ^ t ≠ k := by
    intro t ht1 heqk
    obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hb_dvd_k : b ∣ k := by
      refine ⟨b ^ t' * (k / b ^ t), ?_⟩
      conv_lhs => rw [← heqk]
      rw [ht', pow_succ]
      ring
    have hgcd : b ∣ Nat.gcd k b := Nat.dvd_gcd hb_dvd_k (Nat.dvd_refl b)
    rw [hkb] at hgcd
    have hle1 : b ≤ 1 := Nat.le_of_dvd zero_lt_one hgcd
    omega
  have hge_of : ∀ t : ℕ, 1 ≤ k / b ^ t → k ≤ k / b ^ t * b ^ (t + 1) := by
    intro t hs1t
    have hcrit : k < (k / b ^ t + 1) * b ^ t := by
      have hdiv : k / b ^ t < k / b ^ t + 1 := by omega
      exact (Nat.div_lt_iff_lt_mul (pow_pos hb0 t)).mp hdiv
    have hstrict : k < k / b ^ t * b ^ (t + 1) := by
      calc k < (k / b ^ t + 1) * b ^ t := hcrit
        _ ≤ (k / b ^ t * b) * b ^ t := Nat.mul_le_mul_right _ (by
            calc k / b ^ t + 1 ≤ k / b ^ t + k / b ^ t := by omega
              _ = 2 * (k / b ^ t) := by ring
              _ ≤ b * (k / b ^ t) := Nat.mul_le_mul_right _ hb
              _ = k / b ^ t * b := by ring)
        _ = k / b ^ t * b ^ (t + 1) := by rw [pow_succ]; ring
    exact hstrict.le
  have ht1eq : t1 = eKLow b k (k / b ^ t1) :=
    aux_eKLow_eq_of_spec b k (k / b ^ t1) t1 hb (h1le t1 ht1L) (hlt t1 ht11)
      (lt_of_le_of_ne (Nat.div_mul_le_self k (b ^ t1)) (hne_self t1 ht11)) (hge_of t1 (h1le t1 ht1L))
  have ht2eq : t2 = eKLow b k (k / b ^ t2) :=
    aux_eKLow_eq_of_spec b k (k / b ^ t2) t2 hb (h1le t2 ht2L) (hlt t2 ht21)
      (lt_of_le_of_ne (Nat.div_mul_le_self k (b ^ t2)) (hne_self t2 ht21)) (hge_of t2 (h1le t2 ht2L))
  rw [heq] at ht1eq
  omega

/-- `d ↦ a0 / b^d` 在商正时单射。 -/
lemma g4_a0_div_inj (b a0 d1 d2 : ℕ) (hb : 2 ≤ b)
    (hs1 : 1 ≤ a0 / b ^ d1) (heq : a0 / b ^ d1 = a0 / b ^ d2) : d1 = d2 := by
  have hb0 : 0 < b := by omega
  set s := a0 / b ^ d1
  have hs_pos : 1 ≤ s := hs1
  have hstep : ∀ x y : ℕ, x < y → a0 / b ^ x = s → a0 / b ^ y = s → False := by
    intro x y hxy hx hy
    have hlt1 : a0 < (s + 1) * b ^ x := by
      have hdiv : a0 / b ^ x < s + 1 := by omega
      exact (Nat.div_lt_iff_lt_mul (pow_pos hb0 x)).mp hdiv
    have hle2 : s * b ^ y ≤ a0 := by
      rw [← hy]
      exact Nat.div_mul_le_self a0 (b ^ y)
    have hpow : b ^ (x + 1) ≤ b ^ y := Nat.pow_le_pow_right hb0 (by omega)
    have hmul1 : s + 1 ≤ s * b := by
      calc s + 1 ≤ s + s := by omega
        _ = 2 * s := by ring
        _ ≤ b * s := Nat.mul_le_mul_right s hb
        _ = s * b := by ring
    have hchain : (s + 1) * b ^ x ≤ s * b ^ y := by
      calc (s + 1) * b ^ x ≤ (s * b) * b ^ x := Nat.mul_le_mul_right (b ^ x) hmul1
        _ = s * b ^ (x + 1) := by rw [pow_succ]; ring
        _ ≤ s * b ^ y := Nat.mul_le_mul_left s hpow
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep d1 d2 hlt rfl heq.symm
  · exact hstep d2 d1 hgt heq.symm rfl

/-- 商 `1 ≤ a0 / b^ℓ` 且 `a0 < k` 推出 `ℓ < (Nat.digits b k).length`。 -/
lemma g4_ell_lt_len (b k a0 ℓ : ℕ) (hb : 2 ≤ b) (ha0 : a0 < k)
    (hs1 : 1 ≤ a0 / b ^ ℓ) : ℓ < (Nat.digits b k).length := by
  have hb0 : 0 < b := by omega
  have h1 : b ^ ℓ ≤ a0 := by
    have h := (Nat.one_le_div_iff (pow_pos hb0 ℓ)).mp hs1
    exact h
  have h2 : k < b ^ (Nat.digits b k).length := lt_pow_len hb k
  have h3 : b ^ ℓ < b ^ (Nat.digits b k).length := by omega
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp h3

/-- 失败谓词中的 `Φ` 条件与 `extraG`（`j = 0`）中的 `Φ` 条件等价。 -/
lemma g4_phi_iff (b M R k s t0 d : ℕ) (hM : 2 ≤ M) (hR : R < M)
    (heK : eK b k s = -(t0 : ℤ)) :
    ((((d : ℤ) - (t0 : ℤ)) % (M : ℤ) = (R : ℤ)) ≠ ((R : ℤ) = 0)) ↔
      (if R = 0 then ¬ (M : ℤ) ∣ ((0 : ℤ) - (d : ℤ) - eK b k s)
       else (d : ℤ) - (0 : ℤ) + eK b k s ≡ (R : ℤ) [ZMOD (M : ℤ)]) := by
  rw [heK]
  by_cases hR0 : R = 0
  · subst hR0
    have hneg : (0 : ℤ) - (d : ℤ) - -(t0 : ℤ) = -((d : ℤ) - (t0 : ℤ)) := by ring
    rw [if_pos rfl, hneg, Int.dvd_neg, Int.dvd_iff_emod_eq_zero]
    simp
  · rw [if_neg hR0]
    unfold Int.ModEq
    have hsub : (d : ℤ) - (0 : ℤ) + -(t0 : ℤ) = (d : ℤ) - (t0 : ℤ) := by ring
    have hRmod : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hsub, hRmod]
    simp [hR0]

/-- `d ≤ t0` 且 `d ≠ t0`（`Φ` 在 `d = t0` 时恒假）给出 `d < t0`。 -/
lemma g4_d_lt_t0 (b M R k a0 d t0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkb : Nat.Coprime k b) (ha0 : a0 < k)
    (hs1 : 1 ≤ a0 / b ^ d)
    (ht1 : (a0 / b ^ d + 1) * b ^ t0 ≤ k)
    (ht2 : k ≤ (a0 / b ^ d) * b ^ (t0 + 1))
    (hphi : if R = 0 then ¬ (M : ℤ) ∣ ((0 : ℤ) - (d : ℤ) - eK b k (a0 / b ^ d))
            else (d : ℤ) - (0 : ℤ) + eK b k (a0 / b ^ d) ≡ (R : ℤ) [ZMOD (M : ℤ)]) :
    d < t0 := by
  have hb0 : 0 < b := by omega
  set s := a0 / b ^ d
  have hsk : s < k := lt_of_le_of_lt (Nat.div_le_self a0 (b ^ d)) ha0
  have hle : d ≤ t0 := by
    have hmul : s * b ^ d ≤ a0 := Nat.div_mul_le_self a0 (b ^ d)
    have hlt1 : s * b ^ d < s * b ^ (t0 + 1) := by omega
    have hlt2 : b ^ d < b ^ (t0 + 1) := Nat.lt_of_mul_lt_mul_left hlt1
    have hlt3 : d < t0 + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hlt2
    omega
  have hne : d ≠ t0 := by
    intro hdeq
    have htier := bp_tier_eq b k 0 s t0 hb hk hkb hs1 (by simpa using hsk)
      (by simpa using ht1) (by simpa using ht2)
    have heK : eK b k s = -(d : ℤ) := by omega
    rw [heK] at hphi
    by_cases hR0 : R = 0
    · rw [if_pos hR0] at hphi
      have hz : (0 : ℤ) - (d : ℤ) - -(d : ℤ) = 0 := by ring
      rw [hz] at hphi
      exact hphi (dvd_zero (M : ℤ))
    · rw [if_neg hR0] at hphi
      unfold Int.ModEq at hphi
      have hz : (d : ℤ) - (0 : ℤ) + -(d : ℤ) = 0 := by ring
      rw [hz, Int.zero_emod] at hphi
      have hRmod : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hRmod] at hphi
      exact hR0 (by omega)
  omega

/-- `G4_fail_card`：失败 transient 基数 `= L + extraG b M R k 0 a0`。 -/
lemma G4_fail_card (b M R k a0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b) (ha0 : a0 < k) :
    letI : DecidablePred (fun res : ℕ =>
      res = 0 ∨ isProperPrefix b k res = true ∨
        ∃ t0 ℓ : ℕ, (res + 1) * b ^ t0 ≤ k ∧ k ≤ res * b ^ (t0 + 1) ∧
          ℓ < t0 ∧ a0 / b ^ ℓ = res ∧
          (((ℓ : ℤ) - (t0 : ℤ)) % (M : ℤ) = (R : ℤ)) ≠ ((R : ℤ) = 0)) :=
      fun _ => Classical.propDecidable _
    ((Finset.range k).filter fun res =>
      res = 0 ∨ isProperPrefix b k res = true ∨
        ∃ t0 ℓ : ℕ, (res + 1) * b ^ t0 ≤ k ∧ k ≤ res * b ^ (t0 + 1) ∧
          ℓ < t0 ∧ a0 / b ^ ℓ = res ∧
          (((ℓ : ℤ) - (t0 : ℤ)) % (M : ℤ) = (R : ℤ)) ≠ ((R : ℤ) = 0)).card =
      (Nat.digits b k).length + extraG b M R k 0 a0 := by
  have hb0 : 0 < b := by omega
  classical
  rw [Finset.filter_congr_decidable]
  set L : ℕ := (Nat.digits b k).length with hLdef
  have hLpos : 0 < L := len_pos hb hk
  set P0 : ℕ → Prop := fun res => res = 0 with hP0
  set Pp : ℕ → Prop := fun res => isProperPrefix b k res = true with hPp
  set Pc : ℕ → Prop := fun res => ∃ t0 ℓ : ℕ, (res + 1) * b ^ t0 ≤ k ∧
    k ≤ res * b ^ (t0 + 1) ∧ ℓ < t0 ∧ a0 / b ^ ℓ = res ∧
    (((ℓ : ℤ) - (t0 : ℤ)) % (M : ℤ) = (R : ℤ)) ≠ ((R : ℤ) = 0) with hPc
  set S : Finset ℕ := (Finset.range k).filter (fun res => P0 res ∨ Pp res ∨ Pc res) with hS
  set S0 : Finset ℕ := (Finset.range k).filter P0 with hS0
  set Sp : Finset ℕ := (Finset.range k).filter Pp with hSp
  set Sc : Finset ℕ := (Finset.range k).filter Pc with hSc
  have hSdecomp : S = S0 ∪ Sp ∪ Sc := by
    rw [hS, hS0, hSp, hSc, Finset.filter_or, Finset.filter_or, Finset.union_assoc]
  have hS0eq : S0 = {0} := by
    rw [hS0]
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, hP0, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hx⟩; exact hx
    · intro hx; rw [hx]; exact ⟨hk, rfl⟩
  have hdisj_p_c : Disjoint Sp Sc := by
    rw [Finset.disjoint_left]
    intro x hxS hxC
    rw [hSp, Finset.mem_filter] at hxS
    rw [hSc, Finset.mem_filter] at hxC
    obtain ⟨-, hpp⟩ := hxS
    obtain ⟨hxk, t0, ℓ, ht1, ht2, -, -, -⟩ := hxC
    have hx1 : 1 ≤ x := ((isProperPrefix_iff b k x hb hk hkb).mp hpp).1
    have hfalse := (bp_exists_tier_iff b k 0 x hb hk hkb hx1 (by simpa using hxk)).mp
      ⟨t0, by simpa using ht1, by simpa using ht2⟩
    rw [hpp] at hfalse
    cases hfalse
  have hdisj_0_p : Disjoint ({0} : Finset ℕ) Sp := by
    rw [Finset.disjoint_left]
    intro x hx0 hxS
    rw [Finset.mem_singleton] at hx0
    rw [hSp, Finset.mem_filter] at hxS
    subst hx0
    obtain ⟨-, hpp⟩ := hxS
    have hpp' := (isProperPrefix_iff b k 0 hb hk hkb).mp hpp
    omega
  have hdisj_0_c : Disjoint ({0} : Finset ℕ) Sc := by
    rw [Finset.disjoint_left]
    intro x hx0 hxC
    rw [Finset.mem_singleton] at hx0
    rw [hSc, Finset.mem_filter] at hxC
    subst hx0
    obtain ⟨-, t0, ℓ, ht1, ht2, -, -, -⟩ := hxC
    omega
  set Tset : Finset ℕ := (Finset.range L).erase 0 with hTset
  have hcardT : Tset.card = L - 1 := by
    rw [hTset, Finset.card_erase_of_mem (Finset.mem_range.mpr hLpos), Finset.card_range]
  have hSp_bij : Tset.card = Sp.card := by
    apply Finset.card_bij (fun t _ => k / b ^ t)
    · intro t ht
      rw [hTset, Finset.mem_erase] at ht
      obtain ⟨ht0, htL⟩ := ht
      rw [Finset.mem_range] at htL
      have ht1 : 1 ≤ t := by omega
      rw [hSp, Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have hble : b ≤ b ^ t := by
          calc b = b ^ 1 := (pow_one b).symm
            _ ≤ b ^ t := Nat.pow_le_pow_right hb0 ht1
        exact Nat.div_lt_self hk (by omega)
      · rw [hPp]
        exact (isProperPrefix_iff b k (k / b ^ t) hb hk hkb).mpr
          ⟨by
            have h1 : b ^ t ≤ b ^ (L - 1) := Nat.pow_le_pow_right hb0 (by omega)
            exact (Nat.one_le_div_iff (pow_pos hb0 t)).mpr
              (le_trans h1 (pow_len_pred_le hb hk)), t, ht1, htL, rfl⟩
    · intro t1 ht1 t2 ht2 heq
      rw [hTset, Finset.mem_erase] at ht1 ht2
      obtain ⟨ht10, ht1L⟩ := ht1
      obtain ⟨ht20, ht2L⟩ := ht2
      rw [Finset.mem_range] at ht1L ht2L
      exact g4_div_injOn b k hb hk hkb ⟨by omega, ht1L⟩ ⟨by omega, ht2L⟩ heq
    · intro x hx
      rw [hSp, Finset.mem_filter] at hx
      obtain ⟨-, hxp⟩ := hx
      rw [hPp] at hxp
      obtain ⟨-, t, ht1, htL, hseq⟩ := (isProperPrefix_iff b k x hb hk hkb).mp hxp
      refine ⟨t, ?_, hseq.symm⟩
      rw [hTset, Finset.mem_erase, Finset.mem_range]
      exact ⟨by omega, htL⟩
  set Eset : Finset ℕ := (Finset.range (Nat.digits b (k * b ^ 0)).length).filter (fun d =>
    (if R = 0 then 0 else 0) ≤ d ∧
    1 ≤ a0 / b ^ d ∧
    (¬ ∃ t < (Nat.digits b k).length, 1 ≤ t ∧ a0 / b ^ d = k / b ^ t) ∧
    (if R = 0 then ¬ (M : ℤ) ∣ ((0 : ℤ) - (d : ℤ) - eK b k (a0 / b ^ d))
     else (d : ℤ) - (0 : ℤ) + eK b k (a0 / b ^ d) ≡ (R : ℤ) [ZMOD (M : ℤ)])) with hEset
  have hlen0 : (Nat.digits b (k * b ^ 0)).length = L := by
    rw [hLdef, pow_zero, Nat.mul_one]
  have hextra : extraG b M R k 0 a0 = Eset.card := by
    rw [hEset]
    exact extraG_eq_card b M R k 0 a0 hb hM hR hk hkb
  have hSc_bij : Eset.card = Sc.card := by
    apply Finset.card_bij (fun d _ => a0 / b ^ d)
    · intro d hd
      rw [hEset, Finset.mem_filter, Finset.mem_range, hlen0] at hd
      obtain ⟨-, -, hs1, hnotpp, hphi⟩ := hd
      have hsdk : a0 / b ^ d < k := lt_of_le_of_lt (Nat.div_le_self a0 (b ^ d)) ha0
      have hpp_false : isProperPrefix b k (a0 / b ^ d) = false := by
        cases hv : isProperPrefix b k (a0 / b ^ d) with
        | false => rfl
        | true =>
          obtain ⟨-, t, ht1, htL, hseq⟩ := (isProperPrefix_iff b k (a0 / b ^ d) hb hk hkb).mp hv
          exact False.elim (hnotpp ⟨t, htL, ht1, hseq⟩)
      obtain ⟨t0, ht1t, ht2t⟩ := (bp_exists_tier_iff b k 0 (a0 / b ^ d) hb hk hkb hs1
        (by simpa using hsdk)).mpr hpp_false
      simp only [pow_zero, Nat.mul_one] at ht1t ht2t
      have heK : eK b k (a0 / b ^ d) = -(t0 : ℤ) := by
        have h := bp_tier_eq b k 0 (a0 / b ^ d) t0 hb hk hkb hs1 (by simpa using hsdk)
          (by simpa using ht1t) (by simpa using ht2t)
        omega
      have hdlt : d < t0 := g4_d_lt_t0 b M R k a0 d t0 hb hM hR hk hkb ha0 hs1 ht1t ht2t hphi
      rw [hSc, Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr hsdk, ?_⟩
      rw [hPc]
      refine ⟨t0, d, ht1t, ht2t, hdlt, rfl, ?_⟩
      exact (g4_phi_iff b M R k (a0 / b ^ d) t0 d hM hR heK).mpr hphi
    · intro d1 hd1 d2 hd2 heq
      rw [hEset, Finset.mem_filter] at hd1
      exact g4_a0_div_inj b a0 d1 d2 hb hd1.2.2.1 heq
    · intro res hres
      rw [hSc, Finset.mem_filter] at hres
      obtain ⟨hresk, hpc⟩ := hres
      rw [hPc] at hpc
      obtain ⟨t0, ℓ, ht1t, ht2t, hlt, heqℓ, hphi⟩ := hpc
      have hs1 : 1 ≤ a0 / b ^ ℓ := by
        have hres1 : 1 ≤ res := by
          by_contra hcon
          have h0 : res = 0 := by omega
          rw [h0] at ht2t
          simp only [zero_mul] at ht2t
          omega
        rw [heqℓ]
        exact hres1
      have hresk' : a0 / b ^ ℓ < k := by rw [heqℓ]; exact Finset.mem_range.mp hresk
      have hℓL : ℓ < L := g4_ell_lt_len b k a0 ℓ hb ha0 hs1
      have hpp_false : isProperPrefix b k (a0 / b ^ ℓ) = false := by
        apply (bp_exists_tier_iff b k 0 (a0 / b ^ ℓ) hb hk hkb hs1 (by simpa using hresk')).mp
        refine ⟨t0, ?_, ?_⟩
        · simp only [pow_zero, Nat.mul_one]; rw [heqℓ]; exact ht1t
        · simp only [pow_zero, Nat.mul_one]; rw [heqℓ]; exact ht2t
      have hnotpp : ¬ ∃ t < (Nat.digits b k).length, 1 ≤ t ∧ a0 / b ^ ℓ = k / b ^ t := by
        rintro ⟨t, htL, ht1, hseq⟩
        have htrue : isProperPrefix b k (a0 / b ^ ℓ) = true :=
          (isProperPrefix_iff b k (a0 / b ^ ℓ) hb hk hkb).mpr ⟨hs1, t, ht1, htL, hseq⟩
        rw [hpp_false] at htrue
        cases htrue
      have heK : eK b k (a0 / b ^ ℓ) = -(t0 : ℤ) := by
        have h := bp_tier_eq b k 0 (a0 / b ^ ℓ) t0 hb hk hkb hs1 (by simpa using hresk')
          (by simp only [pow_zero, Nat.mul_one]; rw [heqℓ]; exact ht1t)
          (by simp only [pow_zero, Nat.mul_one]; rw [heqℓ]; exact ht2t)
        omega
      refine ⟨ℓ, ?_, heqℓ⟩
      rw [hEset, Finset.mem_filter, Finset.mem_range, hlen0]
      refine ⟨hℓL, ?_, hs1, hnotpp, ?_⟩
      · by_cases hR0 : R = 0 <;> simp [hR0]
      · exact (g4_phi_iff b M R k (a0 / b ^ ℓ) t0 ℓ hM hR heK).mp hphi
  have hdisj_0p_c : Disjoint ({0} ∪ Sp) Sc :=
    Finset.disjoint_union_left.mpr ⟨hdisj_0_c, hdisj_p_c⟩
  have hcardS : S.card = L + extraG b M R k 0 a0 := by
    rw [hSdecomp, hS0eq, Finset.card_union_of_disjoint hdisj_0p_c,
      Finset.card_union_of_disjoint hdisj_0_p, Finset.card_singleton,
      ← hSp_bij, hcardT, ← hSc_bij, hextra]
    omega
  exact hcardS

end EJC28P12
