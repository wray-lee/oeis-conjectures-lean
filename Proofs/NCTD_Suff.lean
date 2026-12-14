import Proofs.NCTD_Sem

/-!
# r41 NCTD：充分性（proof.md Lemma B，同键 ⟹ 同商）

按词长归纳：空词由键的接受位决定（`ncKey_acc`）；读首位 d 后两侧后继键仍相等
（`succ_key`），后继键用 `key_succ` 化成 `(1, [κ=c], muStep)` 形，再按两侧所在层
（`β<t`、`β=t`、`β>t`）比较：同层时记录值相同；跨层合并只发生在
`β<t` 与 t 孤儿（`L1>1`，`ℓ'=0`）、`β<t` 与顶层 merged（后继全在 t 下方）、
`β<t` 与顶层 crossed（后继全在 t 上方，接受位由 nxt 分量对齐）。
-/

namespace NCTD

open EJC28P12

/-- 读一位数后键仍相等（层序受限版，另两种次序由对称性补齐）。 -/
theorem succ_key_aux (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' d : ℕ) (hd : d < b)
    (h : ncKey b M R k r (N % k) (TD.xsOf b M (N / k)) =
      ncKey b M R k r (N' % k) (TD.xsOf b M (N' / k)))
    (hord : ¬ (TD.thresh b k < N % k ∧ N' % k ≤ TD.thresh b k) ∧
      ¬ (N % k = TD.thresh b k ∧ N' % k < TD.thresh b k)) :
    ncKey b M R k r ((N * b + d) % k) (TD.xsOf b M ((N * b + d) / k)) =
      ncKey b M R k r ((N' * b + d) % k) (TD.xsOf b M ((N' * b + d) / k)) := by
  have hkpos := kpos_nc b k hk1
  have hM0 : 0 < M := by omega
  have hb2 : 2 ≤ b := by omega
  have hβk : N % k < k := Nat.mod_lt _ hkpos
  have hβk' : N' % k < k := Nat.mod_lt _ hkpos
  have htk := thresh_lt_k_nc b k hb hk1 hk2 hk3
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hK0 : (k / Bpart b k) * Bpart b k = k := Nat.div_mul_cancel hBdk
  have hs : (N % k) % (k / Bpart b k) = (N' % k) % (k / Bpart b k) := by
    have e := congrArg Prod.fst h
    rwa [ncKey_fst, ncKey_fst] at e
  rw [key_succ b M R k r N d hb hkpos hd, key_succ b M R k r N' d hb hkpos hd,
    ← succ_same b k (N % k) (N' % k) d hk3 hkpos hs]
  rw [ncKey_xsOf b M R k r _ _ hb2, ncKey_xsOf b M R k r _ _ hb2] at h
  have hμ : TD.occTD b (N / k) % M < M := Nat.mod_lt _ hM0
  have hμ' : TD.occTD b (N' / k) % M < M := Nat.mod_lt _ hM0
  rcases lt_trichotomy (N % k) (TD.thresh b k) with h1 | h1 | h1 <;>
    rcases lt_trichotomy (N' % k) (TD.thresh b k) with h2 | h2 | h2
  · -- lt, lt
    rw [ncKey_lt b M R k r _ _ _ hμ h1, ncKey_lt b M R k r _ _ _ hμ' h2] at h
    obtain ⟨-, -, hμμ, -, -⟩ := tup5 h
    have hn := carry_nonc_lt b k _ d hb hkpos hβk hd h1
    have hn' := carry_nonc_lt b k _ d hb hkpos hβk' hd h2
    rw [if_neg hn, if_neg hn', muStep_nonc b M k N d hn, muStep_nonc b M k N' d hn', hμμ]
  · -- lt, t
    rw [h2] at h
    rw [ncKey_lt b M R k r _ _ _ hμ h1] at h
    by_cases hL : L1nc b k = 1
    · rw [ncKey_eq_t_full b M R k r _ _ hμ' hL] at h
      obtain ⟨-, htag, -, -, -⟩ := tup5 h
      omega
    · rw [ncKey_eq_t b M R k r _ _ hμ' hL] at h
      obtain ⟨-, htag, hμμ, -, -⟩ := tup5 h
      have hq' : ¬ (N' / k) % b = b - 1 := by
        intro hq
        rw [if_pos hq] at htag
        simp at htag
      have hn := carry_nonc_lt b k _ d hb hkpos hβk hd h1
      rw [if_neg hn, muStep_nonc b M k N d hn, hμμ]
      by_cases hc : (b * (N' % k) + d) / k = b - 1
      · rw [if_pos hc, muStep_c b M k N' d hc, if_neg hq', Nat.add_zero, Nat.mod_mod]
        have hδ : k * (b - 1) - b * TD.thresh b k ≤ d := by
          rw [h2] at hc
          exact (carry_t b k d hb hkpos htk hd).1 hc
        have hlt : (b * (N % k) + d) % k < TD.thresh b k := by
          rw [succ_same b k _ _ d hk3 hkpos hs, h2, (t_succ_ge b k d hb hk1 hk2 hk3 hd hδ).1]
          exact t_succ_ge_lt b k d hb hk1 hk2 hk3 hd
            (by have := (L1_pos b k hb hk1 hk2 hk3).1; omega)
        exact key_lt_congr b M R k r _ 0 1 _ hμ' hlt
      · rw [if_neg hc, muStep_nonc b M k N' d hc]
  · -- lt, gt
    have hst := (gt_div b k (N' % k) hb hk1 hk2 hk3 hβk' h2).2
    have hL1 := no_gt_of_L1 b k (N' % k) hb hk1 hk2 hk3 hβk' h2
    rw [ncKey_lt b M R k r _ _ _ hμ h1] at h
    have hn := carry_nonc_lt b k _ d hb hkpos hβk hd h1
    have hc := carry_c_gt b k _ d hb hkpos hβk' hd h2
    rw [if_neg hn, muStep_nonc b M k N d hn, if_pos hc, muStep_c b M k N' d hc]
    by_cases hiso : L1nc b k > 1 ∧ (N' % k) % (k / Bpart b k) = sStar b k
    · rw [ncKey_top_iso b M R k r _ _ _ hμ' h2 hiso.1 hiso.2] at h
      obtain ⟨-, htag, -, -, -⟩ := tup5 h
      omega
    · by_cases hcr : sStar b k < (N' % k) % (k / Bpart b k)
      · rw [ncKey_top_cross b M R k r _ _ _ hμ' h2 hiso hcr] at h
        obtain ⟨-, -, hval, -, hnxt⟩ := tup5 h
        have hgt'' : TD.thresh b k < (b * (N % k) + d) % k := by
          rw [succ_same b k _ _ d hk3 hkpos hs]
          exact (top_succ b k (N' % k) d hb hk1 hk2 hk3 hβk' hd h2 hst).2.2 hcr
        apply key_gt_congr b M R k r _ _ _ _ _ hμ (Nat.mod_lt _ hM0) hgt''
        · rw [hval, Nat.add_zero, Nat.mod_mod]
        · have hhit : (b * (N % k) + d) % k = r →
              succHits b k r ((N' % k) % (k / Bpart b k)) = true := by
            intro hr'
            apply succHits_of b k r _ d hd
            rw [← succ_mod_k_of_s b k (N' % k) d hk3 hK0, ← succ_same b k _ _ d hk3 hkpos hs]
            exact hr'
          constructor
          · rintro ⟨hr', hμR⟩
            refine ⟨hr', ?_⟩
            have hh := hhit hr'
            rw [hs, if_pos ⟨hcr, hh⟩, if_pos hh, if_pos hμR] at hnxt
            by_contra hc2
            rw [if_neg hc2] at hnxt
            exact absurd hnxt one_ne_zero
          · rintro ⟨hr', hμR⟩
            refine ⟨hr', ?_⟩
            have hh := hhit hr'
            rw [hs, if_pos ⟨hcr, hh⟩, if_pos hh, if_pos hμR] at hnxt
            by_contra hc2
            rw [if_neg hc2] at hnxt
            exact absurd hnxt zero_ne_one
      · rw [ncKey_top_merged b M R k r _ _ _ hμ' h2 hiso hcr] at h
        obtain ⟨-, -, hval, -, -⟩ := tup5 h
        have hlt'' : (b * (N % k) + d) % k < TD.thresh b k := by
          rw [succ_same b k _ _ d hk3 hkpos hs]
          have hlt' : (N' % k) % (k / Bpart b k) < sStar b k := by
            rcases lt_trichotomy ((N' % k) % (k / Bpart b k)) (sStar b k) with h3 | h3 | h3
            · exact h3
            · exact absurd ⟨hL1, h3⟩ hiso
            · exact absurd h3 hcr
          exact (top_succ b k (N' % k) d hb hk1 hk2 hk3 hβk' hd h2 hst).1 hlt'
        rw [hval]
        exact key_lt_congr b M R k r _ 0 1 _ (Nat.mod_lt _ hM0) hlt''
  · -- t, lt
    exact absurd ⟨h1, h2⟩ hord.2
  · -- t, t
    have hlay : N % k = N' % k := h1.trans h2.symm
    rw [h1, h2] at h
    have hdec : ((N / k) % b = b - 1 ↔ (N' / k) % b = b - 1) ∧
        TD.occTD b (N / k) % M = TD.occTD b (N' / k) % M := by
      by_cases hL : L1nc b k = 1
      · rw [ncKey_eq_t_full b M R k r _ _ hμ hL, ncKey_eq_t_full b M R k r _ _ hμ' hL] at h
        obtain ⟨-, -, hv, -, -⟩ := tup5 h
        by_cases hq : (N / k) % b = b - 1 <;> by_cases hq' : (N' / k) % b = b - 1
        · rw [if_pos hq, if_pos hq'] at hv
          exact ⟨⟨fun _ => hq', fun _ => hq⟩, by omega⟩
        · rw [if_pos hq, if_neg hq'] at hv
          omega
        · rw [if_neg hq, if_pos hq'] at hv
          omega
        · rw [if_neg hq, if_neg hq'] at hv
          exact ⟨⟨fun hc => absurd hc hq, fun hc => absurd hc hq'⟩, by omega⟩
      · rw [ncKey_eq_t b M R k r _ _ hμ hL, ncKey_eq_t b M R k r _ _ hμ' hL] at h
        obtain ⟨-, htag, hv, -, -⟩ := tup5 h
        refine ⟨?_, hv⟩
        by_cases hq : (N / k) % b = b - 1 <;> by_cases hq' : (N' / k) % b = b - 1
        · exact ⟨fun _ => hq', fun _ => hq⟩
        · rw [if_pos hq, if_neg hq'] at htag
          simp at htag
        · rw [if_neg hq, if_pos hq'] at htag
          simp at htag
        · exact ⟨fun hc => absurd hc hq, fun hc => absurd hc hq'⟩
    rw [muStep_congr b M k N N' d hlay hdec.2 hdec.1, hlay]
  · -- t, gt
    exfalso
    have ht := (t_div_mod b k hb hk1 hk2 hk3).2
    have hst := (gt_div b k (N' % k) hb hk1 hk2 hk3 hβk' h2).2
    rw [h1] at hs
    omega
  · exact absurd ⟨h1, le_of_lt h2⟩ hord.1
  · exact absurd ⟨h1, le_of_eq h2⟩ hord.1
  · -- gt, gt
    have hlay := gt_unique b k _ _ hb hk1 hk2 hk3 hβk hβk' h1 h2 hs
    rw [hlay] at h
    have heff : (TD.occTD b (N / k) % M + (if (N / k) % b = b - 1 then 1 else 0)) % M =
        (TD.occTD b (N' / k) % M + (if (N' / k) % b = b - 1 then 1 else 0)) % M := by
      by_cases hiso : L1nc b k > 1 ∧ (N' % k) % (k / Bpart b k) = sStar b k
      · rw [ncKey_top_iso b M R k r _ _ _ hμ h2 hiso.1 hiso.2,
          ncKey_top_iso b M R k r _ _ _ hμ' h2 hiso.1 hiso.2] at h
        exact (tup5 h).2.2.1
      · by_cases hcr : sStar b k < (N' % k) % (k / Bpart b k)
        · rw [ncKey_top_cross b M R k r _ _ _ hμ h2 hiso hcr,
            ncKey_top_cross b M R k r _ _ _ hμ' h2 hiso hcr] at h
          exact succ_mod_inj M _ _ hM0 (Nat.mod_lt _ hM0) (Nat.mod_lt _ hM0) (tup5 h).2.2.1
        · rw [ncKey_top_merged b M R k r _ _ _ hμ h2 hiso hcr,
            ncKey_top_merged b M R k r _ _ _ hμ' h2 hiso hcr] at h
          exact (tup5 h).2.2.1
    have hc := carry_c_gt b k _ d hb hkpos hβk hd h1
    have hc' := carry_c_gt b k _ d hb hkpos hβk' hd h2
    rw [if_pos hc, if_pos hc', muStep_c b M k N d hc, muStep_c b M k N' d hc', heff]

theorem succ_key (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' d : ℕ) (hd : d < b)
    (h : ncKey b M R k r (N % k) (TD.xsOf b M (N / k)) =
      ncKey b M R k r (N' % k) (TD.xsOf b M (N' / k))) :
    ncKey b M R k r ((N * b + d) % k) (TD.xsOf b M ((N * b + d) / k)) =
      ncKey b M R k r ((N' * b + d) % k) (TD.xsOf b M ((N' * b + d) / k)) := by
  by_cases hx : (TD.thresh b k < N % k ∧ N' % k ≤ TD.thresh b k) ∨
      (N % k = TD.thresh b k ∧ N' % k < TD.thresh b k)
  · have hord : ¬ (TD.thresh b k < N' % k ∧ N % k ≤ TD.thresh b k) ∧
        ¬ (N' % k = TD.thresh b k ∧ N % k < TD.thresh b k) := by
      constructor <;> (intro hc; rcases hx with hx | hx <;> omega)
    exact (succ_key_aux b M R k r hb hM hR hk1 hk2 hk3 hr N' N d hd h.symm hord).symm
  · exact succ_key_aux b M R k r hb hM hR hk1 hk2 hk3 hr N N' d hd h
      ⟨fun hc => hx (Or.inl hc), fun hc => hx (Or.inr hc)⟩

/-- 同键 ⟹ 空词接受一致。 -/
lemma nil_of_key (b M R k r N N' : ℕ)
    (h : ncKey b M R k r (N % k) (TD.xsOf b M (N / k)) =
      ncKey b M R k r (N' % k) (TD.xsOf b M (N' / k))) :
    ([] : List (Fin b)) ∈ TD.qTD b M R k r N ↔ ([] : List (Fin b)) ∈ TD.qTD b M R k r N' := by
  rw [TD.qTD_nil_mem, TD.qTD_nil_mem]
  have e : (ncKey b M R k r (N % k) (TD.xsOf b M (N / k))).2.2.2.1 =
      (ncKey b M R k r (N' % k) (TD.xsOf b M (N' / k))).2.2.2.1 := by rw [h]
  rw [ncKey_acc, ncKey_acc, accNC_xsOf, accNC_xsOf] at e
  constructor
  · intro hc
    by_contra hc2
    rw [if_pos hc, if_neg hc2] at e
    exact absurd e one_ne_zero
  · intro hc
    by_contra hc2
    rw [if_neg hc2, if_pos hc] at e
    exact absurd e zero_ne_one

/-- Lemma B 充分性（proof.md:159-265）：同键 ⟹ 同商。 -/
theorem ncKey_suff (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' : ℕ)
    (h : ncKey b M R k r (N % k) (TD.xsOf b M (N / k)) =
      ncKey b M R k r (N' % k) (TD.xsOf b M (N' / k))) :
    TD.qTD b M R k r N = TD.qTD b M R k r N' := by
  have main : ∀ (w : List (Fin b)) (N N' : ℕ),
      ncKey b M R k r (N % k) (TD.xsOf b M (N / k)) =
        ncKey b M R k r (N' % k) (TD.xsOf b M (N' / k)) →
      (w ∈ TD.qTD b M R k r N ↔ w ∈ TD.qTD b M R k r N') := by
    intro w
    induction w with
    | nil => intro N N' h; exact nil_of_key b M R k r N N' h
    | cons d w ih =>
      intro N N' h
      obtain ⟨dv, hdv⟩ := d
      rw [mem_cons_qTD b M R k r N dv hdv w, mem_cons_qTD b M R k r N' dv hdv w]
      exact ih _ _ (succ_key b M R k r hb hM hR hk1 hk2 hk3 hr N N' dv hdv h)
  ext w
  exact main w N N' h

end NCTD
