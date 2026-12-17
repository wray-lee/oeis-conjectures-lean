import Proofs.Conj3U_Tail
import Proofs.Conj3U_Good
import Proofs.Conj3_Main

/-!
# Beluhov Conjecture 3 uniqueness, alpha = 2 (k = 1): main theorem

Route B sweep: `kk_eq_zero_of_tour` (least-index classification, bad-family
exclusions, good-family closed 4-cycles vs `not_closed_of_tour`), the indicator
table of any tour (`ind_table_of_tour`), two-tour uniqueness
(`eq_tours_k1`), and the frozen target theorem `unique_tour_k1` stated
verbatim from `.scratch/r50-conj3/lean-uniq/stmt-k1-frozen.lean`.
-/

namespace Leaper

open SimpleGraph

/-! ## Table values out of range and coprimality transfer -/

theorem k1xE_of_ge {d r v : ℕ} (h : ¬ v < 7 * d + 4 * r) : k1xE d r v = 0 := by
  simp only [k1xE, if_neg (by omega : ¬ v < d + r),
    if_neg (by omega : ¬ v < 2 * d + r),
    if_neg (by omega : ¬ v < 2 * d + 2 * r),
    if_neg (by omega : ¬ v < 3 * d + r),
    if_neg (by omega : ¬ v < 3 * d + 2 * r),
    if_neg (by omega : ¬ v < 5 * d + 2 * r),
    if_neg (by omega : ¬ v < 5 * d + 3 * r),
    if_neg (by omega : ¬ v < 6 * d + 3 * r)]

theorem k1yE_of_ge {d r v : ℕ} (h : ¬ v < 7 * d + 4 * r) : k1yE d r v = 0 := by
  simp only [k1yE, if_neg (by omega : ¬ v < d + r),
    if_neg (by omega : ¬ v < 2 * d + r),
    if_neg (by omega : ¬ v < 2 * d + 2 * r),
    if_neg (by omega : ¬ v < 3 * d + r),
    if_neg (by omega : ¬ v < 3 * d + 2 * r),
    if_neg (by omega : ¬ v < 5 * d + 2 * r),
    if_neg (by omega : ¬ v < 5 * d + 3 * r),
    if_neg (by omega : ¬ v < 6 * d + 3 * r)]

theorem coprime_rd_of_dr {d r : ℕ} (h : Nat.Coprime (d + r) (2 * d + r)) :
    Nat.Coprime r d := by
  have e : 2 * d + r = d + (d + r) := by omega
  have h1 : Nat.Coprime (d + r) d := by
    have hh := h
    rw [e, Nat.coprime_add_self_right] at hh
    exact hh
  have h2 : Nat.Coprime (r + d) d := by rwa [Nat.add_comm r d]
  exact (Nat.coprime_add_self_left).mp h2

/-! ## Sweep: defect sequence of a tour vanishes on `[0, n)` -/

theorem kk_eq_zero_of_tour {d r : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime (d + r) (2 * d + r))
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk)
    (hFtour : IsTour (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)) F) :
    ∀ v < 7 * d + 4 * r, kk v = 0 := by
  by_contra hcon
  classical
  have hex : ∃ v, v < 7 * d + 4 * r ∧ kk v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hcon hc
  let s := Nat.find hex
  have hsP : s < 7 * d + 4 * r ∧ kk s ≠ 0 := Nat.find_spec hex
  have hmin : ∀ u < s, kk u = 0 := by
    intro u hu
    by_contra hne
    exact (Nat.find_min hex (m := u) hu) ⟨by omega, hne⟩
  obtain ⟨hsn, hs0⟩ := hsP
  have hsubF := tour_subset_edgeFinset hFtour
  have hcrd : Nat.Coprime r d := coprime_rd_of_dr hcop
  rcases least_cases hbits hmin hs0 hsn with
    ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩ |
    ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩
  · rcases good_P1_closed hd hr hmr hbits hmin hsubF hs h1 h2 with ⟨S, hne, hp, hcl⟩
    exact not_closed_of_tour hFtour hne hp hcl
  · rcases good_P2_closed hd hr hbits hmin hsubF hs h1 h2 with ⟨S, hne, hp, hcl⟩
    exact not_closed_of_tour hFtour hne hp hcl
  · exact c1_excl hd hr hmr hcrd hkk hbits hmin hs h1 h2
  · exact r6_excl hd hr hmr hbits hmin hs h1 h2
  · exact neg_R5_excl hd hr hbits hmin hs h1 h2
  · exact neg_R8_excl hr hbits hmin hs h1 h2

/-! ## Indicator tables of tours and two-tour uniqueness -/

theorem ind_table_of_tour {d r : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime (d + r) (2 * d + r))
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))}
    {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk)
    (hFtour : IsTour (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)) F) :
    ∀ v, indA F (d + r) v = k1xE d r v ∧ indB F (2 * d + r) v = k1yE d r v := by
  intro v
  by_cases hv : v < 7 * d + 4 * r
  · have hz := kk_eq_zero_of_tour hd hr hmr hcop hkk hbits hFtour v hv
    have hb := hbits v hv
    have hla : lagZ kk (d + r) v = 0 := by
      by_cases hlt : v < d + r
      · exact lagZ_eq_zero_of_lt hlt
      · simp only [lagZ, if_pos (by omega : d + r ≤ v)]
        exact kk_eq_zero_of_tour hd hr hmr hcop hkk hbits hFtour (v - (d + r)) (by omega)
    have hlb : lagZ kk (2 * d + r) v = 0 := by
      by_cases hlt : v < 2 * d + r
      · exact lagZ_eq_zero_of_lt hlt
      · simp only [lagZ, if_pos (by omega : 2 * d + r ≤ v)]
        exact kk_eq_zero_of_tour hd hr hmr hcop hkk hbits hFtour (v - (2 * d + r)) (by omega)
    constructor
    · have h1 := hb.1
      rw [hlb, hz] at h1
      simp at h1
      exact_mod_cast h1
    · have h2 := hb.2
      rw [hla, hz] at h2
      simp at h2
      exact_mod_cast h2
  · constructor
    · rw [indA_zero_of_ge (by omega), k1xE_of_ge hv]
    · rw [indB_zero_of_ge (by omega), k1yE_of_ge hv]

theorem eq_tours_k1 {d r : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime (d + r) (2 * d + r))
    {F₁ F₂ : Finset (Sym2 (Fin (7 * d + 4 * r)))}
    (h₁ : IsTour (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)) F₁)
    (h₂ : IsTour (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)) F₂) :
    F₁ = F₂ := by
  have mk : ∀ F : Finset (Sym2 (Fin (7 * d + 4 * r))),
      IsTour (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)) F →
      ∀ v, indA F (d + r) v = k1xE d r v ∧ indB F (2 * d + r) v = k1yE d r v := by
    intro F hF
    obtain ⟨kk, hkk⟩ := kk_exists (d := d) (r := r) F
    have hdeg := degEqTwo_of_tour hF
    have hsub := tour_subset_edgeFinset hF
    have hdef : ∀ v < 7 * d + 4 * r,
        lagZ (k1dx d r F) (d + r) v + lagZ (k1dy d r F) (2 * d + r) v +
          k1dx d r F v + k1dy d r F v = 0 := fun v hv =>
      defect_eq hd hr hmr hdeg hsub v hv
    have hbits := bits_of_kk hkk hdef
    exact ind_table_of_tour hd hr hmr hcop hkk hbits hF
  exact eq_of_kk_zero (mk F₁ h₁) (mk F₂ h₂) (tour_subset_edgeFinset h₁)
    (tour_subset_edgeFinset h₂)

/-! ## Target theorem (verbatim from the frozen statement) -/

private theorem existsUnique_rename {a b n a' b' m : ℕ} (h1 : a = a') (h2 : b = b') (h3 : n = m) :
    (∃! E : Finset (Sym2 (Fin n)), IsTour (piGraph a b n) E) →
    (∃! E : Finset (Sym2 (Fin m)), IsTour (piGraph a' b' m) E) := by
  intro h
  subst h1
  subst h2
  subst h3
  exact h

private theorem exists_rename {a b n a' b' m : ℕ} (h1 : a = a') (h2 : b = b') (h3 : n = m) :
    (∃ E : Finset (Sym2 (Fin n)), IsTour (piGraph a b n) E) →
    (∃ E : Finset (Sym2 (Fin m)), IsTour (piGraph a' b' m) E) := by
  intro h
  subst h1
  subst h2
  subst h3
  exact h

theorem unique_tour_k1 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hev : b / (b - a) % 2 = 0)
    (hr : b - a < 2 * (a % (b - a))) (hk1 : b / (b - a) = 2) :
    ∃! E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))),
      IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E := by
  set d := b - a with hd_def
  set r := a % (b - a) with hr_def
  obtain ⟨ha, hb, hn⟩ := k1_param_eq hab hb2 hk1
  have hd : 0 < d := by omega
  have hrin : r < d := Nat.mod_lt a hd
  have hmr : d < 2 * r := by omega
  have hn' : 2 * (b / (b - a)) * b - (b - a) = 7 * d + 4 * r := hn
  have ha' : a = d + r := ha
  have hb' : b = 2 * d + r := hb
  have hcop' : Nat.Coprime (d + r) (2 * d + r) := by
    rw [← ha', ← hb']
    exact hcop
  have hdr : ∃! E : Finset (Sym2 (Fin (7 * d + 4 * r))),
      IsTour (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)) E := by
    obtain ⟨E0, hE0⟩ := exists_tour_conj3 a b hab hb2 hcop hev
    obtain ⟨E0', hE0'⟩ := exists_rename ha' hb' hn' ⟨E0, hE0⟩
    exact ⟨E0', hE0', fun E hE => eq_tours_k1 hd hrin hmr hcop' hE hE0'⟩
  exact existsUnique_rename ha'.symm hb'.symm hn'.symm hdr

end Leaper
