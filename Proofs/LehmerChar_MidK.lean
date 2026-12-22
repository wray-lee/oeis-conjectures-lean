import Proofs.LehmerChar_LargeK

/-!
Lengths `33 ≤ k ≤ 39`: a single vincular pattern whose mask is not `1…101` is never homomesic.

Homomesy gives `k! ∣ lcm (1, …, n) * C(N, B)` with `N = n - k + B` and `B` the number of blocks.
If `p ^ (a + e) ∣ k!` and `n < p ^ (e + 1)`, then `p ^ a ∣ C(N, B)`, and by Kummer's theorem
`N % p ^ a < B ≤ k`. The root bound leaves a few multiples of `2 ^ a` near `N`, and all of them
fail the same condition for `p = 3`.
-/

namespace LehmerHomomesy

/-- If `p ^ a` divides `C(m + B, B)` and `B ≥ 1`, then `m + B` is less than `B` modulo `p ^ a`. -/
lemma mod_lt_of_pow_dvd_choose {p a m B : ℕ} (hp : p.Prime) (hB : 1 ≤ B)
    (h : p ^ a ∣ (m + B).choose B) : (m + B) % p ^ a < B := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pow_zero, Nat.mod_one]
    exact hB
  have hne : (m + B).choose B ≠ 0 := (Nat.choose_pos (Nat.le_add_left B m)).ne'
  have hv := (hp.pow_dvd_iff_le_factorization hne).mp h
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)] at hv
  obtain ⟨i, hi, hai⟩ : ∃ i ∈ (Finset.Ico 1 (Nat.log p (m + B)).succ).filter
      (fun i => p ^ i ≤ B % p ^ i + m % p ^ i), a ≤ i := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.Ico 1 (Nat.log p (m + B)).succ).filter
        (fun i => p ^ i ≤ B % p ^ i + m % p ^ i) ⊆ Finset.Ico 1 a := by
      intro i hi
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      exact Finset.mem_Ico.mpr ⟨h1.1, hcon i hi⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc
    omega
  have hcarry := (Finset.mem_filter.mp hi).2
  have hpos : 0 < p ^ i := pow_pos hp.pos i
  have hmod : (m + B) % p ^ i < B := by
    have h1 := Nat.mod_lt B hpos
    have h2 := Nat.mod_lt m hpos
    have h3 := Nat.mod_le B (p ^ i)
    rw [Nat.add_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  calc (m + B) % p ^ a = (m + B) % p ^ i % p ^ a := (Nat.mod_mod_of_dvd _ (pow_dvd_pow p hai)).symm
    _ ≤ (m + B) % p ^ i := Nat.mod_le _ _
    _ < B := hmod

/-- The residue condition at a prime `p` forced by homomesy. -/
lemma mod_lt_of_homomesic {n k p a e : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) (hp : p.Prime) (hne : n < p ^ (e + 1))
    (hfac : p ^ (a + e) ∣ k.factorial)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    (n - k + blocksBefore (maskOf adj) k) % p ^ a < blocksBefore (maskOf adj) k := by
  have hB : 1 ≤ blocksBefore (maskOf adj) k := blocksBefore_pos (by omega)
  refine mod_lt_of_pow_dvd_choose hp hB ?_
  have hN0 : (n - k + blocksBefore (maskOf adj) k).choose (blocksBefore (maskOf adj) k) ≠ 0 :=
    (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  have hP0 : orbitPeriod n ≠ 0 := (orbitPeriod_pos n).ne'
  have hd := hfac.trans (factorial_dvd_of_homomesic hk hn pat adj hhom)
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hP0 hN0), Nat.factorization_mul hP0 hN0,
    Finsupp.add_apply, show orbitPeriod n = Nat.lcmUpto n from rfl,
    Nat.factorization_lcmUpto n hp] at hd
  rw [hp.pow_dvd_iff_le_factorization hN0]
  have hlog : Nat.log p n < e + 1 := Nat.log_lt_of_lt_pow (by omega) hne
  omega

/-- The finite part: `q * j` runs over the multiples of `q`, `r` over the residues. -/
lemma residue_contra {N B k q s L J : ℕ} (hL : L ≤ N) (hBN : B ≤ N) (hBk : B ≤ k) (hq : N % q < B)
    (hs : N % s < B) (hJ : N / q < J)
    (hcheck : ∀ j < J, 1 ≤ j → ∀ r < k, L ≤ q * j + r → k ≤ (q * j + r) % s) : False := by
  have hdm := Nat.div_add_mod N q
  have hj : 1 ≤ N / q := by
    by_contra h0
    have h1 : N / q = 0 := Nat.eq_zero_of_not_pos h0
    rw [h1, mul_zero, zero_add] at hdm
    exact absurd (hdm ▸ hq) (not_lt.mpr hBN)
  have h := hcheck (N / q) hJ hj (N % q) (lt_of_lt_of_le hq hBk) (by rw [hdm]; exact hL)
  rw [hdm] at h
  exact absurd (hs.trans_le hBk) (not_lt.mpr h)

/-- For `33 ≤ k ≤ 39`, a single vincular pattern whose mask is not `1…101` is never homomesic. -/
theorem vincular_single_not_homomesic_of_mid {k n : ℕ} (hk : 33 ≤ k) (hk2 : k ≤ 39) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧
      adj ⟨k - 3, by omega⟩ = false ∧ adj ⟨k - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  intro hhom
  have hk4 : 4 ≤ k := by omega
  have hroot := root_bound_sharp hk4 hn pat adj hadj hhom
  have hBk : blocksBefore (maskOf adj) k ≤ k := blocksBefore_le (by omega)
  have hBN : blocksBefore (maskOf adj) k ≤ n - k + blocksBefore (maskOf adj) k :=
    Nat.le_add_left _ _
  have key : ∀ {a e b f J : ℕ} (L : ℕ), L ≤ n - k + blocksBefore (maskOf adj) k →
      n < 2 ^ (e + 1) → 2 ^ (a + e) ∣ k.factorial →
      n < 3 ^ (f + 1) → 3 ^ (b + f) ∣ k.factorial →
      (n - k + blocksBefore (maskOf adj) k) / 2 ^ a < J →
      (∀ j < J, 1 ≤ j → ∀ r < k, L ≤ 2 ^ a * j + r → k ≤ (2 ^ a * j + r) % 3 ^ b) → False :=
    fun L h0 h1 h2 h3 h4 h5 h6 => residue_contra h0 hBN hBk
      (mod_lt_of_homomesic hk4 hn pat adj Nat.prime_two h1 h2 hhom)
      (mod_lt_of_homomesic hk4 hn pat adj Nat.prime_three h3 h4 hhom) h5 h6
  generalize blocksBefore (maskOf adj) k = B at hBk hBN key
  unfold scaleD at hroot
  clear hhom hadj
  interval_cases k
  · by_cases h17 : n < 2 ^ 17
    · exact key (a := 15) (e := 16) (b := 5) (f := 10) (J := 5) 0 (Nat.zero_le _) (by norm_num; omega) (by decide +kernel)
        (by norm_num; omega) (by decide +kernel) (by norm_num; omega) (by decide +kernel)
    · refine key (a := 14) (e := 17) (b := 5) (f := 10) (J := 10) 131039 (by omega) (by norm_num; omega)
        (by decide +kernel) (by norm_num; omega) (by decide +kernel) (by norm_num; omega)
        (by decide +kernel)
  · exact key (a := 15) (e := 17) (b := 5) (f := 10) (J := 5) 0 (Nat.zero_le _) (by norm_num; omega)
      (by decide +kernel) (by norm_num; omega) (by decide +kernel) (by norm_num; omega)
      (by decide +kernel)
  · exact key (a := 15) (e := 17) (b := 5) (f := 10) (J := 6) 0 (Nat.zero_le _) (by norm_num; omega)
      (by decide +kernel) (by norm_num; omega) (by decide +kernel) (by norm_num; omega)
      (by decide +kernel)
  · exact key (a := 17) (e := 17) (b := 6) (f := 11) (J := 2) 0 (Nat.zero_le _) (by norm_num; omega)
      (by decide +kernel) (by norm_num; omega) (by decide +kernel) (by norm_num; omega)
      (by decide +kernel)
  · exact key (a := 17) (e := 17) (b := 6) (f := 11) (J := 2) 0 (Nat.zero_le _) (by norm_num; omega)
      (by decide +kernel) (by norm_num; omega) (by decide +kernel) (by norm_num; omega)
      (by decide +kernel)
  · exact key (a := 18) (e := 17) (b := 6) (f := 11) (J := 1) 0 (Nat.zero_le _) (by norm_num; omega)
      (by decide +kernel) (by norm_num; omega) (by decide +kernel) (by norm_num; omega)
      (by decide +kernel)
  · exact key (a := 18) (e := 17) (b := 7) (f := 11) (J := 1) 0 (Nat.zero_le _) (by norm_num; omega)
      (by decide +kernel) (by norm_num; omega) (by decide +kernel) (by norm_num; omega)
      (by decide +kernel)

/-- For every `k ≥ 33`, a single vincular pattern whose mask is not `1…101` is never homomesic. -/
theorem vincular_single_not_homomesic_of_ge {k n : ℕ} (hk : 33 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧
      adj ⟨k - 3, by omega⟩ = false ∧ adj ⟨k - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  rcases Nat.lt_or_ge k 40 with h | h
  · exact vincular_single_not_homomesic_of_mid hk (by omega) hn pat adj hadj
  · exact vincular_single_not_homomesic_of_large h hn pat adj hadj

end LehmerHomomesy
