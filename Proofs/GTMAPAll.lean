import Proofs.GTMAP
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Full composite-alphabet generalization of Parshina's Theorem 1 (WORDS 2017 /
arXiv:1811.03884) for every integer L >= 2, every n >= 1, and every fixed
point of the length-L cyclic generalized Thue-Morse substitution, together
with overlap-freeness of the generalized Thue-Morse word. This module extends
`Proofs.GTMAP` (the case d = L^n - 1) to all differences 1 <= d < L^n.
-/

namespace GTMAP

section Helpers

private theorem ds_zero (L : ℕ) : digitSum L 0 = 0 := by
  rw [digitSum]; simp

private theorem ds_digit {L : ℕ} (hL : 2 ≤ L) (x : ℕ) {r : ℕ} (hr : r < L) :
    digitSum L (x * L + r) = digitSum L x + r := by
  have hp : 0 < L := by omega
  have hd : (x * L + r) / L = x := by
    rw [Nat.add_comm (x * L) r, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, zero_add]
  have hm : (x * L + r) % L = r := by
    rw [Nat.add_comm (x * L) r, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [digitSum]
  simp only [hL, ↓reduceDIte]
  split
  · rename_i e
    rw [e, Nat.zero_div] at hd
    rw [e, Nat.zero_mod] at hm
    rw [← hd, ← hm, ds_zero, zero_add]
  · rw [hd, hm, add_comm]

private theorem ds_small {L x : ℕ} (hL : 2 ≤ L) (hx : x < L) : digitSum L x = x := by
  simpa [ds_zero] using ds_digit hL 0 hx

private theorem ds_block {L : ℕ} (hL : 2 ≤ L) (x : ℕ) {n y : ℕ} (hy : y < L ^ n) :
    digitSum L (x * L ^ n + y) = digitSum L x + digitSum L y := by
  induction n generalizing y with
  | zero =>
    have hy0 : y = 0 := by simpa using hy
    simp [hy0, ds_zero]
  | succ n ih =>
    rw [pow_succ] at hy ⊢
    have hp : 0 < L := by omega
    have hr := Nat.mod_lt y hp
    have he : y / L * L + y % L = y := Nat.div_add_mod' y L
    rw [show x * (L ^ n * L) + y = (x * L ^ n + y / L) * L + y % L by
          rw [add_mul, add_assoc, he, mul_assoc],
        ds_digit hL _ hr, ih ((Nat.div_lt_iff_lt_mul hp).mpr hy), add_assoc]
    exact congrArg (digitSum L x + ·) ((ds_digit hL (y / L) hr).symm.trans (congrArg _ he))

private theorem ds_pow {L : ℕ} (hL : 2 ≤ L) (k : ℕ) : digitSum L (L ^ k) = 1 := by
  have h := ds_block hL 1 (n := k) (y := 0) (Nat.pow_pos (by omega))
  simpa [ds_zero, ds_small hL (by omega : 1 < L)] using h

private theorem ds_inc {L x : ℕ} (hL : 2 ≤ L) (hx : x % L ≠ L - 1) :
    digitSum L (x + 1) = digitSum L x + 1 := by
  have hr := Nat.mod_lt x (show 0 < L by omega)
  have he := Nat.div_add_mod' x L
  rw [← he, add_assoc, ds_digit hL _ (by omega : x % L + 1 < L), ds_digit hL _ hr, add_assoc]

private theorem dvd_succ_of_mod_eq {L : ℕ} (hL : 2 ≤ L) (y : ℕ) (hm : y % L = L - 1) :
    L ∣ y + 1 := by
  refine ⟨y / L + 1, ?_⟩
  have hy := Nat.div_add_mod' y L
  have h1 : y + 1 = y / L * L + L := by omega
  linarith

private theorem ds_modEq_of_w {L a : ℕ} (hL : 2 ≤ L) {w : ℕ → ℕ}
    (hw : IsGTMFixedPoint L a w) {x y : ℕ} (h : w x = w y) :
    digitSum L x ≡ digitSum L y [MOD L] := by
  have e := isGTMFixedPoint_eq L a hL w hw
  rw [e x, e y] at h
  exact Nat.ModEq.add_left_cancel' a h

private theorem discrete_iv (f : ℕ → ℕ) (N : ℕ)
    (hstep : ∀ j, j < N → f (j + 1) ≤ f j + 1) :
    ∀ y, f 0 ≤ y → y ≤ f N → ∃ j ≤ N, f j = y := by
  induction N with
  | zero =>
    intro y h0 h1
    exact ⟨0, le_rfl, by omega⟩
  | succ N ih =>
    intro y h0 h1
    by_cases hy : y ≤ f N
    · obtain ⟨j, hj, hfj⟩ := ih (fun j hj => hstep j (by omega)) y h0 hy
      exact ⟨j, by omega, hfj⟩
    · have hlt := hstep N (by omega)
      exact ⟨N + 1, le_rfl, by omega⟩

private theorem exists_mod_inv {d Q : ℕ} (hcop : d.gcd Q = 1) (hQ : 2 ≤ Q) :
    ∃ e < Q, (e * d) % Q = 1 := by
  have hbez : (1 : ℤ) = (d : ℤ) * Int.gcdA d Q + (Q : ℤ) * Int.gcdB d Q := by
    have h := Int.gcd_eq_gcd_ab (d : ℤ) (Q : ℤ)
    simpa [Int.gcd_natCast_natCast, hcop] using h
  have hQz : (0 : ℤ) < (Q : ℤ) := by omega
  have hnonneg : 0 ≤ Int.gcdA d Q % (Q : ℤ) := Int.emod_nonneg _ (by omega)
  have hlt : Int.gcdA d Q % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ hQz
  let e : ℕ := (Int.gcdA d Q % (Q : ℤ)).toNat
  have he_cast : (e : ℤ) = Int.gcdA d Q % (Q : ℤ) := Int.toNat_of_nonneg hnonneg
  have he_lt : e < Q := by omega
  refine ⟨e, he_lt, ?_⟩
  have hmod : ((e * d : ℕ) : ℤ) % (Q : ℤ) = 1 := by
    have h1 : ((e * d : ℕ) : ℤ) % (Q : ℤ) = (Int.gcdA d Q * (d : ℤ)) % (Q : ℤ) := by
      push_cast
      rw [he_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1, mul_comm (Int.gcdA d Q) (d : ℤ)]
    have h2 : (d : ℤ) * Int.gcdA d Q = 1 + (Q : ℤ) * (-Int.gcdB d Q) := by linarith
    rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hnat : (((e * d) % Q : ℕ) : ℤ) = (1 : ℤ) := by
    rw [Int.natCast_emod]; exact hmod
  exact Int.ofNat.inj hnat

private theorem coprime_hit {d Q : ℕ} (hcop : d.gcd Q = 1) (hQ : 2 ≤ Q) (c : ℕ) :
    ∀ x < Q, ∃ j < Q, (c + j * d) % Q = x := by
  obtain ⟨e, _, he⟩ := exists_mod_inv hcop hQ
  intro x hx
  let j := ((x + Q - c % Q) * e) % Q
  have hj : j < Q := Nat.mod_lt _ (by omega)
  refine ⟨j, hj, ?_⟩
  have h1 : c + j * d ≡ c + (x + Q - c % Q) * (e * d) [MOD Q] := by
    refine Nat.ModEq.add_left c ?_
    have hmod : j ≡ (x + Q - c % Q) * e [MOD Q] := Nat.mod_modEq _ Q
    simpa [mul_assoc] using hmod.mul_right d
  have h2 : c + (x + Q - c % Q) * (e * d) ≡ c % Q + (x + Q - c % Q) * 1 [MOD Q] := by
    have hc : c ≡ c % Q [MOD Q] := (Nat.mod_modEq c Q).symm
    have hed : e * d ≡ 1 [MOD Q] := by
      change (e * d) % Q = 1 % Q
      rw [he, Nat.mod_eq_of_lt (by omega)]
    exact hc.add (hed.mul_left _)
  have h3 : c % Q + (x + Q - c % Q) * 1 = x + Q := by
    have hcQ : c % Q < Q := Nat.mod_lt c (by omega)
    omega
  have h34 : c % Q + (x + Q - c % Q) * 1 ≡ x [MOD Q] := by
    rw [h3]
    change (x + Q) % Q = x % Q
    rw [Nat.add_mod_right]
  have htot : c + j * d ≡ x [MOD Q] := h1.trans (h2.trans h34)
  change (c + j * d) % Q = x % Q at htot
  rwa [Nat.mod_eq_of_lt hx] at htot

private def dig (L d i : ℕ) : ℕ := (d / L ^ i) % L

private theorem split_two_digits (L d k : ℕ) :
    d = ((d / L ^ (k + 2)) * L ^ 2 + dig L d (k + 1) * L + dig L d k) * L ^ k + d % L ^ k := by
  have h1 : d = (d / L ^ k) * L ^ k + d % L ^ k := (Nat.div_add_mod' d (L ^ k)).symm
  have h2 : d / L ^ k = (d / L ^ (k + 1)) * L + dig L d k := by
    have e := (Nat.div_add_mod' (d / L ^ k) L).symm
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at e
    exact e
  have h3 : d / L ^ (k + 1) = (d / L ^ (k + 2)) * L + dig L d (k + 1) := by
    have e := (Nat.div_add_mod' (d / L ^ (k + 1)) L).symm
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at e
    exact e
  calc d = (d / L ^ k) * L ^ k + d % L ^ k := h1
    _ = ((d / L ^ (k + 1)) * L + dig L d k) * L ^ k + d % L ^ k := by rw [h2]
    _ = (((d / L ^ (k + 2)) * L + dig L d (k + 1)) * L + dig L d k) * L ^ k + d % L ^ k := by
        rw [h3]
    _ = ((d / L ^ (k + 2)) * L ^ 2 + dig L d (k + 1) * L + dig L d k) * L ^ k + d % L ^ k := by
        ring

private theorem all_top_digits_eq {L : ℕ} (hL : 2 ≤ L) :
    ∀ len d i₀, d < L ^ (i₀ + len) →
      (∀ i, i₀ ≤ i → i < i₀ + len → dig L d i = L - 1) →
      d = L ^ (i₀ + len) - L ^ i₀ + d % L ^ i₀ := by
  intro len
  induction len with
  | zero =>
    intro d i₀ hd _
    rw [add_zero, Nat.sub_self, zero_add]
    exact (Nat.mod_eq_of_lt (by simpa using hd)).symm
  | succ len ih =>
    intro d i₀ hd hall
    have htop : d / L ^ (i₀ + len) = L - 1 := by
      have hlt : d / L ^ (i₀ + len) < L := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < L))]
        have hpow : L * L ^ (i₀ + len) = L ^ (i₀ + (len + 1)) := by
          rw [← Nat.add_assoc, pow_succ, mul_comm]
        omega
      have hdig := hall (i₀ + len) (by omega) (by omega)
      unfold dig at hdig
      rwa [Nat.mod_eq_of_lt hlt] at hdig
    let d' := d % L ^ (i₀ + len)
    have hd'_lt : d' < L ^ (i₀ + len) := Nat.mod_lt _ (Nat.pow_pos (by omega))
    have hsplit : d = (L - 1) * L ^ (i₀ + len) + d' := by
      have e := (Nat.div_add_mod' d (L ^ (i₀ + len))).symm
      rwa [htop] at e
    have hdig' : ∀ i, i₀ ≤ i → i < i₀ + len → dig L d' i = L - 1 := by
      intro i hi1 hi2
      have hpow : L ^ (i₀ + len) = L ^ i * L ^ (i₀ + len - i) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv : d / L ^ i = (L - 1) * L ^ (i₀ + len - i) + d' / L ^ i := by
        have hrew : d = L ^ i * ((L - 1) * L ^ (i₀ + len - i)) + d' := by
          rw [hsplit, hpow]; ring
        rw [hrew, Nat.mul_add_div (Nat.pow_pos (by omega : 0 < L))]
      have hdvd : L ∣ L ^ (i₀ + len - i) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i₀ + len - i by omega)
        rw [hm, pow_add, pow_one]; exact dvd_mul_right L _
      have hmod : dig L d i = dig L d' i := by
        unfold dig
        rw [hdiv, Nat.add_mod]
        obtain ⟨t, ht⟩ := hdvd
        have hmul : (L - 1) * (L * t) = (L - 1) * t * L := by ring
        rw [ht, hmul, Nat.mul_mod_left, zero_add, Nat.mod_mod]
      rw [← hmod]
      exact hall i hi1 (by omega)
    have ih_eq := ih d' i₀ hd'_lt hdig'
    have hmod_eq : d % L ^ i₀ = d' % L ^ i₀ := by
      have hpow : L ^ (i₀ + len) = L ^ i₀ * L ^ len := pow_add L i₀ len
      have hrew : d = d' + ((L - 1) * L ^ len) * L ^ i₀ := by
        rw [hsplit, hpow]; ring
      rw [hrew, Nat.add_mul_mod_self_right]
    have hpow_le : L ^ i₀ ≤ L ^ (i₀ + len) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_succ : L ^ (i₀ + (len + 1)) = (L - 1) * L ^ (i₀ + len) + L ^ (i₀ + len) := by
      rw [← Nat.add_assoc, pow_succ, mul_comm, ← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega : 1 ≤ L)]
    calc d = (L - 1) * L ^ (i₀ + len) + d' := hsplit
      _ = (L - 1) * L ^ (i₀ + len) + (L ^ (i₀ + len) - L ^ i₀ + d' % L ^ i₀) :=
          congrArg ((L - 1) * L ^ (i₀ + len) + ·) ih_eq
      _ = L ^ (i₀ + (len + 1)) - L ^ i₀ + d' % L ^ i₀ := by rw [hpow_succ]; omega
      _ = L ^ (i₀ + (len + 1)) - L ^ i₀ + d % L ^ i₀ := by rw [hmod_eq]

end Helpers

section OverlapFree

private theorem ds_overlap_free {L : ℕ} (hL : 2 ≤ L) :
    ∀ u, 1 ≤ u → ∀ x₀ : ℕ,
      ¬ ∀ t, t ≤ u → digitSum L (x₀ + t + u) ≡ digitSum L (x₀ + t) [MOD L] := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu x₀ hh
    by_cases hLu : L ∣ u
    · obtain ⟨v, rfl⟩ := hLu
      have hv1 : 1 ≤ v := by
        by_contra h0
        have hv0 : v = 0 := by omega
        subst hv0; simp at hu
      have hvlt : v < L * v := by nlinarith
      refine ih v hvlt hv1 (x₀ / L) (fun r hr => ?_)
      have hmlt : x₀ % L < L := Nat.mod_lt _ (by omega)
      have hx0 : x₀ / L * L + x₀ % L = x₀ := Nat.div_add_mod' x₀ L
      have hle : r * L ≤ L * v := by rw [mul_comm L v]; exact Nat.mul_le_mul_right L hr
      have hhr := hh (r * L) hle
      have s1 : x₀ + r * L + L * v = (x₀ / L + r + v) * L + x₀ % L := by linarith
      have s2 : x₀ + r * L = (x₀ / L + r) * L + x₀ % L := by linarith
      rw [s1, s2, ds_digit hL _ hmlt, ds_digit hL _ hmlt] at hhr
      exact Nat.ModEq.add_right_cancel' _ hhr
    · have hstep : ∀ t, t < u →
          digitSum L (x₀ + t + 1) ≡ digitSum L (x₀ + t) + 1 [MOD L] := by
        intro t ht
        have h0 := hh t (by omega)
        have h1 : digitSum L (x₀ + t + u + 1) ≡ digitSum L (x₀ + t + 1) [MOD L] := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh (t + 1) (by omega)
        by_cases hd1 : L ∣ x₀ + t + 1
        · have hd2 : ¬ L ∣ x₀ + t + u + 1 := by
            intro h2
            have hsub := Nat.dvd_sub h2 hd1
            have he : x₀ + t + u + 1 - (x₀ + t + 1) = u := by omega
            rw [he] at hsub; exact hLu hsub
          have hmod : (x₀ + t + u) % L ≠ L - 1 := by
            intro hm; exact hd2 (dvd_succ_of_mod_eq hL _ hm)
          have hinc := ds_inc hL hmod
          exact h1.symm.trans (hinc ▸ h0.add_right 1)
        · have hmod : (x₀ + t) % L ≠ L - 1 := by
            intro hm; exact hd1 (dvd_succ_of_mod_eq hL _ hm)
          rw [ds_inc hL hmod]
      have hacc : ∀ t, t ≤ u → digitSum L (x₀ + t) ≡ digitSum L x₀ + t [MOD L] := by
        intro t
        induction t with
        | zero => intro _; exact Nat.ModEq.refl _
        | succ t iht =>
          intro ht
          have h1 := hstep t (by omega)
          have h2 := iht (by omega)
          simpa [Nat.add_assoc] using h1.trans (h2.add_right 1)
      have hu_eq : digitSum L x₀ + u ≡ digitSum L x₀ + 0 [MOD L] := by
        have h1 := (hacc u le_rfl).symm
        have h2 := hh 0 (by omega)
        simpa using h1.trans h2
      have hdiv : u ≡ 0 [MOD L] := Nat.ModEq.add_left_cancel' (digitSum L x₀) hu_eq
      exact hLu (Nat.modEq_zero_iff_dvd.mp hdiv)

/-- Every fixed point of the length-L cyclic generalized Thue-Morse substitution
is overlap-free for every integer L >= 2. -/
theorem gtm_overlap_free (L a : ℕ) (hL : 2 ≤ L)
    (w : ℕ → ℕ) (hw : IsGTMFixedPoint L a w)
    (x₀ u : ℕ) (hu : 1 ≤ u) :
    ¬ ∀ t : ℕ, t ≤ u → w (x₀ + t + u) = w (x₀ + t) := by
  intro h
  exact ds_overlap_free hL u hu x₀ (fun t ht => ds_modEq_of_w hL hw (h t ht))

end OverlapFree

section UpperBound

private theorem case_gcd_gt_one {L n d c k : ℕ} (hL : 2 ≤ L)
    (hd1 : 1 ≤ d) (hdQ : d < L ^ n) (hk : L ^ n < k)
    (hmono : ∀ j < k, digitSum L (c + j * d) ≡ digitSum L c [MOD L])
    (hg : 1 < d.gcd (L ^ n)) : False := by
  set Q := L ^ n with hQ_def
  set g := d.gcd Q
  set M := Q / g
  set u := d / g
  have hgQ : g ∣ Q := Nat.gcd_dvd_right d Q
  have hgd : g ∣ d := Nat.gcd_dvd_left d Q
  have hMg : M * g = Q := Nat.div_mul_cancel hgQ
  have hug : u * g = d := Nat.div_mul_cancel hgd
  have hQpos : 0 < Q := Nat.pow_pos (by omega)
  have hQk : Q < k := hQ_def ▸ hk
  have hu1 : 1 ≤ u := by
    by_contra h0
    have hu0 : u = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [hu0, zero_mul] at hug; omega
  have hMd : M * d = u * Q := by
    calc M * d = M * (u * g) := by rw [hug]
      _ = u * (M * g) := by ring
      _ = u * Q := by rw [hMg]
  set N := (g - 1) * M
  have hNM : N + M = Q := by
    calc N + M = (g - 1) * M + 1 * M := by rw [one_mul]
      _ = (g - 1 + 1) * M := (add_mul _ _ _).symm
      _ = g * M := by rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]
      _ = M * g := mul_comm g M
      _ = Q := hMg
  let q : ℕ → ℕ := fun j => (c + j * d) / Q
  have hpair : ∀ j ≤ N, digitSum L (q j + u) ≡ digitSum L (q j) [MOD L] := by
    intro j hj
    have hj2 : j + M < k := by
      have hle : j + M ≤ N + M := Nat.add_le_add_right hj M
      omega
    have hj1 : j < k := lt_of_le_of_lt (Nat.le_add_right j M) hj2
    have hmod : digitSum L (c + (j + M) * d) ≡ digitSum L (c + j * d) [MOD L] :=
      (hmono (j + M) hj2).trans (hmono j hj1).symm
    set r := (c + j * d) % Q
    have hdiv : c + j * d = q j * L ^ n + r := (Nat.div_add_mod' (c + j * d) Q).symm
    have hstep : c + (j + M) * d = (q j + u) * L ^ n + r := by
      calc c + (j + M) * d = (c + j * d) + M * d := by ring
        _ = (q j * L ^ n + r) + u * Q := by rw [hdiv, hMd]
        _ = (q j + u) * L ^ n + r := by rw [hQ_def]; ring
    have hrlt : r < L ^ n := Nat.mod_lt _ hQpos
    rw [hstep, ds_block hL _ hrlt, hdiv, ds_block hL _ hrlt] at hmod
    exact Nat.ModEq.add_right_cancel' (digitSum L r) hmod
  have hqstep : ∀ j < N, q (j + 1) ≤ q j + 1 := by
    intro j _
    have hlt : c + (j + 1) * d < (q j + 2) * Q := by
      have hdiv : c + j * d = q j * Q + (c + j * d) % Q := (Nat.div_add_mod' _ _).symm
      have hrlt : (c + j * d) % Q < Q := Nat.mod_lt _ hQpos
      have h1 : c + (j + 1) * d = c + j * d + d := by ring
      have h2 : (q j + 2) * Q = q j * Q + Q + Q := by ring
      omega
    have hlt' : (c + (j + 1) * d) / Q < q j + 2 := (Nat.div_lt_iff_lt_mul hQpos).mpr hlt
    change (c + (j + 1) * d) / Q ≤ q j + 1
    omega
  have hqN : q N = q 0 + (g - 1) * u := by
    have hN : c + N * d = c + (g - 1) * u * Q := by
      calc c + N * d = c + (g - 1) * (M * d) := by ring
        _ = c + (g - 1) * (u * Q) := by rw [hMd]
        _ = c + (g - 1) * u * Q := by ring
    change (c + N * d) / Q = (c + 0 * d) / Q + (g - 1) * u
    rw [hN, zero_mul, add_zero, Nat.add_mul_div_right _ _ hQpos]
  have hqu : q 0 + u ≤ q N := by
    rw [hqN]
    have h1 : 1 * u ≤ (g - 1) * u := Nat.mul_le_mul_right u (by omega)
    omega
  refine ds_overlap_free hL u hu1 (q 0) (fun t ht => ?_)
  obtain ⟨j, hj, hqj⟩ := discrete_iv q N hqstep (q 0 + t) (by omega) (by omega)
  rw [← hqj]
  exact hpair j hj

private theorem killer_one {L n d c k x : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n)
    (hcop : d.gcd (L ^ n) = 1) (hk : L ^ n < k)
    (hmono : ∀ j < k, digitSum L (c + j * d) ≡ digitSum L c [MOD L])
    (hx : x + d < L ^ n)
    (hne : ¬ digitSum L (x + d) ≡ digitSum L x [MOD L]) : False := by
  have hQ2 : 2 ≤ L ^ n := le_trans hL (by simpa using Nat.pow_le_pow_right (by omega : 0 < L) hn)
  obtain ⟨j, hj, hmod⟩ := coprime_hit hcop hQ2 c x (by omega)
  let y := (c + j * d) / L ^ n
  have h0 : c + j * d = y * L ^ n + x := by
    have e := (Nat.div_add_mod' (c + j * d) (L ^ n)).symm
    rwa [hmod] at e
  have h1 : c + (j + 1) * d = y * L ^ n + (x + d) := by
    calc c + (j + 1) * d = (c + j * d) + d := by ring
      _ = y * L ^ n + (x + d) := by rw [h0]; ring
  have heq : digitSum L (c + (j + 1) * d) ≡ digitSum L (c + j * d) [MOD L] :=
    (hmono (j + 1) (by omega)).trans (hmono j (by omega)).symm
  rw [h1, h0, ds_block hL _ hx, ds_block hL _ (by omega : x < L ^ n)] at heq
  exact hne (Nat.ModEq.add_left_cancel' (digitSum L y) heq)

private theorem case_2b {L n d c k m : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n)
    (hdQ : d < L ^ n) (hcop : d.gcd (L ^ n) = 1) (hk : L ^ n < k)
    (hmono : ∀ j < k, digitSum L (c + j * d) ≡ digitSum L c [MOD L])
    (hdvd : L ∣ digitSum L d)
    (hm1 : 1 ≤ m) (hmn : m < n)
    (hdm : dig L d m < L - 1) (hdm1 : dig L d (m - 1) = L - 1) : False := by
  let t := m - 1
  have ht1 : t + 1 = m := by omega
  have ht2 : t + 2 ≤ n := by omega
  let A := d / L ^ (t + 2)
  let a1 := dig L d (t + 1)
  let B := d % L ^ t
  have ha1 : a1 < L - 1 := by simpa [a1, ht1] using hdm
  have ha1' : a1 + 2 ≤ L := by omega
  have hB : B < L ^ t := Nat.mod_lt d (Nat.pow_pos (by omega))
  have hd_eq : d = ((A * L + a1) * L + (L - 1)) * L ^ t + B := by
    have e := split_two_digits L d t
    rw [hdm1] at e
    simpa [A, a1, B, add_mul, mul_assoc, pow_two] using e
  have hdx_eq : d + L ^ t = ((A * L + (a1 + 1)) * L + 0) * L ^ t + B := by
    have hsub : (L - 1) + 1 = L := by omega
    calc d + L ^ t = ((A * L + a1) * L + ((L - 1) + 1)) * L ^ t + B := by rw [hd_eq]; ring
      _ = ((A * L + (a1 + 1)) * L + 0) * L ^ t + B := by rw [hsub]; ring
  have hdx_lt : L ^ t + d < L ^ n := by
    have hA_lt : A < L ^ (n - (t + 2)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < L))]
      rw [← pow_add, Nat.sub_add_cancel ht2]
      exact hdQ
    have hpow : L ^ (n - (t + 2)) * L ^ 2 * L ^ t = L ^ n := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hcoef : (A * L + (a1 + 1)) * L + 1 ≤ (A + 1) * L ^ 2 := by
      have h1 : (a1 + 1) * L + 1 ≤ L * L := by nlinarith
      nlinarith [pow_two L]
    have h1 : ((A * L + (a1 + 1)) * L + 1) * L ^ t ≤ L ^ n := by
      calc ((A * L + (a1 + 1)) * L + 1) * L ^ t
          ≤ ((A + 1) * L ^ 2) * L ^ t := Nat.mul_le_mul_right _ hcoef
        _ ≤ (L ^ (n - (t + 2)) * L ^ 2) * L ^ t :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = L ^ n := hpow
    rw [add_comm, hdx_eq]
    linarith [show ((A * L + (a1 + 1)) * L + 0) * L ^ t + B <
        ((A * L + (a1 + 1)) * L + 1) * L ^ t by nlinarith]
  have hds_d : digitSum L d = digitSum L A + a1 + (L - 1) + digitSum L B := by
    rw [hd_eq, ds_block hL _ hB, ds_digit hL _ (by omega : L - 1 < L),
        ds_digit hL _ (by omega : a1 < L)]
  have hds_dx : digitSum L (L ^ t + d) = digitSum L A + (a1 + 1) + digitSum L B := by
    rw [add_comm, hdx_eq, ds_block hL _ hB, ds_digit hL _ (by omega : 0 < L),
        ds_digit hL _ (by omega : a1 + 1 < L), add_zero]
  refine killer_one hL hn hcop hk hmono hdx_lt ?_
  intro heq
  rw [ds_pow hL t] at heq
  have hsum : digitSum L (L ^ t + d) + (L - 2) = digitSum L d := by omega
  have h0 : 1 + (L - 2) ≡ 0 [MOD L] := by
    have h1 : digitSum L (L ^ t + d) + (L - 2) ≡ 1 + (L - 2) [MOD L] := heq.add_right _
    rw [hsum] at h1
    exact h1.symm.trans hdvd.modEq_zero_nat
  change (1 + (L - 2)) % L = 0 % L at h0
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h0
  omega

private theorem case_2c {L n d c k : ℕ} (hL : 2 ≤ L) (hn2 : 2 ≤ n)
    (hdQ : d < L ^ n) (hcop : d.gcd (L ^ n) = 1) (hk : L ^ n < k)
    (hmono : ∀ j < k, digitSum L (c + j * d) ≡ digitSum L c [MOD L])
    (hdvd : L ∣ digitSum L d)
    (h0pos : 1 ≤ dig L d 0) (h0lt : dig L d 0 < L - 1) (h1lt : dig L d 1 < L - 1) : False := by
  let A := d / L ^ 2
  let a1 := dig L d 1
  let a0 := dig L d 0
  let x := L - a0
  have ha1' : a1 + 2 ≤ L := by omega
  have hd_eq : d = (A * L + a1) * L + a0 := by
    have e := split_two_digits L d 0
    simpa [A, a1, a0, pow_two, add_mul, mul_assoc, Nat.mod_one] using e
  have hdx_eq : x + d = (A * L + (a1 + 1)) * L + 0 := by
    have : a0 + x = L := by omega
    linarith [hd_eq]
  have hdx_lt : x + d < L ^ n := by
    have hA_lt : A < L ^ (n - 2) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < L))]
      rw [← pow_add, Nat.sub_add_cancel hn2]
      exact hdQ
    have hpow : L ^ (n - 2) * L ^ 2 = L ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hn2]
    have h1 : (A * L + (a1 + 1)) * L < (A + 1) * L ^ 2 := by
      have : (a1 + 1) * L < L * L := by nlinarith
      nlinarith [pow_two L]
    have h2 : (A + 1) * L ^ 2 ≤ L ^ n := by
      calc (A + 1) * L ^ 2 ≤ L ^ (n - 2) * L ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = L ^ n := hpow
    omega
  have hds_d : digitSum L d = digitSum L A + a1 + a0 := by
    rw [hd_eq, ds_digit hL _ (by omega : a0 < L), ds_digit hL _ (by omega : a1 < L)]
  have hds_dx : digitSum L (x + d) = digitSum L A + (a1 + 1) := by
    rw [hdx_eq, ds_digit hL _ (by omega : 0 < L), ds_digit hL _ (by omega : a1 + 1 < L), add_zero]
  have hds_x : digitSum L x = x := ds_small hL (by omega)
  refine killer_one hL (by omega) hcop hk hmono hdx_lt ?_
  intro heq
  rw [hds_x] at heq
  have hsum : digitSum L (x + d) + a0 = digitSum L d + 1 := by omega
  have h1 : digitSum L d + 1 ≡ x + a0 [MOD L] := hsum ▸ heq.add_right a0
  have h2 : x + a0 = L := by omega
  rw [h2] at h1
  have h3 : 1 ≡ 0 [MOD L] := by
    have h0 : digitSum L d + 1 ≡ 0 + 1 [MOD L] := hdvd.modEq_zero_nat.add_right 1
    have hL0 : L ≡ 0 [MOD L] := (dvd_refl L).modEq_zero_nat
    simpa using h0.symm.trans (h1.trans hL0)
  change 1 % L = 0 % L at h3
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h3
  omega

private theorem case_2d_step2 {L n m r y : ℕ} (hL : 3 ≤ L)
    (hr1 : 2 ≤ r) (hr2 : r ≤ L - 1) (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (hQ3L : 3 * L ≤ L ^ n) (hy : y % L = L - 1)
    (h12 : digitSum L ((y + 2) * L ^ n + (m * L + (L - 1) - 2 * r)) ≡
           digitSum L ((y + 1) * L ^ n + (m * L + (L - 1) - r)) [MOD L]) : False := by
  have hL2 : 2 ≤ L := by omega
  have hm_lt : m < L := by omega
  have hmL : m * L ≤ 2 * L := Nat.mul_le_mul_right L hm2
  have hxr_lt : m * L + (L - 1) - r < L ^ n := by omega
  have hx2r_lt : m * L + (L - 1) - 2 * r < L ^ n := by omega
  have hxr_eq : m * L + (L - 1) - r = m * L + (L - 1 - r) := by omega
  have hxr_ds : digitSum L (m * L + (L - 1) - r) = m + (L - 1 - r) := by
    rw [hxr_eq, ds_digit hL2 m (by omega), ds_small hL2 hm_lt]
  have hy1 : (y + 1) % L ≠ L - 1 := by
    have hdvd := dvd_succ_of_mod_eq hL2 y hy
    rw [Nat.mod_eq_zero_of_dvd hdvd]; omega
  have hinc := ds_inc hL2 hy1
  rw [ds_block hL2 _ hx2r_lt, ds_block hL2 _ hxr_lt, hinc, hxr_ds] at h12
  by_cases hrb : r ≤ L - 1 - r
  · have hx2r_eq : m * L + (L - 1) - 2 * r = m * L + (L - 1 - r - r) := by omega
    have hx2r_ds : digitSum L (m * L + (L - 1) - 2 * r) = m + (L - 1 - r - r) := by
      rw [hx2r_eq, ds_digit hL2 m (by omega), ds_small hL2 hm_lt]
    rw [hx2r_ds] at h12
    have hcan : digitSum L (y + 1) + 1 + (m + (L - 1 - r - r)) + r =
        digitSum L (y + 1) + (m + (L - 1 - r)) + 1 := by omega
    have hmod1 : digitSum L (y + 1) + (m + (L - 1 - r)) + 1 ≡
        digitSum L (y + 1) + (m + (L - 1 - r)) + r [MOD L] :=
      hcan ▸ h12.add_right r
    have h1r := Nat.ModEq.add_left_cancel' _ hmod1
    change 1 % L = r % L at h1r
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1r
    omega
  · have hx2r_eq : m * L + (L - 1) - 2 * r = (m - 1) * L + (2 * L - 1 - 2 * r) := by
      have hmul : (m - 1) * L + L = m * L := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm1]
      omega
    have hx2r_ds : digitSum L (m * L + (L - 1) - 2 * r) = (m - 1) + (2 * L - 1 - 2 * r) := by
      rw [hx2r_eq, ds_digit hL2 (m - 1) (by omega), ds_small hL2 (by omega)]
    rw [hx2r_ds] at h12
    have hcan : digitSum L (y + 1) + 1 + (m - 1 + (2 * L - 1 - 2 * r)) + r =
        digitSum L (y + 1) + (m + (L - 1 - r)) + L := by omega
    have hmodL : digitSum L (y + 1) + (m + (L - 1 - r)) + L ≡
        digitSum L (y + 1) + (m + (L - 1 - r)) + r [MOD L] :=
      hcan ▸ h12.add_right r
    have hLr := Nat.ModEq.add_left_cancel' _ hmodL
    change L % L = r % L at hLr
    rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hLr
    omega

private theorem case_2d_step1 {L n m r y : ℕ} (hL : 3 ≤ L)
    (hr1 : 2 ≤ r) (hr2 : r ≤ L - 1) (hm2 : m ≤ 2)
    (hQ3L : 3 * L ≤ L ^ n) (hy : y % L ≠ L - 1)
    (h01 : digitSum L ((y + 1) * L ^ n + (m * L + (L - 1) - r)) ≡
           digitSum L (y * L ^ n + (m * L + (L - 1))) [MOD L]) : False := by
  have hL2 : 2 ≤ L := by omega
  have hm_lt : m < L := by omega
  have hmL : m * L ≤ 2 * L := Nat.mul_le_mul_right L hm2
  have hx_lt : m * L + (L - 1) < L ^ n := by omega
  have hxr_lt : m * L + (L - 1) - r < L ^ n := by omega
  have hx_ds : digitSum L (m * L + (L - 1)) = m + (L - 1) := by
    rw [ds_digit hL2 m (by omega), ds_small hL2 hm_lt]
  have hxr_eq : m * L + (L - 1) - r = m * L + (L - 1 - r) := by omega
  have hxr_ds : digitSum L (m * L + (L - 1) - r) = m + (L - 1 - r) := by
    rw [hxr_eq, ds_digit hL2 m (by omega), ds_small hL2 hm_lt]
  have hinc := ds_inc hL2 hy
  rw [ds_block hL2 _ hxr_lt, ds_block hL2 _ hx_lt, hinc, hxr_ds, hx_ds] at h01
  have hcan : digitSum L y + 1 + (m + (L - 1 - r)) + r =
      digitSum L y + (m + (L - 1)) + 1 := by omega
  have hmod1 : digitSum L y + (m + (L - 1)) + 1 ≡
      digitSum L y + (m + (L - 1)) + r [MOD L] :=
    hcan ▸ h01.add_right r
  have h1r := Nat.ModEq.add_left_cancel' _ hmod1
  change 1 % L = r % L at h1r
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1r
  omega

private theorem case_2d {L n d c k r : ℕ} (hL : 3 ≤ L) (hn2 : 2 ≤ n)
    (hr1 : 2 ≤ r) (hr2 : r ≤ L - 1) (hd_eq : d = L ^ n - r)
    (hcop : d.gcd (L ^ n) = 1) (hk : L ^ n < k)
    (hmono : ∀ j < k, digitSum L (c + j * d) ≡ digitSum L c [MOD L]) : False := by
  have hQ3L : 3 * L ≤ L ^ n := by
    have h1 : L ^ 2 ≤ L ^ n := Nat.pow_le_pow_right (by omega) hn2
    nlinarith [pow_two L]
  have hQ2 : 2 ≤ L ^ n := by omega
  obtain ⟨j₁, hj₁, hm₁⟩ := coprime_hit hcop hQ2 c (1 * L + (L - 1)) (by omega)
  obtain ⟨j₂, hj₂, hm₂⟩ := coprime_hit hcop hQ2 c (2 * L + (L - 1)) (by omega)
  have hne : j₁ ≠ j₂ := by
    intro heq; rw [heq, hm₂] at hm₁; omega
  have hex : ∃ m j, (1 ≤ m ∧ m ≤ 2) ∧ j + 2 < k ∧ (c + j * d) % L ^ n = m * L + (L - 1) := by
    by_cases h1 : j₁ < L ^ n - 1
    · exact ⟨1, j₁, ⟨by omega, by omega⟩, by omega, hm₁⟩
    · exact ⟨2, j₂, ⟨by omega, by omega⟩, by omega, hm₂⟩
  obtain ⟨m, j, ⟨hm1, hm2⟩, hj2, hmod⟩ := hex
  have hL2 : 2 ≤ L := by omega
  have hm_lt : m < L := by omega
  set x := m * L + (L - 1)
  set y := (c + j * d) / L ^ n
  have hx_ge : 2 * r ≤ x := by
    have : L ≤ m * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hx_lt : x < L ^ n := by
    have : m * L ≤ 2 * L := Nat.mul_le_mul_right L hm2
    omega
  have hp0 : c + j * d = y * L ^ n + x := by
    have e := (Nat.div_add_mod' (c + j * d) (L ^ n)).symm
    rwa [hmod] at e
  have hp1 : c + (j + 1) * d = (y + 1) * L ^ n + (x - r) := by
    have hstep : c + (j + 1) * d = (c + j * d) + d := by ring
    have hmul : (y + 1) * L ^ n = y * L ^ n + L ^ n := by ring
    rw [hstep, hp0, hd_eq, hmul]; omega
  have hp2 : c + (j + 2) * d = (y + 2) * L ^ n + (x - 2 * r) := by
    have hstep : c + (j + 2) * d = (c + (j + 1) * d) + d := by ring
    have hmul : (y + 2) * L ^ n = (y + 1) * L ^ n + L ^ n := by ring
    rw [hstep, hp1, hd_eq, hmul]; omega
  have h01 : digitSum L (c + (j + 1) * d) ≡ digitSum L (c + j * d) [MOD L] :=
    (hmono (j + 1) (by omega)).trans (hmono j (by omega)).symm
  have h12 : digitSum L (c + (j + 2) * d) ≡ digitSum L (c + (j + 1) * d) [MOD L] :=
    (hmono (j + 2) (by omega)).trans (hmono (j + 1) (by omega)).symm
  by_cases hy : y % L = L - 1
  · rw [hp2, hp1] at h12
    exact case_2d_step2 hL hr1 hr2 hm1 hm2 hQ3L hy h12
  · rw [hp1, hp0] at h01
    exact case_2d_step1 hL hr1 hr2 hm2 hQ3L hy h01

/-- For every integer L >= 2, every n >= 1, every fixed point `w`, and every
difference `1 ≤ d < L^n - 1`, no monochromatic arithmetic progression of
difference `d` has length exceeding `L^n`. -/
theorem gtm_ap_upper_lt (L n a : ℕ) (hL : 2 ≤ L) (hn : 1 ≤ n)
    (w : ℕ → ℕ) (hw : IsGTMFixedPoint L a w)
    (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < L ^ n - 1)
    (c k : ℕ) (h : MonoAP w c d k) :
    k ≤ L ^ n := by
  by_contra hk
  have hk' : L ^ n < k := Nat.lt_of_not_ge hk
  have hdQ : d < L ^ n := by omega
  have hmono : ∀ j < k, digitSum L (c + j * d) ≡ digitSum L c [MOD L] :=
    fun j hj => ds_modEq_of_w hL hw (h j hj)
  by_cases hcop : d.gcd (L ^ n) = 1
  · by_cases hdvd : L ∣ digitSum L d
    · have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        subst hn1
        rw [pow_one] at hd2
        rw [ds_small hL (by omega)] at hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      by_cases h2b : ∃ m, 1 ≤ m ∧ m < n ∧ dig L d m < L - 1 ∧ dig L d (m - 1) = L - 1
      · obtain ⟨m, hm1, hmn, hdm, hdm1⟩ := h2b
        exact case_2b hL hn hdQ hcop hk' hmono hdvd hm1 hmn hdm hdm1
      · have hprop : ∀ i₀, i₀ < n → dig L d i₀ = L - 1 →
            ∀ i, i₀ ≤ i → i < n → dig L d i = L - 1 := by
          intro i₀ hi₀ hdi₀ i hi1 hi2
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi1
          clear hi1
          induction t with
          | zero => simpa using hdi₀
          | succ t iht =>
            have hprev := iht (by omega)
            have hltL : dig L d (i₀ + (t + 1)) < L := Nat.mod_lt _ (by omega)
            by_contra hne
            exact h2b ⟨i₀ + (t + 1), by omega, hi2, by omega, by simpa using hprev⟩
        have hd0_ne_top : dig L d 0 ≠ L - 1 := by
          intro h0
          have hall := hprop 0 (by omega) h0
          have heq := all_top_digits_eq hL n d 0 (by simpa using hdQ) (by simpa using hall)
          simp at heq
          omega
        have hd0_ne_zero : dig L d 0 ≠ 0 := by
          intro h0
          have hLd : L ∣ d := Nat.dvd_of_mod_eq_zero (by simpa [dig] using h0)
          have hLQ : L ∣ L ^ n := dvd_pow_self L (by omega)
          have hLg : L ∣ d.gcd (L ^ n) := Nat.dvd_gcd hLd hLQ
          rw [hcop] at hLg
          have := Nat.le_of_dvd (by omega) hLg
          omega
        have hd0_lt : dig L d 0 < L - 1 := by
          have : dig L d 0 < L := Nat.mod_lt _ (by omega)
          omega
        have hL3 : 3 ≤ L := by omega
        by_cases hd1_top : dig L d 1 = L - 1
        · have hall := hprop 1 (by omega) hd1_top
          have h1n : 1 + (n - 1) = n := by omega
          have heq := all_top_digits_eq hL (n - 1) d 1 (by simpa [h1n] using hdQ)
            (fun i hi1 hi2 => hall i hi1 (by omega))
          rw [h1n, pow_one] at heq
          have hd_sub : d = L ^ n - (L - dig L d 0) := by
            have hmod : d % L = dig L d 0 := by simp [dig]
            have hLQ : L ≤ L ^ n := by
              have := Nat.pow_le_pow_right (by omega : 0 < L) hn
              simpa using this
            omega
          exact case_2d hL3 hn2 (by omega : 2 ≤ L - dig L d 0)
            (by omega : L - dig L d 0 ≤ L - 1) hd_sub hcop hk' hmono
        · have hd1_lt : dig L d 1 < L - 1 := by
            have : dig L d 1 < L := Nat.mod_lt _ (by omega)
            omega
          exact case_2c hL hn2 hdQ hcop hk' hmono hdvd (by omega) hd0_lt hd1_lt
    · refine killer_one hL hn hcop hk' hmono (by omega : 0 + d < L ^ n) ?_
      intro heq
      rw [zero_add, ds_zero] at heq
      exact hdvd (Nat.modEq_zero_iff_dvd.mp heq)
  · have hgpos : 0 < d.gcd (L ^ n) := Nat.gcd_pos_of_pos_left _ (by omega)
    exact case_gcd_gt_one hL hd1 hdQ hk' hmono (by omega)

/-- Full composite-alphabet generalization of Parshina's Theorem 1: for every
integer L >= 2, every n >= 1, and every fixed point `w`, the maximum length of
a monochromatic arithmetic progression with difference `1 ≤ d < L^n` equals
`maxAPLen L n` (`L^n + 2*L` if `L ∣ n`, and `L^n` otherwise), attained at
`d = L^n - 1`. -/
theorem gtm_ap_max_all_diff (L n a : ℕ) (hL : 2 ≤ L) (hn : 1 ≤ n)
    (w : ℕ → ℕ) (hw : IsGTMFixedPoint L a w) :
    (∃ c : ℕ, MonoAP w c (L ^ n - 1) (maxAPLen L n)) ∧
    (∀ d : ℕ, 1 ≤ d → d < L ^ n → ∀ c k : ℕ, MonoAP w c d k → k ≤ maxAPLen L n) := by
  have hex := gtm_ap_exact L n a hL hn w hw
  refine ⟨hex.1, fun d hd1 hdQ c k h => ?_⟩
  by_cases htop : d = L ^ n - 1
  · rw [htop] at h
    exact hex.2 c k h
  · have hle : k ≤ L ^ n := gtm_ap_upper_lt L n a hL hn w hw d hd1 (by omega) c k h
    have hmax : L ^ n ≤ maxAPLen L n := by
      unfold maxAPLen; split <;> omega
    exact le_trans hle hmax

end UpperBound

end GTMAP
