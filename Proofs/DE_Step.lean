import Proofs.DE_Coprime
import Proofs.EJC_28_3_P12_Long_M2

/-!
# Theorem DE: the multiplier step (Lemmas 5, 5.3 and 5.4)

Pure-arithmetic lemmas `inDE_shift`/`mem_qDE_snoc`/`qDE_step_mem`/`qDE_lift_iff`
and `tmem_iff`/`mem_div` are proved (the `DD_Step` lemmas with `occDD` replaced by `occDE`);
the step is split into three branches and assembled: `q0=e` gives `Δ=2`, `q0∉{d,e}` gives `Δ=1`,
and `q0=d` gives `Δ∈{0,1}`, decided by `exists_partner_j1`/`exists_partner_jge2`.
All statements in this module are proved, with no `sorry`.
-/

namespace DE

open EJC28P12

/-- Last-digit synchronous lift, `occDE` version. -/
lemma inDE_shift (b d e M R m r d0 u : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    ((b * u + d0) % (m * b) = b * r + d0 ∧ occDE b d e ((b * u + d0) / (m * b)) % M = R) ↔
      (u % m = r ∧ occDE b d e (u / m) % M = R) := by
  have hu : u = m * (u / m) + u % m := (Nat.div_add_mod u m).symm
  have hb0 : (0:ℕ) < b := by omega
  constructor
  · rintro ⟨hres, hchi⟩
    have hval : b * u + d0 = b * (m * (u / m) + u % m) + d0 :=
      congrArg (fun z : ℕ => b * z + d0) hu
    rw [hval, shift_mod b m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hres
    have hval' : b * u + d0 = b * (m * (u / m) + u % m) + d0 := hval
    rw [hval', shift_div b m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hchi
    have hs : u % m = r := by
      have h2 : b * (u % m) = b * r := Nat.add_right_cancel hres
      exact Nat.eq_of_mul_eq_mul_left hb0 h2
    exact ⟨hs, hchi⟩
  · rintro ⟨hres, hchi⟩
    have hurew : u = m * (u / m) + r := by omega
    have h1 : b * u + d0 = b * (m * (u / m) + r) + d0 := congrArg (fun z : ℕ => b * z + d0) hurew
    constructor
    · rw [h1, shift_mod b m (u / m) r d0 hm hr hd0]
    · rw [h1, shift_div b m (u / m) r d0 hm hr hd0, hchi]

/-- The `occDE` version of `mem_qT_snoc`. -/
lemma mem_qDE_snoc (b d e M R m r d0 N : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) (v : List (Fin b)) :
    v ++ [⟨d0, hd0⟩] ∈ qDE b d e M R (m * b) (b * r + d0) N ↔
      v ∈ qDE b d e M R m r N := by
  rw [mem_qDE_iff, mem_qDE_iff, List.length_append, List.length_singleton,
    val_append_singleton, pow_succ]
  have h1 : N * (b ^ v.length * b) + (val b v * b + (⟨d0, hd0⟩ : Fin b).val) =
      b * (N * b ^ v.length + val b v) + d0 := by simp; ring
  rw [h1]
  exact inDE_shift b d e M R m r d0 (N * b ^ v.length + val b v) hb hm hr hd0

lemma qDE_step_mem (b d e M R m r d0 N : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) (w : List (Fin b)) :
    w ∈ qDE b d e M R (m * b) (b * r + d0) N ↔
      (w = [] ∧ (N % (m * b) = b * r + d0 ∧ occDE b d e (N / (m * b)) % M = R)) ∨
      (∃ v, w = v ++ [⟨d0, hd0⟩] ∧ v ∈ qDE b d e M R m r N) := by
  constructor
  · intro hw
    by_cases hnil : w = []
    · subst hnil
      refine Or.inl ⟨rfl, ?_⟩
      have h := (qDE_nil_mem b d e M R (m * b) (b * r + d0) N).1 hw
      exact h
    · obtain ⟨v, dd, rfl⟩ := exists_append_singleton w hnil
      have hmod : (N * b ^ (v ++ [dd]).length + val b (v ++ [dd])) % (m * b) = b * r + d0 :=
        hw.1
      have hlast : dd.val = d0 := by
        have hdvd : b ∣ m * b := ⟨m, by ring⟩
        have h := Nat.mod_mod_of_dvd (N * b ^ (v ++ [dd]).length + val b (v ++ [dd])) hdvd
        rw [hmod] at h
        have hshape : (N * b ^ (v ++ [dd]).length + val b (v ++ [dd])) % b = dd.val := by
          rw [List.length_append, List.length_singleton, val_append_singleton, pow_succ,
            show N * (b ^ v.length * b) + (val b v * b + dd.val) =
              b * (N * b ^ v.length + val b v) + dd.val by ring]
          rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt dd.isLt]
        rw [hshape] at h
        have h2 : (b * r + d0) % b = d0 := by
          rw [Nat.add_comm (b * r) d0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
        rw [h2] at h
        exact h.symm
      have hdEq : dd = ⟨d0, hd0⟩ := Fin.ext hlast
      subst dd
      apply Or.inr
      refine ⟨v, rfl, ?_⟩
      exact (mem_qDE_snoc b d e M R m r d0 N hb hm hr hd0 v).1 hw
  · rintro (⟨rfl, hN⟩ | ⟨v, rfl, hv⟩)
    · apply (qDE_nil_mem b d e M R (m * b) (b * r + d0) N).2
      exact hN
    · exact (mem_qDE_snoc b d e M R m r d0 N hb hm hr hd0 v).2 hv

/-- Equal quotients at the large modulus hold iff the quotients at the small modulus agree and the empty-word membership (`t` bit) agrees. -/
lemma qDE_lift_iff (b d e M R m r d0 N N' : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) :
    qDE b d e M R (m * b) (b * r + d0) N = qDE b d e M R (m * b) (b * r + d0) N' ↔
      qDE b d e M R m r N = qDE b d e M R m r N' ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N ↔
          ([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N') := by
  constructor
  · intro h
    have hempty := eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => [] ∈ S) h)
    have ht : ([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N ↔
        ([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N' := hempty
    refine ⟨?_, ht⟩
    ext v
    have hsnoc2 := eq_iff_iff.mp (congrArg
      (fun S : Set (List (Fin b)) => v ++ [⟨d0, hd0⟩] ∈ S) h)
    rw [mem_qDE_snoc b d e M R m r d0 N hb hm hr hd0,
      mem_qDE_snoc b d e M R m r d0 N' hb hm hr hd0] at hsnoc2
    exact hsnoc2
  · rintro ⟨hq, ht⟩
    ext w
    rw [qDE_step_mem b d e M R m r d0 N hb hm hr hd0,
      qDE_step_mem b d e M R m r d0 N' hb hm hr hd0]
    have ht' : (N % (m * b) = b * r + d0 ∧ occDE b d e (N / (m * b)) % M = R) ↔
        (N' % (m * b) = b * r + d0 ∧ occDE b d e (N' / (m * b)) % M = R) := by
      have hnilN := qDE_nil_mem b d e M R (m * b) (b * r + d0) N
      have hnilN' := qDE_nil_mem b d e M R (m * b) (b * r + d0) N'
      exact hnilN.symm.trans (ht.trans hnilN')
    have hqv : ∀ v, v ∈ qDE b d e M R m r N ↔ v ∈ qDE b d e M R m r N' :=
      fun v => eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => v ∈ S) hq)
    constructor
    · rintro (⟨rfl, hcond⟩ | ⟨v, rfl, hv⟩)
      · exact Or.inl ⟨rfl, ht'.1 hcond⟩
      · exact Or.inr ⟨v, rfl, (hqv v).1 hv⟩
    · rintro (⟨rfl, hcond⟩ | ⟨v, rfl, hv⟩)
      · exact Or.inl ⟨rfl, ht'.2 hcond⟩
      · exact Or.inr ⟨v, rfl, (hqv v).2 hv⟩

/-- Numerical characterisation of `t(N)`: `N = r' + (m*b)·y` with `occ(y)≡R`. -/
lemma tmem_iff (b d e M R m r d0 N : ℕ) (hb : 2 ≤ b) (hm : 0 < m)
    (hrp : b * r + d0 < m * b) :
    ([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N ↔
      ∃ y, N = (b * r + d0) + (m * b) * y ∧ occDE b d e y % M = R := by
  have hmpos : (0:ℕ) < m * b := by positivity
  rw [qDE_nil_mem]
  constructor
  · rintro ⟨hmod, hocc⟩
    refine ⟨N / (m * b), ?_, hocc⟩
    have hd := Nat.div_add_mod N (m * b)
    rw [hmod] at hd
    omega
  · rintro ⟨y, rfl, hocc⟩
    constructor
    · have h1 : ((b * r + d0) + (m * b) * y) % (m * b) = (b * r + d0) % (m * b) := by
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
      rw [h1, Nat.mod_eq_of_lt hrp]
    · have h1 : ((b * r + d0) + (m * b) * y) / (m * b) = y := by
        rw [Nat.add_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hrp, add_zero]
      rw [h1]
      exact hocc

/-- Quotient decomposition of a member: `v = N/m = b*y + q0`, `N % m = s0` (where `r'=b*r+d0=m*q0+s0`). -/
lemma mem_div {b m r d0 y q0 s0 : ℕ} (hb : 2 ≤ b) (hm : 0 < m)
    (hs0lt : s0 < m) (hdecomp : b * r + d0 = m * q0 + s0) :
    (((b * r + d0) + (m * b) * y) / m = b * y + q0 ∧
      ((b * r + d0) + (m * b) * y) % m = s0) := by
  have hN : (b * r + d0) + (m * b) * y = m * (b * y + q0) + s0 := by
    rw [hdecomp]; ring
  constructor
  · rw [hN, Nat.mul_add_div hm, Nat.div_eq_of_lt hs0lt, add_zero]
  · rw [hN, Nat.add_comm (m * (b * y + q0)) s0, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs0lt]

/-- Existence of a splitting digit: for `b ≥ 3`, `[0,b) ∖ {d, q0}` is nonempty (Lemma 5). -/
lemma exists_split_digit (b d q0 : ℕ) (hb : 3 ≤ b) (hd : d < b) (hq0 : q0 < b)
    (hne : q0 ≠ d) :
    ∃ ℓ1 : ℕ, ℓ1 < b ∧ ℓ1 ≠ d ∧ ℓ1 ≠ q0 := by
  by_cases h0 : (0:ℕ) ≠ d ∧ (0:ℕ) ≠ q0
  · exact ⟨0, by omega, h0.1, h0.2⟩
  · by_cases h1 : (1:ℕ) ≠ d ∧ (1:ℕ) ≠ q0
    · exact ⟨1, by omega, h1.1, h1.2⟩
    · refine ⟨2, by omega, ?_, ?_⟩ <;> omega

/-! ## Multiplier-step lemmas -/

/-- Lemma 5.3 (the accbit subcase cannot occur, `e ≥ 1` case): with `a = k·d+s0 = b·r0+t` (`0≤t<b`),
`s0=r0` with `u1<r0<u2` is impossible. -/
lemma accbit_impossible (b d e k r0 s0 t : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hk : Nat.Coprime k b) (hde : d ≠ e) (he1 : 1 ≤ e)
    (hs0 : s0 < k) (hr0 : r0 < k) (ht : t < b)
    (ha : k * d + s0 = b * r0 + t) (hseq : s0 = r0) :
    ¬(u1Of b e k < r0 ∧ r0 < u2Of b e k) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  obtain ⟨hb1, hb2, hb3, hb4⟩ := u1u2_bounds b e k hb he hk
  rintro ⟨hgt1, hlt2⟩
  have h1 : (b - 1) * r0 + t = k * d := by
    have h2 : (b - 1) * r0 + r0 = b * r0 := by
      obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [hb']
      simp only [Nat.add_sub_cancel]
      ring
    omega
  have hL : (b - 1) * e < b * d := by
    have h3 : k * e < b * r0 := by
      have h4 : b * (u1Of b e k + 1) ≤ b * r0 := Nat.mul_le_mul_left b (by omega)
      have h5 : b * (u1Of b e k + 1) = b * u1Of b e k + b := by ring
      omega
    have h6 : (b - 1) * (k * e) < (b - 1) * (b * r0) :=
      Nat.mul_lt_mul_of_pos_left h3 (by omega)
    have h7 : (b - 1) * (k * e) = k * ((b - 1) * e) := by ring
    have h8 : (b - 1) * (b * r0) = b * ((b - 1) * r0) := by ring
    have h9 : b * ((b - 1) * r0) ≤ b * (k * d) := by
      apply Nat.mul_le_mul_left
      omega
    have h10 : k * ((b - 1) * e) < b * (k * d) := by omega
    have h11 : b * (k * d) = k * (b * d) := by ring
    by_contra hge
    push Not at hge
    have hle : k * (b * d) ≤ k * ((b - 1) * e) := Nat.mul_le_mul_left k hge
    omega
  have hU : b * d ≤ (b - 1) * (e + 1) := by
    have h3 : b * r0 + b ≤ k * (e + 1) := by
      have h4 : b * (r0 + 1) ≤ b * u2Of b e k := Nat.mul_le_mul_left b (by omega)
      have h5 : b * (r0 + 1) = b * r0 + b := by ring
      omega
    -- Scaling by `(b-1)`: `(b-1)(b·r0) ≤ (b-1)(k(e+1)) - (b-1)b`
    have hscaled : b * ((b - 1) * r0) + (b - 1) * b ≤ (b - 1) * (k * (e + 1)) := by
      have h13 : (b - 1) * (b * r0 + b) ≤ (b - 1) * (k * (e + 1)) :=
        Nat.mul_le_mul_left _ h3
      have h14 : (b - 1) * (b * r0 + b) = (b - 1) * (b * r0) + (b - 1) * b := by ring
      have h15 : (b - 1) * (b * r0) = b * ((b - 1) * r0) := by ring
      omega
    have hsplit : (b - 1) * (k * (e + 1)) = k * ((b - 1) * (e + 1)) := by ring
    have hkd : b * (k * d) = b * ((b - 1) * r0) + b * t := by
      rw [← h1]; ring
    have h16 : b * t ≤ b * (b - 1) := Nat.mul_le_mul_left b (by omega)
    have h17 : b * (b - 1) = (b - 1) * b := Nat.mul_comm b (b - 1)
    by_contra hgt
    push Not at hgt
    have hge : k * ((b - 1) * (e + 1) + 1) ≤ k * (b * d) :=
      Nat.mul_le_mul_left k (by omega)
    have h14 : k * ((b - 1) * (e + 1) + 1) = k * ((b - 1) * (e + 1)) + k := by ring
    have h15 : k * (b * d) = b * (k * d) := by ring
    omega
  have hdeq : d = e := by
    by_contra hne
    have hdle : d ≤ e := by
      by_contra hgt
      push Not at hgt
      have h1 : b * e < b * d := Nat.mul_lt_mul_of_pos_left (by omega : e < d) (by omega)
      have h1' : b * (e + 1) ≤ b * d := Nat.mul_le_mul_left b (by omega)
      have h1'' : b * (e + 1) = b * e + b := by ring
      have h3 : (b - 1) * (e + 1) = b * e + (b - 1 - e) := by
        have h4 : (b - 1) * (e + 1) = b * (e + 1) - (e + 1) := by
          rw [Nat.sub_mul, Nat.one_mul]
        have h5 : b * (e + 1) = b * e + b := by ring
        have h6 : b - 1 - e = b - (e + 1) := by omega
        omega
      omega
    have hdlt : d < e := by omega
    have h1 : b * d ≤ b * (e - 1) := Nat.mul_le_mul_left b (by omega)
    have h2 : b * (e - 1) = b * e - b := by
      have h4 : (e - 1) * b = e * b - 1 * b := Nat.mul_sub_right_distrib e 1 b
      have h5 : b * (e - 1) = (e - 1) * b := Nat.mul_comm b (e - 1)
      have h6 : e * b = b * e := Nat.mul_comm e b
      omega
    have h20 : (b - 1) * e = b * e - e := by
      have h21 : (b - 1) * e = b * e - 1 * e := Nat.mul_sub_right_distrib b 1 e
      omega
    omega
  exact hde hdeq

/-- Lemma 5.3 (`e = 0` case): `s0=r0<s` is impossible. -/
lemma accbit_impossible0 (b d k r0 s0 t : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) (hde : d ≠ 0)
    (hs0 : s0 < k) (hr0 : r0 < k) (ht : t < b)
    (ha : k * d + s0 = b * r0 + t) (hseq : s0 = r0) :
    ¬(r0 < sOf b k) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  intro hlt
  have h1 : (b - 1) * r0 + t = k * d := by
    have h2 : (b - 1) * r0 + r0 = b * r0 := by
      obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [hb']
      simp only [Nat.add_sub_cancel]
      ring
    omega
  have hbs : b * sOf b k ≤ k := by
    have h := Nat.div_mul_le_self k b
    have hc : b * (k / b) = (k / b) * b := Nat.mul_comm _ _
    have hss : sOf b k = k / b := rfl
    rw [hss]
    omega
  have h2 : k * d ≤ (b - 1) * sOf b k := by
    have h3 : (b - 1) * (r0 + 1) ≤ (b - 1) * sOf b k :=
      Nat.mul_le_mul_left _ (by omega)
    have h6 : (b - 1) * (r0 + 1) = (b - 1) * r0 + (b - 1) := by ring
    have h7 : t ≤ b - 1 := by omega
    omega
  have h3 : k * d * b ≤ (b - 1) * k := by
    have h4 : (k * d) * b ≤ ((b - 1) * sOf b k) * b := Nat.mul_le_mul_right b h2
    have h5 : ((b - 1) * sOf b k) * b ≤ (b - 1) * k := by
      have h7 : ((b - 1) * sOf b k) * b = (b - 1) * (b * sOf b k) := by ring
      have h8 : (b - 1) * (b * sOf b k) ≤ (b - 1) * k :=
        Nat.mul_le_mul_left _ hbs
      omega
    omega
  have h4 : k * (b * d) ≤ k * (b - 1) := by
    have heq1 : k * d * b = k * (b * d) := by ring
    have heq2 : (b - 1) * k = k * (b - 1) := Nat.mul_comm _ _
    omega
  have h5 : b * d ≤ b - 1 := Nat.le_of_mul_le_mul_left h4 hkpos
  have h6 : b ≤ b * d := by
    calc b = b * 1 := by ring
      _ ≤ b * d := Nat.mul_le_mul_left b hd1
  omega

open EJC28P12

set_option maxHeartbeats 1600000 in
theorem sc_step_card (b d e M R m r d0 : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (LDE b d e M R (b * m) (b * r + d0)) =
      sc (LDE b d e M R m r) + Nat.card {Q : Set.range (qDE b d e M R m r) |
        ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
          (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
          ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hbm : (0:ℕ) < b * m := by positivity
  have hrp : b * r + d0 < b * m := by
    have h1 : b * (r + 1) = b * r + b := by ring
    have h2 : b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 _
    have h3 : b * (r + 1) ≤ b * m := Nat.mul_le_mul_left b hr
    omega
  have hrpmb : b * r + d0 < m * b := by
    have hswap : m * b = b * m := by ring
    rwa [hswap]
  rw [sc_eq_card_qDE b d e M R (b * m) (b * r + d0) hb2 hbm hrp,
    sc_eq_card_qDE b d e M R m r hb2 hm hr]
  set B' := Set.range (qDE b d e M R (b * m) (b * r + d0)) with hB'def
  set B0 := Set.range (qDE b d e M R m r) with hB0def
  have hcoordbnd : ∀ N : ℕ, coordDE b d e M m N =
      (N % m, (xsOfDE b d e M (N / m)).1, (xsOfDE b d e M (N / m)).2.1, (xsOfDE b d e M (N / m)).2.2) ∧
        (N % m) < m ∧ (xsOfDE b d e M (N / m)).1 < 2 ∧ (xsOfDE b d e M (N / m)).2.1 < 2 ∧
          (xsOfDE b d e M (N / m)).2.2 < M := by
    intro N
    refine ⟨rfl, Nat.mod_lt _ hm, ?_, ?_, ?_⟩
    · by_cases hq0 : N / m = 0
      · simp [xsOfDE, hq0]
      · simp [xsOfDE, hq0]
    · by_cases hq0 : N / m = 0
      · simp [xsOfDE, hq0]
      · simp only [xsOfDE, if_neg hq0]
        split_ifs <;> omega
    · by_cases hq0 : N / m = 0
      · simp only [xsOfDE, if_pos hq0]
        omega
      · simp only [xsOfDE, if_neg hq0]
        exact Nat.mod_lt _ (by omega : 0 < M)
  have hfinB0 : Finite B0 := by
    let φ : B0 → Fin m × Fin 2 × Fin 2 × Fin M := fun S =>
      let c := coordDE b d e M m (Classical.choose S.2)
      (⟨c.1, (hcoordbnd (Classical.choose S.2)).2.1⟩,
        ⟨c.2.1, (hcoordbnd (Classical.choose S.2)).2.2.1⟩,
        ⟨c.2.2.1, (hcoordbnd (Classical.choose S.2)).2.2.2.1⟩,
        ⟨c.2.2.2, (hcoordbnd (Classical.choose S.2)).2.2.2.2⟩)
    apply Finite.of_injective (f := φ)
    intro S T hST
    apply Subtype.ext
    have hS := Classical.choose_spec S.2
    have hT := Classical.choose_spec T.2
    rw [← hS, ← hT]
    apply qDE_det b d e M R m r _ _ hb2 hd1 hm hr
    have h1 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.1.1) hST
    have h2 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.1.1) hST
    have h3 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.2.1.1) hST
    have h4 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.2.2.1) hST
    simp only [φ] at h1 h2 h3 h4
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  haveI : Finite B0 := hfinB0
  let ψ : B' → B0 × Bool := fun S =>
    (⟨qDE b d e M R m r (Classical.choose S.2), ⟨Classical.choose S.2, rfl⟩⟩,
      decide (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) (Classical.choose S.2)))
  have hψ : Function.Injective ψ := by
    intro S T hST
    apply Subtype.ext
    have hbase : qDE b d e M R m r (Classical.choose S.2) = qDE b d e M R m r (Classical.choose T.2) :=
      congrArg Subtype.val (congrArg Prod.fst hST)
    have ht : (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) (Classical.choose S.2)) ↔
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) (Classical.choose T.2)) := by
      have h2 := congrArg Prod.snd hST
      simp only [ψ] at h2
      exact decide_eq_decide.1 h2
    have hlift := (qDE_lift_iff b d e M R m r d0 (Classical.choose S.2) (Classical.choose T.2) hb2 hm hr hd0).2
      ⟨hbase, ht⟩
    have hswap : m * b = b * m := by ring
    rw [hswap] at hlift
    rw [← Classical.choose_spec S.2, ← Classical.choose_spec T.2]
    exact hlift
  let splitCls : Set B0 := {Q | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
      (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
      ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')}
  have hψrange : ∀ p : B0 × Bool, p ∈ Set.range ψ ↔
      ∃ N, qDE b d e M R m r N = p.1.1 ∧
        decide (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) = p.2 := by
    intro p
    constructor
    · rintro ⟨S, hS⟩
      have hbase : qDE b d e M R m r (Classical.choose S.2) = p.1.1 := by
        have h1 := congrArg (fun q : B0 × Bool => q.1.1) hS
        simp only [ψ] at h1
        exact h1
      refine ⟨Classical.choose S.2, hbase, ?_⟩
      have h2 := congrArg Prod.snd hS
      simp only [ψ] at h2
      exact h2
    · rintro ⟨N, hN, hb⟩
      have hswap : (b:ℕ) * m = m * b := by ring
      have hmem : qDE b d e M R (m * b) (b * r + d0) N ∈ B' := by
        rw [hB'def, hswap]
        exact ⟨N, rfl⟩
      refine ⟨⟨qDE b d e M R (m * b) (b * r + d0) N, hmem⟩, ?_⟩
      have hchoose : qDE b d e M R (b * m) (b * r + d0)
          (Classical.choose hmem) = qDE b d e M R (m * b) (b * r + d0) N :=
        Classical.choose_spec hmem
      have hchoose2 : qDE b d e M R (m * b) (b * r + d0)
          (Classical.choose hmem) = qDE b d e M R (m * b) (b * r + d0) N := by
        have hswap : (b:ℕ) * m = m * b := by ring
        simpa only [hswap] using hchoose
      have hlift := (qDE_lift_iff b d e M R m r d0 (Classical.choose hmem) N hb2 hm hr hd0).1 hchoose2
      apply Prod.ext
      · apply Subtype.ext
        simp only [ψ]
        exact hlift.1.trans hN
      · simp only [ψ]
        have ht2 : ([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) (Classical.choose hmem) ↔
            ([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N := hlift.2
        rw [decide_eq_decide.mpr ht2]
        exact hb
  have hcard : Nat.card B' = Nat.card B0 + Nat.card splitCls := by
    classical
    let E0 : Set B0 := {Q | ∃ N, qDE b d e M R m r N = Q.1 ∧
      ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N)}
    let E1 : Set B0 := {Q | ∃ N, qDE b d e M R m r N = Q.1 ∧
      (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N)}
    have hall : ∀ Q : B0, Q ∈ E0 ∪ E1 := by
      intro Q
      obtain ⟨N, hN⟩ := Q.2
      by_cases ht : ([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N
      · exact Or.inr ⟨N, hN, ht⟩
      · exact Or.inl ⟨N, hN, ht⟩
    have hsplitEq : (splitCls : Set B0) = E0 ∩ E1 := by
      ext Q
      constructor
      · rintro ⟨N, N', hN, hN', htN, htN'⟩
        exact ⟨⟨N', hN', htN'⟩, ⟨N, hN, htN⟩⟩
      · rintro ⟨⟨N', hN', htN'⟩, ⟨N, hN, htN⟩⟩
        exact ⟨N, N', hN, hN', htN, htN'⟩
    have hrangeEq : Set.range ψ =
        (fun Q : B0 => (Q, false)) '' E0 ∪ (fun Q : B0 => (Q, true)) '' E1 := by
      ext p
      rw [hψrange p]
      constructor
      · rintro ⟨N, hN, hb⟩
        have hQmem : qDE b d e M R m r N ∈ B0 := ⟨N, rfl⟩
        rcases hb2 : p.2 with _ | _
        · refine Or.inl ⟨⟨qDE b d e M R m r N, ⟨N, rfl⟩⟩, ⟨N, rfl, ?_⟩, ?_⟩
          · have hdec : decide (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) = false := by
              rw [hb, hb2]
            exact of_decide_eq_false hdec
          · obtain ⟨b1, b2⟩ := p
            simp only [Prod.fst, Prod.snd] at hb2 hN ⊢
            subst hb2
            congr 1
            exact Subtype.ext hN
        · refine Or.inr ⟨⟨qDE b d e M R m r N, ⟨N, rfl⟩⟩, ⟨N, rfl, ?_⟩, ?_⟩
          · have hdec : decide (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) = true := by
              rw [hb, hb2]
            exact of_decide_eq_true hdec
          · obtain ⟨a, b⟩ := p
            simp only [Prod.fst, Prod.snd] at hb2 hN ⊢
            subst hb2
            congr 1
            exact Subtype.ext hN
      · rintro (⟨Q, hQe, rfl⟩ | ⟨Q, hQe, rfl⟩)
        · obtain ⟨N, hN, htN⟩ := hQe
          refine ⟨N, hN, ?_⟩
          simp [decide_eq_false htN]
        · obtain ⟨N, hN, htN⟩ := hQe
          refine ⟨N, hN, ?_⟩
          simp [decide_eq_true htN]
    have hfin0 : E0.Finite := Set.Finite.subset (Set.finite_univ) (Set.subset_univ _)
    have hfin1 : E1.Finite := Set.Finite.subset (Set.finite_univ) (Set.subset_univ _)
    have hfinU : (E0 ∪ E1 : Set B0).Finite := hfin0.union hfin1
    have hfinU2 : (Set.univ : Set B0).Finite := Set.finite_univ
    have hfinU1 : ((fun Q : B0 => (Q, false)) '' E0).Finite :=
      hfin0.image _
    have hfinU2' : ((fun Q : B0 => (Q, true)) '' E1).Finite :=
      hfin1.image _
    have hfinR0 : ((fun Q : B0 => (Q, false)) '' E0 ∪
        (fun Q : B0 => (Q, true)) '' E1).Finite := hfinU1.union hfinU2'
    have hfinR : (Set.range ψ).Finite := by
      rw [hrangeEq]
      exact hfinR0
    have hcardB' : Nat.card B' = (Set.range ψ).ncard := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.ofInjective ψ hψ)
    have hU : (E0 ∪ E1 : Set B0) = Set.univ := by
      ext Q
      simp only [Set.mem_univ, iff_true]
      exact hall Q
    have hrangeCard : (hfinR.toFinset).card =
        (hfin0.toFinset).card + (hfin1.toFinset).card := by
      have hdisjf : Disjoint (hfinU1.toFinset) (hfinU2'.toFinset) := by
        rw [Finset.disjoint_left]
        intro p hp hp1
        simp only [Set.Finite.mem_toFinset, Set.mem_image] at hp hp1
        obtain ⟨Q, -, rfl⟩ := hp
        obtain ⟨Q', -, hEq⟩ := hp1
        simp at hEq
      have hRfin : hfinR.toFinset = hfinR0.toFinset := by
        rw [Set.Finite.toFinset_inj]
        exact hrangeEq
      rw [hRfin, hfinU1.toFinset_union hfinU2' hfinR0]
      rw [Finset.card_union_of_disjoint hdisjf]
      rw [hfin0.toFinset_image _ hfinU1, hfin1.toFinset_image _ hfinU2']
      rw [Finset.card_image_of_injective _ (fun a b h => by
        simpa using congrArg Prod.fst h),
        Finset.card_image_of_injective _ (fun a b h => by
        simpa using congrArg Prod.fst h)]
    have hunivC : Nat.card B0 = (hfinU.toFinset).card := by
      have h1 : (Set.univ : Set B0).ncard = Nat.card B0 := Set.ncard_univ B0
      have h2 : (Set.univ : Set B0).ncard = (E0 ∪ E1 : Set B0).ncard := by rw [hU]
      rw [← h1, h2, Set.ncard_eq_toFinset_card _ hfinU]
    have hsplitC : Nat.card splitCls =
        ((hfin0.toFinset) ∩ (hfin1.toFinset)).card := by
      have hfinI : (E0 ∩ E1 : Set B0).Finite := hfin0.subset Set.inter_subset_left
      have h1 : Nat.card splitCls = (E0 ∩ E1 : Set B0).ncard := by
        rw [Nat.card_coe_set_eq, hsplitEq]
      rw [h1, Set.ncard_eq_toFinset_card _ hfinI]
      congr 1
      have := hfin0.toFinset_inter hfin1 hfinI
      rw [this]
    have hB0C : (hfinU.toFinset).card = (hfin0.toFinset).card + (hfin1.toFinset).card -
        ((hfin0.toFinset) ∩ (hfin1.toFinset)).card := by
      have h := Finset.card_union_add_card_inter hfin0.toFinset hfin1.toFinset
      rw [← hfin0.toFinset_union hfin1 hfinU] at h
      omega
    rw [hcardB', hsplitC, hunivC]
    rw [Set.ncard_eq_toFinset_card _ hfinR] at hcardB'
    have hgoal : (Set.range ψ).ncard =
        (hfinU.toFinset).card + ((hfin0.toFinset) ∩ (hfin1.toFinset)).card := by
      rw [Set.ncard_eq_toFinset_card _ hfinR, hrangeCard, hB0C]
      have hle : ((hfin0.toFinset) ∩ (hfin1.toFinset)).card ≤
          (hfin0.toFinset).card + (hfin1.toFinset).card := by
        have hsub := Finset.card_le_card (s := hfin0.toFinset ∩ hfin1.toFinset)
          (t := hfin0.toFinset) (by intro x hx; simp at hx ⊢; exact hx.1)
        omega
      omega
    exact hgoal
  rw [hcard]

open EJC28P12

set_option maxHeartbeats 1600000 in
lemma sc_step_q0_eq_e (b d e M R m r d0 : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e)
    (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (hq0 : (b * r + d0) / m = e) :
    sc (LDE b d e M R (b * m) (b * r + d0)) = sc (LDE b d e M R m r) + 2 := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hM0 : 0 < M := by omega
  have hrp : b * r + d0 < b * m := by
    have h1 : b * (r + 1) = b * r + b := by ring
    have h2 : b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 _
    have h3 : b * (r + 1) ≤ b * m := Nat.mul_le_mul_left b hr
    omega
  have hrpmb : b * r + d0 < m * b := by
    have hswap : m * b = b * m := by ring
    rwa [hswap]
  rw [sc_step_card b d e M R m r d0 hb hd1 hd hM hR hm hr hd0]
  set B0 := Set.range (qDE b d e M R m r) with hB0def
  set s0 : ℕ := (b * r + d0) % m with hs0def
  set q0 : ℕ := (b * r + d0) / m with hq0def
  have hs0lt : s0 < m := Nat.mod_lt _ hm
  have hdecomp : b * r + d0 = m * q0 + s0 := (Nat.div_add_mod (b * r + d0) m).symm
  have hq0lt : q0 < b := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have hswap : b * m = m * b := by ring
    rw [hswap]
    exact hrpmb
  have hq0e : q0 = e := hq0
  have hq0ned : q0 ≠ d := by
    intro hbad
    exact hde (hbad.symm.trans hq0e)
  have ht_iff : ∀ N : ℕ,
      (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ↔
        ∃ y, N = (b * r + d0) + (m * b) * y ∧ occDE b d e y % M = R := by
    intro N
    exact tmem_iff b d e M R m r d0 N hb2 hm hrpmb
  have hocc_add : ∀ y : ℕ, 0 < y → occDE b d e (b * y + q0) =
      occDE b d e y + (if q0 = e ∧ y % b = d then 1 else 0) := by
    intro y hy
    have h := occDE_block b d e y q0 1 (by omega) hd1 hy (by rw [pow_one]; exact hq0lt) (by norm_num)
    simp only [pow_one] at h
    have ht0 : (q0 / b ^ (1 - 1)) % b = q0 := by
      rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
      exact Nat.mod_eq_of_lt hq0lt
    rw [ht0, occDE_of_lt b d e q0 (by omega) hq0lt, Nat.zero_add] at h
    have hform : b * y + q0 = y * b + q0 := by ring
    rw [hform, h]
  have hkmp_of_y : ∀ y : ℕ, (b * y + q0) % b = q0 := by
    intro y
    rw [Nat.add_comm (b * y) q0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq0lt]
  have hxs_of_y : ∀ y : ℕ, 0 < y →
      xsOfDE b d e M (b * y + q0) =
        (1, if q0 = d then 1 else 0, occDE b d e (b * y + q0) % M) := by
    intro y hy
    unfold xsOfDE
    have hne : ¬ (b * y + q0 = 0) := by
      have hpos : 0 < b * y := Nat.mul_pos (by omega) hy
      have hpos2 : 0 < b * y + q0 := Nat.add_pos_left hpos q0
      omega
    rw [if_neg hne, hkmp_of_y]
  have hmem_div : ∀ y : ℕ,
      ((b * r + d0) + (m * b) * y) % m = s0 ∧
      ((b * r + d0) + (m * b) * y) / m = b * y + q0 := by
    intro y
    obtain ⟨hdiv, hmod⟩ := mem_div (b := b) (m := m) (r := r) (d0 := d0) (y := y)
      (q0 := q0) (s0 := s0) hb2 hm hs0lt hdecomp
    exact ⟨hmod, hdiv⟩
  have ht_y : ∀ y' : ℕ, (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0)
      ((b * r + d0) + (m * b) * y')) → occDE b d e y' % M = R := by
    intro y' htmem
    obtain ⟨y, hNy, hyR⟩ := (ht_iff _).1 htmem
    have h1 : ((b * r + d0) + (m * b) * y') / m = ((b * r + d0) + (m * b) * y) / m := by rw [hNy]
    obtain ⟨-, hdiv1⟩ := hmem_div y'
    obtain ⟨-, hdiv2⟩ := hmem_div y
    rw [hdiv1, hdiv2] at h1
    have hyy : y' = y := by
      have h2 : b * y' = b * y := Nat.add_right_cancel h1
      exact Nat.eq_of_mul_eq_mul_left (by omega) h2
    rwa [hyy]
  -- Witness: `occ≡T`, `y≥1`, last digit `ℓ1≠d` (when `ℓ1=e` use `y1` with `occ≡T-1` and last digit `d`)
  have hex_y_l : ∀ (T ℓ1 : ℕ), T < M → ℓ1 ≠ d → ℓ1 < b →
      ∃ y, 0 < y ∧ y % b = ℓ1 ∧ occDE b d e y % M = T := by
    intro T ℓ1 hT hℓ1d hℓ1ltb
    by_cases hℓ1e : ℓ1 = e
    · obtain ⟨y1, hy1pos, hy1mod, hy1occ⟩ : ∃ y, 0 < y ∧ y % b = d ∧
          occDE b d e y % M = (T + M - 1) % M := by
        obtain ⟨w2, hw21, hw22, hw2occ0⟩ := window_occDE b d e M 1 ((T + M - 1) % M) hb hd1 hd he hde hM0 (Nat.mod_lt _ hM0)
        have hw2pos : 0 < w2 := by omega
        by_cases hw2mod : w2 % b = d
        · exact ⟨w2, hw2pos, hw2mod, hw2occ0⟩
        · refine ⟨b * w2 + d, by
            have hpos : 0 < b * w2 := Nat.mul_pos (by omega) hw2pos
            omega, ?_, ?_⟩
          · have ee : (b * w2 + d) % b = (d + b * w2) % b := by rw [Nat.add_comm]
            rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
          · have h := occDE_block b d e w2 d 1 (by omega) hd1 hw2pos (by rw [pow_one]; exact hd) (by norm_num)
            simp only [pow_one] at h
            have ht0 : (d / b ^ (1 - 1)) % b = d := by
              rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
              exact Nat.mod_eq_of_lt hd
            rw [ht0, occDE_of_lt b d e d (by omega) hd, Nat.zero_add] at h
            have hform : b * w2 + d = w2 * b + d := by ring
            have hne : ¬ (d = e ∧ w2 % b = d) := by
              rintro ⟨h1, -⟩; exact hde h1
            rw [hform, h, if_neg hne, Nat.add_zero]
            exact hw2occ0
      refine ⟨b * y1 + ℓ1, by
        have hpos : 0 < b * y1 := Nat.mul_pos (by omega) hy1pos
        omega, ?_, ?_⟩
      · have ee : (b * y1 + ℓ1) % b = (ℓ1 + b * y1) % b := by rw [Nat.add_comm]
        rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ1ltb]
      · have h := occDE_block b d e y1 ℓ1 1 (by omega) hd1 hy1pos (by rw [pow_one]; exact hℓ1ltb) (by norm_num)
        simp only [pow_one] at h
        have ht0 : (ℓ1 / b ^ (1 - 1)) % b = ℓ1 := by
          rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
          exact Nat.mod_eq_of_lt hℓ1ltb
        rw [ht0, occDE_of_lt b d e ℓ1 (by omega) hℓ1ltb, Nat.zero_add] at h
        have hform : b * y1 + ℓ1 = y1 * b + ℓ1 := by ring
        have hpos : ℓ1 = e ∧ y1 % b = d := ⟨hℓ1e, hy1mod⟩
        rw [hform, h, if_pos hpos, Nat.add_mod, hy1occ, Nat.mod_eq_of_lt (by omega : (1:ℕ) < M)]
        by_cases hT0 : T = 0
        · subst hT0
          rw [show ((0 + M - 1) % M + 1) % M = ((M - 1) + 1) % M by
            congr 2
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]]
          have hm1 : M - 1 + 1 = M := by omega
          rw [hm1, Nat.mod_self]
        · have h2m : (T + M - 1) % M = T - 1 := by
            rw [show T + M - 1 = (T - 1) + M by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h2m]
          have h3 : T - 1 + 1 = T := by omega
          rw [h3]
          exact Nat.mod_eq_of_lt hT
    · obtain ⟨w, hw1, hw2, hwocc⟩ := window_occDE b d e M 1 T hb hd1 hd he hde hM0 hT
      have hwpos : 0 < w := by omega
      by_cases hwmod : w % b = ℓ1
      · exact ⟨w, hwpos, hwmod, hwocc⟩
      · refine ⟨b * w + ℓ1, by
          have hpos : 0 < b * w := Nat.mul_pos (by omega) hwpos
          omega, ?_, ?_⟩
        · have ee : (b * w + ℓ1) % b = (ℓ1 + b * w) % b := by rw [Nat.add_comm]
          rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ1ltb]
        · have h := occDE_block b d e w ℓ1 1 (by omega) hd1 hwpos (by rw [pow_one]; exact hℓ1ltb) (by norm_num)
          simp only [pow_one] at h
          have ht0 : (ℓ1 / b ^ (1 - 1)) % b = ℓ1 := by
            rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
            exact Nat.mod_eq_of_lt hℓ1ltb
          rw [ht0, occDE_of_lt b d e ℓ1 (by omega) hℓ1ltb, Nat.zero_add] at h
          have hform : b * w + ℓ1 = w * b + ℓ1 := by ring
          have hne : ¬ (ℓ1 = e ∧ w % b = d) := by
            rintro ⟨h1, -⟩; exact hℓ1e h1
          rw [hform, h, if_neg hne, Nat.add_zero]
          exact hwocc
  -- Witness: `occ≡R`, last digit `d`
  have hex_y_d : ∃ y, 0 < y ∧ y % b = d ∧ occDE b d e y % M = R := by
    obtain ⟨w, hw1, hw2, hwocc⟩ := window_occDE b d e M 1 R hb hd1 hd he hde hM0 hR
    have hwpos : 0 < w := by omega
    by_cases hwmod : w % b = d
    · exact ⟨w, hwpos, hwmod, hwocc⟩
    · refine ⟨b * w + d, by
        have hpos : 0 < b * w := Nat.mul_pos (by omega) hwpos
        omega, ?_, ?_⟩
      · have ee : (b * w + d) % b = (d + b * w) % b := by rw [Nat.add_comm]
        rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
      · have h := occDE_block b d e w d 1 (by omega) hd1 hwpos (by rw [pow_one]; exact hd) (by norm_num)
        simp only [pow_one] at h
        have ht0 : (d / b ^ (1 - 1)) % b = d := by
          rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
          exact Nat.mod_eq_of_lt hd
        rw [ht0, occDE_of_lt b d e d (by omega) hd, Nat.zero_add] at h
        have hform : b * w + d = w * b + d := by ring
        have hne : ¬ (d = e ∧ w % b = d) := by
          rintro ⟨h1, -⟩; exact hde h1
        rw [hform, h, if_neg hne, Nat.add_zero]
        exact hwocc
  have hpartner_t0 : ∀ (w ℓ1 : ℕ) (hℓ1 : ℓ1 < b) (hℓ1q : ℓ1 ≠ q0),
      ¬ (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) (s0 + m * (b * w + ℓ1))) := by
    intro w ℓ1 hℓ1 hℓ1q htmem
    obtain ⟨y, hNy, hyR⟩ := (tmem_iff b d e M R m r d0 (s0 + m * (b * w + ℓ1)) hb2 hm hrpmb).1 htmem
    obtain ⟨hdiv, hmod⟩ := mem_div (b := b) (m := m) (r := r) (d0 := d0) (y := y)
      (q0 := q0) (s0 := s0) hb2 hm hs0lt hdecomp
    have h1 : (s0 + m * (b * w + ℓ1)) / m = b * w + ℓ1 := by
      rw [Nat.add_mul_div_left s0 _ hm, Nat.div_eq_of_lt hs0lt, zero_add]
    have hdiv' : (s0 + m * (b * w + ℓ1)) / m = b * y + q0 := by rw [hNy]; exact hdiv
    have h3 : b * w + ℓ1 = b * y + q0 := by rw [← h1, ← hdiv']
    have e1 : (b * w + ℓ1) % b = ℓ1 := by
      have e : (b * w + ℓ1) % b = (ℓ1 + b * w) % b := by rw [Nat.add_comm]
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ1]
    have e2 : (b * y + q0) % b = q0 := hkmp_of_y y
    have h4 : ℓ1 = q0 := by rw [← e1, h3, e2]
    exact hℓ1q h4
  have hmem_coord : ∀ (Q : B0), Q ∈ {Q | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} →
      ∃ N y, qDE b d e M R m r N = Q.1 ∧ N = (b * r + d0) + (m * b) * y ∧
        occDE b d e y % M = R ∧ N % m = s0 ∧ N / m = b * y + q0 := by
    intro Q hQ
    obtain ⟨N, N', hN, -, htN, -⟩ := hQ
    obtain ⟨y, hNy, hyR⟩ := (ht_iff N).1 htN
    obtain ⟨hmod, hdiv⟩ := hmem_div y
    exact ⟨N, y, hN, hNy, hyR, by rw [hNy]; exact hmod, by rw [hNy]; exact hdiv⟩
  have hcoord_eq : ∀ (N₁ N₂ : ℕ), N₁ % m = N₂ % m →
      xsOfDE b d e M (N₁ / m) = xsOfDE b d e M (N₂ / m) →
      qDE b d e M R m r N₁ = qDE b d e M R m r N₂ := by
    intro N₁ N₂ hm1 hxs
    apply qDE_det b d e M R m r N₁ N₂ hb2 hd1 hm hr
    unfold coordDE
    rw [hm1, hxs]
  -- Witnesses for the two member classes
  obtain ⟨yA, hyApos, hyAmod, hyAocc⟩ := hex_y_l R 0 hR (by omega) (by omega)
  obtain ⟨yB, hyBpos, hyBmod, hyBocc⟩ := hex_y_d
  set NA := (b * r + d0) + (m * b) * yA with hNAdef
  set NB := (b * r + d0) + (m * b) * yB with hNBdef
  have hxsA : xsOfDE b d e M (NA / m) = (1, 0, R) := by
    obtain ⟨hmod, hdiv⟩ := hmem_div yA
    rw [hdiv, hxs_of_y yA hyApos, if_neg hq0ned, hocc_add yA hyApos]
    have hneg : ¬ (q0 = e ∧ yA % b = d) := by
      rintro ⟨-, h2⟩
      rw [hyAmod] at h2
      omega
    rw [if_neg hneg, Nat.add_zero, hyAocc]
  have hxsB : xsOfDE b d e M (NB / m) = (1, 0, (R + 1) % M) := by
    obtain ⟨hmod, hdiv⟩ := hmem_div yB
    rw [hdiv, hxs_of_y yB hyBpos, if_neg hq0ned, hocc_add yB hyBpos]
    have hpos : q0 = e ∧ yB % b = d := ⟨hq0e, hyBmod⟩
    rw [if_pos hpos, Nat.add_mod, hyBocc, Nat.mod_eq_of_lt (by omega : (1:ℕ) < M)]
  have htA : (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) NA) :=
    (ht_iff NA).2 ⟨yA, rfl, hyAocc⟩
  have htB : (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) NB) :=
    (ht_iff NB).2 ⟨yB, rfl, hyBocc⟩
  -- `t=0` partners (`ℓ1∉{d,e}`; the count is obtained through a window)
  obtain ⟨ℓ1, hℓ1lt, hℓ1ne_d, hℓ1ne⟩ := exists_split_digit b d q0 hb hd hq0lt hq0ned
  have hℓ1ne_e : ℓ1 ≠ e := fun hbad => hℓ1ne (by rw [hbad, hq0e])
  have hpartner : ∀ (T : ℕ), T < M →
      ∃ v, 0 < v ∧ v % b = ℓ1 ∧ occDE b d e v % M = T ∧
        xsOfDE b d e M v = (1, 0, T) := by
    intro T hT
    obtain ⟨w2, hw21, hw22, hw2occ⟩ := window_occDE b d e M 1 T hb hd1 hd he hde hM0 hT
    have hw2pos : 0 < w2 := by omega
    refine ⟨b * w2 + ℓ1, by
      have hpos : 0 < b * w2 := Nat.mul_pos (by omega) hw2pos
      omega, ?_, ?_, ?_⟩
    · have ee : (b * w2 + ℓ1) % b = (ℓ1 + b * w2) % b := by rw [Nat.add_comm]
      rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ1lt]
    · have h := occDE_block b d e w2 ℓ1 1 (by omega) hd1 hw2pos (by rw [pow_one]; exact hℓ1lt) (by norm_num)
      simp only [pow_one] at h
      have ht0 : (ℓ1 / b ^ (1 - 1)) % b = ℓ1 := by
        rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
        exact Nat.mod_eq_of_lt hℓ1lt
      rw [ht0, occDE_of_lt b d e ℓ1 (by omega) hℓ1lt, Nat.zero_add] at h
      have hform : b * w2 + ℓ1 = w2 * b + ℓ1 := by ring
      have hne : ¬ (ℓ1 = e ∧ w2 % b = d) := by
        rintro ⟨h1, -⟩; exact hℓ1ne_e h1
      rw [hform, h, if_neg hne, Nat.add_zero]
      exact hw2occ
    · unfold xsOfDE
      have hne : ¬ (b * w2 + ℓ1 = 0) := by
        have hpos : 0 < b * w2 := Nat.mul_pos (by omega) hw2pos
        omega
      rw [if_neg hne]
      have ee : (b * w2 + ℓ1) % b = ℓ1 := by
        have e2 : (b * w2 + ℓ1) % b = (ℓ1 + b * w2) % b := by rw [Nat.add_comm]
        rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ1lt]
      rw [ee, if_neg hℓ1ne_d]
      congr 1
      have h := occDE_block b d e w2 ℓ1 1 (by omega) hd1 hw2pos (by rw [pow_one]; exact hℓ1lt) (by norm_num)
      simp only [pow_one] at h
      have ht0 : (ℓ1 / b ^ (1 - 1)) % b = ℓ1 := by
        rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
        exact Nat.mod_eq_of_lt hℓ1lt
      rw [ht0, occDE_of_lt b d e ℓ1 (by omega) hℓ1lt, Nat.zero_add] at h
      have hform : b * w2 + ℓ1 = w2 * b + ℓ1 := by ring
      have hne2 : ¬ (ℓ1 = e ∧ w2 % b = d) := by
        rintro ⟨h1, -⟩; exact hℓ1ne_e h1
      rw [hform, h, if_neg hne2, Nat.add_zero]
      congr 1
  obtain ⟨vA, hvApos, hvAmod, hvAocc, hxvA⟩ := hpartner R hR
  obtain ⟨vB, hvBpos, hvBmod, hvBocc, hxvB⟩ := hpartner ((R + 1) % M) (Nat.mod_lt _ hM0)
  set NPA := s0 + m * vA with hNPAdef
  set NPB := s0 + m * vB with hNPBdef
  have hPAmod : NPA % m = s0 := by
    rw [hNPAdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
  have hPBmod : NPB % m = s0 := by
    rw [hNPBdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
  have hPAdiv : NPA / m = vA := by
    rw [hNPAdef, Nat.add_mul_div_left s0 _ hm, Nat.div_eq_of_lt hs0lt, zero_add]
  have hPBdiv : NPB / m = vB := by
    rw [hNPBdef, Nat.add_mul_div_left s0 _ hm, Nat.div_eq_of_lt hs0lt, zero_add]
  obtain ⟨hAmod, hAdiv⟩ := hmem_div yA
  obtain ⟨hBmod, hBdiv⟩ := hmem_div yB
  have hsameA : qDE b d e M R m r NA = qDE b d e M R m r NPA :=
    hcoord_eq NA NPA (hAmod.trans hPAmod.symm) (hxsA.trans (by rw [hPAdiv]; exact hxvA.symm))
  have hsameB : qDE b d e M R m r NB = qDE b d e M R m r NPB :=
    hcoord_eq NB NPB (hBmod.trans hPBmod.symm) (hxsB.trans (by rw [hPBdiv]; exact hxvB.symm))
  have htPA : ¬ (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) NPA) := by
    -- Is `vA` of the form `b*wA+ℓ1`? `hpartner` gives only `%b=ℓ1` and the count; to get `t=0` from last digit `ℓ1≠q0` via `partner_t0` we need the `b*w+ℓ1` form. By construction `vA` has this form, but abstraction loses it. Use instead: `NPA/m=vA`, `vA%b=ℓ1≠q0`, `occ(vA)≡R`; if `t`-member then `/m=b*y+q0` and `%b` gives `ℓ1=q0`, a contradiction (direct proof)
    intro htmem
    obtain ⟨y, hNy, hyR⟩ := (tmem_iff b d e M R m r d0 NPA hb2 hm hrpmb).1 htmem
    obtain ⟨hdiv, hmod⟩ := mem_div (b := b) (m := m) (r := r) (d0 := d0) (y := y)
      (q0 := q0) (s0 := s0) hb2 hm hs0lt hdecomp
    have hdiv' : NPA / m = b * y + q0 := by rw [hNy]; exact hdiv
    rw [hPAdiv] at hdiv'
    have e2 : (b * y + q0) % b = q0 := hkmp_of_y y
    have h5 : ℓ1 = q0 := by
      have := congrArg (fun v => v % b) hdiv'
      rw [hvAmod, e2] at this
      exact this
    exact hℓ1ne h5
  have htPB : ¬ (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) NPB) := by
    intro htmem
    obtain ⟨y, hNy, hyR⟩ := (tmem_iff b d e M R m r d0 NPB hb2 hm hrpmb).1 htmem
    obtain ⟨hdiv, hmod⟩ := mem_div (b := b) (m := m) (r := r) (d0 := d0) (y := y)
      (q0 := q0) (s0 := s0) hb2 hm hs0lt hdecomp
    have hdiv' : NPB / m = b * y + q0 := by rw [hNy]; exact hdiv
    rw [hPBdiv] at hdiv'
    have e2 : (b * y + q0) % b = q0 := hkmp_of_y y
    have h5 : ℓ1 = q0 := by
      have hh := congrArg (fun v => v % b) hdiv'
      rw [hvBmod, e2] at hh
      exact hh
    exact hℓ1ne h5
  set QA : B0 := ⟨qDE b d e M R m r NA, ⟨NA, rfl⟩⟩ with hQAdef
  set QB : B0 := ⟨qDE b d e M R m r NB, ⟨NB, rfl⟩⟩ with hQBdef
  have hQA : QA ∈ {Q | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} :=
    ⟨NA, NPA, rfl, hsameA.symm, htA, htPA⟩
  have hQB : QB ∈ {Q | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} :=
    ⟨NB, NPB, rfl, hsameB.symm, htB, htPB⟩
  have hne : QA ≠ QB := by
    intro hEqAB
    have hval : qDE b d e M R m r NA = qDE b d e M R m r NB := congrArg Subtype.val hEqAB
    obtain ⟨s, u, hu, hmodu, hocc, hsge⟩ :=
      hitting_coreDE b d e m r s0 (M - 1) hb hd1 hd he hde hm hs0lt hr M hM (by omega)
    set w := wordOfLen hb2 s u with hwdef
    have hwlen : w.length = s := wordOfLen_length hb2 hu
    have hwval : val b w = u := val_wordOfLen hb2 s u
    have hmemA : w ∈ qDE b d e M R m r NA ↔ w ∈ qDE b d e M R m r NB :=
      eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => w ∈ S) hval)
    have eA := accept_of_coord b d e M R m r NA hb2 hd1 hm w
    have eB := accept_of_coord b d e M R m r NB hb2 hd1 hm w
    rw [hwlen, hwval, hAmod, hxsA] at eA
    rw [hwlen, hwval, hBmod, hxsB] at eB
    simp only [] at eA eB
    rw [hmodu] at eA eB
    have hℓ0A : (if s ≠ 0 ∧ ((s0 * b ^ s + u) / m / b ^ (s - 1)) % b = e ∧ (1, 0, R).2.1 = 1 then 1 else 0) = 0 :=
      if_neg (fun hh => by simp at hh)
    have hℓ0B : (if s ≠ 0 ∧ ((s0 * b ^ s + u) / m / b ^ (s - 1)) % b = e ∧ (1, 0, (R + 1) % M).2.1 = 1 then 1 else 0) = 0 :=
      if_neg (fun hh => by simp at hh)
    simp only [hℓ0A, hℓ0B] at eA eB
    have hoccM : occDE b d e ((s0 * b ^ s + u) / m) % M = M - 1 := hocc
    have hAacc : (R + occDE b d e ((s0 * b ^ s + u) / m) + 0) % M ≠ R := by
      have h1 : (R + occDE b d e ((s0 * b ^ s + u) / m)) % M = (R + (M - 1)) % M := by
        rw [Nat.add_mod, hoccM, Nat.mod_eq_of_lt hR]
      rw [show R + occDE b d e ((s0 * b ^ s + u) / m) + 0 = R + occDE b d e ((s0 * b ^ s + u) / m) by ring, h1]
      by_cases hR0 : R = 0
      · subst hR0
        show (0 + (M - 1)) % M ≠ 0
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
        omega
      · have h2 : R + (M - 1) = (R - 1) + M := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : R - 1 < M)]
        omega
    have hBacc : ((R + 1) % M + occDE b d e ((s0 * b ^ s + u) / m) + 0) % M = R := by
      have h1 : ((R + 1) % M + occDE b d e ((s0 * b ^ s + u) / m)) % M = ((R + 1) % M + (M - 1)) % M := by
        rw [Nat.add_mod, hoccM, Nat.mod_mod]
      rw [show (R + 1) % M + occDE b d e ((s0 * b ^ s + u) / m) + 0 =
          (R + 1) % M + occDE b d e ((s0 * b ^ s + u) / m) by ring, h1]
      by_cases hR0 : R = 0
      · subst hR0
        show ((0 + 1) % M + (M - 1)) % M = 0
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : (1:ℕ) < M)]
        have heq : 1 + (M - 1) = M := by omega
        rw [heq, Nat.mod_self]
      · by_cases hR1 : R + 1 < M
        · rw [Nat.mod_eq_of_lt hR1]
          have heq : R + 1 + (M - 1) = R + M := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hR]
        · have h6 : R + 1 = M := by omega
          rw [h6, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
          omega
    by_cases hw : w ∈ qDE b d e M R m r NA
    · have hPA := eA.mp hw
      have hPB := eB.mp (hmemA.mp hw)
      exact hAacc hPA.2
    · exact hw (hmemA.mpr (eB.mpr ⟨trivial, hBacc⟩))
  have hset : {Q : B0 | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} = ({QA, QB} : Set B0) := by
    ext Q
    constructor
    · intro hQ
      obtain ⟨N, y, hN, hNy, hyR, hNmod, hNdiv⟩ := hmem_coord Q hQ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hy0 : y = 0
      · left
        apply Subtype.ext
        show Q.1 = qDE b d e M R m r NA
        rw [← hN]
        have hR0 : R = 0 := by
          have hh : occDE b d e 0 % M = R := by
            rw [hy0] at hyR; exact hyR
          rw [occDE_zero b d e] at hh
          simp at hh
          omega
        by_cases he0 : e = 0
        · -- `U` and `(1,0,0)` are in the same layer and class (`accept_of_coord` gives `ℓ=0`, `μ=0` on both sides)
          ext w'
          have e1 := accept_of_coord b d e M R m r N hb2 hd1 hm w'
          have e2 := accept_of_coord b d e M R m r NA hb2 hd1 hm w'
          rw [hNmod] at e1
          rw [hAmod] at e2
          have hNdiv0 : N / m = 0 := by
            rw [hNdiv, hy0, Nat.mul_zero, Nat.zero_add, hq0e, he0]
          rw [hNdiv0, xsOfDE_zero] at e1
          rw [hxsA] at e2
          simp only [] at e1 e2
          subst hR0
          constructor
          · intro h1
            have h2 := e1.mp h1
            apply e2.mpr
            constructor
            · exact h2.1
            · have h2' := h2.2
              simpa using h2'
          · intro h1
            have h2 := e2.mp h1
            apply e1.mpr
            constructor
            · exact h2.1
            · have h2' := h2.2
              simpa using h2'
        · have hxN : xsOfDE b d e M (N / m) = (1, 0, R) := by
            rw [hNdiv, hy0, Nat.mul_zero, Nat.zero_add]
            unfold xsOfDE
            rw [if_neg (by omega : ¬ (q0 = 0))]
            rw [Nat.mod_eq_of_lt hq0lt, if_neg hq0ned, occDE_of_lt b d e q0 (by omega) hq0lt, hR0]
            simp [hq0e]
          exact hcoord_eq N NA (hNmod.trans hAmod.symm) (hxN.trans hxsA.symm)
      · have hypos : 0 < y := Nat.pos_of_ne_zero hy0
        by_cases hyc : y % b = d
        · right
          apply Subtype.ext
          show Q.1 = qDE b d e M R m r NB
          rw [← hN]
          have hxN : xsOfDE b d e M (N / m) = (1, 0, (R + 1) % M) := by
            rw [hNdiv, hxs_of_y y hypos, if_neg hq0ned, hocc_add y hypos]
            have hpos : q0 = e ∧ y % b = d := ⟨hq0e, hyc⟩
            rw [if_pos hpos, Nat.add_mod, hyR, Nat.mod_eq_of_lt (by omega : (1:ℕ) < M)]
          exact hcoord_eq N NB (hNmod.trans hBmod.symm) (hxN.trans hxsB.symm)
        · left
          apply Subtype.ext
          show Q.1 = qDE b d e M R m r NA
          rw [← hN]
          have hxN : xsOfDE b d e M (N / m) = (1, 0, R) := by
            rw [hNdiv, hxs_of_y y hypos, if_neg hq0ned, hocc_add y hypos]
            have hne : ¬ (q0 = e ∧ y % b = d) := fun hh => hyc hh.2
            rw [if_neg hne, Nat.add_zero, hyR]
          exact hcoord_eq N NA (hNmod.trans hAmod.symm) (hxN.trans hxsA.symm)
    · rintro (rfl | rfl)
      · exact hQA
      · exact hQB
  rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hne]

open EJC28P12

set_option maxHeartbeats 1600000 in
lemma sc_step_q0_ne (b d e M R m r d0 : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e)
    (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (hq0ne : (b * r + d0) / m ∉ ({d, e} : Finset ℕ)) :
    sc (LDE b d e M R (b * m) (b * r + d0)) = sc (LDE b d e M R m r) + 1 := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hM0 : 0 < M := by omega
  have hrp : b * r + d0 < b * m := by
    have h1 : b * (r + 1) = b * r + b := by ring
    have h2 : b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 _
    have h3 : b * (r + 1) ≤ b * m := Nat.mul_le_mul_left b hr
    omega
  have hrpmb : b * r + d0 < m * b := by
    have hswap : m * b = b * m := by ring
    rwa [hswap]
  rw [sc_step_card b d e M R m r d0 hb hd1 hd hM hR hm hr hd0]
  set B0 := Set.range (qDE b d e M R m r) with hB0def
  set s0 : ℕ := (b * r + d0) % m with hs0def
  set q0 : ℕ := (b * r + d0) / m with hq0def
  have hs0lt : s0 < m := Nat.mod_lt _ hm
  have hdecomp : b * r + d0 = m * q0 + s0 := (Nat.div_add_mod (b * r + d0) m).symm
  have hq0lt : q0 < b := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have hswap : b * m = m * b := by ring
    rw [hswap]
    exact hrpmb
  have hq0ned : q0 ≠ d := by
    intro hbad
    apply hq0ne
    rw [hbad]
    simp
  have hq0nee : q0 ≠ e := by
    intro hbad
    apply hq0ne
    rw [hbad]
    simp
  have ht_iff : ∀ N : ℕ,
      (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ↔
        ∃ y, N = (b * r + d0) + (m * b) * y ∧ occDE b d e y % M = R := by
    intro N
    exact tmem_iff b d e M R m r d0 N hb2 hm hrpmb
  have hocc_add : ∀ y : ℕ, 0 < y → occDE b d e (b * y + q0) =
      occDE b d e y + (if q0 = e ∧ y % b = d then 1 else 0) := by
    intro y hy
    have h := occDE_block b d e y q0 1 (by omega) hd1 hy (by rw [pow_one]; exact hq0lt) (by norm_num)
    simp only [pow_one] at h
    have ht0 : (q0 / b ^ (1 - 1)) % b = q0 := by
      rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
      exact Nat.mod_eq_of_lt hq0lt
    rw [ht0, occDE_of_lt b d e q0 (by omega) hq0lt, Nat.zero_add] at h
    have hform : b * y + q0 = y * b + q0 := by ring
    rw [hform, h]
  have hkmp_of_y : ∀ y : ℕ, (b * y + q0) % b = q0 := by
    intro y
    rw [Nat.add_comm (b * y) q0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq0lt]
  have hxs_of_y : ∀ y : ℕ, 0 < y →
      xsOfDE b d e M (b * y + q0) =
        (1, if q0 = d then 1 else 0, occDE b d e (b * y + q0) % M) := by
    intro y hy
    unfold xsOfDE
    have hne : ¬ (b * y + q0 = 0) := by
      have hpos : 0 < b * y := Nat.mul_pos (by omega) hy
      have hpos2 : 0 < b * y + q0 := Nat.add_pos_left hpos q0
      omega
    rw [if_neg hne, hkmp_of_y]
  have hmem_div : ∀ y : ℕ,
      ((b * r + d0) + (m * b) * y) % m = s0 ∧
      ((b * r + d0) + (m * b) * y) / m = b * y + q0 := by
    intro y
    obtain ⟨hdiv, hmod⟩ := mem_div (b := b) (m := m) (r := r) (d0 := d0) (y := y)
      (q0 := q0) (s0 := s0) hb2 hm hs0lt hdecomp
    exact ⟨hmod, hdiv⟩
  have ht_y : ∀ y' : ℕ, (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0)
      ((b * r + d0) + (m * b) * y')) → occDE b d e y' % M = R := by
    intro y' htmem
    obtain ⟨y, hNy, hyR⟩ := (ht_iff _).1 htmem
    have h1 : ((b * r + d0) + (m * b) * y') / m = ((b * r + d0) + (m * b) * y) / m := by rw [hNy]
    obtain ⟨-, hdiv1⟩ := hmem_div y'
    obtain ⟨-, hdiv2⟩ := hmem_div y
    rw [hdiv1, hdiv2] at h1
    have hyy : y' = y := by
      have h2 : b * y' = b * y := Nat.add_right_cancel h1
      exact Nat.eq_of_mul_eq_mul_left (by omega) h2
    rwa [hyy]
  -- Witness: `occ≡T`, `y≥1`, last digit `ℓ1≠d` and `ℓ1≠e`
  have hex_y_lt : ∀ (T ℓ1 : ℕ), T < M → ℓ1 ≠ d → ℓ1 ≠ e → ℓ1 < b →
      ∃ y, 0 < y ∧ y % b = ℓ1 ∧ occDE b d e y % M = T := by
    intro T ℓ1 hT hℓ1d hℓ1e hℓ1ltb
    obtain ⟨w, hw1, hw2, hwocc⟩ := window_occDE b d e M 1 T hb hd1 hd he hde hM0 hT
    have hwpos : 0 < w := by omega
    refine ⟨b * w + ℓ1, by
      have hpos : 0 < b * w := Nat.mul_pos (by omega) hwpos
      omega, ?_, ?_⟩
    · have e : (b * w + ℓ1) % b = (ℓ1 + b * w) % b := by rw [Nat.add_comm]
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ1ltb]
    · have h := occDE_block b d e w ℓ1 1 (by omega) hd1 hwpos (by rw [pow_one]; exact hℓ1ltb) (by norm_num)
      simp only [pow_one] at h
      have ht0 : (ℓ1 / b ^ (1 - 1)) % b = ℓ1 := by
        rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
        exact Nat.mod_eq_of_lt hℓ1ltb
      rw [ht0, occDE_of_lt b d e ℓ1 (by omega) hℓ1ltb, Nat.zero_add] at h
      have hform : b * w + ℓ1 = w * b + ℓ1 := by ring
      have hne : ¬ (ℓ1 = e ∧ w % b = d) := by
        rintro ⟨h1, -⟩; exact hℓ1e h1
      rw [hform, h, if_neg hne, Nat.add_zero]
      exact hwocc
  have hpartner_t0 : ∀ (w ℓ1 : ℕ) (hℓ1 : ℓ1 < b) (hℓ1q : ℓ1 ≠ q0),
      ¬ (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) (s0 + m * (b * w + ℓ1))) := by
    intro w ℓ1 hℓ1 hℓ1q htmem
    obtain ⟨y, hNy, hyR⟩ := (tmem_iff b d e M R m r d0 (s0 + m * (b * w + ℓ1)) hb2 hm hrpmb).1 htmem
    obtain ⟨hdiv, hmod⟩ := mem_div (b := b) (m := m) (r := r) (d0 := d0) (y := y)
      (q0 := q0) (s0 := s0) hb2 hm hs0lt hdecomp
    have h1 : (s0 + m * (b * w + ℓ1)) / m = b * w + ℓ1 := by
      rw [Nat.add_mul_div_left s0 _ hm, Nat.div_eq_of_lt hs0lt, zero_add]
    have hdiv' : (s0 + m * (b * w + ℓ1)) / m = b * y + q0 := by rw [hNy]; exact hdiv
    have h3 : b * w + ℓ1 = b * y + q0 := by rw [← h1, ← hdiv']
    have e1 : (b * w + ℓ1) % b = ℓ1 := by
      have e : (b * w + ℓ1) % b = (ℓ1 + b * w) % b := by rw [Nat.add_comm]
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ1]
    have e2 : (b * y + q0) % b = q0 := hkmp_of_y y
    have h4 : ℓ1 = q0 := by rw [← e1, h3, e2]
    exact hℓ1q h4
  have hmem_coord : ∀ (Q : B0), Q ∈ {Q | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} →
      ∃ N y, qDE b d e M R m r N = Q.1 ∧ N = (b * r + d0) + (m * b) * y ∧
        occDE b d e y % M = R ∧ N % m = s0 ∧ N / m = b * y + q0 := by
    intro Q hQ
    obtain ⟨N, N', hN, -, htN, -⟩ := hQ
    obtain ⟨y, hNy, hyR⟩ := (ht_iff N).1 htN
    obtain ⟨hmod, hdiv⟩ := hmem_div y
    exact ⟨N, y, hN, hNy, hyR, by rw [hNy]; exact hmod, by rw [hNy]; exact hdiv⟩
  have hcoord_eq : ∀ (N₁ N₂ : ℕ), N₁ % m = N₂ % m →
      xsOfDE b d e M (N₁ / m) = xsOfDE b d e M (N₂ / m) →
      qDE b d e M R m r N₁ = qDE b d e M R m r N₂ := by
    intro N₁ N₂ hm1 hxs
    apply qDE_det b d e M R m r N₁ N₂ hb2 hd1 hm hr
    unfold coordDE
    rw [hm1, hxs]
  -- Case `q0∉{d,e}`: `splitCls = {QM}`, `δ=1` (the `b=3` subcase with `ℓ1=e` is handled separately)
  have hδ : Nat.card {Q : B0 | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} = 1 := by
    obtain ⟨ℓ1, hℓ1lt, hℓ1ne_d, hℓ1ne⟩ := exists_split_digit b d q0 hb hd hq0lt hq0ned
    -- Partner witness `y0`: `occ≡R`, last digit `ℓ1`; when `ℓ1=e` choose instead `occ(w)+ℓ(w)≡R`
    obtain ⟨y0, hy0pos, hy0mod, hy0occ⟩ : ∃ y, 0 < y ∧ y % b = ℓ1 ∧ occDE b d e y % M = R := by
      by_cases hℓ1e : ℓ1 = e
      · -- Forced `b=3` case: `{d,e,q0}` are pairwise distinct and `ℓ1=e`. Take `w` with `occ(w)≡R` and `w%b≠d`.
        obtain ⟨w, hw1, hw2, hwocc⟩ := window_occDE b d e M 1 R hb hd1 hd he hde hM0 hR
        have hwpos : 0 < w := by omega
        by_cases hwmod : w % b = d
        · -- Take `y1` with `occ(y1)≡R-1` and `y1%b=d` (last-digit correction: `v=b·w2+d`, boundary `[d=e]=0`), then take `v=b·y1+e`
          obtain ⟨w2, hw21, hw22, hw2occ0⟩ := window_occDE b d e M 1 ((R + M - 1) % M) hb hd1 hd he hde hM0 (Nat.mod_lt _ hM0)
          have hw2pos : 0 < w2 := by omega
          obtain ⟨y1, hy1pos, hy1mod, hy1occ⟩ : ∃ y, 0 < y ∧ y % b = d ∧ occDE b d e y % M = (R + M - 1) % M := by
            by_cases hw2mod : w2 % b = d
            · exact ⟨w2, hw2pos, hw2mod, hw2occ0⟩
            · refine ⟨b * w2 + d, by
                have hpos : 0 < b * w2 := Nat.mul_pos (by omega) hw2pos
                omega, ?_, ?_⟩
              · have ee : (b * w2 + d) % b = (d + b * w2) % b := by rw [Nat.add_comm]
                rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
              · have h := occDE_block b d e w2 d 1 (by omega) hd1 hw2pos (by rw [pow_one]; exact hd) (by norm_num)
                simp only [pow_one] at h
                have ht0 : (d / b ^ (1 - 1)) % b = d := by
                  rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
                  exact Nat.mod_eq_of_lt hd
                rw [ht0, occDE_of_lt b d e d (by omega) hd, Nat.zero_add] at h
                have hform : b * w2 + d = w2 * b + d := by ring
                have hne : ¬ (d = e ∧ w2 % b = d) := by
                  rintro ⟨h1, -⟩; exact hde h1
                rw [hform, h, if_neg hne, Nat.add_zero]
                exact hw2occ0
          have hy1occR : (occDE b d e y1 + 1) % M = R := by
            rw [Nat.add_mod, hy1occ, Nat.mod_eq_of_lt (by omega : (1:ℕ) < M)]
            by_cases hR0 : R = 0
            · subst hR0
              rw [show ((0 + M - 1) % M + 1) % M = ((M - 1) + 1) % M by
                congr 2
                rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]]
              have hm1 : M - 1 + 1 = M := by omega
              rw [hm1, Nat.mod_self]
            · have h2 : (R + M - 1) % M = R - 1 := by
                rw [show R + M - 1 = (R - 1) + M by omega, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt (by omega)
              rw [h2]
              have h3 : R - 1 + 1 = R := by omega
              rw [h3]
              exact Nat.mod_eq_of_lt hR
          refine ⟨b * y1 + e, by
            have hpos : 0 < b * y1 := Nat.mul_pos (by omega) hy1pos
            omega, ?_, ?_⟩
          · have ee : (b * y1 + e) % b = (e + b * y1) % b := by rw [Nat.add_comm]
            rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he, ← hℓ1e]
          · have h := occDE_block b d e y1 e 1 (by omega) hd1 hy1pos (by rw [pow_one]; exact he) (by norm_num)
            simp only [pow_one] at h
            have ht0 : (e / b ^ (1 - 1)) % b = e := by
              rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
              exact Nat.mod_eq_of_lt he
            rw [ht0, occDE_of_lt b d e e (by omega) he, Nat.zero_add] at h
            have hform : b * y1 + e = y1 * b + e := by ring
            have hpos : e = e ∧ y1 % b = d := ⟨rfl, hy1mod⟩
            rw [hform, h, if_pos hpos]
            exact hy1occR
        · exact ⟨b * w + ℓ1, by
            have hpos : 0 < b * w := Nat.mul_pos (by omega) hwpos
            omega, by
            have ee : (b * w + ℓ1) % b = (ℓ1 + b * w) % b := by rw [Nat.add_comm]
            rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ1lt], by
            have h := occDE_block b d e w ℓ1 1 (by omega) hd1 hwpos (by rw [pow_one]; exact hℓ1lt) (by norm_num)
            simp only [pow_one] at h
            have ht0 : (ℓ1 / b ^ (1 - 1)) % b = ℓ1 := by
              rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
              exact Nat.mod_eq_of_lt hℓ1lt
            rw [ht0, occDE_of_lt b d e ℓ1 (by omega) hℓ1lt, Nat.zero_add] at h
            have hform : b * w + ℓ1 = w * b + ℓ1 := by ring
            have hne : ¬ (ℓ1 = e ∧ w % b = d) := by
              intro hh; exact hwmod hh.2
            rw [hform, h, if_neg hne, Nat.add_zero]
            exact hwocc⟩
      · exact hex_y_lt R ℓ1 hR hℓ1ne_d hℓ1e hℓ1lt
    set NM := (b * r + d0) + (m * b) * y0 with hNMdef
    obtain ⟨hMmod, hMdiv⟩ := hmem_div y0
    have hxsM : xsOfDE b d e M (NM / m) = (1, 0, R) := by
      rw [hMdiv, hxs_of_y y0 hy0pos]
      rw [if_neg hq0ned, hocc_add y0 hy0pos]
      have hne : ¬ (q0 = e ∧ y0 % b = d) := by simp [hq0nee]
      rw [if_neg hne, Nat.add_zero, hy0occ]
    have htM : (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) NM) :=
      (ht_iff NM).2 ⟨y0, rfl, hy0occ⟩
    -- The partner `w`: the `ℓ1=e` subcase needs `occ(w)+[w%b=d]≡R`; uniformly take `w` with `occ(w)≡R` and (when `ℓ1=e`) `w%b≠d`, otherwise take `y1` with `occ≡R-1` and `w%b=d`
    obtain ⟨w, hwpos, hwocc, hwextra⟩ : ∃ w, 0 < w ∧ occDE b d e w % M = R ∧ (ℓ1 = e → w % b ≠ d) := by
      obtain ⟨w0, hw01, hw02, hw0occ⟩ := window_occDE b d e M 1 R hb hd1 hd he hde hM0 hR
      have hw0pos : 0 < w0 := by omega
      by_cases hℓ1e : ℓ1 = e
      · by_cases hw0mod : w0 % b = d
        · -- Take `c∉{d,e}`, `w:=b*w0+c`, `occ(w)=occ(w0)=R` (boundary term `[c=e]=0`), `w%b=c≠d`
          obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c, c < b ∧ c ≠ d ∧ c ≠ e := by
            by_cases h0 : (0:ℕ) ≠ d ∧ (0:ℕ) ≠ e
            · exact ⟨0, by omega, h0⟩
            · by_cases h1 : (1:ℕ) ≠ d ∧ (1:ℕ) ≠ e
              · exact ⟨1, by omega, h1⟩
              · exact ⟨2, by omega, by omega, by omega⟩
          refine ⟨b * w0 + c, by
            have hpos : 0 < b * w0 := Nat.mul_pos (by omega) hw0pos
            omega, ?_, fun _ => ?_⟩
          · have h := occDE_block b d e w0 c 1 (by omega) hd1 hw0pos (by rw [pow_one]; exact hc1) (by norm_num)
            simp only [pow_one] at h
            have ht0 : (c / b ^ (1 - 1)) % b = c := by
              rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
              exact Nat.mod_eq_of_lt hc1
            rw [ht0, occDE_of_lt b d e c (by omega) hc1, Nat.zero_add] at h
            have hform : b * w0 + c = w0 * b + c := by ring
            have hne : ¬ (c = e ∧ w0 % b = d) := by
              rintro ⟨h1, -⟩; exact hc3 h1
            rw [hform, h, if_neg hne, Nat.add_zero]
            exact hw0occ
          · have ee : (b * w0 + c) % b = (c + b * w0) % b := by rw [Nat.add_comm]
            rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
            exact hc2
        · exact ⟨w0, hw0pos, hw0occ, fun _ => hw0mod⟩
      · exact ⟨w0, hw0pos, hw0occ, fun hcontra => absurd hcontra hℓ1e⟩
    set NP := s0 + m * (b * w + ℓ1) with hNPdef
    have hPmod : NP % m = s0 := by
      rw [hNPdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
    have hPdiv : NP / m = b * w + ℓ1 := by
      rw [hNPdef, Nat.add_mul_div_left s0 _ hm, Nat.div_eq_of_lt hs0lt, zero_add]
    have hxsP : xsOfDE b d e M (NP / m) = (1, 0, R) := by
      rw [hPdiv]
      have hx : xsOfDE b d e M (b * w + ℓ1) =
          (1, if ℓ1 = d then 1 else 0, occDE b d e (b * w + ℓ1) % M) := by
        unfold xsOfDE
        have hne : ¬ (b * w + ℓ1 = 0) := by
          have hpos : 0 < b * w := Nat.mul_pos (by omega) hwpos
          omega
        rw [if_neg hne]
        have ee : (b * w + ℓ1) % b = ℓ1 := by
          have e2 : (b * w + ℓ1) % b = (ℓ1 + b * w) % b := by rw [Nat.add_comm]
          rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : ℓ1 < b)]
        rw [ee]
      rw [hx]
      have hne1 : ¬ (ℓ1 = d) := hℓ1ne_d
      rw [if_neg hne1]
      have h := occDE_block b d e w ℓ1 1 (by omega) hd1 hwpos
        (by rw [pow_one]; omega) (by norm_num)
      simp only [pow_one] at h
      have ht0 : (ℓ1 / b ^ (1 - 1)) % b = ℓ1 := by
        rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
        exact Nat.mod_eq_of_lt (by omega : ℓ1 < b)
      rw [ht0, occDE_of_lt b d e ℓ1 (by omega) (by omega : ℓ1 < b), Nat.zero_add] at h
      have hform : b * w + ℓ1 = w * b + ℓ1 := by ring
      by_cases hℓ1e : ℓ1 = e
      · have hne2 : ¬ (ℓ1 = e ∧ w % b = d) := fun hh => hwextra hℓ1e hh.2
        rw [hform, h, if_neg hne2, Nat.add_zero, hwocc]
      · have hne2 : ¬ (ℓ1 = e ∧ w % b = d) := by
          rintro ⟨h1, -⟩; exact hℓ1e h1
        rw [hform, h, if_neg hne2, Nat.add_zero, hwocc]
    have hsameMP : qDE b d e M R m r NM = qDE b d e M R m r NP :=
      hcoord_eq NM NP (hMmod.trans hPmod.symm) (hxsM.trans hxsP.symm)
    have htP : ¬ (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) NP) :=
      hpartner_t0 w ℓ1 (by omega) hℓ1ne
    set QM : B0 := ⟨qDE b d e M R m r NM, ⟨NM, rfl⟩⟩ with hQMdef
    have hQM : QM ∈ {Q | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
          (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
          ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} :=
      ⟨NM, NP, rfl, hsameMP.symm, htM, htP⟩
    have hset : {Q : B0 | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
          (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
          ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} = ({QM} : Set B0) := by
      ext Q
      constructor
      · intro hQ
        obtain ⟨N, y, hN, hNy, hyR, hNmod, hNdiv⟩ := hmem_coord Q hQ
        simp only [Set.mem_singleton_iff]
        apply Subtype.ext
        show Q.1 = qDE b d e M R m r NM
        rw [← hN]
        by_cases hy0 : y = 0
        · subst hy0
          have hR0 : R = 0 := by
            have hh : occDE b d e 0 % M = R := hyR
            rw [occDE_zero b d e] at hh
            simp at hh
            omega
          by_cases hq00 : q0 = 0
          · ext w'
            have e1 := accept_of_coord b d e M R m r N hb2 hd1 hm w'
            have e2 := accept_of_coord b d e M R m r NM hb2 hd1 hm w'
            rw [hNmod] at e1
            rw [hMmod] at e2
            have hNdiv0 : N / m = 0 := by
              rw [hNdiv, Nat.mul_zero, Nat.zero_add, hq00]
            rw [hNdiv0, xsOfDE_zero] at e1
            rw [hxsM] at e2
            simp only [] at e1 e2
            subst hR0
            exact e1.trans e2.symm
          · have hxN : xsOfDE b d e M (N / m) = (1, 0, R) := by
              rw [hNdiv, Nat.mul_zero, Nat.zero_add]
              unfold xsOfDE
              rw [if_neg (by omega : ¬ (q0 = 0))]
              rw [Nat.mod_eq_of_lt hq0lt, if_neg hq0ned,
                occDE_of_lt b d e q0 (by omega) hq0lt, hR0]
              simp
            exact hcoord_eq N NM (hNmod.trans hMmod.symm) (hxN.trans hxsM.symm)
        · have hypos : 0 < y := Nat.pos_of_ne_zero hy0
          have hxN : xsOfDE b d e M (N / m) = (1, 0, R) := by
            rw [hNdiv, hxs_of_y y hypos]
            rw [if_neg hq0ned, hocc_add y hypos]
            have hne : ¬ (q0 = e ∧ y % b = d) := by simp [hq0nee]
            rw [if_neg hne, Nat.add_zero, hyR]
          exact hcoord_eq N NM (hNmod.trans hMmod.symm) (hxN.trans hxsM.symm)
      · intro hQQ
        rw [hQQ]
        exact hQM
    rw [hset]
    simp
  rw [hδ]

open EJC28P12

set_option maxHeartbeats 1600000 in
lemma sc_step_q0_d (b d e M R m r d0 : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e)
    (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (hq0 : (b * r + d0) / m = d) :
    sc (LDE b d e M R (b * m) (b * r + d0)) = sc (LDE b d e M R m r) ∨
      sc (LDE b d e M R (b * m) (b * r + d0)) = sc (LDE b d e M R m r) + 1 := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hM0 : 0 < M := by omega
  have hrp : b * r + d0 < b * m := by
    have h1 : b * (r + 1) = b * r + b := by ring
    have h2 : b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 _
    have h3 : b * (r + 1) ≤ b * m := Nat.mul_le_mul_left b hr
    omega
  have hrpmb : b * r + d0 < m * b := by
    have hswap : m * b = b * m := by ring
    rwa [hswap]
  rw [sc_step_card b d e M R m r d0 hb hd1 hd hM hR hm hr hd0]
  set B0 := Set.range (qDE b d e M R m r) with hB0def
  set s0 : ℕ := (b * r + d0) % m with hs0def
  set q0 : ℕ := (b * r + d0) / m with hq0def
  have hs0lt : s0 < m := Nat.mod_lt _ hm
  have hdecomp : b * r + d0 = m * q0 + s0 := (Nat.div_add_mod (b * r + d0) m).symm
  have hq0lt : q0 < b := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have hswap : b * m = m * b := by ring
    rw [hswap]
    exact hrpmb
  have hq0d : q0 = d := hq0
  have ht_iff : ∀ N : ℕ,
      (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ↔
        ∃ y, N = (b * r + d0) + (m * b) * y ∧ occDE b d e y % M = R := by
    intro N
    exact tmem_iff b d e M R m r d0 N hb2 hm hrpmb
  have hocc_add : ∀ y : ℕ, 0 < y → occDE b d e (b * y + q0) =
      occDE b d e y + (if q0 = e ∧ y % b = d then 1 else 0) := by
    intro y hy
    have h := occDE_block b d e y q0 1 (by omega) hd1 hy (by rw [pow_one]; exact hq0lt) (by norm_num)
    simp only [pow_one] at h
    have ht0 : (q0 / b ^ (1 - 1)) % b = q0 := by
      rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
      exact Nat.mod_eq_of_lt hq0lt
    rw [ht0, occDE_of_lt b d e q0 (by omega) hq0lt, Nat.zero_add] at h
    have hform : b * y + q0 = y * b + q0 := by ring
    rw [hform, h]
  have hkmp_of_y : ∀ y : ℕ, (b * y + q0) % b = q0 := by
    intro y
    rw [Nat.add_comm (b * y) q0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq0lt]
  have hxs_of_y : ∀ y : ℕ, 0 < y →
      xsOfDE b d e M (b * y + q0) =
        (1, if q0 = d then 1 else 0, occDE b d e (b * y + q0) % M) := by
    intro y hy
    unfold xsOfDE
    have hne : ¬ (b * y + q0 = 0) := by
      have hpos : 0 < b * y := Nat.mul_pos (by omega) hy
      have hpos2 : 0 < b * y + q0 := Nat.add_pos_left hpos q0
      omega
    rw [if_neg hne, hkmp_of_y]
  have hmem_div : ∀ y : ℕ,
      ((b * r + d0) + (m * b) * y) % m = s0 ∧
      ((b * r + d0) + (m * b) * y) / m = b * y + q0 := by
    intro y
    obtain ⟨hdiv, hmod⟩ := mem_div (b := b) (m := m) (r := r) (d0 := d0) (y := y)
      (q0 := q0) (s0 := s0) hb2 hm hs0lt hdecomp
    exact ⟨hmod, hdiv⟩
  have hmem_coord : ∀ (Q : B0), Q ∈ {Q | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} →
      ∃ N y, qDE b d e M R m r N = Q.1 ∧ N = (b * r + d0) + (m * b) * y ∧
        occDE b d e y % M = R ∧ N % m = s0 ∧ N / m = b * y + q0 := by
    intro Q hQ
    obtain ⟨N, N', hN, -, htN, -⟩ := hQ
    obtain ⟨y, hNy, hyR⟩ := (ht_iff N).1 htN
    obtain ⟨hmod, hdiv⟩ := hmem_div y
    exact ⟨N, y, hN, hNy, hyR, by rw [hNy]; exact hmod, by rw [hNy]; exact hdiv⟩
  have hcoord_eq : ∀ (N₁ N₂ : ℕ), N₁ % m = N₂ % m →
      xsOfDE b d e M (N₁ / m) = xsOfDE b d e M (N₂ / m) →
      qDE b d e M R m r N₁ = qDE b d e M R m r N₂ := by
    intro N₁ N₂ hm1 hxs
    apply qDE_det b d e M R m r N₁ N₂ hb2 hd1 hm hr
    unfold coordDE
    rw [hm1, hxs]
  -- The member coordinate is always `(s0,(1,1,R))` (the `y=0` branch included); `splitCls` has at most one class
  have hxsmem : ∀ (y : ℕ), 0 < y → occDE b d e y % M = R →
      xsOfDE b d e M (b * y + q0) = (1, 1, R) := by
    intro y hy hyR
    rw [hxs_of_y y hy, if_pos hq0d, hocc_add y hy]
    have hne : ¬ (q0 = e ∧ y % b = d) := by
      rintro ⟨h1, -⟩
      exact hde (hq0d.symm.trans h1)
    rw [if_neg hne, Nat.add_zero, hyR]
  have hsub : ∀ Q₁ Q₂ : B0,
      Q₁ ∈ {Q : B0 | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} →
      Q₂ ∈ {Q : B0 | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} → Q₁ = Q₂ := by
    intro Q₁ Q₂ hQ₁ hQ₂
    obtain ⟨N₁, y₁, hN₁, hNy₁, hyR₁, hNmod₁, hNdiv₁⟩ := hmem_coord Q₁ hQ₁
    obtain ⟨N₂, y₂, hN₂, hNy₂, hyR₂, hNmod₂, hNdiv₂⟩ := hmem_coord Q₂ hQ₂
    apply Subtype.ext
    rw [← hN₁, ← hN₂]
    by_cases hy₁0 : y₁ = 0
    · -- `y1=0`: `N1/m = q0 = d`, coordinate `(1,1,R')`; `R'=0` and `hyR₁` give `R=0`
      have hR0 : R = 0 := by
        have hh : occDE b d e 0 % M = R := by
          rw [hy₁0] at hyR₁; exact hyR₁
        rw [occDE_zero b d e] at hh
        simp at hh
        omega
      have hx1 : xsOfDE b d e M (N₁ / m) = (1, 1, R) := by
        rw [hNdiv₁, hy₁0, Nat.mul_zero, Nat.zero_add]
        unfold xsOfDE
        rw [if_neg (by omega : ¬ (q0 = 0))]
        rw [Nat.mod_eq_of_lt hq0lt, if_pos hq0d, occDE_of_lt b d e q0 (by omega) hq0lt, hR0]
        simp
      by_cases hy₂0 : y₂ = 0
      · have hx2 : xsOfDE b d e M (N₂ / m) = (1, 1, R) := by
          rw [hNdiv₂, hy₂0, Nat.mul_zero, Nat.zero_add]
          unfold xsOfDE
          rw [if_neg (by omega : ¬ (q0 = 0))]
          rw [Nat.mod_eq_of_lt hq0lt, if_pos hq0d, occDE_of_lt b d e q0 (by omega) hq0lt, hR0]
          simp
        exact hcoord_eq N₁ N₂ (hNmod₁.trans hNmod₂.symm) (hx1.trans hx2.symm)
      · have hy₂pos : 0 < y₂ := Nat.pos_of_ne_zero hy₂0
        have hx2 : xsOfDE b d e M (N₂ / m) = (1, 1, R) := by
          rw [hNdiv₂]; exact hxsmem y₂ hy₂pos hyR₂
        exact hcoord_eq N₁ N₂ (hNmod₁.trans hNmod₂.symm) (hx1.trans hx2.symm)
    · have hy₁pos : 0 < y₁ := Nat.pos_of_ne_zero hy₁0
      have hx1 : xsOfDE b d e M (N₁ / m) = (1, 1, R) := by
        rw [hNdiv₁]; exact hxsmem y₁ hy₁pos hyR₁
      by_cases hy₂0 : y₂ = 0
      · have hR0 : R = 0 := by
          have hh : occDE b d e 0 % M = R := by
            rw [hy₂0] at hyR₂; exact hyR₂
          rw [occDE_zero b d e] at hh
          simp at hh
          omega
        have hx2 : xsOfDE b d e M (N₂ / m) = (1, 1, R) := by
          rw [hNdiv₂, hy₂0, Nat.mul_zero, Nat.zero_add]
          unfold xsOfDE
          rw [if_neg (by omega : ¬ (q0 = 0))]
          rw [Nat.mod_eq_of_lt hq0lt, if_pos hq0d, occDE_of_lt b d e q0 (by omega) hq0lt, hR0]
          simp
        exact hcoord_eq N₁ N₂ (hNmod₁.trans hNmod₂.symm) (hx1.trans hx2.symm)
      · have hy₂pos : 0 < y₂ := Nat.pos_of_ne_zero hy₂0
        have hx2 : xsOfDE b d e M (N₂ / m) = (1, 1, R) := by
          rw [hNdiv₂]; exact hxsmem y₂ hy₂pos hyR₂
        exact hcoord_eq N₁ N₂ (hNmod₁.trans hNmod₂.symm) (hx1.trans hx2.symm)
  -- Δ = Nat.card splitCls ∈ {0,1}
  by_cases hempty : ({Q : B0 | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} : Set B0) = ∅
  · left
    rw [hempty]
    simp
  · right
    push Not at hempty
    obtain ⟨Q₀, hQ₀⟩ : ∃ Q : B0, Q ∈ {Q : B0 | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} := hempty
    have hset : {Q : B0 | ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
        (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
        ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} = ({Q₀} : Set B0) := by
      ext Q
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hQ
        exact hsub Q Q₀ hQ hQ₀
      · intro hQQ
        rw [hQQ]
        exact hQ₀
    rw [hset]
    simp

/-- Fibre lemma (Lemma 5, `q0=d` case): every point of the `(s0,(1,1,R))` fibre has `t=1`. -/
lemma fibre_all_t1 (b d e M R m r d0 N : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e)
    (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (hq0 : (b * r + d0) / m = d) (hs0 : N % m = (b * r + d0) % m)
    (hfib : xsOfDE b d e M (N / m) = (1, 1, R)) :
    ([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N := by
  have hM0 : 0 < M := by omega
  have hq0lt : (b * r + d0) / m < b := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have h1 : m * b = b * m := by ring
    have h2 : b * r + d0 < b * m := by
      have h3 : b * (r + 1) ≤ b * m := Nat.mul_le_mul_left b hr
      have h4 : b * (r + 1) = b * r + b := by ring
      omega
    omega
  have hlast : (N / m) % b = d := by
    have hne : N / m ≠ 0 := by
      intro h0
      rw [h0] at hfib
      simp [xsOfDE_zero] at hfib
    simp only [xsOfDE, if_neg hne] at hfib
    have h1last : (if (N / m) % b = d then 1 else 0) = 1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hfib
    by_cases hc : (N / m) % b = d
    · exact hc
    · rw [if_neg hc] at h1last
      omega
  have hocc : occDE b d e (N / m) % M = R := by
    have hne : N / m ≠ 0 := by
      intro h0
      rw [h0] at hfib
      simp [xsOfDE_zero] at hfib
    simp [xsOfDE, hne] at hfib
    exact hfib.2
  -- `v = N/m = b*w + d`, `occ(v) = occ(w)` (boundary term `[d=e]=0`)
  obtain ⟨w, hw⟩ : ∃ w, N / m = w * b + d := by
    refine ⟨(N / m) / b, ?_⟩
    have hdm := Nat.div_add_mod (N / m) b
    rw [hlast] at hdm
    have hcomm : (N / m) / b * b = b * ((N / m) / b) := Nat.mul_comm _ _
    omega
  have hwocc : occDE b d e w % M = R := by
    have h1 : occDE b d e (w * b + d) = occDE b d e w := by
      rw [occDE_mul_add b d e w d (by omega) hd1 hd]
      have hne : ¬ (d = e ∧ w % b = d) := by
        rintro ⟨h1, -⟩
        exact hde h1
      rw [if_neg hne, Nat.add_zero]
    rw [hw] at hocc
    rw [h1] at hocc
    exact hocc
  -- N = r' + (m*b)*w
  have hrp : b * r + d0 < m * b := by
    have h1 : m * b = b * m := by ring
    rw [h1]
    have h2 : b * (r + 1) ≤ b * m := Nat.mul_le_mul_left b hr
    have h3 : b * (r + 1) = b * r + b := by ring
    omega
  have hN : N = (b * r + d0) + (m * b) * w := by
    have hdmN := Nat.div_add_mod N m
    have hdmm := Nat.div_add_mod (b * r + d0) m
    have hq : (b * r + d0) % m = (b * r + d0) - m * d := by
      have hcc : m * ((b * r + d0) / m) = m * d := by rw [hq0]
      omega
    have hN2 : N = m * (N / m) + N % m := hdmN.symm
    have hr2 : b * r + d0 = m * d + (b * r + d0) % m := by
      have h4 : m * ((b * r + d0) / m) + (b * r + d0) % m = b * r + d0 :=
        Nat.div_add_mod _ _
      rw [hq0] at h4
      omega
    have e1 : m * (N / m) = m * (w * b + d) := by rw [hw]
    have e2 : m * (w * b + d) = (m * b) * w + m * d := by ring
    omega
  exact (tmem_iff b d e M R m r d0 N (by omega) hm hrp).2 ⟨w, hN, hwocc⟩

open EJC28P12

set_option maxHeartbeats 1600000 in
lemma exists_partner_j1 (b d e M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e) (he1 : 1 ≤ e)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k)
    (s0 : ℕ) (hs0 : s0 < k) (hnotfull : ¬isFull b e k s0)
    (hnotacc : ¬(s0 = r ∧ u1Of b e k < r ∧ r < u2Of b e k)) :
    ∃ N' μ' qm, coordDE b d e M k N' = (s0, (1, 0, μ')) ∧
      xsOfDE b d e M qm = (1, 1, R) ∧
      qDE b d e M R k r N' = qDE b d e M R k r (s0 + k * qm) ∧
      μ' = (R + (if u1Of b e k < s0 ∧ s0 < u2Of b e k then 1 else 0)) % M := by
  classical
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  set μ' : ℕ := (R + (if u1Of b e k < s0 ∧ s0 < u2Of b e k then 1 else 0)) % M with hμ'def
  obtain ⟨q, hqpos, hq⟩ := exists_q_stateDE b d e M hb hd1 hd he hde hM0 0 μ' (by omega) (Nat.mod_lt _ hM0)
  obtain ⟨qm, hqmpos, hqm⟩ := exists_q_stateDE b d e M hb hd1 hd he hde hM0 1 R (by omega) hR
  set N' : ℕ := s0 + k * q with hN'def
  set Nm : ℕ := s0 + k * qm with hNmdef
  have hN'mod : N' % k = s0 := by
    rw [hN'def, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0]
  have hN'div : N' / k = q := by
    rw [hN'def, Nat.add_mul_div_left s0 q hkpos, Nat.div_eq_of_lt hs0, zero_add]
  have hNmmod : Nm % k = s0 := by
    rw [hNmdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0]
  have hNmdiv : Nm / k = qm := by
    rw [hNmdef, Nat.add_mul_div_left s0 qm hkpos, Nat.div_eq_of_lt hs0, zero_add]
  refine ⟨N', μ', qm, ?_, hqm, ?_, rfl⟩
  · unfold coordDE
    rw [hN'mod, hN'div, hq]
  · apply copKey_suff b d e M R k r hb hd1 hd he hM hR hk hr he1
    rw [hN'mod, hNmmod, hN'div, hNmdiv, hq, hqm]
    have hu1 : ¬ (s0 = u1Of b e k) := fun hh => hnotfull (Or.inl hh)
    have hu2 : ¬ (u2Of b e k < k ∧ s0 = u2Of b e k) := by
      rintro ⟨h1, h2⟩
      exact hnotfull (Or.inr ⟨h1, h2⟩)
    have haccN : ¬ (s0 = r ∧ u1Of b e k < r ∧ r < u2Of b e k) := hnotacc
    unfold copKey effCnt
    rw [if_neg hu1, if_neg hu1, if_neg hu2, if_neg hu2, if_neg haccN, if_neg haccN]
    by_cases hδ : u1Of b e k < s0 ∧ s0 < u2Of b e k
    · simp only [if_pos hδ]
      congr 1
      simp only [show ¬ ((1:ℕ) = 0) from by omega, if_false]
      have hμ'eq : μ' = (R + 1) % M := by
        rw [hμ'def, if_pos hδ]
      rw [hμ'eq]
      by_cases hR1 : R + 1 < M
      · rw [Nat.mod_eq_of_lt hR1, Nat.mod_eq_of_lt (by omega : R + 1 < M)]
      · have h6 : R + 1 = M := by omega
        rw [h6, Nat.mod_self]
        simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : (1:ℕ) < M), h6]
    · simp only [if_neg hδ]
      congr 1
      simp only [show ¬ ((1:ℕ) = 0) from by omega, if_false]
      have hμ'eq : μ' = R := by
        rw [hμ'def, if_neg hδ]
        simp [Nat.mod_eq_of_lt hR]
      rw [hμ'eq]

/- The numerical cons bridge for left-congruence induction is `mem_cons_bDE` (proved in `DE_Coprime`): `c::w` is the same as lifting the quotient by one digit. -/

/-- Partner invariant for `j≥2` (Lemma 5.4): when `b∣m` the member-layer partner `μ'=R+ε*` exists,
and `(s0,(0,μ'))` is in the same class as `(s0,(1,R))` (the member coordinate, taken at an existential representative `qm`). -/
lemma exists_partner_jge2 (b d e M R m rprev rp : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e)
    (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hbdiv : b ∣ m) (hrprev : rprev < m)
    (hrp : rp < b * m) (hq0 : rp / m = d)
    (hML : rp = d * m + rp % m)
    (hdecomp : rp = b * rprev + rp % b) :
    ∃ N' μ' qm, coordDE b d e M m N' = (rp % m, (1, 0, μ')) ∧
      xsOfDE b d e M qm = (1, 1, R) ∧
      qDE b d e M R m rprev N' = qDE b d e M R m rprev (rp % m + m * qm) ∧
      μ' = (R + (if (e * m ≤ b * (rp % m)) ∧ (b * (rp % m + 1) ≤ (e + 1) * m) then 1 else 0)) % M := by
  classical
  have hM0 : 0 < M := by omega
  set ρ : ℕ := rp % m with hρdef
  have hρlt : ρ < m := Nat.mod_lt _ hm
  set ε : ℕ := if (e * m ≤ b * ρ) ∧ (b * (ρ + 1) ≤ (e + 1) * m) then 1 else 0 with hεdef
  set μ' : ℕ := (R + ε) % M with hμ'def
  obtain ⟨q, hqpos, hq⟩ := exists_q_stateDE b d e M hb hd1 hd he hde hM0 0 μ' (by omega) (Nat.mod_lt _ hM0)
  obtain ⟨qm, hqmpos, hqm⟩ := exists_q_stateDE b d e M hb hd1 hd he hde hM0 1 R (by omega) hR
  set N' : ℕ := ρ + m * q with hN'def
  set Nm : ℕ := ρ + m * qm with hNmdef
  have hN'mod : N' % m = ρ := by
    rw [hN'def, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρlt]
  have hN'div : N' / m = q := by
    rw [hN'def, Nat.add_mul_div_left ρ q hm, Nat.div_eq_of_lt hρlt, zero_add]
  have hNmmod : Nm % m = ρ := by
    rw [hNmdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρlt]
  have hNmdiv : Nm / m = qm := by
    rw [hNmdef, Nat.add_mul_div_left ρ qm hm, Nat.div_eq_of_lt hρlt, zero_add]
  -- Empty-word exclusion: `ρ=rprev` with `ε=1` contradicts `(ML)` (the `(U)(L)` chains of Lemma 5.4)
  have hexcl : ρ = rprev → ε = 0 := by
    intro hρr
    rw [hεdef]
    by_contra hne
    have hε1 : (e * m ≤ b * ρ) ∧ (b * (ρ + 1) ≤ (e + 1) * m) := by
      by_cases hh : (e * m ≤ b * ρ) ∧ (b * (ρ + 1) ≤ (e + 1) * m)
      · exact hh
      · rw [if_neg hh] at hne; omega
    obtain ⟨hU1, hU2raw⟩ := hε1
    -- `(G)`: `(b-1)ρ + (rp%b) = d·m`, by `hdecomp` (when `ρ=rprev`, `rp=b·ρ+rp%b`) and `hML`, closed by `omega`.
    have hG : (b - 1) * ρ + (rp % b) = d * m := by
      have h3 : (b - 1) * ρ + ρ = b * ρ := by
        obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        rw [hb']; simp only [Nat.add_sub_cancel]; ring
      have hML' : rp = d * m + ρ := hML
      have hdecomp' : rp = b * ρ + rp % b := by rw [hρr]; exact hdecomp
      omega
    have hU2 : b * (ρ + 1) ≤ (e + 1) * m := hU2raw
    -- (U): b·d ≤ (b-1)(e+1)
    have hU : b * d ≤ (b - 1) * (e + 1) := by
      have hb1 : b * (ρ + 1) = b * ρ + b := by ring
      have hle1 : b * ρ ≤ (e + 1) * m - b := by omega
      have hscale : (b - 1) * (b * ρ) ≤ (b - 1) * ((e + 1) * m - b) :=
        Nat.mul_le_mul_left _ hle1
      have hG2 : b * ((b - 1) * ρ) + b * (rp % b) = b * (d * m) := by
        have hbd : b * ((b - 1) * ρ + (rp % b)) = b * (d * m) := by rw [hG]
        have hsplit : b * ((b - 1) * ρ + (rp % b)) = b * ((b - 1) * ρ) + b * (rp % b) := by ring
        rw [hsplit] at hbd; exact hbd
      have hsplit2 : (b - 1) * ((e + 1) * m - b) + (b - 1) * b = (b - 1) * ((e + 1) * m) := by
        have hge2 : b ≤ (e + 1) * m := by omega
        have e1 : (e + 1) * m - b + b = (e + 1) * m := Nat.sub_add_cancel hge2
        have e2 : (b - 1) * ((e + 1) * m - b + b) = (b - 1) * ((e + 1) * m) := by rw [e1]
        have e3 : (b - 1) * ((e + 1) * m - b + b) =
            (b - 1) * ((e + 1) * m - b) + (b - 1) * b := Nat.mul_add _ _ _
        rw [← e2, e3]
      have hbb : (b - 1) * b = b * (b - 1) := Nat.mul_comm _ _
      have hscale2 : (b - 1) * (b * ρ) = b * ((b - 1) * ρ) := by ring
      have hmodleU : b * (rp % b) ≤ b * (b - 1) := by
        apply Nat.mul_le_mul_left
        have hmodlt : rp % b < b := Nat.mod_lt _ (by omega)
        omega
      have hchain : b * (d * m) ≤ (b - 1) * ((e + 1) * m) := by
        have h2 : b * ((b - 1) * ρ) ≤ (b - 1) * ((e + 1) * m - b) := by
          rw [← hscale2]; exact hscale
        have h3 : (b - 1) * ((e + 1) * m - b) + b * (b - 1) = (b - 1) * ((e + 1) * m) := by
          rw [← hbb]; exact hsplit2
        omega
      by_contra hgt
      push Not at hgt
      have hge : (b - 1) * (e + 1) + 1 ≤ b * d := by omega
      have hmul : m * ((b - 1) * (e + 1) + 1) ≤ m * (b * d) := Nat.mul_le_mul_left m hge
      have e1 : m * ((b - 1) * (e + 1) + 1) = (b - 1) * ((e + 1) * m) + m := by ring
      have e2 : b * (d * m) = m * (b * d) := by ring
      omega
    -- (L): (b-1)e ≤ b·d
    have hL : (b - 1) * e ≤ b * d := by
      have hscale : (b - 1) * (e * m) ≤ (b - 1) * (b * ρ) :=
        Nat.mul_le_mul_left _ hU1
      have hG2 : b * ((b - 1) * ρ) + b * (rp % b) = b * (d * m) := by
        have hbd : b * ((b - 1) * ρ + (rp % b)) = b * (d * m) := by rw [hG]
        have hsplit : b * ((b - 1) * ρ + (rp % b)) = b * ((b - 1) * ρ) + b * (rp % b) := by ring
        rw [hsplit] at hbd; exact hbd
      have e1f : (b - 1) * (e * m) = m * ((b - 1) * e) := by ring
      have e2f : b * (d * m) = m * (b * d) := by ring
      have e3f : (b - 1) * (b * ρ) = b * ((b - 1) * ρ) := by ring
      by_contra hgt
      push Not at hgt
      have hge : b * d + 1 ≤ (b - 1) * e := by omega
      have hmul : m * (b * d + 1) ≤ m * ((b - 1) * e) := Nat.mul_le_mul_left m hge
      have e4 : m * (b * d + 1) = m * (b * d) + m := by ring
      have hle1 : b * ((b - 1) * ρ) ≤ b * (d * m) := by omega
      omega
    -- `(U)(L)` give `d=e` (direct arithmetic, ending as in `accbit_impossible`)
    have hdeq : d = e := by
      by_contra hne2
      have hdle : d ≤ e := by
        by_contra hgt
        push Not at hgt
        have h1 : b * e < b * d := Nat.mul_lt_mul_of_pos_left (by omega : e < d) (by omega)
        have h1' : b * (e + 1) ≤ b * d := Nat.mul_le_mul_left b (by omega)
        have h1'' : b * (e + 1) = b * e + b := by ring
        have h3 : (b - 1) * (e + 1) = b * e + (b - 1 - e) := by
          have h4 : (b - 1) * (e + 1) = b * (e + 1) - (e + 1) := by
            rw [Nat.sub_mul, Nat.one_mul]
          have h5 : b * (e + 1) = b * e + b := by ring
          have h6 : b - 1 - e = b - (e + 1) := by omega
          omega
        omega
      have hdlt : d < e := by omega
      have h1 : b * d ≤ b * (e - 1) := Nat.mul_le_mul_left b (by omega)
      have h2 : b * (e - 1) = b * e - b := by
        have h4 : (e - 1) * b = e * b - 1 * b := Nat.mul_sub_right_distrib e 1 b
        have h5 : b * (e - 1) = (e - 1) * b := Nat.mul_comm b (e - 1)
        have h6 : e * b = b * e := Nat.mul_comm e b
        omega
      have h20 : (b - 1) * e = b * e - e := by
        have h21 : (b - 1) * e = b * e - 1 * e := Nat.mul_sub_right_distrib b 1 e
        omega
      have hble : b * e - e ≤ b * e - b := by omega
      have hbe : e ≤ b * e := by
        have hh1 : e * 1 ≤ e * b := Nat.mul_le_mul_left e (by omega : 1 ≤ b)
        simp only [Nat.mul_one] at hh1
        have hh2 : e * b = b * e := Nat.mul_comm e b
        omega
      have hs1 : b * e - e + e = b * e := Nat.sub_add_cancel hbe
      have hs2 : b * e - b + b = b * e := Nat.sub_add_cancel (by
        have hh1 : b * 1 ≤ b * e := Nat.mul_le_mul_left b (by omega : 1 ≤ e)
        simpa using hh1)
      omega
    exact hde hdeq
  refine ⟨N', μ', qm, ?_, hqm, ?_, rfl⟩
  · unfold coordDE
    rw [hN'mod, hN'div, hq]
  · -- Left-congruence induction (MSD cons): the empty word by `hexcl`, one step merged by `carry_band` (unfolding `feedDigitDE`)
    have hoccq : occDE b d e q % M = μ' := by
      have hh := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hq
      simpa [xsOfDE, Nat.ne_of_gt hqpos] using hh
    have hoccqm : occDE b d e qm % M = R := by
      have hh := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hqm
      simpa [xsOfDE, Nat.ne_of_gt hqmpos] using hh
    have hmain : ∀ w : List (Fin b), w ∈ qDE b d e M R m rprev N' ↔ w ∈ qDE b d e M R m rprev Nm := by
      intro w
      induction w with
      | nil =>
        simp only [qDE_nil_mem]
        rw [hN'mod, hN'div, hNmmod, hNmdiv, hoccq, hoccqm]
        by_cases hρr : ρ = rprev
        · have hε0 : ε = 0 := hexcl hρr
          have hμ'R : μ' = R := by rw [hμ'def, hε0]; simp [Nat.mod_eq_of_lt hR]
          rw [hρr, hμ'R]
        · constructor
          · intro h1; exact absurd h1.1 hρr
          · intro h1; exact absurd h1.1 hρr
      | cons cd w hc =>
        have hκ : ((b * ρ + cd.val) / m = e) ↔
            ((e * m ≤ b * ρ) ∧ (b * (ρ + 1) ≤ (e + 1) * m)) := by
          -- Copy the interval-equivalence form of the proved `carry_band` proof verbatim, with `c` replaced by `cd.val`
          have htri : (b * (ρ + 1) ≤ e * m ∨ e * m ≤ b * ρ ∧ b * (ρ + 1) ≤ (e + 1) * m ∨
              (e + 1) * m ≤ b * ρ) ∧
              ((e * m ≤ b * ρ ∧ b * (ρ + 1) ≤ (e + 1) * m) →
                b * (ρ + 1) > e * m ∧ b * ρ < (e + 1) * m) := by
            obtain ⟨m0, hm0⟩ := hbdiv
            have hmod1 : (e * m) % b = 0 := by
              rw [hm0]
              have e1 : e * (b * m0) = b * (e * m0) := by ring
              rw [e1, Nat.mul_mod_right]
            have hmod2 : ((e + 1) * m) % b = 0 := by
              rw [hm0]
              have e1 : (e + 1) * (b * m0) = b * ((e + 1) * m0) := by ring
              rw [e1, Nat.mul_mod_right]
            have hstr1 : ¬ (b * ρ < e * m ∧ e * m < b * (ρ + 1)) := by
              rintro ⟨h1, h2⟩
              have h5 : e * m - b * ρ < b := by
                have h7 : b * (ρ + 1) = b * ρ + b := by ring
                omega
              have h8 : (e * m) % b = (e * m - b * ρ) % b := by
                have h9 : e * m = (e * m - b * ρ) + b * ρ := by omega
                conv_lhs => rw [h9]
                rw [Nat.add_mul_mod_self_left]
              rw [hmod1, Nat.mod_eq_of_lt h5] at h8
              omega
            have hstr2 : ¬ (b * ρ < (e + 1) * m ∧ (e + 1) * m < b * (ρ + 1)) := by
              rintro ⟨h1, h2⟩
              have h5 : (e + 1) * m - b * ρ < b := by
                have h7 : b * (ρ + 1) = b * ρ + b := by ring
                omega
              have h8 : ((e + 1) * m) % b = ((e + 1) * m - b * ρ) % b := by
                have h9 : (e + 1) * m = ((e + 1) * m - b * ρ) + b * ρ := by omega
                conv_lhs => rw [h9]
                rw [Nat.add_mul_mod_self_left]
              rw [hmod2, Nat.mod_eq_of_lt h5] at h8
              omega
            refine ⟨?_, ?_⟩
            · by_cases h1 : e * m ≤ b * ρ
              · by_cases h2 : b * (ρ + 1) ≤ (e + 1) * m
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · push Not at h2
                  exact Or.inr (Or.inr (by omega))
              · push Not at h1
                exact Or.inl (by omega)
            · rintro ⟨h1, h2⟩
              constructor
              · by_contra hle
                push Not at hle
                have h7 : b * (ρ + 1) = b * ρ + b := by ring
                omega
              · by_contra hle
                push Not at hle
                have h7 : b * (ρ + 1) = b * ρ + b := by ring
                omega
          obtain ⟨htri', -⟩ := htri
          obtain ⟨h1i, h2i⟩ : e * m ≤ b * ρ + cd.val ∧ b * ρ + cd.val < (e + 1) * m ↔
              (e * m ≤ b * ρ ∧ b * (ρ + 1) ≤ (e + 1) * m) := by
            constructor
            · rintro ⟨hlo, hhi⟩
              have hle1 : e * m ≤ b * ρ + cd.val := hlo
              have hle2 : b * ρ + cd.val < (e + 1) * m := hhi
              rcases htri' with hcase | ⟨hcase1, hcase2⟩ | hcase
              · have h7 : b * (ρ + 1) = b * ρ + b := by ring
                omega
              · exact ⟨hcase1, hcase2⟩
              · omega
            · rintro ⟨hlo, hhi⟩
              have h7 : b * (ρ + 1) = b * ρ + b := by ring
              constructor <;> omega
          rw [show ((b * ρ + cd.val) / m = e) ↔
              e * m ≤ b * ρ + cd.val ∧ b * ρ + cd.val < (e + 1) * m from by
            constructor
            · intro hq
              have hdm := Nat.div_add_mod (b * ρ + cd.val) m
              have hmodlt : (b * ρ + cd.val) % m < m := Nat.mod_lt _ hm
              rw [hq] at hdm
              have e3 : m * (e + 1) = m * e + m := by ring
              have e4 : e * m = m * e := by ring
              have e5 : (e + 1) * m = m * (e + 1) := by ring
              constructor <;> omega
            · rintro ⟨h1, h2⟩
              have hdm := Nat.div_add_mod (b * ρ + cd.val) m
              have hmodlt : (b * ρ + cd.val) % m < m := Nat.mod_lt _ hm
              have e4 : e * m = m * e := by ring
              have e5 : (e + 1) * m = m * (e + 1) := by ring
              have hup : b * ρ + cd.val < m * ((b * ρ + cd.val) / m + 1) := by
                have e3 : m * ((b * ρ + cd.val) / m + 1) =
                    m * ((b * ρ + cd.val) / m) + m := by ring
                rw [e3]
                omega
              have hlow : m * ((b * ρ + cd.val) / m) ≤ b * ρ + cd.val :=
                Nat.mul_div_le _ _
              have hq1 : (b * ρ + cd.val) / m ≤ e := by
                by_contra hgt
                have hge : e + 1 ≤ (b * ρ + cd.val) / m := by omega
                have hmul : m * (e + 1) ≤ m * ((b * ρ + cd.val) / m) :=
                  Nat.mul_le_mul_left m hge
                omega
              have hq2 : e ≤ (b * ρ + cd.val) / m := by
                by_contra hgt
                have hge : (b * ρ + cd.val) / m + 1 ≤ e := by omega
                have hmul : m * ((b * ρ + cd.val) / m + 1) ≤ m * e :=
                  Nat.mul_le_mul_left m hge
                omega
              omega]
          exact ⟨h1i, h2i⟩
        have hstep : coordDE b d e M m (N' * b + cd.val) = coordDE b d e M m (Nm * b + cd.val) := by
          rw [coordDE_step b d e M m N' cd.val (by omega) hd1 hm cd.isLt,
            coordDE_step b d e M m Nm cd.val (by omega) hd1 hm cd.isLt, hN'mod, hNmmod, hN'div, hNmdiv, hq, hqm]
          congr 1
          by_cases hε : (e * m ≤ b * ρ) ∧ (b * (ρ + 1) ≤ (e + 1) * m)
          · have hεv : ε = 1 := by rw [hεdef, if_pos hε]
            have hκe : (b * ρ + cd.val) / m = e := hκ.2 hε
            have hmod : μ' = (R + 1) % M := by rw [hμ'def, hεv]
            have h1 : feedDigitDE b d e M (1, 0, μ') ((b * ρ + cd.val) / m) =
                (1, if e = d then 1 else 0, (μ' + 0) % M) := by
              simp only [feedDigitDE, hκe, show ¬((1:ℕ) = 0) by norm_num, ↓reduceIte, if_pos rfl]
            have h2 : feedDigitDE b d e M (1, 1, R) ((b * ρ + cd.val) / m) =
                (1, if e = d then 1 else 0, (R + 1) % M) := by
              simp only [feedDigitDE, hκe, show ¬((1:ℕ) = 0) by norm_num, ↓reduceIte, if_pos rfl]
            rw [h1, h2, hmod]
            simp only [Nat.add_zero, Nat.mod_mod]

          · have hεv : ε = 0 := by
              rw [hεdef, if_neg hε]
            have hκe : (b * ρ + cd.val) / m ≠ e := fun hh => hε (hκ.1 hh)
            have hμ'R : μ' = R := by rw [hμ'def, hεv]; simp [Nat.mod_eq_of_lt hR]
            have h1 : feedDigitDE b d e M (1, 0, μ') ((b * ρ + cd.val) / m) =
                (1, if (b * ρ + cd.val) / m = d then 1 else 0, (μ' + 0) % M) := by
              simp only [feedDigitDE, show ¬((1:ℕ) = 0) by norm_num, ↓reduceIte, if_neg hκe]
            have h2 : feedDigitDE b d e M (1, 1, R) ((b * ρ + cd.val) / m) =
                (1, if (b * ρ + cd.val) / m = d then 1 else 0, (R + 0) % M) := by
              simp only [feedDigitDE, show ¬((1:ℕ) = 0) by norm_num, ↓reduceIte, if_neg hκe]
            rw [h1, h2, hμ'R]
        have hdet : qDE b d e M R m rprev (N' * b + cd.val) =
            qDE b d e M R m rprev (Nm * b + cd.val) :=
          qDE_det b d e M R m rprev (N' * b + cd.val) (Nm * b + cd.val) (by omega) hd1 hm hrprev hstep
        have hdetw : w ∈ qDE b d e M R m rprev (N' * b + cd.val) ↔
            w ∈ qDE b d e M R m rprev (Nm * b + cd.val) :=
          eq_iff_iff.1 (congrArg (fun S : Set (List (Fin b)) => w ∈ S) hdet)
        have h1 : (cd :: w ∈ qDE b d e M R m rprev N') ↔ w ∈ qDE b d e M R m rprev (N' * b + cd.val) := by
          have hh := mem_cons_bDE b d e M R m rprev N' cd.val hb hm cd.isLt w
          have hcd : (⟨cd.val, cd.isLt⟩ : Fin b) = cd := Fin.eta _ _
          rw [hcd] at hh
          exact hh
        have h2 : (cd :: w ∈ qDE b d e M R m rprev Nm) ↔ w ∈ qDE b d e M R m rprev (Nm * b + cd.val) := by
          have hh := mem_cons_bDE b d e M R m rprev Nm cd.val hb hm cd.isLt w
          have hcd : (⟨cd.val, cd.isLt⟩ : Fin b) = cd := Fin.eta _ _
          rw [hcd] at hh
          exact hh
        constructor
        · intro hh
          exact h2.2 (hdetw.1 (h1.1 hh))
        · intro hh
          exact h1.2 (hdetw.2 (h2.1 hh))
    ext w
    exact hmain w

/-- Endpoint lemma (Lemma 5.4): when `b∣m` the hitting interval `I_L(m,rprev,ρ)` lies in a single
first-digit zone, with indicator `ε*(ρ)=[A1≥0∧A4≤0]`, independent of `L`. -/
lemma endpoint_eps (b e m ρ : ℕ) (hb : 3 ≤ b) (he : e < b) (hm : 0 < m) (hbdiv : b ∣ m)
    (hρ : ρ < m) :
    (b * (ρ + 1) ≤ e * m ∨ e * m ≤ b * ρ ∧ b * (ρ + 1) ≤ (e + 1) * m ∨ (e + 1) * m ≤ b * ρ) ∧
    ((e * m ≤ b * ρ ∧ b * (ρ + 1) ≤ (e + 1) * m) →
      b * (ρ + 1) > e * m ∧ b * ρ < (e + 1) * m) := by
  -- Trichotomy by `e*m ≤ b*ρ` and `b*(ρ+1) ≤ (e+1)*m`; straddling is excluded by `b∣m`
  have hmod1 : (e * m) % b = 0 := by
    obtain ⟨m0, hm0⟩ := hbdiv
    rw [hm0]
    have e1 : e * (b * m0) = b * (e * m0) := by ring
    rw [e1, Nat.mul_mod_right]
  have hmod2 : ((e + 1) * m) % b = 0 := by
    obtain ⟨m0, hm0⟩ := hbdiv
    rw [hm0]
    have e1 : (e + 1) * (b * m0) = b * ((e + 1) * m0) := by ring
    rw [e1, Nat.mul_mod_right]
  have hstr1 : ¬ (b * ρ < e * m ∧ e * m < b * (ρ + 1)) := by
    rintro ⟨h1, h2⟩
    have h3 : e * m = b * ρ + (e * m - b * ρ) := by omega
    have h4 : 0 < e * m - b * ρ := by omega
    have h5 : e * m - b * ρ < b := by
      have h6 : (e * m - b * ρ) + b * ρ = e * m := by omega
      have h7 : b * (ρ + 1) = b * ρ + b := by ring
      omega
    have h8 : (e * m) % b = (e * m - b * ρ) % b := by
      have h9 : e * m = (e * m - b * ρ) + b * ρ := by omega
      conv_lhs => rw [h9]
      rw [Nat.add_mul_mod_self_left]
    rw [hmod1, Nat.mod_eq_of_lt h5] at h8
    omega
  have hstr2 : ¬ (b * ρ < (e + 1) * m ∧ (e + 1) * m < b * (ρ + 1)) := by
    rintro ⟨h1, h2⟩
    have h3 : (e + 1) * m = b * ρ + ((e + 1) * m - b * ρ) := by omega
    have h4 : 0 < (e + 1) * m - b * ρ := by omega
    have h5 : (e + 1) * m - b * ρ < b := by
      have h7 : b * (ρ + 1) = b * ρ + b := by ring
      omega
    have h8 : ((e + 1) * m) % b = ((e + 1) * m - b * ρ) % b := by
      have h9 : (e + 1) * m = ((e + 1) * m - b * ρ) + b * ρ := by omega
      conv_lhs => rw [h9]
      rw [Nat.add_mul_mod_self_left]
    rw [hmod2, Nat.mod_eq_of_lt h5] at h8
    omega
  refine ⟨?_, ?_⟩
  · by_cases h1 : e * m ≤ b * ρ
    · by_cases h2 : b * (ρ + 1) ≤ (e + 1) * m
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · push Not at h2
        exact Or.inr (Or.inr (by omega))
    · push Not at h1
      exact Or.inl (by omega)
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hle
      push Not at hle
      have h7 : b * (ρ + 1) = b * ρ + b := by ring
      omega
    · by_contra hle
      push Not at hle
      have h7 : b * (ρ + 1) = b * ρ + b := by ring
      omega

/-- Carry-band identity (Lemma 5.4): `[κ_c=e]=ε*(ρ)` for every `c`. -/
lemma carry_band (b e m ρ c : ℕ) (hb : 3 ≤ b) (he : e < b) (hm : 0 < m) (hbdiv : b ∣ m)
    (hρ : ρ < m) (hc : c < b) :
    ((b * ρ + c) / m = e ↔ (e * m ≤ b * ρ ∧ b * (ρ + 1) ≤ (e + 1) * m)) := by
  obtain ⟨htri, -⟩ := endpoint_eps b e m ρ hb he hm hbdiv hρ
  obtain ⟨h1, h2⟩ : e * m ≤ b * ρ + c ∧ b * ρ + c < (e + 1) * m ↔
      (e * m ≤ b * ρ ∧ b * (ρ + 1) ≤ (e + 1) * m) := by
    constructor
    · rintro ⟨hlo, hhi⟩
      have hle1 : e * m ≤ b * ρ + c := hlo
      have hle2 : b * ρ + c < (e + 1) * m := hhi
      rcases htri with hcase | ⟨hcase1, hcase2⟩ | hcase
      · have h7 : b * (ρ + 1) = b * ρ + b := by ring
        omega
      · exact ⟨hcase1, hcase2⟩
      · omega
    · rintro ⟨hlo, hhi⟩
      have h7 : b * (ρ + 1) = b * ρ + b := by ring
      constructor <;> omega
  rw [show ((b * ρ + c) / m = e) ↔ e * m ≤ b * ρ + c ∧ b * ρ + c < (e + 1) * m from by
    constructor
    · intro hq
      have hdm := Nat.div_add_mod (b * ρ + c) m
      have hmodlt : (b * ρ + c) % m < m := Nat.mod_lt _ hm
      rw [hq] at hdm
      have e3 : m * (e + 1) = m * e + m := by ring
      have e4 : e * m = m * e := by ring
      have e5 : (e + 1) * m = m * (e + 1) := by ring
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      have hdm := Nat.div_add_mod (b * ρ + c) m
      have hmodlt : (b * ρ + c) % m < m := Nat.mod_lt _ hm
      have e4 : e * m = m * e := by ring
      have e5 : (e + 1) * m = m * (e + 1) := by ring
      have hup : b * ρ + c < m * ((b * ρ + c) / m + 1) := by
        have e3 : m * ((b * ρ + c) / m + 1) = m * ((b * ρ + c) / m) + m := by ring
        rw [e3]
        omega
      have hlow : m * ((b * ρ + c) / m) ≤ b * ρ + c := Nat.mul_div_le _ _
      have hq1 : (b * ρ + c) / m ≤ e := by
        by_contra hgt
        have hge : e + 1 ≤ (b * ρ + c) / m := by omega
        have hmul : m * (e + 1) ≤ m * ((b * ρ + c) / m) :=
          Nat.mul_le_mul_left m hge
        omega
      have hq2 : e ≤ (b * ρ + c) / m := by
        by_contra hgt
        have hge : (b * ρ + c) / m + 1 ≤ e := by omega
        have hmul : m * ((b * ρ + c) / m + 1) ≤ m * e :=
          Nat.mul_le_mul_left m hge
        omega
      omega]
  exact ⟨h1, h2⟩

/-- Assembly of Lemma 5 (`j=1` branch, `e ≥ 1`): `Δ₁ = 1+[q0=e]−corr₁`. -/
lemma sc_step_j1 (b d e M R k r d0 : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e) (he1 : 1 ≤ e)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (hd0 : d0 < b) :
    sc (LDE b d e M R (b * k) (b * r + d0)) = sc (LDE b d e M R k r) +
      (1 + (if (b * r + d0) / k = e then 1 else 0) -
        (if (b * r + d0) / k = d ∧ ((b * r + d0) % k = u1Of b e k ∨
          ((b * r + d0) % k = u2Of b e k ∧ u2Of b e k < k)) then 1 else 0)) := by
  classical
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk; omega
    · exact hpos
  have hM0 : 0 < M := by omega
  by_cases hqe : (b * r + d0) / k = e
  · rw [sc_step_q0_eq_e b d e M R k r d0 hb hd1 hd he hde hM hR hkpos hr hd0 hqe, if_pos hqe]
    have hne : ¬ ((b * r + d0) / k = d ∧ ((b * r + d0) % k = u1Of b e k ∨
        ((b * r + d0) % k = u2Of b e k ∧ u2Of b e k < k))) := by
      rintro ⟨h1, -⟩; exact hde (h1.symm.trans hqe)
    rw [if_neg hne]
  · by_cases hqd : (b * r + d0) / k = d
    · -- Case `q0=d`: with the correction `Δ=0`, otherwise `Δ=1` (the partner `t=0` fibre point excludes the other value of `Δ` via `fibre_all_t1`)
      have hfull_or : (isFull b e k ((b * r + d0) % k)) ∨ ¬ (isFull b e k ((b * r + d0) % k)) :=
        Classical.em _
      have hcase := sc_step_q0_d b d e M R k r d0 hb hd1 hd he hde hM hR hkpos hr hd0 hqd
      by_cases hfull : isFull b e k ((b * r + d0) % k)
      · -- Full layer: `Δ=0` (if `Δ=1`, the partner point in the same class contradicts `fibre_all_t1`); `corr=1`
        have hΔ0 : sc (LDE b d e M R (b * k) (b * r + d0)) = sc (LDE b d e M R k r) := by
          rcases hcase with h0 | h1
          · exact h0
          · exfalso
            -- When `Δ=1` the nonempty member class in `splitCls` contains a `t=0` point; its coordinate has the same key as the member by `copKey_necc`,
            -- and a full-layer key fixes `cnt/last`, so its `xs=(1,1,R)`, contradicting `fibre_all_t1`. Reproved in card form:
            rw [sc_step_card b d e M R k r d0 hb hd1 hd hM hR hkpos hr hd0] at h1
            have hcard1 : Nat.card {Q : Set.range (qDE b d e M R k r) |
                ∃ N N', qDE b d e M R k r N = Q.1 ∧ qDE b d e M R k r N' = Q.1 ∧
                  (([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N) ∧
                  ¬(([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N')} = 1 := by omega
            -- The unique element of `splitCls` must have `t=1` and `t=0` points in one class; the `t=1` point has coordinate `(s0,(1,1,R))`,
            -- and the same full-layer key forces the `t=0` point to have `xs=(1,1,R)` too, contradicting the `t=1` from `fibre_all_t1`.
            obtain ⟨⟨Q, hQmem⟩, hQsplit⟩ : ∃ Q : Set.range (qDE b d e M R k r),
                Q ∈ {Q : Set.range (qDE b d e M R k r) |
                  ∃ N N', qDE b d e M R k r N = Q.1 ∧ qDE b d e M R k r N' = Q.1 ∧
                    (([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N) ∧
                    ¬(([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N')} := by
              by_contra hcontra
              push Not at hcontra
              have hempty : {Q : Set.range (qDE b d e M R k r) |
                  ∃ N N', qDE b d e M R k r N = Q.1 ∧ qDE b d e M R k r N' = Q.1 ∧
                    (([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N) ∧
                    ¬(([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N')} = ∅ := by
                ext Q
                simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                exact fun hQ => hcontra Q hQ
              rw [hempty] at hcard1
              simp at hcard1
            obtain ⟨N, N', hN, hN', htN, htN'⟩ := hQsplit
            -- Decomposition of the `t=1` point `N` (the `ht_iff`/`mem_div` route of the `q0_ne` case)
            have hrp : b * r + d0 < k * b := by
              have h1 : b * (r + 1) = b * r + b := by ring
              have h2 : b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 _
              have h3 : b * (r + 1) ≤ b * k := Nat.mul_le_mul_left b hr
              have h3' : b * k = k * b := by ring
              omega
            obtain ⟨y, hNy, hyR⟩ := (tmem_iff b d e M R k r d0 N (by omega) hkpos hrp).1 htN
            have hs0lt : (b * r + d0) % k < k := Nat.mod_lt _ hkpos
            have hdecomp : b * r + d0 = k * d + (b * r + d0) % k := by
              have hdm := Nat.div_add_mod (b * r + d0) k
              rw [hqd] at hdm
              omega
            obtain ⟨hdivN, hmodN⟩ := mem_div (b := b) (m := k) (r := r) (d0 := d0) (y := y)
              (q0 := d) (s0 := (b * r + d0) % k) (by omega) hkpos hs0lt hdecomp
            rw [← hNy] at hdivN hmodN
            -- The `xs` of `N`: for `y≥1`, `occ(b·y+d)=occ(y)` (boundary `[d=e]=0`) gives `(1,1,R)`; for `y=0`, `occ≡R` gives `R=0`,
            -- and `xs(d)=(1,1,0)=(1,1,R)`. Uniformly `xs(N/k)=(1,1,R)`.
            have hxN : xsOfDE b d e M (N / k) = (1, 1, R) := by
              rw [hdivN]
              by_cases hy0 : y = 0
              · subst hy0
                have hR0 : R = 0 := by
                  have hh : occDE b d e 0 % M = R := hyR
                  rw [occDE_zero b d e] at hh
                  simp at hh; omega
                have hdne : ¬ (b * 0 + d = 0) := by omega
                have hmodd : d % b = d := Nat.mod_eq_of_lt hd
                simp only [xsOfDE, Nat.mul_zero, Nat.zero_add, if_neg hdne, hmodd,
                  show ¬ (d = 0) by omega, if_true, if_false, ↓reduceIte,
                  occDE_of_lt b d e d (by omega) hd, hR0, Nat.zero_mod]
              · have hypos : 0 < y := Nat.pos_of_ne_zero hy0
                unfold xsOfDE
                have hne : ¬ (b * y + d = 0) := by
                  have hpos : 0 < b * y := Nat.mul_pos (by omega) hypos
                  omega
                rw [if_neg hne]
                have hmod2 : (b * y + d) % b = d := by
                  rw [Nat.add_comm (b * y) d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
                rw [hmod2, if_pos rfl]
                have hocc : occDE b d e (b * y + d) = occDE b d e y := by
                  have hform : b * y + d = y * b + d := by ring
                  rw [hform, occDE_mul_add b d e y d (by omega) hd1 hd,
                    if_neg (fun h => hde h.1), Nat.add_zero]
                rw [hocc, hyR]
            -- `N'` in the same class as `N` gives the same key by `copKey_necc`; the full-layer key `(cnt,last)` fixes `xs.2.2/xs.2.1`,
            -- so `xs(N'/k)=(1,1,R)` and `N'/k%b` is given by `xs`; we must check `N'` also satisfies the fibre hypothesis:
            -- `N'%k = s0` from the first key component, `xs(N'/k)=(1,1,R)` from the `(cnt,last)` components of the full key.
            have hkey := copKey_necc b d e M R k r hb hd1 hd he hde hM hR hk hr he1 N N'
              (by rw [hN, hN'])
            have hmodN' : N' % k = (b * r + d0) % k := by
              have h1 := congrArg Prod.fst hkey
              simp only [copKey] at h1
              split_ifs at h1
              all_goals simp only [] at h1
              all_goals rw [hmodN] at h1; exact h1.symm
            have hxN' : xsOfDE b d e M (N' / k) = (1, 1, R) := by
              have hNfull : (N % k) = (b * r + d0) % k := hmodN
              have hcnt : (xsOfDE b d e M (N' / k)).2.2 = R := by
                have e1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) hkey
                simp only [copKey, hxN] at e1
                rcases hfull with hf1 | ⟨hf2k, hf2⟩
                · have h1a : (N % k) = u1Of b e k := by rw [hNfull]; exact hf1
                  have h1b : (N' % k) = u1Of b e k := by rw [hmodN']; exact hf1
                  simp only [copKey, h1a, h1b, ↓reduceIte, xsOfDE_cnt_eq, hxN] at e1
                  exact e1.symm
                · have h1a : (N % k) = u2Of b e k := by rw [hNfull]; exact hf2
                  have h1b : (N' % k) = u2Of b e k := by rw [hmodN']; exact hf2
                  by_cases h1eq : (N % k) = u1Of b e k
                  · have h1eq' : (N' % k) = u1Of b e k := by rw [hmodN', ← hNfull]; exact h1eq
                    simp only [copKey, h1eq, h1eq', ↓reduceIte, xsOfDE_cnt_eq, hxN] at e1
                    exact e1.symm
                  · have h1eq' : ¬ ((N' % k) = u1Of b e k) := by
                      rw [hmodN', ← hNfull]; exact h1eq
                    have h1c : ¬ (u2Of b e k = u1Of b e k) := fun hh => h1eq (by rw [h1a]; exact hh)
                    simp only [copKey, h1eq, h1eq', h1a, h1b, hf2k, h1c, ↓reduceIte, xsOfDE_cnt_eq, hxN,
                      show ¬ ((1:ℕ) = 0) by norm_num, and_true, true_and] at e1
                    exact e1.symm
              have hlast : (xsOfDE b d e M (N' / k)).2.1 = 1 := by
                have e2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) hkey
                simp only [copKey, hxN] at e2
                rcases hfull with hf1 | ⟨hf2k, hf2⟩
                · have h1a : (N % k) = u1Of b e k := by rw [hNfull]; exact hf1
                  have h1b : (N' % k) = u1Of b e k := by rw [hmodN']; exact hf1
                  simp only [copKey, h1a, h1b, ↓reduceIte, xsOfDE_last_eq, hxN] at e2
                  exact e2.symm
                · have h1a : (N % k) = u2Of b e k := by rw [hNfull]; exact hf2
                  have h1b : (N' % k) = u2Of b e k := by rw [hmodN']; exact hf2
                  by_cases h1eq : (N % k) = u1Of b e k
                  · have h1eq' : (N' % k) = u1Of b e k := by rw [hmodN', ← hNfull]; exact h1eq
                    simp only [copKey, h1eq, h1eq', ↓reduceIte, xsOfDE_last_eq, hxN] at e2
                    exact e2.symm
                  · have h1eq' : ¬ ((N' % k) = u1Of b e k) := by
                      rw [hmodN', ← hNfull]; exact h1eq
                    have h1c : ¬ (u2Of b e k = u1Of b e k) := fun hh => h1eq (by rw [h1a]; exact hh)
                    simp only [copKey, h1eq, h1eq', h1a, h1b, hf2k, h1c, ↓reduceIte, xsOfDE_last_eq, hxN,
                      show ¬ ((1:ℕ) = 0) by norm_num, and_true, true_and] at e2
                    exact e2.symm
              have hfirst : (xsOfDE b d e M (N' / k)).1 = 1 := by
                by_contra h0
                have hq0 : N' / k = 0 := by
                  by_contra hne
                  simp [xsOfDE, hne] at h0
                rw [hq0, xsOfDE_zero] at hlast
                simp at hlast
              exact Prod.ext hfirst (Prod.ext hlast hcnt)
            exact htN' (fibre_all_t1 b d e M R k r d0 N' hb hd1 hd he hde hM hR hkpos hr hd0 hqd
              (by rw [hmodN']) hxN')
        have hcorr : (b * r + d0) / k = d ∧ ((b * r + d0) % k = u1Of b e k ∨
            ((b * r + d0) % k = u2Of b e k ∧ u2Of b e k < k)) := by
          refine ⟨hqd, ?_⟩
          rcases hfull with h1 | ⟨h2k, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h2, h2k⟩
        rw [hΔ0, if_neg hqe, if_pos hcorr]; simp
      · -- Non-full: `Δ=1` (the partner `t=0` point); the accbit subcase is excluded by `accbit_impossible`.
        have hΔ1 : sc (LDE b d e M R (b * k) (b * r + d0)) = sc (LDE b d e M R k r) + 1 := by
          rcases hcase with h0 | h1
          · exfalso
            -- If `Δ=0` then `splitCls` is empty; but the partner construction gives a same-class `t=0` point, so `splitCls` is nonempty, a contradiction.
            obtain ⟨N', μ', qm, hcoordN', hxsqm, hsame, -⟩ :=
              exists_partner_j1 b d e M R k r hb hd1 hd he hde he1 hM hR hk hr
                ((b * r + d0) % k) (Nat.mod_lt _ hkpos) hfull (by
                  intro hacc
                  obtain ⟨hs0eq, hgt1, hlt2⟩ := hacc
                  have ha : k * d + (b * r + d0) % k = b * r + d0 := by
                    have hdm := Nat.div_add_mod (b * r + d0) k
                    rw [hqd] at hdm; omega
                  have hseq : (b * r + d0) % k = r := hs0eq
                  have hcontra := accbit_impossible b d e k r ((b * r + d0) % k) d0 hb hd1 hd he hk hde he1
                    (Nat.mod_lt _ hkpos) hr hd0 (by omega) hseq
                  exact hcontra ⟨hgt1, hlt2⟩)
            -- Member point `Nm = s0 + k*qm`: `t=1` (`fibre_all_t1`; `xs=(1,1,R)` from `hxsqm` and the coordinate)
            have hs0lt : (b * r + d0) % k < k := Nat.mod_lt _ hkpos
            have hNmmem : ([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0)
                (((b * r + d0) % k) + k * qm) := by
              apply fibre_all_t1 b d e M R k r d0 _ hb hd1 hd he hde hM hR hkpos hr hd0 hqd
              · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
              · have hdiv : (((b * r + d0) % k) + k * qm) / k = qm := by
                  rw [Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt hs0lt, zero_add]
                rw [hdiv]; exact hxsqm
            -- The `t=0` of `N'`: `N'/k = q` (from the partner construction) has last digit `ℓ1≠d`, so it is not in the fibre;
            -- Directly by `tmem_iff`: if `t(N')=1` then `N' = r' + (k*b)*y` and `/k = b*y+d`,
            -- contradicting, via the same class, the coordinate `(1,0,μ')` and `hxsqm` giving `(1,1,R)`. Use the converse direction of `fibre_all_t1`:
            -- `N'` and `Nm` are in the same class (`hsame`), with `Nm` having `xs=(1,1,R)` and `N'` having `xs=(1,0,μ')`;
            -- if `t(N')=1`, the direction of `fibre_all_t1` just proved (points with `xs=(1,1,R)` have `t=1`) does not apply directly.
            -- Use `copKey_necc` instead: same class gives the same key; in a non-full non-accbit layer the key of `Nm` is `(β,eff,0,0)`,
            -- the key of `N'` has `eff = μ'` (since `ℓ=0`), and `Nm` has `eff = R+[interior] = μ'` (the partner definition),
            -- so the same-class statement is consistent; `t` is decided by the last digit of `/k` via `tmem_iff`: `t(N')=1` gives `N'/k = b*y+d` and `xs.2.1=1`,
            -- contradicting the 0 from the coordinate.
            have htN' : ¬ (([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N') := by
              intro htmem
              have hrp : b * r + d0 < k * b := by
                have h1 : b * (r + 1) = b * r + b := by ring
                have h2 : b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 _
                have h3 : b * (r + 1) ≤ b * k := Nat.mul_le_mul_left b hr
                have h3' : b * k = k * b := by ring
                omega
              obtain ⟨y, hNy, -⟩ := (tmem_iff b d e M R k r d0 N' (by omega) hkpos hrp).1 htmem
              have hdecomp : b * r + d0 = k * d + (b * r + d0) % k := by
                have hdm := Nat.div_add_mod (b * r + d0) k
                rw [hqd] at hdm; omega
              obtain ⟨hdiv, -⟩ := mem_div (b := b) (m := k) (r := r) (d0 := d0) (y := y)
                (q0 := d) (s0 := (b * r + d0) % k) (by omega) hkpos hs0lt hdecomp
              rw [← hNy] at hdiv
              have hcoord1 : (xsOfDE b d e M (N' / k)).2.1 = 0 := by
                have hh := congrArg Prod.snd hcoordN'
                simp only [coordDE] at hh
                have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hh
                simpa using this
              rw [hdiv] at hcoord1
              have hne : ¬ (b * y + d = 0) := by omega
              have hmod2 : (b * y + d) % b = d := by
                rw [Nat.add_comm (b * y) d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
              simp only [xsOfDE, if_neg hne, hmod2, ↓reduceIte, if_pos rfl] at hcoord1
              omega
            -- `Δ=0` would give `card splitCls = 0` by `sc_step_card`, contradicting the split class constructed above
            rw [sc_step_card b d e M R k r d0 hb hd1 hd hM hR hkpos hr hd0] at h0
            have hcard0 : Nat.card {Q : Set.range (qDE b d e M R k r) |
                ∃ N N', qDE b d e M R k r N = Q.1 ∧ qDE b d e M R k r N' = Q.1 ∧
                  (([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N) ∧
                  ¬(([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N')} = 0 := by omega
            have hmemsplit : (⟨qDE b d e M R k r (((b * r + d0) % k) + k * qm),
                ⟨_, rfl⟩⟩ : Set.range (qDE b d e M R k r)) ∈
                {Q : Set.range (qDE b d e M R k r) |
                  ∃ N N', qDE b d e M R k r N = Q.1 ∧ qDE b d e M R k r N' = Q.1 ∧
                    (([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N) ∧
                    ¬(([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N')} :=
              ⟨_, _, rfl, hsame, hNmmem, htN'⟩
            have hne0 : Nat.card {Q : Set.range (qDE b d e M R k r) |
                ∃ N N', qDE b d e M R k r N = Q.1 ∧ qDE b d e M R k r N' = Q.1 ∧
                  (([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N) ∧
                  ¬(([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N')} ≠ 0 := by
              intro hzero
              have hfin : (Set.range (qDE b d e M R k r)).Finite := by
                  have hcoordbnd : ∀ N : ℕ, coordDE b d e M k N =
                      (N % k, (xsOfDE b d e M (N / k)).1, (xsOfDE b d e M (N / k)).2.1, (xsOfDE b d e M (N / k)).2.2) ∧
                        (N % k) < k ∧ (xsOfDE b d e M (N / k)).1 < 2 ∧ (xsOfDE b d e M (N / k)).2.1 < 2 ∧
                          (xsOfDE b d e M (N / k)).2.2 < M := by
                    intro N
                    refine ⟨rfl, Nat.mod_lt _ hkpos, ?_, ?_, ?_⟩
                    · by_cases hq0 : N / k = 0
                      · simp [xsOfDE, hq0]
                      · simp [xsOfDE, hq0]
                    · by_cases hq0 : N / k = 0
                      · simp [xsOfDE, hq0]
                      · simp only [xsOfDE, if_neg hq0]
                        split_ifs <;> omega
                    · by_cases hq0 : N / k = 0
                      · simp only [xsOfDE, if_pos hq0]
                        omega
                      · simp only [xsOfDE, if_neg hq0]
                        exact Nat.mod_lt _ (by omega : 0 < M)
                  let φ : (Set.range (qDE b d e M R k r)) → Fin k × Fin 2 × Fin 2 × Fin M := fun S =>
                    let c := coordDE b d e M k (Classical.choose S.2)
                    (⟨c.1, (hcoordbnd (Classical.choose S.2)).2.1⟩,
                      ⟨c.2.1, (hcoordbnd (Classical.choose S.2)).2.2.1⟩,
                      ⟨c.2.2.1, (hcoordbnd (Classical.choose S.2)).2.2.2.1⟩,
                      ⟨c.2.2.2, (hcoordbnd (Classical.choose S.2)).2.2.2.2⟩)
                  have hφ : Function.Injective φ := by
                    intro S T hST
                    apply Subtype.ext
                    have hS := Classical.choose_spec S.2
                    have hT := Classical.choose_spec T.2
                    rw [← hS, ← hT]
                    apply qDE_det b d e M R k r _ _ (by omega) hd1 hkpos hr
                    have h1 := congrArg (fun p : Fin k × Fin 2 × Fin 2 × Fin M => p.1.1) hST
                    have h2 := congrArg (fun p : Fin k × Fin 2 × Fin 2 × Fin M => p.2.1.1) hST
                    have h3 := congrArg (fun p : Fin k × Fin 2 × Fin 2 × Fin M => p.2.2.1.1) hST
                    have h4 := congrArg (fun p : Fin k × Fin 2 × Fin 2 × Fin M => p.2.2.2.1) hST
                    simp only [φ] at h1 h2 h3 h4
                    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
                  haveI : Finite (Set.range (qDE b d e M R k r)) := Finite.of_injective φ hφ
                  exact Set.toFinite _
              rw [Nat.card_eq_zero] at hzero
              rcases hzero with hI | hInf
              · exact hI.false ⟨_, hmemsplit⟩
              · haveI : Finite (Set.range (qDE b d e M R k r)) := hfin.to_subtype
                have hfinCls : Finite {Q : Set.range (qDE b d e M R k r) |
                    ∃ N N', qDE b d e M R k r N = Q.1 ∧ qDE b d e M R k r N' = Q.1 ∧
                      (([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N) ∧
                      ¬(([] : List (Fin b)) ∈ qDE b d e M R (k * b) (b * r + d0) N')} :=
                  Set.toFinite _
                exact (hInf.not_finite hfinCls).elim
            exact hne0 hcard0
          · exact h1
        have hcorr : ¬ ((b * r + d0) / k = d ∧ ((b * r + d0) % k = u1Of b e k ∨
            ((b * r + d0) % k = u2Of b e k ∧ u2Of b e k < k))) := by
          rintro ⟨-, h2⟩
          rcases h2 with h1 | ⟨h2, h2k⟩
          · exact hfull (Or.inl h1)
          · exact hfull (Or.inr ⟨h2k, h2⟩)
        rw [hΔ1, if_neg hqe, if_neg hcorr]
    · -- q0∉{d,e}: Δ=1
      have hq0ne : (b * r + d0) / k ∉ ({d, e} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hqd (by simpa using h), fun h => hqe (by simpa using h)⟩
      rw [sc_step_q0_ne b d e M R k r d0 hb hd1 hd he hde hM hR hkpos hr hd0 hq0ne, if_neg hqe]
      have hne : ¬ ((b * r + d0) / k = d ∧ ((b * r + d0) % k = u1Of b e k ∨
          ((b * r + d0) % k = u2Of b e k ∧ u2Of b e k < k))) := fun h => hqd h.1
      rw [if_neg hne]

/-- Assembly of Lemma 5 (`j=1` branch, `e = 0`): `Δ₁ = 1+[q0=0]−corr'₁`. -/
lemma sc_step_j1_0 (b d M R k r d0 : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hde : d ≠ 0)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (hd0 : d0 < b) :
    sc (LDE b d 0 M R (b * k) (b * r + d0)) = sc (LDE b d 0 M R k r) +
      (1 + (if (b * r + d0) / k = 0 then 1 else 0) -
        (if (b * r + d0) / k = d ∧ (b * r + d0) % k = sOf b k then 1 else 0)) := by
  classical
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk; omega
    · exact hpos
  have hM0 : 0 < M := by omega
  by_cases hqe : (b * r + d0) / k = 0
  · rw [sc_step_q0_eq_e b d 0 M R k r d0 hb hd1 hd (by omega) hde hM hR hkpos hr hd0 hqe, if_pos hqe]
    have hne : ¬ ((b * r + d0) / k = d ∧ (b * r + d0) % k = sOf b k) := by
      rintro ⟨h1, -⟩; exact hde (h1.symm.trans hqe)
    rw [if_neg hne]
  · by_cases hqd : (b * r + d0) / k = d
    · have hcase := sc_step_q0_d b d 0 M R k r d0 hb hd1 hd (by omega) hde hM hR hkpos hr hd0 hqd
      by_cases hfull : isFull0 b k ((b * r + d0) % k)
      · have hΔ0 : sc (LDE b d 0 M R (b * k) (b * r + d0)) = sc (LDE b d 0 M R k r) := by
          rcases hcase with h0 | h1
          · exact h0
          · exfalso
            rw [sc_step_card b d 0 M R k r d0 hb hd1 hd hM hR hkpos hr hd0] at h1
            have hcard1 : Nat.card {Q : Set.range (qDE b d 0 M R k r) |
                ∃ N N', qDE b d 0 M R k r N = Q.1 ∧ qDE b d 0 M R k r N' = Q.1 ∧
                  (([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N) ∧
                  ¬(([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N')} = 1 := by omega
            obtain ⟨⟨Q, hQmem⟩, hQsplit⟩ : ∃ Q : Set.range (qDE b d 0 M R k r),
                Q ∈ {Q : Set.range (qDE b d 0 M R k r) |
                  ∃ N N', qDE b d 0 M R k r N = Q.1 ∧ qDE b d 0 M R k r N' = Q.1 ∧
                    (([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N) ∧
                    ¬(([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N')} := by
              by_contra hcontra
              push Not at hcontra
              have hempty : {Q : Set.range (qDE b d 0 M R k r) |
                  ∃ N N', qDE b d 0 M R k r N = Q.1 ∧ qDE b d 0 M R k r N' = Q.1 ∧
                    (([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N) ∧
                    ¬(([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N')} = ∅ := by
                ext Q
                simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                exact fun hQ => hcontra Q hQ
              rw [hempty] at hcard1
              simp at hcard1
            obtain ⟨N, N', hN, hN', htN, htN'⟩ := hQsplit
            have hrp : b * r + d0 < k * b := by
              have h1 : b * (r + 1) = b * r + b := by ring
              have h2 : b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 _
              have h3 : b * (r + 1) ≤ b * k := Nat.mul_le_mul_left b hr
              have h3' : b * k = k * b := by ring
              omega
            obtain ⟨y, hNy, hyR⟩ := (tmem_iff b d 0 M R k r d0 N (by omega) hkpos hrp).1 htN
            have hs0lt : (b * r + d0) % k < k := Nat.mod_lt _ hkpos
            have hdecomp : b * r + d0 = k * d + (b * r + d0) % k := by
              have hdm := Nat.div_add_mod (b * r + d0) k
              rw [hqd] at hdm
              omega
            obtain ⟨hdivN, hmodN⟩ := mem_div (b := b) (m := k) (r := r) (d0 := d0) (y := y)
              (q0 := d) (s0 := (b * r + d0) % k) (by omega) hkpos hs0lt hdecomp
            rw [← hNy] at hdivN hmodN
            have hxN : xsOfDE b d 0 M (N / k) = (1, 1, R) := by
              rw [hdivN]
              by_cases hy0 : y = 0
              · subst hy0
                have hR0 : R = 0 := by
                  have hh : occDE b d 0 0 % M = R := hyR
                  rw [occDE_zero b d 0] at hh
                  simp at hh; omega
                have hdne : ¬ (b * 0 + d = 0) := by omega
                have hmodd : d % b = d := Nat.mod_eq_of_lt hd
                simp only [xsOfDE, Nat.mul_zero, Nat.zero_add, if_neg hdne, hmodd,
                  show ¬ (d = 0) by omega, if_true, if_false, ↓reduceIte,
                  occDE_of_lt b d 0 d (by omega) hd, hR0, Nat.zero_mod]
              · have hypos : 0 < y := Nat.pos_of_ne_zero hy0
                unfold xsOfDE
                have hne : ¬ (b * y + d = 0) := by
                  have hpos : 0 < b * y := Nat.mul_pos (by omega) hypos
                  omega
                rw [if_neg hne]
                have hmod2 : (b * y + d) % b = d := by
                  rw [Nat.add_comm (b * y) d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
                rw [hmod2, if_pos rfl]
                have hocc : occDE b d 0 (b * y + d) = occDE b d 0 y := by
                  have hform : b * y + d = y * b + d := by ring
                  rw [hform, occDE_mul_add b d 0 y d (by omega) hd1 hd,
                    if_neg (fun h => hde h.1), Nat.add_zero]
                rw [hocc, hyR]
            have hkey := copKey0_necc b d M R k r hb hd1 hd hM hR hk hr hde N N'
              (by rw [hN, hN'])
            have hmodN' : N' % k = (b * r + d0) % k := by
              have h1 := congrArg Prod.fst hkey
              simp only [copKey0] at h1
              split_ifs at h1
              all_goals simp only [] at h1
              all_goals rw [hmodN] at h1; exact h1.symm
            have hxN' : xsOfDE b d 0 M (N' / k) = (1, 1, R) := by
              have hfull' : (b * r + d0) % k = sOf b k := hfull
              have hNfull : (N % k) = sOf b k := by rw [hmodN]; exact hfull'
              have hN'full : (N' % k) = sOf b k := by rw [hmodN']; exact hfull'
              have hcnt : (xsOfDE b d 0 M (N' / k)).2.2 = R := by
                have e1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) hkey
                simp only [copKey0, hNfull, hN'full, ↓reduceIte, xsOfDE_cnt_eq, hxN] at e1
                exact e1.symm
              have hlast : (xsOfDE b d 0 M (N' / k)).2.1 = 1 := by
                have e2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) hkey
                simp only [copKey0, hNfull, hN'full, ↓reduceIte, xsOfDE_last_eq, hxN] at e2
                exact e2.symm
              have hfirst : (xsOfDE b d 0 M (N' / k)).1 = 1 := by
                by_contra h0
                have hq0 : N' / k = 0 := by
                  by_contra hne
                  simp [xsOfDE, hne] at h0
                rw [hq0, xsOfDE_zero] at hlast
                simp at hlast
              exact Prod.ext hfirst (Prod.ext hlast hcnt)
            exact htN' (fibre_all_t1 b d 0 M R k r d0 N' hb hd1 hd (by omega) hde hM hR hkpos hr hd0 hqd
              (by rw [hmodN']) hxN')
        have hcorr : (b * r + d0) / k = d ∧ (b * r + d0) % k = sOf b k := ⟨hqd, hfull⟩
        rw [hΔ0, if_neg hqe, if_pos hcorr]; simp
      · -- Non-full: `Δ=1` (the `e=0` partner: `copKey0_suff` same key, a `t=0` fibre point, and `accbit_impossible0`)
        have hΔ1 : sc (LDE b d 0 M R (b * k) (b * r + d0)) = sc (LDE b d 0 M R k r) + 1 := by
          rcases hcase with h0 | h1
          · exfalso
            have hs0lt : (b * r + d0) % k < k := Nat.mod_lt _ hkpos
            have hnotfull : ¬ isFull0 b k ((b * r + d0) % k) := hfull
            have hnotacc : ¬ (((b * r + d0) % k) = r ∧ (b * r + d0) % k < sOf b k) := by
              rintro ⟨hs0eq, hlt⟩
              have ha : k * d + (b * r + d0) % k = b * r + d0 := by
                have hdm := Nat.div_add_mod (b * r + d0) k
                rw [hqd] at hdm; omega
              have hcontra := accbit_impossible0 b d k r ((b * r + d0) % k) d0 hb hd1 hd hk hde
                hs0lt hr hd0 ha hs0eq
              exact hcontra (by rw [hs0eq] at hlt; exact hlt)
            set s0 : ℕ := (b * r + d0) % k with hs0def
            set μ' : ℕ := (R + (if s0 < sOf b k then 1 else 0)) % M with hμ'def
            obtain ⟨q, hqpos, hq⟩ := exists_q_stateDE b d 0 M hb hd1 hd (by omega) hde hM0 0 μ' (by omega) (Nat.mod_lt _ hM0)
            obtain ⟨qm, hqmpos, hqm⟩ := exists_q_stateDE b d 0 M hb hd1 hd (by omega) hde hM0 1 R (by omega) hR
            set N' : ℕ := s0 + k * q with hN'def
            set Nm : ℕ := s0 + k * qm with hNmdef
            have hN'mod : N' % k = s0 := by
              rw [hN'def, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
            have hN'div : N' / k = q := by
              rw [hN'def, Nat.add_mul_div_left s0 q hkpos, Nat.div_eq_of_lt hs0lt, zero_add]
            have hNmmod : Nm % k = s0 := by
              rw [hNmdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
            have hNmdiv : Nm / k = qm := by
              rw [hNmdef, Nat.add_mul_div_left s0 qm hkpos, Nat.div_eq_of_lt hs0lt, zero_add]
            have hsame : qDE b d 0 M R k r N' = qDE b d 0 M R k r Nm := by
              apply copKey0_suff b d M R k r hb hd1 hd hM hR hk hr hde
              rw [hN'mod, hNmmod, hN'div, hNmdiv, hq, hqm]
              have hsne : ¬ (s0 = sOf b k) := fun hh => hnotfull hh
              have haccN : ¬ (s0 = r ∧ r < sOf b k) := fun h => hnotacc ⟨h.1, by rw [h.1]; exact h.2⟩
              unfold copKey0 effCnt0 accBit
              rw [if_neg hsne, if_neg hsne, if_neg haccN, if_neg haccN]
              by_cases hδ : s0 < sOf b k
              · simp only [if_pos hδ]
                congr 1
                simp only [show ¬ ((1:ℕ) = 0) from by omega, ↓reduceIte]
                have hμ'eq : μ' = (R + 1) % M := by rw [hμ'def, if_pos hδ]
                rw [hμ'eq]
                by_cases hR1 : R + 1 < M
                · rw [Nat.mod_eq_of_lt hR1, Nat.mod_eq_of_lt (by omega : R + 1 < M)]
                · have h6 : R + 1 = M := by omega
                  rw [h6, Nat.mod_self]
                  simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : (1:ℕ) < M), h6]
              · simp only [if_neg hδ]
                congr 1
                simp only [show ¬ ((1:ℕ) = 0) from by omega, ↓reduceIte]
                have hμ'eq : μ' = R := by
                  rw [hμ'def, if_neg hδ]
                  simp [Nat.mod_eq_of_lt hR]
                rw [hμ'eq]
            have hNmmem : ([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) Nm := by
              apply fibre_all_t1 b d 0 M R k r d0 Nm hb hd1 hd (by omega) hde hM hR hkpos hr hd0 hqd
              · rw [hNmmod]
              · rw [hNmdiv]; exact hqm
            have htN' : ¬ (([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N') := by
              intro htmem
              have hrp : b * r + d0 < k * b := by
                have h1 : b * (r + 1) = b * r + b := by ring
                have h2 : b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 _
                have h3 : b * (r + 1) ≤ b * k := Nat.mul_le_mul_left b hr
                have h3' : b * k = k * b := by ring
                omega
              obtain ⟨y, hNy, -⟩ := (tmem_iff b d 0 M R k r d0 N' (by omega) hkpos hrp).1 htmem
              have hdecomp : b * r + d0 = k * d + (b * r + d0) % k := by
                have hdm := Nat.div_add_mod (b * r + d0) k
                rw [hqd] at hdm; omega
              obtain ⟨hdiv, -⟩ := mem_div (b := b) (m := k) (r := r) (d0 := d0) (y := y)
                (q0 := d) (s0 := (b * r + d0) % k) (by omega) hkpos hs0lt hdecomp
              rw [← hNy] at hdiv
              -- `N'/k = q` has `xs=(1,0,μ')` (`hq`), while `hdiv` gives `N'/k = b·y+d` and `xs.2.1=1`, a contradiction.
              have hcoord1 : (xsOfDE b d 0 M (N' / k)).2.1 = 0 := by
                rw [hN'div, hq]
              rw [hdiv] at hcoord1
              have hne : ¬ (b * y + d = 0) := by
                have hdpos : 0 < d := by omega
                omega
              have hmod2 : (b * y + d) % b = d := by
                rw [Nat.add_comm (b * y) d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
              simp only [xsOfDE, if_neg hne, hmod2, ↓reduceIte, if_pos rfl] at hcoord1
              omega
            rw [sc_step_card b d 0 M R k r d0 hb hd1 hd hM hR hkpos hr hd0] at h0
            have hcard0 : Nat.card {Q : Set.range (qDE b d 0 M R k r) |
                ∃ N N', qDE b d 0 M R k r N = Q.1 ∧ qDE b d 0 M R k r N' = Q.1 ∧
                  (([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N) ∧
                  ¬(([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N')} = 0 := by omega
            have hmemsplit : (⟨qDE b d 0 M R k r Nm, ⟨Nm, rfl⟩⟩ : Set.range (qDE b d 0 M R k r)) ∈
                {Q : Set.range (qDE b d 0 M R k r) |
                  ∃ N N', qDE b d 0 M R k r N = Q.1 ∧ qDE b d 0 M R k r N' = Q.1 ∧
                    (([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N) ∧
                    ¬(([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N')} :=
              ⟨Nm, N', rfl, hsame, hNmmem, htN'⟩
            have hne0 : Nat.card {Q : Set.range (qDE b d 0 M R k r) |
                ∃ N N', qDE b d 0 M R k r N = Q.1 ∧ qDE b d 0 M R k r N' = Q.1 ∧
                  (([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N) ∧
                  ¬(([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N')} ≠ 0 := by
              intro hzero
              have hfin : (Set.range (qDE b d 0 M R k r)).Finite := by
                  have hcoordbnd : ∀ N : ℕ, coordDE b d 0 M k N =
                      (N % k, (xsOfDE b d 0 M (N / k)).1, (xsOfDE b d 0 M (N / k)).2.1, (xsOfDE b d 0 M (N / k)).2.2) ∧
                        (N % k) < k ∧ (xsOfDE b d 0 M (N / k)).1 < 2 ∧ (xsOfDE b d 0 M (N / k)).2.1 < 2 ∧
                          (xsOfDE b d 0 M (N / k)).2.2 < M := by
                    intro N
                    refine ⟨rfl, Nat.mod_lt _ hkpos, ?_, ?_, ?_⟩
                    · by_cases hq0 : N / k = 0
                      · simp [xsOfDE, hq0]
                      · simp [xsOfDE, hq0]
                    · by_cases hq0 : N / k = 0
                      · simp [xsOfDE, hq0]
                      · simp only [xsOfDE, if_neg hq0]
                        split_ifs <;> omega
                    · by_cases hq0 : N / k = 0
                      · simp only [xsOfDE, if_pos hq0]
                        omega
                      · simp only [xsOfDE, if_neg hq0]
                        exact Nat.mod_lt _ (by omega : 0 < M)
                  let φ : (Set.range (qDE b d 0 M R k r)) → Fin k × Fin 2 × Fin 2 × Fin M := fun S =>
                    let c := coordDE b d 0 M k (Classical.choose S.2)
                    (⟨c.1, (hcoordbnd (Classical.choose S.2)).2.1⟩,
                      ⟨c.2.1, (hcoordbnd (Classical.choose S.2)).2.2.1⟩,
                      ⟨c.2.2.1, (hcoordbnd (Classical.choose S.2)).2.2.2.1⟩,
                      ⟨c.2.2.2, (hcoordbnd (Classical.choose S.2)).2.2.2.2⟩)
                  have hφ : Function.Injective φ := by
                    intro S T hST
                    apply Subtype.ext
                    have hS := Classical.choose_spec S.2
                    have hT := Classical.choose_spec T.2
                    rw [← hS, ← hT]
                    apply qDE_det b d 0 M R k r _ _ (by omega) hd1 hkpos hr
                    have h1 := congrArg (fun p : Fin k × Fin 2 × Fin 2 × Fin M => p.1.1) hST
                    have h2 := congrArg (fun p : Fin k × Fin 2 × Fin 2 × Fin M => p.2.1.1) hST
                    have h3 := congrArg (fun p : Fin k × Fin 2 × Fin 2 × Fin M => p.2.2.1.1) hST
                    have h4 := congrArg (fun p : Fin k × Fin 2 × Fin 2 × Fin M => p.2.2.2.1) hST
                    simp only [φ] at h1 h2 h3 h4
                    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
                  haveI : Finite (Set.range (qDE b d 0 M R k r)) := Finite.of_injective φ hφ
                  exact Set.toFinite _
              rw [Nat.card_eq_zero] at hzero
              rcases hzero with hI | hInf
              · exact hI.false ⟨_, hmemsplit⟩
              · haveI : Finite (Set.range (qDE b d 0 M R k r)) := hfin.to_subtype
                have hfinCls : Finite {Q : Set.range (qDE b d 0 M R k r) |
                    ∃ N N', qDE b d 0 M R k r N = Q.1 ∧ qDE b d 0 M R k r N' = Q.1 ∧
                      (([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N) ∧
                      ¬(([] : List (Fin b)) ∈ qDE b d 0 M R (k * b) (b * r + d0) N')} :=
                  Set.toFinite _
                exact (hInf.not_finite hfinCls).elim
            exact hne0 hcard0
          · exact h1
        have hcorr : ¬ ((b * r + d0) / k = d ∧ (b * r + d0) % k = sOf b k) := by
          rintro ⟨-, h2⟩
          exact hfull h2
        rw [hΔ1, if_neg hqe, if_neg hcorr]
    · have hq0ne : (b * r + d0) / k ∉ ({d, 0} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hqd (by simpa using h), fun h => hqe (by simpa using h)⟩
      rw [sc_step_q0_ne b d 0 M R k r d0 hb hd1 hd (by omega) hde hM hR hkpos hr hd0 hq0ne, if_neg hqe]
      have hne : ¬ ((b * r + d0) / k = d ∧ (b * r + d0) % k = sOf b k) := fun h => hqd h.1
      rw [if_neg hne]

/-- Assembly of Lemma 5 (`j≥2` branch, general `m`): `Δ = 1+[q0=e]`. -/
lemma sc_step_jge2 (b d e M R m r d0 : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e)
    (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) (hbdiv : b ∣ m) :
    sc (LDE b d e M R (b * m) (b * r + d0)) = sc (LDE b d e M R m r) +
      (1 + (if (b * r + d0) / m = e then 1 else 0)) := by
  classical
  have hM0 : 0 < M := by omega
  by_cases hqe : (b * r + d0) / m = e
  · rw [sc_step_q0_eq_e b d e M R m r d0 hb hd1 hd he hde hM hR hm hr hd0 hqe, if_pos hqe]
  · by_cases hqd : (b * r + d0) / m = d
    · -- Case `q0=d`: `Δ=1` (the partner `t=0` point excludes `Δ=0`)
      have hΔ1 : sc (LDE b d e M R (b * m) (b * r + d0)) = sc (LDE b d e M R m r) + 1 := by
        have hcase := sc_step_q0_d b d e M R m r d0 hb hd1 hd he hde hM hR hm hr hd0 hqd
        rcases hcase with h0 | h1
        · exfalso
          have hrp : b * r + d0 < b * m := by
            have h1 : b * (r + 1) = b * r + b := by ring
            have h2 : b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 _
            have h3 : b * (r + 1) ≤ b * m := Nat.mul_le_mul_left b hr
            omega
          have hdecomp : b * r + d0 = b * r + (b * r + d0) % b := by
            have hmod : (b * r + d0) % b = d0 := by
              rw [Nat.add_comm (b * r) d0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
            rw [hmod]
          obtain ⟨N', μ', qm, hcoordN', hxsqm, hsame, -⟩ :=
            exists_partner_jge2 b d e M R m r (b * r + d0) hb hd1 hd he hde hM hR hm hbdiv hr
              hrp hqd (by
                have hdm := Nat.div_add_mod (b * r + d0) m
                rw [hqd] at hdm
                have hcomm : d * m = m * d := Nat.mul_comm _ _
                omega) hdecomp
          have hs0lt : (b * r + d0) % m < m := Nat.mod_lt _ hm
          have hNmmem : ([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0)
              (((b * r + d0) % m) + m * qm) := by
            apply fibre_all_t1 b d e M R m r d0 _ hb hd1 hd he hde hM hR hm hr hd0 hqd
            · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
            · have hdiv : (((b * r + d0) % m) + m * qm) / m = qm := by
                rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hs0lt, zero_add]
              rw [hdiv]; exact hxsqm
          have htN' : ¬ (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N') := by
            intro htmem
            have hrp2 : b * r + d0 < m * b := by
              have h1 : b * (r + 1) = b * r + b := by ring
              have h2 : b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 _
              have h3 : b * (r + 1) ≤ b * m := Nat.mul_le_mul_left b hr
              have hswap : m * b = b * m := by ring
              omega
            obtain ⟨y, hNy, -⟩ := (tmem_iff b d e M R m r d0 N' (by omega) hm hrp2).1 htmem
            have hdecomp2 : b * r + d0 = m * d + (b * r + d0) % m := by
              have hdm := Nat.div_add_mod (b * r + d0) m
              rw [hqd] at hdm; omega
            obtain ⟨hdiv, -⟩ := mem_div (b := b) (m := m) (r := r) (d0 := d0) (y := y)
              (q0 := d) (s0 := (b * r + d0) % m) (by omega) hm hs0lt hdecomp2
            rw [← hNy] at hdiv
            have hcoord1 : (xsOfDE b d e M (N' / m)).2.1 = 0 := by
              have hh := congrArg Prod.snd hcoordN'
              simp only [coordDE] at hh
              have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hh
              simpa using this
            rw [hdiv] at hcoord1
            have hne : ¬ (b * y + d = 0) := by omega
            have hmod2 : (b * y + d) % b = d := by
              rw [Nat.add_comm (b * y) d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
            simp only [xsOfDE, if_neg hne, hmod2, ↓reduceIte, if_pos rfl] at hcoord1
            omega
          rw [sc_step_card b d e M R m r d0 hb hd1 hd hM hR hm hr hd0] at h0
          have hcard0 : Nat.card {Q : Set.range (qDE b d e M R m r) |
              ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
                (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
                ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} = 0 := by omega
          have hmemsplit : (⟨qDE b d e M R m r (((b * r + d0) % m) + m * qm),
              ⟨_, rfl⟩⟩ : Set.range (qDE b d e M R m r)) ∈
              {Q : Set.range (qDE b d e M R m r) |
                ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
                  (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
                  ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} :=
            ⟨_, _, rfl, hsame, hNmmem, htN'⟩
          have hne0 : Nat.card {Q : Set.range (qDE b d e M R m r) |
              ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
                (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
                ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} ≠ 0 := by
            intro hzero
            have hfin : (Set.range (qDE b d e M R m r)).Finite := by
                have hcoordbnd : ∀ N : ℕ, coordDE b d e M m N =
                    (N % m, (xsOfDE b d e M (N / m)).1, (xsOfDE b d e M (N / m)).2.1, (xsOfDE b d e M (N / m)).2.2) ∧
                      (N % m) < m ∧ (xsOfDE b d e M (N / m)).1 < 2 ∧ (xsOfDE b d e M (N / m)).2.1 < 2 ∧
                        (xsOfDE b d e M (N / m)).2.2 < M := by
                  intro N
                  refine ⟨rfl, Nat.mod_lt _ hm, ?_, ?_, ?_⟩
                  · by_cases hq0 : N / m = 0
                    · simp [xsOfDE, hq0]
                    · simp [xsOfDE, hq0]
                  · by_cases hq0 : N / m = 0
                    · simp [xsOfDE, hq0]
                    · simp only [xsOfDE, if_neg hq0]
                      split_ifs <;> omega
                  · by_cases hq0 : N / m = 0
                    · simp only [xsOfDE, if_pos hq0]
                      omega
                    · simp only [xsOfDE, if_neg hq0]
                      exact Nat.mod_lt _ (by omega : 0 < M)
                let φ : (Set.range (qDE b d e M R m r)) → Fin m × Fin 2 × Fin 2 × Fin M := fun S =>
                  let c := coordDE b d e M m (Classical.choose S.2)
                  (⟨c.1, (hcoordbnd (Classical.choose S.2)).2.1⟩,
                    ⟨c.2.1, (hcoordbnd (Classical.choose S.2)).2.2.1⟩,
                    ⟨c.2.2.1, (hcoordbnd (Classical.choose S.2)).2.2.2.1⟩,
                    ⟨c.2.2.2, (hcoordbnd (Classical.choose S.2)).2.2.2.2⟩)
                have hφ : Function.Injective φ := by
                  intro S T hST
                  apply Subtype.ext
                  have hS := Classical.choose_spec S.2
                  have hT := Classical.choose_spec T.2
                  rw [← hS, ← hT]
                  apply qDE_det b d e M R m r _ _ (by omega) hd1 hm hr
                  have h1 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.1.1) hST
                  have h2 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.1.1) hST
                  have h3 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.2.1.1) hST
                  have h4 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.2.2.1) hST
                  simp only [φ] at h1 h2 h3 h4
                  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
                haveI : Finite (Set.range (qDE b d e M R m r)) := Finite.of_injective φ hφ
                exact Set.toFinite _
            rw [Nat.card_eq_zero] at hzero
            rcases hzero with hI | hInf
            · exact hI.false ⟨_, hmemsplit⟩
            · haveI : Finite (Set.range (qDE b d e M R m r)) := hfin.to_subtype
              have hfinCls : Finite {Q : Set.range (qDE b d e M R m r) |
                  ∃ N N', qDE b d e M R m r N = Q.1 ∧ qDE b d e M R m r N' = Q.1 ∧
                    (([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N) ∧
                    ¬(([] : List (Fin b)) ∈ qDE b d e M R (m * b) (b * r + d0) N')} :=
                Set.toFinite _
              exact (hInf.not_finite hfinCls).elim
          exact hne0 hcard0
        · exact h1
      rw [hΔ1, if_neg hqe]
    · have hq0ne : (b * r + d0) / m ∉ ({d, e} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hqd (by simpa using h), fun h => hqe (by simpa using h)⟩
      rw [sc_step_q0_ne b d e M R m r d0 hb hd1 hd he hde hM hR hm hr hd0 hq0ne, if_neg hqe]

end DE
