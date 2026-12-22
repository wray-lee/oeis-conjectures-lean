import Proofs.LehmerChar_RootEq
import Proofs.LehmerChar_MidK

/-!
Lengths `20 ≤ k ≤ 32`: a single vincular pattern whose mask is not `1…101` is never homomesic.

Two consequences of homomesy are compared. The root equation gives, in the main case, an integer
equation `b(b-1)(k+1)(k+2) s + b(k+2) t m + q m(m-1) = 0` with `s = ±1` and `t` small, so `m` divides
`b(b-1)(k+1)(k+2)`. The integrality condition gives `p ^ a * B! ∣ (m+B)(m+B-1)⋯(m+1)` whenever
`p ^ (a+e) ∣ k!` and `n < p ^ (e+1)`. The kernel checks that no `m` meets both.
-/

namespace LehmerHomomesy

/-! ### The integrality test -/

/-- Legendre's formula with fuel. -/
def legendre : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, k, p => k / p + legendre f (k / p) p

/-- Integer logarithm with fuel. -/
def ilog : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, n, p => if n < p then 0 else ilog f (n / p) p + 1

/-- `true` when the prime `p` shows that `(m, B)` is incompatible with homomesy. -/
def killedAt (k m B p : ℕ) : Bool :=
  let e := ilog 24 (k + m) p
  let a := legendre 6 k p - e
  Nat.blt (k + m) (p ^ (e + 1)) && (k.factorial % p ^ (a + e) == 0) &&
    !((m + B).descFactorial B % (p ^ a * B.factorial) == 0)

/-- `true` when one of the primes `2, 3, 5, 7` excludes `(m, B)`. -/
def killed (k m B : ℕ) : Bool :=
  killedAt k m B 2 || killedAt k m B 3 || killedAt k m B 5 || killedAt k m B 7

lemma pow_dvd_choose_of_homomesic {n k p a e : ℕ} (hk : 4 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool) (hp : p.Prime) (hne : n < p ^ (e + 1))
    (hfac : p ^ (a + e) ∣ k.factorial)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    p ^ a ∣ (n - k + blocksBefore (maskOf adj) k).choose (blocksBefore (maskOf adj) k) := by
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

lemma killedAt_false {n k p : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) (hp : p.Prime)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    killedAt k (n - k) (blocksBefore (maskOf adj) k) p = false := by
  by_contra hne
  rw [Bool.not_eq_false] at hne
  unfold killedAt at hne
  generalize ilog 24 (k + (n - k)) p = e at hne
  generalize legendre 6 k p = v at hne
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hne
  obtain ⟨⟨h1, h2⟩, h3⟩ := hne
  have h1' : n < p ^ (e + 1) := by
    have h := Nat.le_of_ble_eq_true h1
    omega
  have hd := pow_dvd_choose_of_homomesic hk hn pat adj hp h1' (Nat.dvd_of_mod_eq_zero h2) hhom
  apply h3
  apply Nat.mod_eq_zero_of_dvd
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (p ^ (v - e))]
  exact Nat.mul_dvd_mul_left _ hd

lemma killed_false {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    killed k (n - k) (blocksBefore (maskOf adj) k) = false := by
  unfold killed
  rw [killedAt_false hk hn pat adj Nat.prime_two hhom,
    killedAt_false hk hn pat adj Nat.prime_three hhom,
    killedAt_false hk hn pat adj Nat.prime_five hhom,
    killedAt_false hk hn pat adj (by norm_num) hhom]
  rfl

/-! ### The equation test -/

/-- Bounded universal quantifier, evaluated by structural recursion. -/
def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allLt n f

lemma allLt_apply {f : ℕ → Bool} : ∀ {n : ℕ}, allLt n f = true → ∀ i < n, f i = true
  | n + 1, h, i, hi => by
    unfold allLt at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
    · exact allLt_apply h.2 i h1
    · exact h.1

/-- No admissible `t` solves the quadratic equation when `d = b(b-1)(k+1)(k+2) / m`. -/
def noT (k b y m d : ℕ) : Bool :=
  allLt ((2 + y) * (k + 1) + 1) fun t =>
    !((d + b * (k + 2) * t) % (m - 1) == 0) && !(d % (m - 1) == b * (k + 2) * t % (m - 1))

/-- The test of one divisor `m`. -/
def divOK (k b m d : ℕ) : Bool :=
  (killed k m (b + 2) || noT k b 0 m d) && (killed k m (b + 1) || noT k b 1 m d)

/-- All divisors `m` of `b(b-1)(k+1)(k+2)`, found through the smaller cofactor. -/
def quadOK (k b : ℕ) : Bool :=
  allLt 1001 fun d =>
    if d * (b * (b - 1) * ((k + 1) * (k + 2)) / d) == b * (b - 1) * ((k + 1) * (k + 2)) then
      divOK k b d (b * (b - 1) * ((k + 1) * (k + 2)) / d) &&
        divOK k b (b * (b - 1) * ((k + 1) * (k + 2)) / d) d
    else true

/-- The affine shape: `m` divides `b(k+1)`. -/
def linOK (k b : ℕ) : Bool :=
  allLt (b * (k + 1) + 1) fun m =>
    if b * (k + 1) % m == 0 then m == 0 || (killed k m (b + 2) && killed k m (b + 1)) else true

/-- The complete finite test for one length `k`. -/
def lengthOK (k : ℕ) : Bool :=
  allLt k (fun B => killed k 0 (B + 1)) &&
  allLt (k - 1) (fun b => Nat.blt b 2 || quadOK k b) &&
  allLt (k - 2) (fun b => b == 0 || linOK k b) &&
  allLt (2 * ((k + 1) * (k + 2)) + 2) (fun m => m == 0 || killed k m 3)

lemma noT_false {k b y m d : ℕ} (hm : 1 ≤ m) {s t q : ℤ} (hs : s = 1 ∨ s = -1)
    (ht : |t| ≤ (2 + (y : ℤ)) * ((k : ℤ) + 1))
    (h : s * (d : ℤ) + (b : ℤ) * ((k : ℤ) + 2) * t + q * ((m : ℤ) - 1) = 0) :
    noT k b y m d = false := by
  by_contra hne
  rw [Bool.not_eq_false] at hne
  have htn : t.natAbs < (2 + y) * (k + 1) + 1 := by
    rw [Int.abs_eq_natAbs] at ht
    have h1 : t.natAbs ≤ (2 + y) * (k + 1) := by exact_mod_cast ht
    omega
  have h1 := allLt_apply hne t.natAbs htn
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
  obtain ⟨hA, hB⟩ := h1
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by push_cast [Nat.cast_sub hm]; ring
  -- the sum and the difference of `d` and `b(k+2)|t|`
  have hcases : (∃ r : ℤ, (d : ℤ) + b * ((k : ℤ) + 2) * t.natAbs = r * ((m : ℤ) - 1)) ∨
      (∃ r : ℤ, (d : ℤ) - b * ((k : ℤ) + 2) * t.natAbs = r * ((m : ℤ) - 1)) := by
    rcases Int.natAbs_eq t with e | e <;> rw [e] at h <;> rcases hs with rfl | rfl
    · exact Or.inl ⟨-q, by linear_combination h⟩
    · exact Or.inr ⟨q, by linear_combination -h⟩
    · exact Or.inr ⟨-q, by linear_combination h⟩
    · exact Or.inl ⟨q, by linear_combination -h⟩
  rw [← Int.abs_eq_natAbs t] at hcases
  rcases hcases with ⟨r, hr⟩ | ⟨r, hr⟩
  · apply hA
    apply Nat.mod_eq_zero_of_dvd
    have : ((m - 1 : ℕ) : ℤ) ∣ ((d + b * (k + 2) * t.natAbs : ℕ) : ℤ) := by
      rw [hm1]
      refine ⟨r, ?_⟩
      push_cast
      linear_combination hr
    exact_mod_cast this
  · apply hB
    have : (b * (k + 2) * t.natAbs) ≡ d [MOD (m - 1)] := by
      rw [Nat.modEq_iff_dvd, hm1]
      refine ⟨r, ?_⟩
      push_cast
      linear_combination hr
    exact this.symm

lemma quad_false {k b y B m : ℕ} (hm : 1 ≤ m) (hb : 2 ≤ b) (hy : y ≤ 1) (hB : B + y = b + 2)
    (hkill : killed k m B = false) (hOK : quadOK k b = true)
    (hX : b * (b - 1) * ((k + 1) * (k + 2)) < 1001 * 1001) {s t q : ℤ} (hs : s = 1 ∨ s = -1)
    (ht : |t| ≤ (2 + (y : ℤ)) * ((k : ℤ) + 1))
    (h : (b : ℤ) * ((b : ℤ) - 1) * (s * (((k : ℤ) + 1) * ((k : ℤ) + 2))) +
      (b : ℤ) * (((k : ℤ) + 2) * t) * (m : ℤ) + q * ((m : ℤ) * ((m : ℤ) - 1)) = 0) : False := by
  have hXz : ((b * (b - 1) * ((k + 1) * (k + 2)) : ℕ) : ℤ) =
      (b : ℤ) * ((b : ℤ) - 1) * (((k : ℤ) + 1) * ((k : ℤ) + 2)) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ b)]
    ring
  have hdvd : m ∣ b * (b - 1) * ((k + 1) * (k + 2)) := by
    have : (m : ℤ) ∣ ((b * (b - 1) * ((k + 1) * (k + 2)) : ℕ) : ℤ) := by
      rw [hXz]
      rcases hs with rfl | rfl
      · exact ⟨-((b : ℤ) * (((k : ℤ) + 2) * t) + q * ((m : ℤ) - 1)), by linear_combination h⟩
      · exact ⟨(b : ℤ) * (((k : ℤ) + 2) * t) + q * ((m : ℤ) - 1), by linear_combination -h⟩
    exact_mod_cast this
  obtain ⟨d, hd⟩ := hdvd
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have hred : s * (d : ℤ) + (b : ℤ) * ((k : ℤ) + 2) * t + q * ((m : ℤ) - 1) = 0 := by
    have hdz : (b : ℤ) * ((b : ℤ) - 1) * (((k : ℤ) + 1) * ((k : ℤ) + 2)) = (m : ℤ) * d := by
      rw [← hXz, hd]
      push_cast
      ring
    have h2 : (m : ℤ) * (s * (d : ℤ) + (b : ℤ) * ((k : ℤ) + 2) * t + q * ((m : ℤ) - 1)) = 0 := by
      linear_combination h - s * hdz
    exact (mul_eq_zero.mp h2).resolve_left hm0
  have hnoT := noT_false hm hs ht hred
  have hdiv : divOK k b m d = false := by
    unfold divOK
    rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl
    · rw [show b + 2 = B by omega, hkill, hnoT]
      rfl
    · rw [show b + 1 = B by omega, hkill, hnoT, Bool.or_false, Bool.and_false]
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [mul_zero] at hd
      have : 0 < b * (b - 1) * ((k + 1) * (k + 2)) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
      omega
    · exact hd0
  unfold quadOK at hOK
  rcases Nat.lt_or_ge m 1001 with hlt | hge
  · have h1 := allLt_apply hOK m hlt
    rw [hd, Nat.mul_div_cancel_left d (by omega)] at h1
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at h1
    rw [hdiv] at h1
    exact absurd h1.1 (by decide)
  · have hdlt : d < 1001 := by
      by_contra hcon
      have := Nat.mul_le_mul hge (not_lt.mp hcon)
      omega
    have h1 := allLt_apply hOK d hdlt
    rw [hd, Nat.mul_div_cancel _ hd0, mul_comm d m] at h1
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at h1
    rw [hdiv] at h1
    exact absurd h1.2 (by decide)

lemma lin_false {k b y B m : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hy : y ≤ 1) (hB : B + y = b + 2)
    (hkill : killed k m B = false) (hOK : linOK k b = true) {s t : ℤ} (hs : s = 1 ∨ s = -1)
    (h : (b : ℤ) * (s * ((k : ℤ) + 1)) + t * (m : ℤ) = 0) : False := by
  have hdvd : m ∣ b * (k + 1) := by
    have : (m : ℤ) ∣ ((b * (k + 1) : ℕ) : ℤ) := by
      push_cast
      rcases hs with rfl | rfl
      · exact ⟨-t, by linear_combination h⟩
      · exact ⟨t, by linear_combination -h⟩
    exact_mod_cast this
  have hle := Nat.le_of_dvd (Nat.mul_pos hb (Nat.succ_pos k)) hdvd
  have h1 := allLt_apply hOK m (Nat.lt_succ_of_le hle)
  rw [Nat.mod_eq_zero_of_dvd hdvd] at h1
  simp only [beq_self_eq_true, ite_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · omega
  · rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl
    · rw [show b + 2 = B by omega, hkill] at h1
      exact absurd h1.1 (by decide)
    · rw [show b + 1 = B by omega, hkill] at h1
      exact absurd h1.2 (by decide)

/-- The finite test implies the theorem for one length. -/
theorem not_homomesic_of_lengthOK {k n : ℕ} (hk : 4 ≤ k) (hk2 : k ≤ 32) (hn : k ≤ n)
    (hOK : lengthOK k = true) (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧
      adj ⟨k - 3, by omega⟩ = false ∧ adj ⟨k - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  intro hhom
  have hkill := killed_false hk hn pat adj hhom
  have hBk : blocksBefore (maskOf adj) k ≤ k := blocksBefore_le (by omega)
  have hBp : 1 ≤ blocksBefore (maskOf adj) k := blocksBefore_pos (by omega)
  unfold lengthOK at hOK
  simp only [Bool.and_eq_true] at hOK
  obtain ⟨⟨⟨h0, hQ⟩, hL⟩, hO⟩ := hOK
  rcases Nat.eq_zero_or_pos (n - k) with hz | hm
  · have h1 := allLt_apply h0 (blocksBefore (maskOf adj) k - 1) (by omega)
    rw [Nat.sub_add_cancel hBp] at h1
    rw [hz, h1] at hkill
    exact absurd hkill (by decide)
  · rcases root_equation hk (by omega) pat adj hadj hhom with
      ⟨b, y, s, t, hb, hbk, hy, hB, hs, ht, he⟩ | ⟨b, y, s, t, hb, hbk, hy, hB, hs, he⟩ | ⟨hB, hle⟩
    · have h1 := allLt_apply hQ b (by omega)
      rw [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · have := Nat.le_of_ble_eq_true h1
        omega
      · refine quad_false hm hb hy hB hkill h1 ?_ hs ht he
        have e1 : b * (b - 1) ≤ 30 * 29 := Nat.mul_le_mul (by omega) (by omega)
        have e2 : (k + 1) * (k + 2) ≤ 33 * 34 := Nat.mul_le_mul (by omega) (by omega)
        have e3 := Nat.mul_le_mul e1 e2
        omega
    · have h1 := allLt_apply hL b (by omega)
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · omega
      · exact lin_false hm hb hy hB hkill h1 hs he
    · have h1 := allLt_apply hO (n - k) (by omega)
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · omega
      · rw [hB, h1] at hkill
        exact absurd hkill (by decide)

/-! ### The lengths `20 ≤ k ≤ 32` -/

lemma lengthOK_20 : lengthOK 20 = true := by decide +kernel
lemma lengthOK_21 : lengthOK 21 = true := by decide +kernel
lemma lengthOK_22 : lengthOK 22 = true := by decide +kernel
lemma lengthOK_23 : lengthOK 23 = true := by decide +kernel
lemma lengthOK_24 : lengthOK 24 = true := by decide +kernel
lemma lengthOK_25 : lengthOK 25 = true := by decide +kernel
lemma lengthOK_26 : lengthOK 26 = true := by decide +kernel
lemma lengthOK_27 : lengthOK 27 = true := by decide +kernel
lemma lengthOK_28 : lengthOK 28 = true := by decide +kernel
lemma lengthOK_29 : lengthOK 29 = true := by decide +kernel
lemma lengthOK_30 : lengthOK 30 = true := by decide +kernel
lemma lengthOK_31 : lengthOK 31 = true := by decide +kernel
lemma lengthOK_32 : lengthOK 32 = true := by decide +kernel

/-- For every `k ≥ 20`, a single vincular pattern whose mask is not `1…101` is never homomesic. -/
theorem vincular_single_not_homomesic_of_twenty_le {k n : ℕ} (hk : 20 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧
      adj ⟨k - 3, by omega⟩ = false ∧ adj ⟨k - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  rcases Nat.lt_or_ge k 33 with h | h
  · refine not_homomesic_of_lengthOK (by omega) (by omega) hn ?_ pat adj hadj
    clear hadj hn pat adj
    interval_cases k
    · exact lengthOK_20
    · exact lengthOK_21
    · exact lengthOK_22
    · exact lengthOK_23
    · exact lengthOK_24
    · exact lengthOK_25
    · exact lengthOK_26
    · exact lengthOK_27
    · exact lengthOK_28
    · exact lengthOK_29
    · exact lengthOK_30
    · exact lengthOK_31
    · exact lengthOK_32
  · exact vincular_single_not_homomesic_of_ge h hn pat adj hadj

/-- For every `k ≥ 20`, a single classical pattern is never homomesic. -/
theorem classical_single_not_homomesic_of_twenty_le {k n : ℕ} (hk : 20 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) :=
  vincular_single_not_homomesic_of_twenty_le hk hn pat (fun _ => false) (by
    rintro ⟨-, -, h2⟩
    exact absurd h2 (by decide))

end LehmerHomomesy
