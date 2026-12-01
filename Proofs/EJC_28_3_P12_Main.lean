import Proofs.EJC_28_3_P12

/-!
# EJC 28(3) P3.12, Section 10: positive theorem, z = 0 case

Proven here: `sc (L b c M R k r) = M * k`, the `z = 0` case of `sc_eq`,
for `0 < c < b`, `gcd k b = 1`, `0 < k`, `r < k`, `R < M`, `2 ≤ M`.
The general case is `sc_eq` in `EJC_28_3_P12_General.lean`, which reuses the helpers here.
-/

namespace EJC28P12

/-! ### Values of words -/

lemma val_singleton_eq (b : ℕ) (d : Fin b) : val b [d] = d := by
  simp [val]

lemma val_append_singleton (b : ℕ) (w : List (Fin b)) (d : Fin b) :
    val b (w ++ [d]) = val b w * b + d := by
  rw [val_append, val_singleton_eq, List.length_singleton, pow_one]

lemma val_eq_ofDigits (b : ℕ) (w : List (Fin b)) :
    val b w = Nat.ofDigits b (w.map Fin.val).reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w d ih =>
    rw [val_append_singleton, ih, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
    ring

lemma val_lt_base_pow_length {b : ℕ} (hb : 2 ≤ b) (w : List (Fin b)) :
    val b w < b ^ w.length := by
  rw [val_eq_ofDigits]
  have hlen : ((w.map Fin.val).reverse).length = w.length := by simp
  rw [← hlen]
  apply Nat.ofDigits_lt_base_pow_length (by omega)
  intro x hx
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨d, _, rfl⟩ := hx
  exact d.isLt

/-- `x` reduced into `Fin b`. -/
def modFin (b : ℕ) (hb : 0 < b) (x : ℕ) : Fin b := ⟨x % b, Nat.mod_lt x hb⟩

/-- Base-`b` digits of `n`, most significant first, as a word. -/
def wordOfNat {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : List (Fin b) :=
  (Nat.digits b n).reverse.map (modFin b (by omega))

lemma map_val_wordOfNat {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (wordOfNat hb n).map Fin.val = (Nat.digits b n).reverse := by
  unfold wordOfNat
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (Nat.digits b n).reverse]
  apply List.map_congr_left
  intro x hx
  have hxb : x < b := Nat.digits_lt_base (by omega) (List.mem_reverse.mp hx)
  simp [modFin, Nat.mod_eq_of_lt hxb]

lemma val_wordOfNat {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : val b (wordOfNat hb n) = n := by
  rw [val_eq_ofDigits, map_val_wordOfNat, List.reverse_reverse, Nat.ofDigits_digits]

/-- Zero-padded word of length `s` representing `n` (valid when `n < b^s`). -/
def wordOfLen {b : ℕ} (hb : 2 ≤ b) (s n : ℕ) : List (Fin b) :=
  List.replicate (s - (wordOfNat hb n).length) (modFin b (by omega) 0) ++ wordOfNat hb n

lemma val_replicate_zero {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    val b (List.replicate k (modFin b (by omega) 0)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', val_append_singleton, ih]
    simp [modFin]

lemma wordOfLen_length {b : ℕ} (hb : 2 ≤ b) {s n : ℕ} (hn : n < b ^ s) :
    (wordOfLen hb s n).length = s := by
  unfold wordOfLen
  rw [List.length_append, List.length_replicate]
  have hle : (Nat.digits b n).length ≤ s := (Nat.digits_length_le_iff (b := b) (by omega) n).mpr hn
  have hlen : (wordOfNat hb n).length = (Nat.digits b n).length := by
    unfold wordOfNat; simp
  rw [hlen]
  omega

lemma val_wordOfLen {b : ℕ} (hb : 2 ≤ b) (s n : ℕ) : val b (wordOfLen hb s n) = n := by
  unfold wordOfLen
  rw [val_append, val_replicate_zero hb, Nat.zero_mul, Nat.zero_add, val_wordOfNat]

/-! ### Digit counts modulo M -/

/-- Number of occurrences of digit `c` in the base-`b` expansion of `n`, modulo `M`. -/
def chi (b c M : ℕ) (n : ℕ) : ℕ := (Nat.digits b n).count c % M

lemma chi_def (b c M n : ℕ) : chi b c M n = (Nat.digits b n).count c % M := rfl

lemma chi_lt (b c M : ℕ) (hM : 0 < M) (n : ℕ) : chi b c M n < M := Nat.mod_lt _ hM

lemma chi_mod (b c M n : ℕ) : chi b c M n % M = chi b c M n := by
  rw [chi_def, Nat.mod_mod]

lemma chi_zero (b c M : ℕ) : chi b c M 0 = 0 := by
  rw [chi_def, Nat.digits_zero]
  simp

lemma count_replicate_zero (c k : ℕ) (hc : c ≠ 0) : (List.replicate k 0).count c = 0 := by
  rw [List.count_replicate, if_neg]
  intro h
  have h1 : (0 == c) = true := h
  simp at h1
  omega

lemma chi_mul_pow (b c M a s : ℕ) (hb1 : 1 < b) (ha : 0 < a) (hc : c ≠ 0) :
    chi b c M (a * b ^ s) = chi b c M a := by
  have hd : Nat.digits b (a * b ^ s) = List.replicate s 0 ++ Nat.digits b a := by
    rw [mul_comm a, Nat.digits_base_pow_mul hb1 ha]
  rw [chi_def, chi_def, hd, List.count_append, count_replicate_zero c s hc, Nat.zero_add]

/-- Block additivity: the digit count of `a * b^s + u` is the sum of the two blocks mod `M`. -/
lemma chi_add (b c M a u s : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hu : u < b ^ s) :
    chi b c M (a * b ^ s + u) = (chi b c M a + chi b c M u) % M := by
  have hb1 : 1 < b := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.zero_mul, Nat.zero_add, chi_zero, Nat.zero_add, chi_mod]
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · rw [Nat.add_zero, chi_mul_pow b c M a s hb1 ha hc, chi_zero, Nat.add_zero, chi_mod]
  · have hlen : (Nat.digits b u).length ≤ s := (Nat.digits_length_le_iff hb1 u).mpr hu
    have hd := Nat.digits_append_zeroes_append_digits (b := b)
      (k := s - (Nat.digits b u).length) (m := a) (n := u) hb1 ha
    rw [show (Nat.digits b u).length + (s - (Nat.digits b u).length) = s by omega] at hd
    rw [Nat.add_comm u, mul_comm (b ^ s) a] at hd
    have hcnt : (Nat.digits b (a * b ^ s + u)).count c =
        (Nat.digits b u).count c + (Nat.digits b a).count c := by
      rw [← hd, List.count_append, List.count_append, count_replicate_zero c _ hc, Nat.add_zero]
    rw [chi_def, chi_def, chi_def, hcnt,
      Nat.add_mod (List.count c (Nat.digits b u)) (List.count c (Nat.digits b a)) M,
      Nat.add_comm (List.count c (Nat.digits b u) % M)]

/-- Splitting `n * t + u` along `k`, with `n = k * (n / k) + n % k`. -/
lemma split_mod_div (n k t u : ℕ) (hk : 0 < k) :
    (n * t + u) % k = ((n % k) * t + u) % k ∧
    (n * t + u) / k = (n / k) * t + ((n % k) * t + u) / k := by
  have h : n * t + u = ((n % k) * t + u) + k * ((n / k) * t) := by
    conv_lhs => rw [← Nat.div_add_mod n k]
    ring
  rw [h]
  exact ⟨Nat.add_mul_mod_self_left _ _ _, by rw [Nat.add_mul_div_left _ _ hk]; exact Nat.add_comm _ _⟩

/-- Membership criterion for `L` when `k = m`: the left quotient is governed by the
pair `(val w % k, chi (val w / k))`. -/
lemma mem_crit (b c M R k r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hk : 0 < k) (hr : r < k)
    (w v : List (Fin b)) :
    w ++ v ∈ L b c M R k r ↔
      ((val b w % k) * b ^ v.length + val b v) % k = r ∧
      (chi b c M (val b w / k) + chi b c M (((val b w % k) * b ^ v.length + val b v) / k)) % M = R := by
  have hb1 : 1 < b := by omega
  have hu : val b v < b ^ v.length := val_lt_base_pow_length hb v
  have hj : val b w % k < k := Nat.mod_lt _ hk
  have h1 : b ^ v.length * (val b w % k + 1) ≤ b ^ v.length * k := Nat.mul_le_mul_left _ hj
  have h2 : b ^ v.length * (val b w % k + 1) = (val b w % k) * b ^ v.length + b ^ v.length := by
    ring
  have hX : (val b w % k) * b ^ v.length + val b v < b ^ v.length * k := by omega
  have hY : ((val b w % k) * b ^ v.length + val b v) / k < b ^ v.length :=
    (Nat.div_lt_iff_lt_mul hk).2 hX
  rw [mem_L_state b c M R k r hk hr, val_append]
  obtain ⟨e1, e2⟩ := split_mod_div (val b w) k (b ^ v.length) (val b v) hk
  rw [e1, e2, ← chi_def, chi_add b c M (val b w / k) _ v.length hb hc hY]

lemma quot_det (b c M R k r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hk : 0 < k) (hr : r < k)
    (w w' : List (Fin b)) (h1 : val b w % k = val b w' % k)
    (h2 : chi b c M (val b w / k) = chi b c M (val b w' / k)) (v : List (Fin b)) :
    w ++ v ∈ L b c M R k r ↔ w' ++ v ∈ L b c M R k r := by
  rw [mem_crit b c M R k r hb hc hk hr w v, mem_crit b c M R k r hb hc hk hr w' v, h1, h2]

lemma quot_eq (b c M R k r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hk : 0 < k) (hr : r < k)
    (w w' : List (Fin b)) (h1 : val b w % k = val b w' % k)
    (h2 : chi b c M (val b w / k) = chi b c M (val b w' / k)) :
    {v | w ++ v ∈ L b c M R k r} = {v | w' ++ v ∈ L b c M R k r} := by
  ext v
  exact quot_det b c M R k r hb hc hk hr w w' h1 h2 v

/-! ### Numbers with `t` digits all equal to `c` -/

/-- `ell b c t` is the base-`b` number whose `t` digits are all `c`. -/
def ell (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => ell b c t * b + c

lemma chi_digit (b c M : ℕ) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M) : chi b c M c = 1 := by
  have h1 : (Nat.digits b c).count c = 1 := by
    rw [Nat.digits_of_lt b c hc hcb]
    simp
  rw [chi_def, h1]
  exact Nat.mod_eq_of_lt (by omega)

lemma ell_chi (b c M : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M) (t : ℕ) :
    chi b c M (ell b c t) = t % M := by
  induction t with
  | zero => simp [ell, chi_zero]
  | succ t ih =>
    have h := chi_add b c M (ell b c t) c 1 hb hc (by rw [pow_one]; exact hcb)
    rw [pow_one] at h
    show chi b c M (ell b c t * b + c) = (t + 1) % M
    rw [h, ih, chi_digit b c M hc hcb hM, Nat.mod_add_mod]

lemma ell_lt (b c : ℕ) (hb : 2 ≤ b) (hcb : c < b) (t : ℕ) : ell b c t < b ^ t := by
  induction t with
  | zero => simp [ell]
  | succ t ih =>
    have ih' : ell b c t + 1 ≤ b ^ t := ih
    show ell b c t * b + c < b ^ (t + 1)
    calc ell b c t * b + c < ell b c t * b + b := by omega
      _ = (ell b c t + 1) * b := by ring
      _ ≤ b ^ t * b := Nat.mul_le_mul_right b ih'
      _ = b ^ (t + 1) := by ring

/-! ### Arithmetic: a block of length `b^M` and a window of length `2 b^M` -/

lemma exists_block (lo Q : ℕ) (hQ : 0 < Q) : ∃ A, lo ≤ Q * A ∧ Q * A < lo + Q := by
  obtain ⟨A, hA⟩ : ∃ A, A = (lo + Q - 1) / Q := ⟨_, rfl⟩
  have h1 : Q * A + (lo + Q - 1) % Q = lo + Q - 1 := by
    rw [hA]; exact Nat.div_add_mod _ _
  have h2 : (lo + Q - 1) % Q < Q := Nat.mod_lt _ hQ
  exact ⟨A, by omega, by omega⟩

/-- Every residue of `chi` is attained inside any window of length `2 b^M`. -/
lemma window_chi (b c M : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M)
    (lo y : ℕ) (hy : y < M) :
    ∃ d, lo ≤ d ∧ d < lo + 2 * b ^ M ∧ chi b c M d = y := by
  obtain ⟨A, hA1, hA2⟩ := exists_block lo (b ^ M) (pow_pos (by omega) M)
  have hA1' : lo ≤ A * b ^ M := by rw [Nat.mul_comm]; exact hA1
  have hA2' : A * b ^ M < lo + b ^ M := by rw [Nat.mul_comm]; exact hA2
  have hAchi : chi b c M A < M := chi_lt b c M (by omega) A
  obtain ⟨t, ht⟩ : ∃ t, t = if chi b c M A ≤ y then y - chi b c M A else y + M - chi b c M A :=
    ⟨_, rfl⟩
  have htM : t < M := by
    rw [ht]; split_ifs <;> omega
  have hsum : (chi b c M A + t) % M = y := by
    rw [ht]
    split_ifs with h
    · rw [show chi b c M A + (y - chi b c M A) = y by omega]
      exact Nat.mod_eq_of_lt hy
    · rw [show chi b c M A + (y + M - chi b c M A) = y + M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hy
  have hlt : ell b c t < b ^ M :=
    lt_of_lt_of_le (ell_lt b c hb hcb t) (Nat.pow_le_pow_right (by omega) htM.le)
  have hchi : chi b c M (A * b ^ M + ell b c t) = y := by
    rw [chi_add b c M A (ell b c t) M hb hc hlt, ell_chi b c M hb hc hcb hM,
      Nat.mod_eq_of_lt htM]
    exact hsum
  exact ⟨A * b ^ M + ell b c t, by omega, by omega, hchi⟩

lemma eq_of_mod_eq (k B u j j' r : ℕ) (hk : 0 < k) (hcop : Nat.Coprime k B) (hj : j < k)
    (hj' : j' < k) (h1 : (j * B + u) % k = r) (h2 : (j' * B + u) % k = r) : j = j' := by
  have h3 : j * B + u ≡ j' * B + u [MOD k] := h1.trans h2.symm
  have h4 : j * B ≡ j' * B [MOD k] := Nat.ModEq.add_right_cancel' u h3
  have h5 : B * j ≡ B * j' [MOD k] := by
    rw [Nat.mul_comm B j, Nat.mul_comm B j']; exact h4
  have h6 : j ≡ j' [MOD k] := Nat.ModEq.cancel_left_of_coprime hcop h5
  unfold Nat.ModEq at h6
  rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h6

/-- Suffix existence: for a prefix with invariant `(j, x)`, some suffix is accepted
and `j`, `x` are forced by the acceptance condition. -/
lemma exists_suffix (b c M R k r j x : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hr : r < k) (hj : j < k) (hx : x < M) :
    ∃ s u, u < b ^ s ∧ (j * b ^ s + u) % k = r ∧
      (x + chi b c M ((j * b ^ s + u) / k)) % M = R ∧ k ≤ s := by
  obtain ⟨y, hy, hxy⟩ : ∃ y, y < M ∧ (x + y) % M = R := by
    by_cases h : x ≤ R
    · refine ⟨R - x, by omega, ?_⟩
      rw [show x + (R - x) = R by omega]
      exact Nat.mod_eq_of_lt hR
    · refine ⟨R + M - x, by omega, ?_⟩
      rw [show x + (R + M - x) = R + M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hR
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * (k * b ^ M) + 2 * k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b ^ s := ⟨_, rfl⟩
  have hsB : s < B := by rw [hB]; exact Nat.lt_pow_self (by omega)
  obtain ⟨lo, hlo1, hlo2⟩ := exists_block (j * B) k hk
  obtain ⟨d, hd1, hd2, hdchi⟩ := window_chi b c M hb hc hcb hM lo y hy
  have hkd : k * lo ≤ k * d := Nat.mul_le_mul_left k hd1
  have hkd1 : k * (d + 1) ≤ k * lo + 2 * (k * b ^ M) := by
    have h := Nat.mul_le_mul_left k (show d + 1 ≤ lo + 2 * b ^ M by omega)
    have e : k * (lo + 2 * b ^ M) = k * lo + 2 * (k * b ^ M) := by ring
    rw [e] at h
    exact h
  have hkd2 : k * (d + 1) = k * d + k := by ring
  obtain ⟨u, hu⟩ : ∃ u, u = k * d + r - j * B := ⟨_, rfl⟩
  have hjB : j * B ≤ k * d + r := by omega
  have hsum : j * B + u = k * d + r := by omega
  have hu' : u < B := by omega
  refine ⟨s, u, by rw [← hB]; exact hu', ?_, ?_, by omega⟩
  · rw [← hB, hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · rw [← hB, hsum, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, add_zero, hdchi]
    exact hxy

/-! ### Left quotient family, the invariant, and the two bounds -/

/-- Left quotient family of `L` at a prefix `w`. -/
def fam (b c M R k r : ℕ) (w : List (Fin b)) : Set (List (Fin b)) :=
  {v | w ++ v ∈ L b c M R k r}

lemma sc_eq_card (b c M R k r : ℕ) :
    sc (L b c M R k r) = Nat.card (Set.range (fam b c M R k r)) := rfl

/-- Invariant of a prefix `w` at level `k`: `val w % k` and `chi (val w / k)`. -/
def key (b c M k : ℕ) (hk : 0 < k) (hM : 0 < M) (w : List (Fin b)) : Fin k × Fin M :=
  (⟨val b w % k, Nat.mod_lt _ hk⟩, ⟨chi b c M (val b w / k), chi_lt b c M hM _⟩)

lemma fam_eq_of_key (b c M R k r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hk : 0 < k) (hr : r < k)
    (hM : 0 < M) (w w' : List (Fin b)) (h : key b c M k hk hM w = key b c M k hk hM w') :
    fam b c M R k r w = fam b c M R k r w' := by
  have h1 : val b w % k = val b w' % k := congrArg (fun p : Fin k × Fin M => (p.1 : ℕ)) h
  have h2 : chi b c M (val b w / k) = chi b c M (val b w' / k) :=
    congrArg (fun p : Fin k × Fin M => (p.2 : ℕ)) h
  exact quot_eq b c M R k r hb hc hk hr w w' h1 h2

/-- Upper bound: the family is finite with at most `k * M` members. -/
lemma fam_finite_card (b c M R k r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hk : 0 < k) (hr : r < k)
    (hM : 2 ≤ M) :
    Finite (Set.range (fam b c M R k r)) ∧ Nat.card (Set.range (fam b c M R k r)) ≤ k * M := by
  have hM0 : 0 < M := by omega
  let φ : Set.range (fam b c M R k r) → Fin k × Fin M :=
    fun S => key b c M k hk hM0 (Classical.choose S.2)
  have hφ : Function.Injective φ := by
    intro S T hST
    apply Subtype.ext
    have hS : fam b c M R k r (Classical.choose S.2) = S.1 := Classical.choose_spec S.2
    have hT : fam b c M R k r (Classical.choose T.2) = T.1 := Classical.choose_spec T.2
    exact hS.symm.trans ((fam_eq_of_key b c M R k r hb hc hk hr hM0 _ _ hST).trans hT)
  refine ⟨Finite.of_injective φ hφ, ?_⟩
  have h := Nat.card_le_card_of_injective φ hφ
  simpa [Nat.card_prod] using h

/-- Representative of the pair `p = (j, x)`: the number `j + k * ell x`. -/
def rep (b c M k : ℕ) (hb : 2 ≤ b) (p : Fin k × Fin M) : List (Fin b) :=
  wordOfNat hb (p.1.val + k * ell b c p.2.val)

lemma rep_mod (b c M k : ℕ) (hb : 2 ≤ b) (p : Fin k × Fin M) :
    val b (rep b c M k hb p) % k = p.1.val := by
  unfold rep
  rw [val_wordOfNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]

lemma rep_div (b c M k : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M) (hk : 0 < k)
    (p : Fin k × Fin M) :
    chi b c M (val b (rep b c M k hb p) / k) = p.2.val := by
  unfold rep
  rw [val_wordOfNat, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt p.1.isLt, zero_add,
    ell_chi b c M hb hc hcb hM, Nat.mod_eq_of_lt p.2.isLt]

lemma mem_fam_rep (b c M R k r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hk : 0 < k) (hr : r < k)
    (hcb : c < b) (hM : 2 ≤ M) (p : Fin k × Fin M) (v : List (Fin b)) :
    v ∈ fam b c M R k r (rep b c M k hb p) ↔
      (p.1.val * b ^ v.length + val b v) % k = r ∧
      (p.2.val + chi b c M ((p.1.val * b ^ v.length + val b v) / k)) % M = R := by
  show rep b c M k hb p ++ v ∈ L b c M R k r ↔ _
  rw [mem_crit b c M R k r hb hc hk hr (rep b c M k hb p) v, rep_mod b c M k hb p,
    rep_div b c M k hb hc hcb hM hk p]

/-- Pairs `(j, x)` are separated by the left quotients of their representatives. -/
lemma rep_inj (b c M R k r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k)
    (p q : Fin k × Fin M)
    (h : fam b c M R k r (rep b c M k hb p) = fam b c M R k r (rep b c M k hb q)) : p = q := by
  obtain ⟨j, x⟩ := p
  obtain ⟨j', x'⟩ := q
  obtain ⟨s, u, hu, hmod, hacc, -⟩ :=
    exists_suffix b c M R k r j.val x.val hb hc hcb hM hR hk hr j.isLt x.isLt
  obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen hb s u := ⟨_, rfl⟩
  have hvval : val b v = u := by rw [hv]; exact val_wordOfLen hb s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length hb hu
  have hP : v ∈ fam b c M R k r (rep b c M k hb (j, x)) := by
    rw [mem_fam_rep b c M R k r hb hc hk hr hcb hM, hvlen, hvval]
    exact ⟨hmod, hacc⟩
  have hQ : v ∈ fam b c M R k r (rep b c M k hb (j', x')) := by
    rw [← h]; exact hP
  rw [mem_fam_rep b c M R k r hb hc hk hr hcb hM, hvlen, hvval] at hQ
  obtain ⟨hmodQ, haccQ⟩ := hQ
  have hjj : j.val = j'.val :=
    eq_of_mod_eq k (b ^ s) u j.val j'.val r hk (Nat.Coprime.pow_right s hkb) j.isLt j'.isLt
      hmod hmodQ
  rw [← hjj] at haccQ
  have hxx : x.val = x'.val := by
    have h6 : x.val + chi b c M ((j.val * b ^ s + u) / k) ≡
        x'.val + chi b c M ((j.val * b ^ s + u) / k) [MOD M] := by
      unfold Nat.ModEq; rw [hacc, haccQ]
    have h7 := Nat.ModEq.add_right_cancel' _ h6
    unfold Nat.ModEq at h7
    rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt] at h7
  exact Prod.ext (Fin.ext hjj) (Fin.ext hxx)

/-- Lower bound: the `k * M` representatives give pairwise distinct left quotients. -/
lemma card_lower (b c M R k r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k)
    (hfin : Finite (Set.range (fam b c M R k r))) :
    k * M ≤ Nat.card (Set.range (fam b c M R k r)) := by
  haveI := hfin
  have hinj : Function.Injective (fun p : Fin k × Fin M =>
      (⟨fam b c M R k r (rep b c M k hb p), rep b c M k hb p, rfl⟩ :
        Set.range (fam b c M R k r))) := by
    intro p q hpq
    exact rep_inj b c M R k r hb hc hcb hM hR hk hkb hr p q (congrArg Subtype.val hpq)
  have h := Nat.card_le_card_of_injective _ hinj
  have hcard : Nat.card (Fin k × Fin M) = k * M := by simp [Nat.card_prod]
  rw [hcard] at h
  exact h

/-! ### Main results -/

/-- The `z = 0` case of the positive theorem: `sc (L b c M R k r) = M * k`. -/
theorem sc_L_z0 (b c M R k r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k) :
    sc (L b c M R k r) = M * k := by
  obtain ⟨hfin, hup⟩ := fam_finite_card b c M R k r hb hc hk hr hM
  have hlow := card_lower b c M R k r hb hc hcb hM hR hk hkb hr hfin
  rw [sc_eq_card, Nat.mul_comm M k]
  exact le_antisymm hup hlow

/-- The statement of `sc_eq` restricted to `z = 0`. -/
theorem sc_eq_z0 (b c M R k r : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k * b ^ 0) :
    sc (L b c M R (k * b ^ 0) r) = M * k + 0 := by
  have hr' : r < k := by simpa using hr
  simp only [pow_zero, mul_one, add_zero]
  exact sc_L_z0 b c M R k r hb (by omega) hcb hM hR hk hkb hr'

/-- `conjecture_prime_base` in the case `q ∤ m` (so the exponent is `0`). -/
theorem conjecture_prime_base_of_not_dvd (q c M R m r : ℕ) (hq : q.Prime) (hc0 : 0 < c)
    (hcq : c < q) (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m) (hndvd : ¬ q ∣ m) :
    sc (L q c M R m r) = M * (m / q ^ (m.factorization q)) + m.factorization q := by
  have hf : m.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  have hcop : Nat.Coprime m q := ((Nat.Prime.coprime_iff_not_dvd hq).2 hndvd).symm
  rw [hf, pow_zero, Nat.div_one, add_zero]
  exact sc_L_z0 q c M R m r hq.two_le (by omega) hcq hM hR hm hcop hr

end EJC28P12
