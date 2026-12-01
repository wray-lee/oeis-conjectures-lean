import Proofs.EJC_28_3_P12_Main
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# EJC 28(3) P3.12, Section 10: the general positive theorem

For `m = k * b^z` with `gcd k b = 1`, a nonzero digit `c`, `2 ≤ M`, `R < M` and `r < m`,
the left quotients of `0* rep_b(m X + r)` number exactly `M * k + z`.

Proof outline (all on prefix values `N = val w`):
* suffixes of length `≥ z` are decided by `(N % k, chi (N / k))` (`long_iff`);
* a suffix of length `l < z` can only be accepted if its value is `r % b^l` (`short_eq`);
  write `P N l` for "the padded word of `r % b^l` is accepted after `N`";
* if `α` is the least `l < z` with `P N l`, the whole quotient depends only on `α` (`alpha_iff`).
This gives at most `z + k * M` quotients. Representatives for every class, separated by
explicit suffixes, give the matching lower bound; their existence uses a counting argument
(`avoid`).
-/

namespace EJC28P12

open Finset

/-- `N` lies in `m X + r` (for `r < m`). -/
def inT (b c M R m r N : ℕ) : Prop := N % m = r ∧ chi b c M (N / m) = R

lemma mem_L_inT (b c M R m r : ℕ) (hm : 0 < m) (hr : r < m) (w : List (Fin b)) :
    w ∈ L b c M R m r ↔ inT b c M R m r (val b w) := by
  rw [mem_L_state b c M R m r hm hr]
  exact Iff.rfl

lemma mem_append_iff (b c M R m r : ℕ) (hm : 0 < m) (hr : r < m) (w v : List (Fin b)) :
    w ++ v ∈ L b c M R m r ↔ inT b c M R m r (val b w * b ^ v.length + val b v) := by
  rw [mem_L_inT b c M R m r hm hr, val_append]

/-! ### Splitting lemmas -/

lemma inT_split (b c M R m r Y s D : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hm : 0 < m)
    (hD : D < m * b ^ s) :
    inT b c M R m r (m * (Y * b ^ s) + D) ↔
      D % m = r ∧ (chi b c M Y + chi b c M (D / m)) % M = R := by
  have hDm : D / m < b ^ s := (Nat.div_lt_iff_lt_mul hm).2 (by rw [Nat.mul_comm]; exact hD)
  unfold inT
  rw [Nat.mul_add_mod, Nat.mul_add_div hm, chi_add b c M Y (D / m) s hb hc hDm]

/-- A short suffix (length `≤ z`) can only be accepted if its value is `r % b^l`. -/
lemma short_eq (b c M R k z r n l e : ℕ) (hl : l ≤ z) (he : e < b ^ l)
    (h : inT b c M R (k * b ^ z) r (n * b ^ l + e)) : e = r % b ^ l := by
  have hdvd : b ^ l ∣ k * b ^ z := Dvd.dvd.mul_left (pow_dvd_pow b hl) k
  have h1 := Nat.mod_mod_of_dvd (n * b ^ l + e) hdvd
  rw [h.1] at h1
  rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]

/-- Long suffixes are decided by `(n % k, chi (n / k))`. -/
lemma long_iff (b c M R k z r n l e : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hk : 0 < k) (hl : z ≤ l)
    (he : e < b ^ l) :
    inT b c M R (k * b ^ z) r (n * b ^ l + e) ↔
      ((n % k) * b ^ l + e) % (k * b ^ z) = r ∧
      (chi b c M (n / k) + chi b c M (((n % k) * b ^ l + e) / (k * b ^ z))) % M = R := by
  have hpow : b ^ l = b ^ z * b ^ (l - z) := by rw [← pow_add, Nat.add_sub_cancel' hl]
  have hm : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos (by omega) z)
  have hj : n % k < k := Nat.mod_lt _ hk
  have hD : (n % k) * b ^ l + e < k * b ^ z * b ^ (l - z) := by
    have h1 : (n % k + 1) * b ^ l ≤ k * b ^ l := Nat.mul_le_mul_right _ hj
    have h2 : (n % k + 1) * b ^ l = n % k * b ^ l + b ^ l := by ring
    have h3 : k * b ^ z * b ^ (l - z) = k * b ^ l := by rw [hpow]; ring
    omega
  have hN : n * b ^ l + e = k * b ^ z * (n / k * b ^ (l - z)) + ((n % k) * b ^ l + e) := by
    have h0 : n * b ^ l = (k * (n / k) + n % k) * (b ^ z * b ^ (l - z)) := by
      rw [Nat.div_add_mod n k, ← hpow]
    rw [h0, hpow]; ring
  rw [hN, inT_split b c M R (k * b ^ z) r (n / k) (l - z) _ hb hc hm hD]

/-- `P N l`: the suffix of value `r % b^l` and length `l` is accepted after `N`. -/
def P (b c M R k z r N l : ℕ) : Prop := inT b c M R (k * b ^ z) r (N * b ^ l + r % b ^ l)

/-- Once `P n α` holds (`α ≤ z`), every suffix of length `≥ α` is decided by `α` alone. -/
lemma alpha_iff (b c M R k z r n α l e : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hk : 0 < k)
    (hr : r < k * b ^ z) (hαz : α ≤ z) (hαl : α ≤ l) (he : e < b ^ l)
    (hP : P b c M R k z r n α) :
    inT b c M R (k * b ^ z) r (n * b ^ l + e) ↔
      ((r / b ^ α) * b ^ l + e) % (k * b ^ z) = r ∧
      (R + chi b c M (((r / b ^ α) * b ^ l + e) / (k * b ^ z))) % M = R := by
  have hm : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos (by omega) z)
  obtain ⟨hP1, hP2⟩ := hP
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n * b ^ α + r % b ^ α) / (k * b ^ z) := ⟨_, rfl⟩
  rw [← hY] at hP2
  have e1 : k * b ^ z * Y + r = n * b ^ α + r % b ^ α := by
    have := Nat.div_add_mod (n * b ^ α + r % b ^ α) (k * b ^ z)
    rw [hP1, ← hY] at this; exact this
  have e2 : b ^ α * (r / b ^ α) + r % b ^ α = r := Nat.div_add_mod r (b ^ α)
  have e3 : n * b ^ α = k * b ^ z * Y + r / b ^ α * b ^ α := by linarith
  have hpl : b ^ l = b ^ α * b ^ (l - α) := by rw [← pow_add, Nat.add_sub_cancel' hαl]
  have hz : b ^ z = b ^ (z - α) * b ^ α := by rw [← pow_add, Nat.sub_add_cancel hαz]
  have hN : n * b ^ l + e = k * b ^ z * (Y * b ^ (l - α)) + (r / b ^ α * b ^ l + e) := by
    have h0 : n * b ^ l = (k * b ^ z * Y + r / b ^ α * b ^ α) * b ^ (l - α) := by
      rw [← e3, hpl]; ring
    rw [h0, hpl]; ring
  have hq : r / b ^ α < k * b ^ (z - α) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) α)]
    calc r < k * b ^ z := hr
      _ = k * b ^ (z - α) * b ^ α := by rw [hz]; ring
  have hD : r / b ^ α * b ^ l + e < k * b ^ z * b ^ (l - α) := by
    have h1 : (r / b ^ α + 1) * b ^ l ≤ k * b ^ (z - α) * b ^ l := Nat.mul_le_mul_right _ hq
    have h2 : (r / b ^ α + 1) * b ^ l = r / b ^ α * b ^ l + b ^ l := by ring
    have h3 : k * b ^ (z - α) * b ^ l = k * b ^ z * b ^ (l - α) := by rw [hz, hpl]; ring
    omega
  rw [hN, inT_split b c M R (k * b ^ z) r Y (l - α) _ hb hc hm hD, hP2]

/-- `P n β` pins `n` modulo `k * b^(z - β)`. -/
lemma modP (b c M R k z r n β : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hβ : β ≤ z)
    (hP : P b c M R k z r n β) :
    n % (k * b ^ (z - β)) = r / b ^ β := by
  have hz : b ^ z = b ^ (z - β) * b ^ β := by rw [← pow_add, Nat.sub_add_cancel hβ]
  have hB : 0 < b ^ β := pow_pos (by omega) β
  have hKpos : 0 < k * b ^ (z - β) := Nat.mul_pos hk (pow_pos (by omega) _)
  have hm : k * b ^ z = k * b ^ (z - β) * b ^ β := by rw [hz]; ring
  have hq : n % (k * b ^ (z - β)) < k * b ^ (z - β) := Nat.mod_lt _ hKpos
  have hrb : r % b ^ β < b ^ β := Nat.mod_lt _ hB
  have hD : n % (k * b ^ (z - β)) * b ^ β + r % b ^ β < k * b ^ (z - β) * b ^ β := by
    have h1 : (n % (k * b ^ (z - β)) + 1) * b ^ β ≤ k * b ^ (z - β) * b ^ β :=
      Nat.mul_le_mul_right _ hq
    have h2 : (n % (k * b ^ (z - β)) + 1) * b ^ β = n % (k * b ^ (z - β)) * b ^ β + b ^ β := by
      ring
    omega
  have hsplit : n * b ^ β + r % b ^ β = k * b ^ (z - β) * b ^ β * (n / (k * b ^ (z - β))) +
      (n % (k * b ^ (z - β)) * b ^ β + r % b ^ β) := by
    have h0 : n = k * b ^ (z - β) * (n / (k * b ^ (z - β))) + n % (k * b ^ (z - β)) :=
      (Nat.div_add_mod n _).symm
    conv_lhs => rw [h0]
    ring
  have h1 := hP.1
  rw [hm, hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hD] at h1
  have e2 : b ^ β * (r / b ^ β) + r % b ^ β = r := Nat.div_add_mod r (b ^ β)
  have h3 : n % (k * b ^ (z - β)) * b ^ β = r / b ^ β * b ^ β := by linarith
  exact Nat.eq_of_mul_eq_mul_right hB h3

/-! ### Small arithmetic helpers -/

lemma mod_mul_add (K Y o B : ℕ) (hB : 0 < B) (ho : o < K) :
    (K * Y + o) % (K * B) = K * (Y % B) + o := by
  have h1 : K * Y + o = K * B * (Y / B) + (K * (Y % B) + o) := by
    have h0 : Y = B * (Y / B) + Y % B := (Nat.div_add_mod Y B).symm
    conv_lhs => rw [h0]
    ring
  have h2 : K * (Y % B) + o < K * B := by
    have h3 : K * (Y % B + 1) ≤ K * B := Nat.mul_le_mul_left K (Nat.mod_lt _ hB)
    have h4 : K * (Y % B + 1) = K * (Y % B) + K := by ring
    omega
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]

lemma mod_low (b A τ n β : ℕ) (hβ : β ≤ n) :
    (A * b ^ n + τ) % b ^ (n - β) = τ % b ^ (n - β) := by
  have h : A * b ^ n = b ^ (n - β) * (A * b ^ β) := by
    rw [show b ^ n = b ^ (n - β) * b ^ β by rw [← pow_add, Nat.sub_add_cancel hβ]]; ring
  rw [h, Nat.add_comm, Nat.add_mul_mod_self_left]

lemma exists_add_mod (M a x : ℕ) (hx : x < M) : ∃ t, t < M ∧ (t + a % M) % M = x := by
  have ha : a % M < M := Nat.mod_lt _ (by omega)
  by_cases h : a % M ≤ x
  · exact ⟨x - a % M, by omega, by rw [show x - a % M + a % M = x by omega]; exact Nat.mod_eq_of_lt hx⟩
  · refine ⟨x + M - a % M, by omega, ?_⟩
    rw [show x + M - a % M + a % M = x + M by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hx

/-- A number below `b^n` whose low blocks avoid prescribed values: there are at most
`∑_{β<n} b^β < b^n` bad candidates. -/
lemma geom_lt (b n : ℕ) (hb : 2 ≤ b) : ∑ i ∈ range n, b ^ i < b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have : b ^ n * 2 ≤ b ^ n * b := Nat.mul_le_mul_left _ hb
    omega

lemma avoid (b n K o : ℕ) (hb : 2 ≤ b) (hK : 0 < K) (ρ : ℕ → ℕ) :
    ∃ τ, τ < b ^ n ∧ ∀ β < n, K * (τ % b ^ (n - β)) + o ≠ ρ β := by
  classical
  let bad : ℕ → Finset ℕ := fun β =>
    (range (b ^ n)).filter (fun τ => K * (τ % b ^ (n - β)) + o = ρ β)
  have hcard : ∀ β ∈ range n, (bad β).card ≤ b ^ β := by
    intro β hβ
    have hβn : β < n := mem_range.mp hβ
    have hpow : b ^ n = b ^ β * b ^ (n - β) := by rw [← pow_add, Nat.add_sub_cancel' hβn.le]
    have hpos : 0 < b ^ (n - β) := pow_pos (by omega) _
    calc (bad β).card ≤ (range (b ^ β)).card := by
          apply card_le_card_of_injOn (fun τ => τ / b ^ (n - β))
          · intro τ hτ
            have hτ' : τ ∈ bad β := hτ
            simp only [bad, mem_filter, mem_range] at hτ'
            show τ / b ^ (n - β) ∈ range (b ^ β)
            rw [mem_range, Nat.div_lt_iff_lt_mul hpos, ← hpow]
            exact hτ'.1
          · intro τ1 h1 τ2 h2 h12
            have h1' : τ1 ∈ bad β := h1
            have h2' : τ2 ∈ bad β := h2
            simp only [bad, mem_filter, mem_range] at h1' h2'
            have hmod : τ1 % b ^ (n - β) = τ2 % b ^ (n - β) := by
              have := h1'.2.trans h2'.2.symm
              exact Nat.eq_of_mul_eq_mul_left hK (by omega)
            have hdiv : τ1 / b ^ (n - β) = τ2 / b ^ (n - β) := h12
            rw [← Nat.div_add_mod τ1 (b ^ (n - β)), ← Nat.div_add_mod τ2 (b ^ (n - β)), hmod, hdiv]
      _ = b ^ β := card_range _
  have hU : ((range n).biUnion bad).card < (range (b ^ n)).card := by
    calc ((range n).biUnion bad).card ≤ ∑ β ∈ range n, (bad β).card := card_biUnion_le
      _ ≤ ∑ β ∈ range n, b ^ β := sum_le_sum hcard
      _ < b ^ n := geom_lt b n hb
      _ = (range (b ^ n)).card := (card_range _).symm
  obtain ⟨τ, hτ, hτU⟩ := exists_mem_notMem_of_card_lt_card hU
  refine ⟨τ, mem_range.mp hτ, fun β hβ heq => hτU ?_⟩
  rw [mem_biUnion]
  exact ⟨β, mem_range.mpr hβ, by simp only [bad, mem_filter]; exact ⟨hτ, heq⟩⟩

/-- Build a number `ell t * b^n + τ` with prescribed `chi`. -/
lemma chi_pad (b c M n τ x : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M)
    (hτ : τ < b ^ n) (hx : x < M) :
    ∃ A, chi b c M (A * b ^ n + τ) = x := by
  obtain ⟨t, htM, ht⟩ := exists_add_mod M (chi b c M τ) x hx
  refine ⟨ell b c t, ?_⟩
  rw [chi_add b c M _ τ n hb hc hτ, ell_chi b c M hb hc hcb hM, Nat.mod_eq_of_lt htM]
  rw [chi_mod] at ht
  exact ht

/-! ### Representatives -/

/-- A representative of the class `α < z`: `P` holds at `α` and fails below. -/
lemma exists_repA (b c M R k z r α : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hr : r < k * b ^ z) (hα : α < z) :
    ∃ N, P b c M R k z r N α ∧ ∀ β < α, ¬ P b c M R k z r N β := by
  have hz : b ^ z = b ^ (z - α) * b ^ α := by rw [← pow_add, Nat.sub_add_cancel hα.le]
  have hK : 0 < k * b ^ (z - α) := Nat.mul_pos hk (pow_pos (by omega) _)
  have ho : r / b ^ α < k * b ^ (z - α) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) α)]
    calc r < k * b ^ z := hr
      _ = k * b ^ (z - α) * b ^ α := by rw [hz]; ring
  obtain ⟨τ, hτ, hav⟩ := avoid b α (k * b ^ (z - α)) (r / b ^ α) hb hK (fun β => r / b ^ β)
  obtain ⟨A, hA⟩ := chi_pad b c M α τ R hb hc hcb hM hτ hR
  refine ⟨k * b ^ (z - α) * (A * b ^ α + τ) + r / b ^ α, ?_, ?_⟩
  · have hm : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos (by omega) z)
    have e2 : b ^ α * (r / b ^ α) + r % b ^ α = r := Nat.div_add_mod r (b ^ α)
    have hval : (k * b ^ (z - α) * (A * b ^ α + τ) + r / b ^ α) * b ^ α + r % b ^ α =
        k * b ^ z * (A * b ^ α + τ) + r := by
      have h' : (k * b ^ (z - α) * (A * b ^ α + τ) + r / b ^ α) * b ^ α + r % b ^ α =
          k * (b ^ (z - α) * b ^ α) * (A * b ^ α + τ) + (b ^ α * (r / b ^ α) + r % b ^ α) := by
        ring
      rw [h', e2, ← hz]
    unfold P inT
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hm, Nat.div_eq_of_lt hr,
      add_zero, hA]
    exact ⟨rfl, rfl⟩
  · intro β hβ hPβ
    have h1 := modP b c M R k z r _ β hb hk (by omega) hPβ
    have hsplit : k * b ^ (z - β) = k * b ^ (z - α) * b ^ (α - β) := by
      rw [Nat.mul_assoc, ← pow_add]; congr 2; omega
    rw [hsplit, mod_mul_add _ _ _ _ (pow_pos (by omega) _) ho, mod_low b A τ α β hβ.le] at h1
    exact hav β hβ h1

/-- A representative of the class `(j, x)`: prescribed key and no `P` below `z`. -/
lemma exists_repB (b c M R k z r j x : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M)
    (hk : 0 < k) (hj : j < k) (hx : x < M) :
    ∃ N, N % k = j ∧ chi b c M (N / k) = x ∧ ∀ β < z, ¬ P b c M R k z r N β := by
  obtain ⟨τ, hτ, hav⟩ := avoid b z k j hb hk (fun β => r / b ^ β)
  obtain ⟨A, hA⟩ := chi_pad b c M z τ x hb hc hcb hM hτ hx
  refine ⟨k * (A * b ^ z + τ) + j, ?_, ?_, ?_⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  · rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hj, add_zero, hA]
  · intro β hβ hPβ
    have h1 := modP b c M R k z r _ β hb hk hβ.le hPβ
    rw [mod_mul_add _ _ _ _ (pow_pos (by omega) _) hj, mod_low b A τ z β hβ.le] at h1
    exact hav β hβ h1

/-! ### The classifier and the upper bound -/

open Classical in
/-- Class of a prefix value: the least `α < z` with `P`, or else the key `(N % k, chi (N / k))`. -/
noncomputable def cls (b c M R k z r : ℕ) (hk : 0 < k) (hM : 0 < M) (N : ℕ) :
    Fin z ⊕ (Fin k × Fin M) :=
  if h : ∃ α, α < z ∧ P b c M R k z r N α then Sum.inl ⟨Nat.find h, (Nat.find_spec h).1⟩
  else Sum.inr (⟨N % k, Nat.mod_lt _ hk⟩, ⟨chi b c M (N / k), chi_lt b c M hM _⟩)

lemma inT_eq_of_cls (b c M R k z r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hk : 0 < k) (hM : 0 < M)
    (hr : r < k * b ^ z) (N N' : ℕ) (hcls : cls b c M R k z r hk hM N = cls b c M R k z r hk hM N')
    (l e : ℕ) (he : e < b ^ l) :
    inT b c M R (k * b ^ z) r (N * b ^ l + e) ↔ inT b c M R (k * b ^ z) r (N' * b ^ l + e) := by
  classical
  -- a short accepted suffix forces `P` at its length
  have shortP : ∀ n, l < z → inT b c M R (k * b ^ z) r (n * b ^ l + e) → P b c M R k z r n l := by
    intro n hl h
    have := short_eq b c M R k z r n l e hl.le he h
    unfold P; rw [← this]; exact h
  unfold cls at hcls
  split_ifs at hcls with h h'
  · have hfind : Nat.find h = Nat.find h' := by
      have := Sum.inl.inj hcls
      exact congrArg Fin.val this
    have hPα := (Nat.find_spec h).2
    have hPα' := (Nat.find_spec h').2
    rw [← hfind] at hPα'
    have hαz := (Nat.find_spec h).1
    by_cases hl : Nat.find h ≤ l
    · rw [alpha_iff b c M R k z r N _ l e hb hc hk hr hαz.le hl he hPα,
        alpha_iff b c M R k z r N' _ l e hb hc hk hr hαz.le hl he hPα']
    · push Not at hl
      constructor
      · intro hT
        exact absurd (Nat.find_min' h ⟨by omega, shortP N (by omega) hT⟩) (by omega)
      · intro hT
        exact absurd (Nat.find_min' h' ⟨by omega, shortP N' (by omega) hT⟩) (by omega)
  · have hpair := Sum.inr.inj hcls
    have h1 : N % k = N' % k := congrArg (fun p : Fin k × Fin M => (p.1 : ℕ)) hpair
    have h2 : chi b c M (N / k) = chi b c M (N' / k) :=
      congrArg (fun p : Fin k × Fin M => (p.2 : ℕ)) hpair
    by_cases hl : z ≤ l
    · rw [long_iff b c M R k z r N l e hb hc hk hl he, long_iff b c M R k z r N' l e hb hc hk hl he,
        h1, h2]
    · push Not at hl
      constructor
      · intro hT; exact absurd ⟨l, hl, shortP N hl hT⟩ h
      · intro hT; exact absurd ⟨l, hl, shortP N' hl hT⟩ ‹¬∃ α < z, P b c M R k z r N' α›

/-- Left quotient family of `L` at prefix `w`, for `m = k * b^z`. -/
def famG (b c M R k z r : ℕ) (w : List (Fin b)) : Set (List (Fin b)) :=
  {v | w ++ v ∈ L b c M R (k * b ^ z) r}

lemma mem_famG (b c M R k z r : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hr : r < k * b ^ z)
    (w v : List (Fin b)) :
    v ∈ famG b c M R k z r w ↔ inT b c M R (k * b ^ z) r (val b w * b ^ v.length + val b v) :=
  mem_append_iff b c M R (k * b ^ z) r (Nat.mul_pos hk (pow_pos (by omega) z)) hr w v

lemma famG_upper (b c M R k z r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hk : 0 < k) (hM : 2 ≤ M)
    (hr : r < k * b ^ z) :
    Finite (Set.range (famG b c M R k z r)) ∧
      Nat.card (Set.range (famG b c M R k z r)) ≤ z + k * M := by
  have hM0 : 0 < M := by omega
  let φ : Set.range (famG b c M R k z r) → Fin z ⊕ (Fin k × Fin M) :=
    fun S => cls b c M R k z r hk hM0 (val b (Classical.choose S.2))
  have hφ : Function.Injective φ := by
    intro S T hST
    apply Subtype.ext
    have hS : famG b c M R k z r (Classical.choose S.2) = S.1 := Classical.choose_spec S.2
    have hT : famG b c M R k z r (Classical.choose T.2) = T.1 := Classical.choose_spec T.2
    rw [← hS, ← hT]
    ext v
    rw [mem_famG b c M R k z r hb hk hr, mem_famG b c M R k z r hb hk hr]
    exact inT_eq_of_cls b c M R k z r hb hc hk hM0 hr _ _ hST _ _ (val_lt_base_pow_length hb v)
  refine ⟨Finite.of_injective φ hφ, ?_⟩
  have h := Nat.card_le_card_of_injective φ hφ
  simpa [Nat.card_sum, Nat.card_prod] using h

/-! ### Lower bound -/

lemma mem_famG_word (b c M R k z r : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hr : r < k * b ^ z)
    (N s u : ℕ) (hu : u < b ^ s) :
    wordOfLen hb s u ∈ famG b c M R k z r (wordOfNat hb N) ↔
      inT b c M R (k * b ^ z) r (N * b ^ s + u) := by
  rw [mem_famG b c M R k z r hb hk hr, val_wordOfNat, wordOfLen_length hb hu, val_wordOfLen]

lemma mem_famG_P (b c M R k z r : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hr : r < k * b ^ z)
    (N α : ℕ) :
    wordOfLen hb α (r % b ^ α) ∈ famG b c M R k z r (wordOfNat hb N) ↔ P b c M R k z r N α :=
  mem_famG_word b c M R k z r hb hk hr N α _ (Nat.mod_lt _ (pow_pos (by omega) α))

lemma famG_lower (b c M R k z r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hcb : c < b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k * b ^ z)
    (hfin : Finite (Set.range (famG b c M R k z r))) :
    z + k * M ≤ Nat.card (Set.range (famG b c M R k z r)) := by
  haveI := hfin
  have hm : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos (by omega) z)
  choose NA hNA using fun α : Fin z =>
    exists_repA b c M R k z r α.val hb hc hcb hM hR hk hr α.isLt
  choose NB hNB1 hNB2 hNB3 using fun p : Fin k × Fin M =>
    exists_repB b c M R k z r p.1.val p.2.val hb hc hcb hM hk p.1.isLt p.2.isLt
  let rep : Fin z ⊕ (Fin k × Fin M) → ℕ := fun i => Sum.elim NA NB i
  let F : Fin z ⊕ (Fin k × Fin M) → Set.range (famG b c M R k z r) :=
    fun i => ⟨famG b c M R k z r (wordOfNat hb (rep i)), _, rfl⟩
  have hF : Function.Injective F := by
    intro i i' hii
    have hfam : famG b c M R k z r (wordOfNat hb (rep i)) =
        famG b c M R k z r (wordOfNat hb (rep i')) := congrArg Subtype.val hii
    -- the short separating word for class `α`
    have sep : ∀ (α : Fin z) (i'' : Fin z ⊕ (Fin k × Fin M)),
        famG b c M R k z r (wordOfNat hb (NA α)) = famG b c M R k z r (wordOfNat hb (rep i'')) →
        P b c M R k z r (rep i'') α.val := by
      intro α i'' h
      rw [← mem_famG_P b c M R k z r hb hk hr, ← h, mem_famG_P b c M R k z r hb hk hr]
      exact (hNA α).1
    rcases i with α | ⟨j, x⟩ <;> rcases i' with α' | ⟨j', x'⟩
    · have h1 := sep α (Sum.inl α') hfam
      have h2 := sep α' (Sum.inl α) hfam.symm
      have h1' := (hNA α').2 α.val
      have h2' := (hNA α).2 α'.val
      congr 1
      apply Fin.ext
      rcases lt_trichotomy α.val α'.val with h | h | h
      · exact absurd h1 (h1' h)
      · exact h
      · exact absurd h2 (h2' h)
    · exact absurd (sep α (Sum.inr (j', x')) hfam) (hNB3 (j', x') α.val α.isLt)
    · exact absurd (sep α' (Sum.inr (j, x)) hfam.symm) (hNB3 (j, x) α'.val α'.isLt)
    · obtain ⟨s, u, hu, hmod, hacc, hks⟩ :=
        exists_suffix b c M R (k * b ^ z) r j.val x.val hb hc hcb hM hR hm hr
          (lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_right k (pow_pos (by omega) z))) x.isLt
      have hzs : z ≤ s := by
        have h1 : z < b ^ z := Nat.lt_pow_self (by omega)
        have h2 : b ^ z ≤ k * b ^ z := Nat.le_mul_of_pos_left _ hk
        omega
      have hmemB : ∀ p : Fin k × Fin M,
          wordOfLen hb s u ∈ famG b c M R k z r (wordOfNat hb (NB p)) ↔
            (p.1.val * b ^ s + u) % (k * b ^ z) = r ∧
            (p.2.val + chi b c M ((p.1.val * b ^ s + u) / (k * b ^ z))) % M = R := by
        intro p
        rw [mem_famG_word b c M R k z r hb hk hr _ s u hu,
          long_iff b c M R k z r _ s u hb hc hk hzs hu, hNB1 p, hNB2 p]
      have hP : wordOfLen hb s u ∈ famG b c M R k z r (wordOfNat hb (NB (j, x))) :=
        (hmemB (j, x)).2 ⟨hmod, hacc⟩
      have hQ : wordOfLen hb s u ∈ famG b c M R k z r (wordOfNat hb (NB (j', x'))) := by
        have : rep (Sum.inr (j, x)) = NB (j, x) := rfl
        have : rep (Sum.inr (j', x')) = NB (j', x') := rfl
        change wordOfLen hb s u ∈ famG b c M R k z r (wordOfNat hb (rep (Sum.inr (j', x'))))
        rw [← hfam]; exact hP
      obtain ⟨hmodQ, haccQ⟩ := (hmemB (j', x')).1 hQ
      have hjj : j.val = j'.val := by
        have e1 := Nat.mod_mul_right_mod (j.val * b ^ s + u) k (b ^ z)
        have e2 := Nat.mod_mul_right_mod (j'.val * b ^ s + u) k (b ^ z)
        rw [hmod] at e1; rw [hmodQ] at e2
        exact eq_of_mod_eq k (b ^ s) u j.val j'.val (r % k) hk (Nat.Coprime.pow_right s hkb)
          j.isLt j'.isLt e1.symm e2.symm
      rw [← hjj] at haccQ
      have hxx : x.val = x'.val := by
        have h6 : x.val + chi b c M ((j.val * b ^ s + u) / (k * b ^ z)) ≡
            x'.val + chi b c M ((j.val * b ^ s + u) / (k * b ^ z)) [MOD M] := by
          unfold Nat.ModEq; rw [hacc, haccQ]
        have h7 := Nat.ModEq.add_right_cancel' _ h6
        unfold Nat.ModEq at h7
        rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt] at h7
      congr 1
      exact Prod.ext (Fin.ext hjj) (Fin.ext hxx)
  have h := Nat.card_le_card_of_injective F hF
  simpa [Nat.card_sum, Nat.card_prod] using h

/-! ### Main theorems -/

theorem sc_eq (b c M R k z r : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k * b ^ z) :
    sc (L b c M R (k * b ^ z) r) = M * k + z := by
  have hc : c ≠ 0 := by omega
  obtain ⟨hfin, hup⟩ := famG_upper b c M R k z r hb hc hk hM hr
  have hlow := famG_lower b c M R k z r hb hc hcb hM hR hk hkb hr hfin
  have hsc : sc (L b c M R (k * b ^ z) r) = Nat.card (Set.range (famG b c M R k z r)) := rfl
  rw [hsc]
  have : M * k + z = z + k * M := by ring
  rw [this]
  exact le_antisymm hup hlow

/-- The conjecture for a prime base `q` (where `p = 1`) and a nonzero digit `c`. -/
theorem conjecture_prime_base (q c M R m r : ℕ) (hq : q.Prime) (hc0 : 0 < c) (hcq : c < q)
    (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m) :
    sc (L q c M R m r) = M * (m / q ^ (m.factorization q)) + m.factorization q := by
  have hm0 : m ≠ 0 := by omega
  have hsplit : m = m / q ^ (m.factorization q) * q ^ (m.factorization q) := by
    have := Nat.ordProj_mul_ordCompl_eq_self m q
    rw [Nat.mul_comm] at this; exact this.symm
  have hk : 0 < m / q ^ (m.factorization q) := by
    rcases Nat.eq_zero_or_pos (m / q ^ (m.factorization q)) with h | h
    · rw [h, Nat.zero_mul] at hsplit; omega
    · exact h
  have hcop : Nat.Coprime (m / q ^ (m.factorization q)) q :=
    (Nat.coprime_ordCompl hq hm0).symm
  have hr' : r < m / q ^ (m.factorization q) * q ^ (m.factorization q) := by
    rw [← hsplit]; exact hr
  conv_lhs => rw [hsplit]
  exact sc_eq q c M R _ _ r hq.two_le hc0 hcq hM hR hk hcop hr'

/-- The conjecture for a prime-power base `b = q^p`, a nonzero digit `c`, and `p ∣ z`
(the case where `⌈z/p⌉ = z/p`). -/
theorem conjecture_prime_power_of_dvd (q p c M R k z r : ℕ) (hq : q.Prime) (hp : 0 < p)
    (hpz : p ∣ z) (hc0 : 0 < c) (hcb : c < q ^ p) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k)
    (hkq : Nat.Coprime k q) (hr : r < k * q ^ z) :
    sc (L (q ^ p) c M R (k * q ^ z) r) = M * k + (z + p - 1) / p := by
  obtain ⟨t, rfl⟩ := hpz
  have hpow : q ^ (p * t) = (q ^ p) ^ t := pow_mul q p t
  have hdiv : (p * t + p - 1) / p = t := by
    rw [show p * t + p - 1 = p * t + (p - 1) by omega, Nat.mul_add_div hp,
      Nat.div_eq_of_lt (by omega), add_zero]
  have hb : 2 ≤ q ^ p := le_trans hq.two_le (Nat.le_self_pow hp.ne' q)
  rw [hdiv, hpow]
  rw [hpow] at hr
  exact sc_eq (q ^ p) c M R k t r hb hc0 hcb hM hR hk (Nat.Coprime.pow_right p hkq) hr

end EJC28P12
