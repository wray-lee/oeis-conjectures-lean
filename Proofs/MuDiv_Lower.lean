import Proofs.MuDiv_LowerCert
import Proofs.Leaper_Bridge
import Proofs.MuDiv_Defs
import Proofs.MuDiv_Upper
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lower bound for `muDiv a (a+1)`: the certificate lemma and the main theorems

The diagonal sweep identity turns a 2-factor into the inequality
`2 * Σ π ≤ Σ_E max 0 (π_u + π_v)` for every weight `π`; with the splice
certificate of `MuDiv_LowerCert` the gap is positive, so no 2-factor exists
below `a * (2a+1) + 1`, giving `muDiv a (a+1) = a * (2a+1) + 1`.
-/

namespace Leaper

/-- Shifting a sum whose first `a` terms vanish. -/
theorem sum_shift_sub (f : ℕ → ℤ) (a n : ℕ) :
    (∑ v ∈ Finset.range n, if a ≤ v then f (v - a) else 0) =
      ∑ u ∈ Finset.range (n - a), f u := by
  by_cases h : n ≤ a
  · have hz : n - a = 0 := by omega
    rw [hz, Finset.sum_range_zero]
    apply Finset.sum_eq_zero
    intro v hv
    rw [Finset.mem_range] at hv
    rw [if_neg (by omega)]
  · have h2 : n = a + (n - a) := by omega
    conv_lhs => rw [h2, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun v hv => by
      rw [Finset.mem_range] at hv
      rw [if_neg (by omega)]), zero_add]
    apply Finset.sum_congr rfl
    intro u hu
    rw [if_pos (by omega)]
    congr 1
    omega

/-- Certificate lemma: a 2-factor forces `2 * Σ π ≤ Σ_E max 0 (π_u + π_v)`
over all `a`- and `(a+1)`-steps. -/
theorem cert_two_mul_le (a n : ℕ) (ha : 1 ≤ a) (π : ℕ → ℤ)
    (E : Finset (Sym2 (Fin n))) (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) :
    2 * (∑ v ∈ Finset.range n, π v) ≤
      (∑ v ∈ Finset.range (n - a), max 0 (π v + π (v + a))) +
      (∑ v ∈ Finset.range (n - (a + 1)), max 0 (π v + π (v + (a + 1)))) := by
  have hx0 : ∀ i : ℕ, n ≤ i + a → indA E a i = 0 := by
    intro i hi
    simp only [indA, dif_neg (by omega : ¬ i + a < n)]
  have hy0 : ∀ i : ℕ, n ≤ i + (a + 1) → indB E (a + 1) i = 0 := by
    intro i hi
    simp only [indB, dif_neg (by omega : ¬ i + (a + 1) < n)]
  have hsw := diag_sweep_eq (E := E) ha hdeg hsub
  -- sweep equation at each vertex, multiplied by π v
  have key : ∀ v < n, 2 * π v =
      π v * (if a ≤ v then (indA E a (v - a) : ℤ) else 0) +
      π v * (if a + 1 ≤ v then (indB E (a + 1) (v - (a + 1)) : ℤ) else 0) +
      π v * (indA E a v : ℤ) + π v * (indB E (a + 1) v : ℤ) := by
    intro v hv
    have h := hsw v hv
    have h2 := congrArg (fun k : ℕ => π v * (k : ℤ)) h
    simp only [Nat.cast_add, Nat.cast_ofNat] at h2
    -- the casts of the if-terms
    have hc1 : ((if a ≤ v then indA E a (v - a) else 0 : ℕ) : ℤ) =
        (if a ≤ v then (indA E a (v - a) : ℤ) else 0) := by
      by_cases hv1 : a ≤ v <;> simp [hv1]
    have hc2 : ((if a + 1 ≤ v then indB E (a + 1) (v - (a + 1)) else 0 : ℕ) : ℤ) =
        (if a + 1 ≤ v then (indB E (a + 1) (v - (a + 1)) : ℤ) else 0) := by
      by_cases hv2 : a + 1 ≤ v <;> simp [hv2]
    rw [hc1, hc2] at h2
    linarith
  have hsum2 : 2 * (∑ v ∈ Finset.range n, π v) =
      ∑ v ∈ Finset.range n, (π v * (if a ≤ v then (indA E a (v - a) : ℤ) else 0) +
        π v * (if a + 1 ≤ v then (indB E (a + 1) (v - (a + 1)) : ℤ) else 0) +
        π v * (indA E a v : ℤ) + π v * (indB E (a + 1) v : ℤ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_range] at hv
    exact key v hv
  -- regroup the a-step terms
  have hA : (∑ v ∈ Finset.range n, (π v * (if a ≤ v then (indA E a (v - a) : ℤ) else 0) +
        π v * (indA E a v : ℤ))) =
      ∑ u ∈ Finset.range (n - a), (indA E a u : ℤ) * (π u + π (u + a)) := by
    rw [Finset.sum_add_distrib]
    have e1 : (∑ v ∈ Finset.range n, π v * (if a ≤ v then (indA E a (v - a) : ℤ) else 0)) =
        ∑ u ∈ Finset.range (n - a), π (u + a) * (indA E a u : ℤ) := by
      have step1 : (∑ v ∈ Finset.range n,
          π v * (if a ≤ v then (indA E a (v - a) : ℤ) else 0)) =
          ∑ v ∈ Finset.range n, (if a ≤ v then π v * (indA E a (v - a) : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv1 : a ≤ v <;> simp [hv1]
      rw [step1]
      have step2 : (∑ v ∈ Finset.range n,
            (if a ≤ v then π v * (indA E a (v - a) : ℤ) else 0)) =
          ∑ v ∈ Finset.range n,
            (if a ≤ v then (fun u => π (u + a) * (indA E a u : ℤ)) (v - a) else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv1 : a ≤ v
        · rw [if_pos hv1, if_pos hv1]
          show π v * (indA E a (v - a) : ℤ) = π (v - a + a) * (indA E a (v - a) : ℤ)
          rw [Nat.sub_add_cancel hv1]
        · rw [if_neg hv1, if_neg hv1]
      rw [step2, sum_shift_sub (fun u => π (u + a) * (indA E a u : ℤ)) a n]
    have e2 : (∑ v ∈ Finset.range n, π v * (indA E a v : ℤ)) =
        ∑ u ∈ Finset.range (n - a), π u * (indA E a u : ℤ) := by
      have hsub : Finset.range (n - a) ⊆ Finset.range n := by
        intro x hx
        rw [Finset.mem_range] at hx ⊢
        omega
      have hf : ∀ v ∈ Finset.range n, v ∉ Finset.range (n - a) →
          π v * (indA E a v : ℤ) = 0 := by
        intro v _ hv2
        simp only [Finset.mem_range, not_lt] at hv2
        rw [hx0 v (by omega), Nat.cast_zero, mul_zero]
      exact (Finset.sum_subset hsub hf).symm
    rw [e1, e2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hB : (∑ v ∈ Finset.range n,
        (π v * (if a + 1 ≤ v then (indB E (a + 1) (v - (a + 1)) : ℤ) else 0) +
        π v * (indB E (a + 1) v : ℤ))) =
      ∑ u ∈ Finset.range (n - (a + 1)), (indB E (a + 1) u : ℤ) * (π u + π (u + (a + 1))) := by
    rw [Finset.sum_add_distrib]
    have e1 : (∑ v ∈ Finset.range n,
        π v * (if a + 1 ≤ v then (indB E (a + 1) (v - (a + 1)) : ℤ) else 0)) =
        ∑ u ∈ Finset.range (n - (a + 1)), π (u + (a + 1)) * (indB E (a + 1) u : ℤ) := by
      have step1 : (∑ v ∈ Finset.range n,
          π v * (if a + 1 ≤ v then (indB E (a + 1) (v - (a + 1)) : ℤ) else 0)) =
          ∑ v ∈ Finset.range n,
            (if a + 1 ≤ v then π v * (indB E (a + 1) (v - (a + 1)) : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv1 : a + 1 ≤ v <;> simp [hv1]
      rw [step1]
      have step2 : (∑ v ∈ Finset.range n,
            (if a + 1 ≤ v then π v * (indB E (a + 1) (v - (a + 1)) : ℤ) else 0)) =
          ∑ v ∈ Finset.range n,
            (if a + 1 ≤ v then
              (fun u => π (u + (a + 1)) * (indB E (a + 1) u : ℤ)) (v - (a + 1)) else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv1 : a + 1 ≤ v
        · rw [if_pos hv1, if_pos hv1]
          show π v * (indB E (a + 1) (v - (a + 1)) : ℤ) =
            π (v - (a + 1) + (a + 1)) * (indB E (a + 1) (v - (a + 1)) : ℤ)
          rw [Nat.sub_add_cancel hv1]
        · rw [if_neg hv1, if_neg hv1]
      rw [step2, sum_shift_sub (fun u => π (u + (a + 1)) * (indB E (a + 1) u : ℤ)) (a + 1) n]
    have e2 : (∑ v ∈ Finset.range n, π v * (indB E (a + 1) v : ℤ)) =
        ∑ u ∈ Finset.range (n - (a + 1)), π u * (indB E (a + 1) u : ℤ) := by
      have hsub : Finset.range (n - (a + 1)) ⊆ Finset.range n := by
        intro x hx
        rw [Finset.mem_range] at hx ⊢
        omega
      have hf : ∀ v ∈ Finset.range n, v ∉ Finset.range (n - (a + 1)) →
          π v * (indB E (a + 1) v : ℤ) = 0 := by
        intro v _ hv2
        simp only [Finset.mem_range, not_lt] at hv2
        rw [hy0 v (by omega), Nat.cast_zero, mul_zero]
      exact (Finset.sum_subset hsub hf).symm
    rw [e1, e2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  -- bound each ind-weighted term by the max-cost
  have hbA : (∑ u ∈ Finset.range (n - a), (indA E a u : ℤ) * (π u + π (u + a))) ≤
      ∑ u ∈ Finset.range (n - a), max 0 (π u + π (u + a)) := by
    apply Finset.sum_le_sum
    intro u _
    have h1 : (indA E a u : ℤ) ≤ 1 := by exact_mod_cast indA_le_one a u
    have hnn : (0 : ℤ) ≤ max 0 (π u + π (u + a)) := le_max_left _ _
    calc (indA E a u : ℤ) * (π u + π (u + a))
        ≤ (indA E a u : ℤ) * max 0 (π u + π (u + a)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Int.ofNat_nonneg _)
      _ ≤ 1 * max 0 (π u + π (u + a)) := mul_le_mul_of_nonneg_right h1 hnn
      _ = max 0 (π u + π (u + a)) := one_mul _
  have hbB : (∑ u ∈ Finset.range (n - (a + 1)),
        (indB E (a + 1) u : ℤ) * (π u + π (u + (a + 1)))) ≤
      ∑ u ∈ Finset.range (n - (a + 1)), max 0 (π u + π (u + (a + 1))) := by
    apply Finset.sum_le_sum
    intro u _
    have h1 : (indB E (a + 1) u : ℤ) ≤ 1 := by exact_mod_cast indB_le_one (a + 1) u
    have hnn : (0 : ℤ) ≤ max 0 (π u + π (u + (a + 1))) := le_max_left _ _
    calc (indB E (a + 1) u : ℤ) * (π u + π (u + (a + 1)))
        ≤ (indB E (a + 1) u : ℤ) * max 0 (π u + π (u + (a + 1))) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Int.ofNat_nonneg _)
      _ ≤ 1 * max 0 (π u + π (u + (a + 1))) := mul_le_mul_of_nonneg_right h1 hnn
      _ = max 0 (π u + π (u + (a + 1))) := one_mul _
  have hregroup : (∑ v ∈ Finset.range n, (π v * (if a ≤ v then (indA E a (v - a) : ℤ) else 0) +
        π v * (if a + 1 ≤ v then (indB E (a + 1) (v - (a + 1)) : ℤ) else 0) +
        π v * (indA E a v : ℤ) + π v * (indB E (a + 1) v : ℤ))) =
      (∑ v ∈ Finset.range n, (π v * (if a ≤ v then (indA E a (v - a) : ℤ) else 0) +
        π v * (indA E a v : ℤ))) +
      (∑ v ∈ Finset.range n, (π v * (if a + 1 ≤ v then (indB E (a + 1) (v - (a + 1)) : ℤ) else 0) +
        π v * (indB E (a + 1) v : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hsum2, hregroup, hA, hB]
  exact add_le_add hbA hbB

/-- No 2-factor exists for `n ≤ a * (2a+1)` not divisible by `2a+1`. -/
theorem no_twoFactor_below (a : ℕ) (ha : 2 ≤ a) (n : ℕ) (hn : 0 < n)
    (hle : n ≤ a * (2 * a + 1)) (hnd : ¬ (2 * a + 1) ∣ n) :
    ∀ E : Finset (Sym2 (Fin n)), (∀ v : Fin n, degIn E v = 2) →
      E ⊆ (piGraph a (a + 1) n).edgeFinset → False := by
  intro E hdeg hsub
  set s := 2 * a + 1 with hsdef
  obtain ⟨m, t, hmn, htlt⟩ : ∃ m t, n = m * s + t ∧ t < s :=
    ⟨n / s, n % s, by
      have h := (Nat.div_add_mod n s).symm
      rw [Nat.mul_comm] at h
      exact h, Nat.mod_lt _ (by omega)⟩
  have hs0 : 0 < s := by omega
  have ht1 : 1 ≤ t := by
    by_contra hc
    push Not at hc
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [add_zero] at hmn
    exact hnd ⟨m, by rw [hmn, hsdef]; ring⟩
  have ht2 : t ≤ 2 * a := by omega
  have hmlea : m ≤ a := by
    have has : a * s = a * (2 * a + 1) := by rw [hsdef]
    have hms : m * s ≤ a * s := by omega
    exact Nat.le_of_mul_le_mul_right hms hs0
  have hm : m ≤ a - 1 := by
    by_cases hma : m = a
    · exfalso
      rw [hma] at hmn
      have ht0 : t = 0 := by
        have has : a * s = a * (2 * a + 1) := by rw [hsdef]
        omega
      subst ht0
      simp only [add_zero] at hmn
      exact hnd ⟨a, by rw [hmn, hsdef]; ring⟩
    · omega
  -- the splice point
  set Kz : ℤ := (m * (2 * a + 1) : ℤ) - a * t + 1 with hKzdef
  by_cases hKcase : Kz ≤ 0
  · -- pure Br certificate
    have hπeq : certPi a n 0 = sgnBr a n := by
      funext v
      unfold certPi
      rw [if_neg (by omega : ¬ v < 0)]
    have hcert := cert_two_mul_le a n (by omega) (certPi a n 0) E hdeg hsub
    rw [hπeq] at hcert
    have hcost := cost_eq_two_mul_card (sgnBr a n) (fun v => sgnBr_cases a n v) a n
    have hgap := pureBr_gap a n (by omega : 1 ≤ a)
    have hKle : (m * (2 * a + 1) : ℤ) + 1 ≤ a * t := by
      have h1 : Kz ≤ 0 := hKcase
      rw [hKzdef] at h1
      omega
    have hpos := pureB_pos_of_Kle a m t ha hm ht1 ht2 hKle
    rw [← hmn] at hpos
    omega
  · -- splice certificate, gap exactly 1
    have hKpos : 1 ≤ Kz := by omega
    set K := Kz.toNat with hKdef
    have hcert := cert_two_mul_le a n (by omega) (certPi a n K) E hdeg hsub
    have hcost := cost_eq_two_mul_card (certPi a n K) (fun v => certPi_cases a n K v) a n
    have hgap := splice_gap_eq_one a m t ha hm ht1 ht2 (by
      have h1 : 1 ≤ Kz := hKpos
      rw [hKzdef] at h1
      omega)
    have hmn' : m * (2 * a + 1) + t = n := by rw [hmn, hsdef]
    rw [hmn'] at hgap
    have hgap2 : (∑ v ∈ Finset.range n, certPi a n K v) -
        (((Finset.range (n - a)).filter
          (fun v => certPi a n K v = 1 ∧ certPi a n K (v + a) = 1)).card : ℤ) -
        (((Finset.range (n - (a + 1))).filter
          (fun v => certPi a n K v = 1 ∧ certPi a n K (v + (a + 1)) = 1)).card : ℤ) = 1 :=
      hgap
    omega

/-- `a * (2a+1) + 1 ≤ muDiv a (a+1)`: no tour below the upper-bound `n`. -/
theorem le_muDiv_top (a : ℕ) (ha : 2 ≤ a) :
    ((a * (2 * a + 1) + 1 : ℕ) : WithTop ℕ) ≤ muDiv a (a + 1) := by
  apply le_muDiv_of_no_tour
  intro n hn hnlt hnd E
  apply no_tour_of_no_twoFactor _ E
  intro E' hdeg hsub
  have hnd' : ¬ (2 * a + 1) ∣ n := by
    have h := hnd
    rwa [show a + (a + 1) = 2 * a + 1 by ring] at h
  exact no_twoFactor_below a ha n hn (by omega) hnd' E' hdeg hsub

/-- `muDiv a (a+1) = a * (2a+1) + 1`. -/
theorem muDiv_eq_top (a : ℕ) (ha : 2 ≤ a) :
    muDiv a (a + 1) = ((a * (2 * a + 1) + 1 : ℕ) : WithTop ℕ) :=
  le_antisymm (muDiv_le_top a ha) (le_muDiv_top a ha)

end Leaper
