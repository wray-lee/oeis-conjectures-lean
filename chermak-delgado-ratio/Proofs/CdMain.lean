import Proofs.CdRed
import Proofs.CdBig
import Proofs.CdTwist
import Proofs.CdCubic
import PaperLib.GroupTheory.Finite.ChermakDelgado.Extremal

/-!
# Chermak-Delgado ratios `1 / (q p ^ 2)` and `1 / (q p ^ 3)`

M. Tarnauceanu (arXiv:2607.19588) asks for which `d` there is a finite group with Chermak-Delgado
ratio `1 / d`. The answer is given here for `d = q p ^ 2` and `d = q p ^ 3` with primes `p ≠ q`.
-/

namespace CdRatio

open Papers.arxiv_2607_19588

/-- Some finite group has Chermak-Delgado ratio `1 / d`. -/
def Realizable (d : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G), chermakDelgadoRatio G = 1 / (d : ℚ)

variable {p q : ℕ}

/-- A unit of order `q` in a finite field. -/
theorem exists_unit (K : Type) [Field K] [Finite K] (hq : q.Prime) (h : q ∣ Nat.card K - 1) :
    ∃ ζ : Kˣ, orderOf ζ = q := by
  haveI := Fact.mk hq
  refine exists_prime_orderOf_dvd_card' q ?_
  rwa [Nat.card_units]

/-- Part (a). -/
theorem realizable_sq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Realizable (q * p ^ 2) ↔ q ∣ p ^ 2 - 1 := by
  haveI := Fact.mk hp
  constructor
  · rintro ⟨G, _, _, h⟩
    obtain ⟨h1, h2⟩ := reduction hp hq hpq (Or.inl rfl) h
    exact dvd_sq_sub_one hp hq hpq h1 h2.orderOf
  · intro h
    have h1 := Nat.sq_sub_sq p 1
    rw [one_pow] at h1
    have h2 := hp.two_le
    rw [h1] at h
    have h3 : p ^ 2 ≤ q * p ^ 2 := Nat.le_mul_of_pos_left _ hq.pos
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · have hK : Nat.card (GaloisField p 2) = p ^ 2 := GaloisField.card p 2 two_ne_zero
      obtain ⟨ζ, hζ⟩ := exists_unit (GaloisField p 2) hq (by
        rw [hK, h1]; exact h.mul_right _)
      have h4 := Nat.le_of_dvd (Nat.succ_pos p) h
      exact exists_ratio (good_nonsplit hK hζ h) h3 (by nlinarith)
    · have hK : Nat.card (ZMod p) = p := Nat.card_zmod p
      obtain ⟨ζ, hζ⟩ := exists_unit (ZMod p) hq (by rwa [hK])
      have h4 := Nat.le_of_dvd (by omega) h
      exact exists_ratio (good_split hK hζ) h3 (by nlinarith [Nat.sub_le p 1])

/-- Part (b). -/
theorem realizable_cube (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Realizable (q * p ^ 3) ↔ q = 2 ∨ q = 3 ∧ (p = 2 ∨ p % 3 = 1) := by
  haveI := Fact.mk hp
  have hK : Nat.card (ZMod p) = p := Nat.card_zmod p
  have hp2 := hp.two_le
  have h23 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by norm_num)
  constructor
  · rintro ⟨G, _, _, h⟩
    obtain ⟨h1, h2⟩ := reduction hp hq hpq (Or.inr rfl) h
    rcases lt_or_gt_of_ne hpq with h3 | h3
    · by_cases h4 : p = 2 ∧ q = 3
      · exact Or.inr ⟨h4.2, Or.inl h4.1⟩
      · exact (big hp hq h3 h4 h1 h2).elim
    · rcases small hp hq h3 h1 h2 with h4 | ⟨h4, h5⟩
      · exact Or.inl h4
      · exact Or.inr ⟨h4, Or.inr h5⟩
  · rintro (rfl | ⟨rfl, rfl | h3⟩)
    · have h1 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hpq
      obtain ⟨ζ, hζ⟩ := exists_unit (ZMod p) Nat.prime_two (by rw [hK]; omega)
      exact exists_ratio (good_two hK hζ) (by nlinarith) (by nlinarith)
    · refine ⟨Equiv.Perm (Fin 4), inferInstance, inferInstance, ?_⟩
      rw [chermakDelgadoRatio_def, Group.maxChermakDelgadoMeasure_perm_fin_four, Nat.card_perm,
        Nat.card_fin, show Nat.factorial 4 = 24 from rfl]
      norm_num
    · obtain ⟨ζ, hζ⟩ := exists_unit (ZMod p) Nat.prime_three (by rw [hK]; omega)
      have e2 : (2 : ZMod p) ≠ 0 := by
        intro h
        have h1 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
        have := Nat.le_of_dvd (by norm_num) h1
        have : p = 2 := by omega
        omega
      have e3 : (3 : ZMod p) ≠ 0 := by
        intro h
        have h1 := (ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)
        exact hpq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h1)
      exact exists_ratio (good_three hK e2 e3 hζ) (by nlinarith) (by nlinarith)

end CdRatio
