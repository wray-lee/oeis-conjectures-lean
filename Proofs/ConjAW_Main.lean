import Proofs.ConjAW_Bijection

namespace Leaper
open ConjAW

theorem tour_count_general (a b : ℕ) (hcop : Nat.Coprime a b)
    (hA : 2 ≤ b / (b - a)) (hd : 2 < b - a) :
    {E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))) |
        IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E}.ncard
      = gA (b / (b - a)) ((b - a - a % (b - a)) / (a % (b - a)) + 1)
          ^ ((b - a - a % (b - a)) % (a % (b - a)))
        * gA (b / (b - a)) ((b - a - a % (b - a)) / (a % (b - a)))
          ^ (a % (b - a) - (b - a - a % (b - a)) % (a % (b - a))) := by
  have hp : 0 < a % (b-a) := by
    by_contra! h
    have h1 := Nat.dvd_of_mod_eq_zero (show a % (b-a) = 0 by omega)
    have h2 : b-a ∣ b := by simpa [Nat.sub_add_cancel (show a ≤ b by omega)] using Nat.dvd_add (dvd_refl (b-a)) h1
    have h3 := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one, Nat.dvd_one] at h3
    omega
  rw [← words_card _ _ _ hA hp (Nat.mod_lt a (by omega)), ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq]
  exact Nat.card_congr (tour_words a b hcop hA hd).some
end Leaper
