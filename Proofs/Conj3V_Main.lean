import Proofs.Conj3V_Switch
import Proofs.Conj3U_Main

namespace Leaper
open Finset

theorem tour_count_k1 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (h2 : b / (b - a) = 2)
    (hr : 2 * (a % (b - a)) < b - a) :
    {E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))) |
        IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E}.ncard
      = Nat.fib ((b - a - 2 * (a % (b - a))) / (a % (b - a)) + 3)
          ^ ((b - a - 2 * (a % (b - a))) % (a % (b - a)))
        * Nat.fib ((b - a - 2 * (a % (b - a))) / (a % (b - a)) + 2)
          ^ (a % (b - a) - (b - a - 2 * (a % (b - a))) % (a % (b - a))) := by
  obtain ⟨ha, hb, hn⟩ := k1_param_eq hab hb2 h2
  let d := b - a
  let r := a % d
  have hp : 0 < r := by unfold r d; omega
  have hc : Nat.Coprime r d := coprime_rd_of_dr ((congrArg₂ Nat.Coprime ha hb).mp hcop)
  let count := fun x y n => {E : Finset (Sym2 (Fin n)) | IsTour (piGraph x y n) E}.ncard
  calc
    _ = count (d+r) (2*d+r) (7*d+4*r) := congrArg₂ (fun f n => f n) (congrArg₂ count ha hb) hn
    _ = (indepSets (d-2*r) r).card := le_antisymm (tour_count_k1_le hp hr hc) (tour_count_k1_ge hp hr hc)
    _ = _ := indepSets_card_closed _ hp

end Leaper
