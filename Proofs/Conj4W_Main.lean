import Proofs.Conj4W_Glue
import Proofs.Conj4W_Count

/-!
# α=4 tour 计数（冻结陈述，.scratch/r97-a4/frozen.txt）
-/

namespace Leaper
open Finset

theorem tour_count_a4 (a b : ℕ) (hcop : Nat.Coprime a b)
    (h4 : b / (b - a) = 4) (hd : 2 < b - a) :
    {E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))) |
        IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E}.ncard
      = g4 ((b - a - a % (b - a)) / (a % (b - a)) + 1)
          ^ ((b - a - a % (b - a)) % (a % (b - a)))
        * g4 ((b - a - a % (b - a)) / (a % (b - a)))
          ^ (a % (b - a) - (b - a - a % (b - a)) % (a % (b - a))) := by
  obtain ⟨ha, hb, hn, hp, hr, hc⟩ := w4_param_eq hcop h4 hd
  let count := fun x y n => {E : Finset (Sym2 (Fin n)) | IsTour (piGraph x y n) E}.ncard
  have hn' : 2 * (b / (b - a)) * b - (b - a) = w4N (b - a) (a % (b - a)) := by
    rw [hn]; unfold w4N; omega
  calc
    _ = count (3*(b-a)+a%(b-a)) (4*(b-a)+a%(b-a)) (w4N (b-a) (a%(b-a))) :=
        congrArg₂ (fun f n => f n) (congrArg₂ count ha hb) hn'
    _ = Nat.card {W : w4Word (b-a) // w4Legal (a%(b-a)) W} :=
        (Nat.card_coe_set_eq _).symm.trans (Nat.card_congr (w4_bij hd hp hr hc).some)
    _ = _ := w4_count hp hr

#print axioms tour_count_a4
end Leaper
