import Proofs.Conj5W_Glue
import Proofs.Conj5W_Count

/-!
# α=5 tour 计数（冻结陈述，.scratch/r102-a5/data/frozen.txt）
-/

namespace Leaper
open Finset

theorem tour_count_a5 (a b : ℕ) (hcop : Nat.Coprime a b)
    (h5 : b / (b - a) = 5) (hd : 2 < b - a) :
    {E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))) |
        IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E}.ncard
      = g5 ((b - a - a % (b - a)) / (a % (b - a)) + 1)
          ^ ((b - a - a % (b - a)) % (a % (b - a)))
        * g5 ((b - a - a % (b - a)) / (a % (b - a)))
          ^ (a % (b - a) - (b - a - a % (b - a)) % (a % (b - a))) := by
  obtain ⟨ha, hb, hn, hp, hr, hc⟩ := w5_param_eq hcop h5 hd
  let count := fun x y n => {E : Finset (Sym2 (Fin n)) | IsTour (piGraph x y n) E}.ncard
  have hn' : 2 * (b / (b - a)) * b - (b - a) = w5N (b - a) (a % (b - a)) := by
    rw [hn]; unfold w5N; omega
  calc
    _ = count (4*(b-a)+a%(b-a)) (5*(b-a)+a%(b-a)) (w5N (b-a) (a%(b-a))) :=
        congrArg₂ (fun f n => f n) (congrArg₂ count ha hb) hn'
    _ = Nat.card {W : w5Word (b-a) // w5Legal (a%(b-a)) W} :=
        (Nat.card_coe_set_eq _).symm.trans (Nat.card_congr (w5_bij hd hp hr hc).some)
    _ = _ := w5_count hp hr

#print axioms tour_count_a5
end Leaper
