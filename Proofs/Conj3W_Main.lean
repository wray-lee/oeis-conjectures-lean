import Proofs.Conj3W_Glue
import Proofs.Conj3W_Count

/-!
# α=3 tour 计数（冻结陈述，.scratch/r92-a3/frozen.txt:12-19）
-/

namespace Leaper
open Finset

theorem tour_count_a3 (a b : ℕ) (hcop : Nat.Coprime a b)
    (h3 : b / (b - a) = 3) (hd : 2 < b - a) :
    {E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))) |
        IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E}.ncard
      = g3 ((b - a - a % (b - a)) / (a % (b - a)) + 1)
          ^ ((b - a - a % (b - a)) % (a % (b - a)))
        * g3 ((b - a - a % (b - a)) / (a % (b - a)))
          ^ (a % (b - a) - (b - a - a % (b - a)) % (a % (b - a))) := by
  obtain ⟨ha, hb, hn, hp, hr, hc⟩ := w3_param_eq hcop h3 hd
  let count := fun x y n => {E : Finset (Sym2 (Fin n)) | IsTour (piGraph x y n) E}.ncard
  have hn' : 2 * (b / (b - a)) * b - (b - a) = w3N (b - a) (a % (b - a)) := by
    rw [hn]; unfold w3N; omega
  calc
    _ = count (2*(b-a)+a%(b-a)) (3*(b-a)+a%(b-a)) (w3N (b-a) (a%(b-a))) :=
        congrArg₂ (fun f n => f n) (congrArg₂ count ha hb) hn'
    _ = Nat.card {W : w3Word (b-a) // w3Legal (a%(b-a)) W} :=
        (Nat.card_coe_set_eq _).symm.trans (Nat.card_congr (w3_bij hd hp hr hc).some)
    _ = _ := w3_count hp hr

#print axioms tour_count_a3
end Leaper
