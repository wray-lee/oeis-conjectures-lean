import Proofs.MuDiv_GenEven
import Proofs.MuDiv_GenOdd
import Proofs.MuDiv_Defs

/-!
# 一般上界：`exists_tour_gen` 与 `muDiv_le_gen`

按 `b / (b - a)` 的奇偶分流到 `exists_tour_gen_even` / `exists_tour_gen_odd`。
`muDiv_le_gen` 由 `muDiv_le_of_tour` 得到：目标大小
`n = b / (b - a) * (a + b) + (b - a)` 正，且 `a + b` 不整除 `n`
（否则 `a + b` 将整除余项 `b - a`，但 `0 < b - a < a + b`）。
-/

namespace Leaper

theorem exists_tour_gen (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) :
    ∃ E : Finset (Sym2 (Fin (b / (b - a) * (a + b) + (b - a)))),
      IsTour (piGraph a b (b / (b - a) * (a + b) + (b - a))) E := by
  have hpar : b / (b - a) % 2 = 0 ∨ b / (b - a) % 2 = 1 := by omega
  rcases hpar with hev | hod
  · exact exists_tour_gen_even a b hab hb2 hcop hd hev
  · exact exists_tour_gen_odd a b hab hb2 hcop hd hod

theorem muDiv_le_gen (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) :
    muDiv a b ≤ ((b / (b - a) * (a + b) + (b - a) : ℕ) : WithTop ℕ) := by
  obtain ⟨E, hE⟩ := exists_tour_gen a b hab hb2 hcop hd
  have ha0 : 0 < a := by omega
  have hdpos : 0 < b - a := by omega
  have hdlt : b - a < a + b := by omega
  have hn : 0 < b / (b - a) * (a + b) + (b - a) := by omega
  have hnd : ¬ (a + b) ∣ b / (b - a) * (a + b) + (b - a) := by
    rintro ⟨c, hc⟩
    rw [mul_comm (b / (b - a)) (a + b)] at hc
    by_cases hcle : c ≤ b / (b - a)
    · have hle : (a + b) * c ≤ (a + b) * (b / (b - a)) :=
        Nat.mul_le_mul (le_refl _) hcle
      omega
    · push_neg at hcle
      have hle : (a + b) * (b / (b - a) + 1) ≤ (a + b) * c :=
        Nat.mul_le_mul (le_refl _) hcle
      have hexp : (a + b) * (b / (b - a) + 1)
          = (a + b) * (b / (b - a)) + (a + b) := by ring
      omega
  exact muDiv_le_of_tour hn hnd hE

end Leaper
