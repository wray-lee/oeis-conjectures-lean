/-!
# OEIS A057490: a term divisible by neither 5 nor 7

A057490 lists the `k` that divide `2^k + 3^k + ... + 8^k`. A 2017 comment asks whether `1` is the
only term not divisible by `5` or `7`. It is not: `12317783 = 53 * 232411` is another.
-/

namespace A057490

/-- `k` is a term of OEIS A057490. -/
def Term (k : Nat) : Prop := k ∣ 2 ^ k + 3 ^ k + 4 ^ k + 5 ^ k + 6 ^ k + 7 ^ k + 8 ^ k

theorem term_12317783 : Term 12317783 := by
  unfold Term
  rw [Nat.dvd_iff_mod_eq_zero]
  decide +kernel

/-- There is a term other than `1` divisible by neither `5` nor `7`. -/
theorem exists_other : ∃ k, 1 < k ∧ Term k ∧ ¬5 ∣ k ∧ ¬7 ∣ k :=
  ⟨12317783, by decide, term_12317783, by decide, by decide⟩

end A057490
