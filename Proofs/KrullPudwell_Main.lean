import Proofs.KrullPudwell_Layered
import Proofs.KrullPudwell_Count

namespace KrullPudwell

/-- 在 n = 10 时，反例的 296 次超过所有 layered 排列的上界 294。 -/
theorem not_layered_optimal_ten :
    ∃ p : List ℕ, p.Perm (List.range' 1 10) ∧
      ∀ q : List ℕ, q.Perm (List.range' 1 10) → Layered q → occ1423 (rdl q) < occ1423 (rdl p) := by
  refine ⟨[1,8,7,6,5,4,3,9,2,10], by decide, ?_⟩
  intro q hp hl
  rw [witness_count]
  exact lt_of_le_of_lt (layered_count q (layered_mem_layeredWords q hp hl)) (by decide)

end KrullPudwell
