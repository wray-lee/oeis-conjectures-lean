import Proofs.Crazy_Gen
import Proofs.Crazy_K211
import Proofs.Crazy_K217
import Proofs.Crazy_K221
import Proofs.Crazy_K225
import Proofs.Crazy_K229
import Proofs.Crazy_K237
import Proofs.Crazy_K241
import Mathlib.Tactic

namespace CrazyResidual

/-- 八个残留 k 的目标一并成立 (Mella-Pasotti arXiv:2311.09054v2 (6.1) 排除集). -/
theorem crazyResidualTarget : CrazyResidualSpec.CrazyResidualTarget := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CrazyGen.crazyKTarget_205
  · exact CrazyK211.crazyKTarget_211
  · exact Crazy_K217.crazyKTarget_217
  · exact CrazyK221.crazyKTarget_221
  · exact CrazyK225.crazyKTarget_225
  · exact Crazy_K229.crazyKTarget_229
  · exact CrazyK237.crazyKTarget_237
  · exact CrazyK241.crazyKTarget_241

end CrazyResidual

#print axioms CrazyResidual.crazyResidualTarget
