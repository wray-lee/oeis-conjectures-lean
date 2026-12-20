import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK237
open Crazy205Spec CrazyProbe

/-!
k=237 模板模块: 残差 236 的非互素奇 r 只有 59 与 177 两类,
基点 n0=295 (r=59) 与 n0=413 (r=177), 均取 m=62 初段.
组装经 CrazyGen.crazyKTarget_of_bases; 基例 Single 经
Crazy205Bridge.single_of_seWalk 与 seWalk 的 decide 证书.
-/

set_option maxRecDepth 100000 in
theorem se295 : (seWalk 295 237 62 295).1.length = 295 ∧
    (seWalk 295 237 62 295).2 = 1 := by decide

theorem single_295 : Single 295 (reduced 295 237 (List.range' 1 62)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se295

set_option maxRecDepth 100000 in
theorem se413 : (seWalk 413 237 62 413).1.length = 413 ∧
    (seWalk 413 237 62 413).2 = 1 := by decide

theorem single_413 : Single 413 (reduced 413 237 (List.range' 1 62)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se413

theorem crazyKTarget_237 : CrazyResidualSpec.CrazyKTarget 237 :=
  CrazyGen.crazyKTarget_of_bases (by decide) (by decide) fun r hrodd hr1 hrle hgcd => by
    have hrle' : r ≤ 235 := by omega
    interval_cases r <;> first
      | omega
      | exact absurd hgcd (by decide)
      | (refine ⟨62, by norm_num, by norm_num, ?_⟩; exact_mod_cast single_295)
      | (refine ⟨62, by norm_num, by norm_num, ?_⟩; exact_mod_cast single_413)

#print axioms se295
#print axioms se413
#print axioms single_295
#print axioms single_413
#print axioms crazyKTarget_237

end CrazyK237
