import Proofs.Crazy_K217_Base1
import Proofs.Crazy_K217_Base2
import Proofs.Crazy_Gen
import Mathlib.Tactic

namespace Crazy_K217
open Crazy205Spec

/-! k=217 组装: CrazyGen.crazyKTarget_of_bases, 基例来自 Crazy_K217_Base1, Crazy_K217_Base2. -/

theorem crazyKTarget_217 : CrazyResidualSpec.CrazyKTarget 217 :=
  CrazyGen.crazyKTarget_of_bases (by decide) (by decide) fun r hrodd hr1 hrle hgcd => by
    have hrle' : r ≤ 215 := by omega
    interval_cases r <;> first
      | omega
      | exact absurd hgcd (by decide)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_219)
      | (refine ⟨10, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_225)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_231)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_237)
      | (refine ⟨29, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_243)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_249)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_255)
      | (refine ⟨10, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_261)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_267)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_273)
      | (refine ⟨10, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_279)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_285)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_291)
      | (refine ⟨29, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_297)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_303)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_309)
      | (refine ⟨10, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_315)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base1.single_321)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_327)
      | (refine ⟨10, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_333)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_339)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_345)
      | (refine ⟨29, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_351)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_357)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_363)
      | (refine ⟨10, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_369)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_375)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_381)
      | (refine ⟨10, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_387)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_393)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_399)
      | (refine ⟨29, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_405)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_411)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_417)
      | (refine ⟨10, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_423)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K217_Base2.single_429)

#print axioms crazyKTarget_217

end Crazy_K217
