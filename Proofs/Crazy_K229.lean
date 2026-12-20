import Proofs.Crazy_K229_Base1
import Proofs.Crazy_K229_Base2
import Proofs.Crazy_K229_Base3
import Proofs.Crazy_Gen
import Mathlib.Tactic

namespace Crazy_K229
open Crazy205Spec

/-! k=229 组装: CrazyGen.crazyKTarget_of_bases, 基例来自 Crazy_K229_Base1, Crazy_K229_Base2, Crazy_K229_Base3. -/

theorem crazyKTarget_229 : CrazyResidualSpec.CrazyKTarget 229 :=
  CrazyGen.crazyKTarget_of_bases (by decide) (by decide) fun r hrodd hr1 hrle hgcd => by
    have hrle' : r ≤ 227 := by omega
    interval_cases r <;> first
      | omega
      | exact absurd hgcd (by decide)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_231)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_237)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_243)
      | (refine ⟨21, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_247)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_249)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_255)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_261)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_267)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_273)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_279)
      | (refine ⟨58, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_285)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_291)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_297)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base1.single_303)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_309)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_315)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_321)
      | (refine ⟨21, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_323)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_327)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_333)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_339)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_345)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_351)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_357)
      | (refine ⟨21, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_361)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_363)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_369)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base2.single_375)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_381)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_387)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_393)
      | (refine ⟨58, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_399)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_405)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_411)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_417)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_423)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_429)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_435)
      | (refine ⟨21, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_437)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_441)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_447)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy_K229_Base3.single_453)

#print axioms crazyKTarget_229

end Crazy_K229
