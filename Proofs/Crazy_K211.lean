import Proofs.Crazy_K211_Base1
import Proofs.Crazy_K211_Base2
import Proofs.Crazy_K211_Base3
import Proofs.Crazy_K211_Base4
import Proofs.Crazy_K211_Base5
import Proofs.Crazy_K211_Base6
import Proofs.Crazy_K211_Base7
import Proofs.Crazy_K211_Base8
import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK211
open Crazy205Spec CrazyProbe

theorem crazyKTarget_211 : CrazyResidualSpec.CrazyKTarget 211 :=
  CrazyGen.crazyKTarget_of_bases (by decide) (by decide) fun r hrodd hr1 hrle hgcd => by
    have hrle' : r ≤ 209 := by omega
    interval_cases r <;> first
      | omega
      | exact absurd hgcd (by decide)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base1.single_213)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base1.single_219)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base1.single_237)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base2.single_243)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base2.single_249)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base2.single_261)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base2.single_267)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base3.single_279)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base3.single_291)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base3.single_297)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base4.single_303)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base4.single_309)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base4.single_321)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base4.single_327)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base5.single_333)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base5.single_339)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base5.single_351)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base6.single_363)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base6.single_369)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base6.single_381)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base7.single_387)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base7.single_393)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base7.single_411)
      | (refine ⟨4, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base8.single_417)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base1.single_215)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base1.single_217)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base1.single_235)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base2.single_259)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base2.single_265)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base3.single_275)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base3.single_287)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base3.single_295)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base4.single_301)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base4.single_305)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base4.single_325)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base5.single_329)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base5.single_335)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base5.single_343)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base5.single_355)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base6.single_365)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base6.single_371)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base7.single_395)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base7.single_413)
      | (refine ⟨8, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base7.single_415)
      | (refine ⟨16, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base1.single_225)
      | (refine ⟨16, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base2.single_255)
      | (refine ⟨16, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base3.single_285)
      | (refine ⟨16, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base5.single_345)
      | (refine ⟨16, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base6.single_375)
      | (refine ⟨16, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base7.single_405)
      | (refine ⟨22, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base1.single_231)
      | (refine ⟨22, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base3.single_273)
      | (refine ⟨22, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base6.single_357)
      | (refine ⟨22, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base7.single_399)
      | (refine ⟨37, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base2.single_245)
      | (refine ⟨37, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base6.single_385)
      | (refine ⟨106, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK211Base4.single_315)

#print axioms crazyKTarget_211
end CrazyK211
