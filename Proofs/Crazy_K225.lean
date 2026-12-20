import Proofs.Crazy_K225_Base1
import Proofs.Crazy_K225_Base2
import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK225
open Crazy205Spec CrazyProbe

theorem crazyKTarget_225 : CrazyResidualSpec.CrazyKTarget 225 :=
  CrazyGen.crazyKTarget_of_bases (by decide) (by decide) fun r hrodd hr1 hrle hgcd => by
    have hrle' : r ≤ 223 := by omega
    interval_cases r <;> first
      | omega
      | exact absurd hgcd (by decide)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base1.single_231)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base1.single_245)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base1.single_259)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base1.single_273)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base1.single_287)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base1.single_301)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base1.single_315)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base1.single_329)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base2.single_343)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base2.single_357)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base2.single_371)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base2.single_385)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base2.single_399)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base2.single_413)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base2.single_427)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast CrazyK225Base2.single_441)

#print axioms crazyKTarget_225
end CrazyK225
