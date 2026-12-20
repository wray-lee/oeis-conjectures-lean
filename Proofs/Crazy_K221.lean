import Proofs.Crazy_K221_Base1
import Proofs.Crazy_K221_Base2
import Proofs.Crazy_K221_Base3
import Proofs.Crazy_K221_Base4
import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK221
open Crazy205Spec CrazyProbe

theorem s265_6 : Single 265 (reduced 265 221 (List.range' 1 6)) :=
  CrazyK221Base1.single_265

theorem s295_6 : Single 295 (reduced 295 221 (List.range' 1 6)) :=
  CrazyK221Base1.single_295

theorem s355_6 : Single 355 (reduced 355 221 (List.range' 1 6)) :=
  CrazyK221Base1.single_355

theorem s385_57 : Single 385 (reduced 385 221 (List.range' 1 57)) :=
  CrazyK221Base1.single_385

theorem s235_6 : Single 235 (reduced 235 221 (List.range' 1 6)) :=
  CrazyK221Base2.single_235

theorem s275_57 : Single 275 (reduced 275 221 (List.range' 1 57)) :=
  CrazyK221Base2.single_275

theorem s285_6 : Single 285 (reduced 285 221 (List.range' 1 6)) :=
  CrazyK221Base2.single_285

theorem s325_6 : Single 325 (reduced 325 221 (List.range' 1 6)) :=
  CrazyK221Base2.single_325

theorem s365_6 : Single 365 (reduced 365 221 (List.range' 1 6)) :=
  CrazyK221Base2.single_365

theorem s405_6 : Single 405 (reduced 405 221 (List.range' 1 6)) :=
  CrazyK221Base2.single_405

theorem s435_6 : Single 435 (reduced 435 221 (List.range' 1 6)) :=
  CrazyK221Base2.single_435

theorem s225_6 : Single 225 (reduced 225 221 (List.range' 1 6)) :=
  CrazyK221Base3.single_225

theorem s231_13 : Single 231 (reduced 231 221 (List.range' 1 13)) :=
  CrazyK221Base3.single_231

theorem s245_6 : Single 245 (reduced 245 221 (List.range' 1 6)) :=
  CrazyK221Base3.single_245

theorem s315_6 : Single 315 (reduced 315 221 (List.range' 1 6)) :=
  CrazyK221Base3.single_315

theorem s319_13 : Single 319 (reduced 319 221 (List.range' 1 13)) :=
  CrazyK221Base3.single_319

theorem s341_13 : Single 341 (reduced 341 221 (List.range' 1 13)) :=
  CrazyK221Base3.single_341

theorem s345_6 : Single 345 (reduced 345 221 (List.range' 1 6)) :=
  CrazyK221Base3.single_345

theorem s375_6 : Single 375 (reduced 375 221 (List.range' 1 6)) :=
  CrazyK221Base3.single_375

theorem s425_6 : Single 425 (reduced 425 221 (List.range' 1 6)) :=
  CrazyK221Base3.single_425

theorem s429_13 : Single 429 (reduced 429 221 (List.range' 1 13)) :=
  CrazyK221Base3.single_429

theorem s253_13 : Single 253 (reduced 253 221 (List.range' 1 13)) :=
  CrazyK221Base4.single_253

theorem s255_6 : Single 255 (reduced 255 221 (List.range' 1 6)) :=
  CrazyK221Base4.single_255

theorem s297_13 : Single 297 (reduced 297 221 (List.range' 1 13)) :=
  CrazyK221Base4.single_297

theorem s305_6 : Single 305 (reduced 305 221 (List.range' 1 6)) :=
  CrazyK221Base4.single_305

theorem s335_6 : Single 335 (reduced 335 221 (List.range' 1 6)) :=
  CrazyK221Base4.single_335

theorem s363_13 : Single 363 (reduced 363 221 (List.range' 1 13)) :=
  CrazyK221Base4.single_363

theorem s395_6 : Single 395 (reduced 395 221 (List.range' 1 6)) :=
  CrazyK221Base4.single_395

theorem s407_13 : Single 407 (reduced 407 221 (List.range' 1 13)) :=
  CrazyK221Base4.single_407

theorem s415_6 : Single 415 (reduced 415 221 (List.range' 1 6)) :=
  CrazyK221Base4.single_415

theorem crazyKTarget_221 : CrazyResidualSpec.CrazyKTarget 221 :=
  CrazyGen.crazyKTarget_of_bases (by decide) (by decide) fun r hrodd hr1 hrle hgcd => by
    have hrle' : r ≤ 219 := by omega
    interval_cases r <;> first
      | omega
      | exact absurd hgcd (by decide)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s265_6)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s295_6)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s355_6)
      | (refine ⟨57, by norm_num, by norm_num, ?_⟩; exact_mod_cast s385_57)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s235_6)
      | (refine ⟨57, by norm_num, by norm_num, ?_⟩; exact_mod_cast s275_57)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s285_6)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s325_6)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s365_6)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s405_6)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s435_6)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s225_6)
      | (refine ⟨13, by norm_num, by norm_num, ?_⟩; exact_mod_cast s231_13)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s245_6)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s315_6)
      | (refine ⟨13, by norm_num, by norm_num, ?_⟩; exact_mod_cast s319_13)
      | (refine ⟨13, by norm_num, by norm_num, ?_⟩; exact_mod_cast s341_13)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s345_6)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s375_6)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s425_6)
      | (refine ⟨13, by norm_num, by norm_num, ?_⟩; exact_mod_cast s429_13)
      | (refine ⟨13, by norm_num, by norm_num, ?_⟩; exact_mod_cast s253_13)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s255_6)
      | (refine ⟨13, by norm_num, by norm_num, ?_⟩; exact_mod_cast s297_13)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s305_6)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s335_6)
      | (refine ⟨13, by norm_num, by norm_num, ?_⟩; exact_mod_cast s363_13)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s395_6)
      | (refine ⟨13, by norm_num, by norm_num, ?_⟩; exact_mod_cast s407_13)
      | (refine ⟨6, by norm_num, by norm_num, ?_⟩; exact_mod_cast s415_6)

#print axioms crazyKTarget_221

end CrazyK221
