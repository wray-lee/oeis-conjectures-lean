import Proofs.Crazy_K241_Base1
import Proofs.Crazy_K241_Base2
import Proofs.Crazy_K241_Base3
import Proofs.Crazy_K241_Base4
import Proofs.Crazy_K241_Base5
import Proofs.Crazy_K241_Base6
import Proofs.Crazy_K241_Base7
import Proofs.Crazy_K241_Base8
import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK241
open Crazy205Spec CrazyProbe

theorem s243_7 : Single 243 (reduced 243 241 (List.range' 1 7)) :=
  CrazyK241Base1.single_243

theorem s303_7 : Single 303 (reduced 303 241 (List.range' 1 7)) :=
  CrazyK241Base1.single_303

theorem s305_9 : Single 305 (reduced 305 241 (List.range' 1 9)) :=
  CrazyK241Base1.single_305

theorem s335_9 : Single 335 (reduced 335 241 (List.range' 1 9)) :=
  CrazyK241Base1.single_335

theorem s351_7 : Single 351 (reduced 351 241 (List.range' 1 7)) :=
  CrazyK241Base1.single_351

theorem s465_19 : Single 465 (reduced 465 241 (List.range' 1 19)) :=
  CrazyK241Base1.single_465

theorem s477_7 : Single 477 (reduced 477 241 (List.range' 1 7)) :=
  CrazyK241Base1.single_477

theorem s249_7 : Single 249 (reduced 249 241 (List.range' 1 7)) :=
  CrazyK241Base2.single_249

theorem s275_9 : Single 275 (reduced 275 241 (List.range' 1 9)) :=
  CrazyK241Base2.single_275

theorem s309_7 : Single 309 (reduced 309 241 (List.range' 1 7)) :=
  CrazyK241Base2.single_309

theorem s385_9 : Single 385 (reduced 385 241 (List.range' 1 9)) :=
  CrazyK241Base2.single_385

theorem s393_7 : Single 393 (reduced 393 241 (List.range' 1 7)) :=
  CrazyK241Base2.single_393

theorem s435_19 : Single 435 (reduced 435 241 (List.range' 1 19)) :=
  CrazyK241Base2.single_435

theorem s441_7 : Single 441 (reduced 441 241 (List.range' 1 7)) :=
  CrazyK241Base2.single_441

theorem s245_9 : Single 245 (reduced 245 241 (List.range' 1 9)) :=
  CrazyK241Base3.single_245

theorem s261_7 : Single 261 (reduced 261 241 (List.range' 1 7)) :=
  CrazyK241Base3.single_261

theorem s357_7 : Single 357 (reduced 357 241 (List.range' 1 7)) :=
  CrazyK241Base3.single_357

theorem s395_9 : Single 395 (reduced 395 241 (List.range' 1 9)) :=
  CrazyK241Base3.single_395

theorem s399_7 : Single 399 (reduced 399 241 (List.range' 1 7)) :=
  CrazyK241Base3.single_399

theorem s405_19 : Single 405 (reduced 405 241 (List.range' 1 19)) :=
  CrazyK241Base3.single_405

theorem s447_7 : Single 447 (reduced 447 241 (List.range' 1 7)) :=
  CrazyK241Base3.single_447

theorem s267_7 : Single 267 (reduced 267 241 (List.range' 1 7)) :=
  CrazyK241Base4.single_267

theorem s321_7 : Single 321 (reduced 321 241 (List.range' 1 7)) :=
  CrazyK241Base4.single_321

theorem s363_7 : Single 363 (reduced 363 241 (List.range' 1 7)) :=
  CrazyK241Base4.single_363

theorem s375_19 : Single 375 (reduced 375 241 (List.range' 1 19)) :=
  CrazyK241Base4.single_375

theorem s411_7 : Single 411 (reduced 411 241 (List.range' 1 7)) :=
  CrazyK241Base4.single_411

theorem s415_9 : Single 415 (reduced 415 241 (List.range' 1 9)) :=
  CrazyK241Base4.single_415

theorem s453_7 : Single 453 (reduced 453 241 (List.range' 1 7)) :=
  CrazyK241Base4.single_453

theorem s273_7 : Single 273 (reduced 273 241 (List.range' 1 7)) :=
  CrazyK241Base5.single_273

theorem s327_7 : Single 327 (reduced 327 241 (List.range' 1 7)) :=
  CrazyK241Base5.single_327

theorem s345_19 : Single 345 (reduced 345 241 (List.range' 1 19)) :=
  CrazyK241Base5.single_345

theorem s355_9 : Single 355 (reduced 355 241 (List.range' 1 9)) :=
  CrazyK241Base5.single_355

theorem s369_7 : Single 369 (reduced 369 241 (List.range' 1 7)) :=
  CrazyK241Base5.single_369

theorem s417_7 : Single 417 (reduced 417 241 (List.range' 1 7)) :=
  CrazyK241Base5.single_417

theorem s425_9 : Single 425 (reduced 425 241 (List.range' 1 9)) :=
  CrazyK241Base5.single_425

theorem s279_7 : Single 279 (reduced 279 241 (List.range' 1 7)) :=
  CrazyK241Base6.single_279

theorem s295_9 : Single 295 (reduced 295 241 (List.range' 1 9)) :=
  CrazyK241Base6.single_295

theorem s315_19 : Single 315 (reduced 315 241 (List.range' 1 19)) :=
  CrazyK241Base6.single_315

theorem s325_9 : Single 325 (reduced 325 241 (List.range' 1 9)) :=
  CrazyK241Base6.single_325

theorem s333_7 : Single 333 (reduced 333 241 (List.range' 1 7)) :=
  CrazyK241Base6.single_333

theorem s445_9 : Single 445 (reduced 445 241 (List.range' 1 9)) :=
  CrazyK241Base6.single_445

theorem s459_7 : Single 459 (reduced 459 241 (List.range' 1 7)) :=
  CrazyK241Base6.single_459

theorem s285_19 : Single 285 (reduced 285 241 (List.range' 1 19)) :=
  CrazyK241Base7.single_285

theorem s291_7 : Single 291 (reduced 291 241 (List.range' 1 7)) :=
  CrazyK241Base7.single_291

theorem s339_7 : Single 339 (reduced 339 241 (List.range' 1 7)) :=
  CrazyK241Base7.single_339

theorem s365_9 : Single 365 (reduced 365 241 (List.range' 1 9)) :=
  CrazyK241Base7.single_365

theorem s381_7 : Single 381 (reduced 381 241 (List.range' 1 7)) :=
  CrazyK241Base7.single_381

theorem s423_7 : Single 423 (reduced 423 241 (List.range' 1 7)) :=
  CrazyK241Base7.single_423

theorem s455_9 : Single 455 (reduced 455 241 (List.range' 1 9)) :=
  CrazyK241Base7.single_455

theorem s255_19 : Single 255 (reduced 255 241 (List.range' 1 19)) :=
  CrazyK241Base8.single_255

theorem s265_9 : Single 265 (reduced 265 241 (List.range' 1 9)) :=
  CrazyK241Base8.single_265

theorem s297_7 : Single 297 (reduced 297 241 (List.range' 1 7)) :=
  CrazyK241Base8.single_297

theorem s387_7 : Single 387 (reduced 387 241 (List.range' 1 7)) :=
  CrazyK241Base8.single_387

theorem s429_7 : Single 429 (reduced 429 241 (List.range' 1 7)) :=
  CrazyK241Base8.single_429

theorem s471_7 : Single 471 (reduced 471 241 (List.range' 1 7)) :=
  CrazyK241Base8.single_471

theorem s475_9 : Single 475 (reduced 475 241 (List.range' 1 9)) :=
  CrazyK241Base8.single_475

theorem crazyKTarget_241 : CrazyResidualSpec.CrazyKTarget 241 :=
  CrazyGen.crazyKTarget_of_bases (by decide) (by decide) fun r hrodd hr1 hrle hgcd => by
    have hrle' : r ≤ 239 := by omega
    interval_cases r <;> first
      | omega
      | exact absurd hgcd (by decide)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s243_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s303_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s305_9)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s335_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s351_7)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast s465_19)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s477_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s249_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s275_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s309_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s385_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s393_7)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast s435_19)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s441_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s245_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s261_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s357_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s395_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s399_7)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast s405_19)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s447_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s267_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s321_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s363_7)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast s375_19)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s411_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s415_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s453_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s273_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s327_7)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast s345_19)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s355_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s369_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s417_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s425_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s279_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s295_9)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast s315_19)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s325_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s333_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s445_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s459_7)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast s285_19)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s291_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s339_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s365_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s381_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s423_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s455_9)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast s255_19)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s265_9)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s297_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s387_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s429_7)
      | (refine ⟨7, by norm_num, by norm_num, ?_⟩; exact_mod_cast s471_7)
      | (refine ⟨9, by norm_num, by norm_num, ?_⟩; exact_mod_cast s475_9)

#print axioms crazyKTarget_241

end CrazyK241
