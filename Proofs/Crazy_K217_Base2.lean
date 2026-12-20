import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace Crazy_K217_Base2
open Crazy205Spec CrazyProbe

/-! k=217 基点模块 Crazy_K217_Base2: 基点 n0 与初段 m  -/

set_option maxRecDepth 100000 in
theorem se327 : (seWalk 327 217 5 327).1.length = 327 ∧
    (seWalk 327 217 5 327).2 = 1 := by decide

theorem single_327 : Single 327 (reduced 327 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se327

set_option maxRecDepth 100000 in
theorem se333 : (seWalk 333 217 10 333).1.length = 333 ∧
    (seWalk 333 217 10 333).2 = 1 := by decide

theorem single_333 : Single 333 (reduced 333 217 (List.range' 1 10)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se333

set_option maxRecDepth 100000 in
theorem se339 : (seWalk 339 217 5 339).1.length = 339 ∧
    (seWalk 339 217 5 339).2 = 1 := by decide

theorem single_339 : Single 339 (reduced 339 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se339

set_option maxRecDepth 100000 in
theorem se345 : (seWalk 345 217 5 345).1.length = 345 ∧
    (seWalk 345 217 5 345).2 = 1 := by decide

theorem single_345 : Single 345 (reduced 345 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se345

set_option maxRecDepth 100000 in
theorem se351 : (seWalk 351 217 29 351).1.length = 351 ∧
    (seWalk 351 217 29 351).2 = 1 := by decide

theorem single_351 : Single 351 (reduced 351 217 (List.range' 1 29)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se351

set_option maxRecDepth 100000 in
theorem se357 : (seWalk 357 217 5 357).1.length = 357 ∧
    (seWalk 357 217 5 357).2 = 1 := by decide

theorem single_357 : Single 357 (reduced 357 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se357

set_option maxRecDepth 100000 in
theorem se363 : (seWalk 363 217 5 363).1.length = 363 ∧
    (seWalk 363 217 5 363).2 = 1 := by decide

theorem single_363 : Single 363 (reduced 363 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se363

set_option maxRecDepth 100000 in
theorem se369 : (seWalk 369 217 10 369).1.length = 369 ∧
    (seWalk 369 217 10 369).2 = 1 := by decide

theorem single_369 : Single 369 (reduced 369 217 (List.range' 1 10)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se369

set_option maxRecDepth 100000 in
theorem se375 : (seWalk 375 217 5 375).1.length = 375 ∧
    (seWalk 375 217 5 375).2 = 1 := by decide

theorem single_375 : Single 375 (reduced 375 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se375

set_option maxRecDepth 100000 in
theorem se381 : (seWalk 381 217 5 381).1.length = 381 ∧
    (seWalk 381 217 5 381).2 = 1 := by decide

theorem single_381 : Single 381 (reduced 381 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se381

set_option maxRecDepth 100000 in
theorem se387 : (seWalk 387 217 10 387).1.length = 387 ∧
    (seWalk 387 217 10 387).2 = 1 := by decide

theorem single_387 : Single 387 (reduced 387 217 (List.range' 1 10)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se387

set_option maxRecDepth 100000 in
theorem se393 : (seWalk 393 217 5 393).1.length = 393 ∧
    (seWalk 393 217 5 393).2 = 1 := by decide

theorem single_393 : Single 393 (reduced 393 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se393

set_option maxRecDepth 100000 in
theorem se399 : (seWalk 399 217 5 399).1.length = 399 ∧
    (seWalk 399 217 5 399).2 = 1 := by decide

theorem single_399 : Single 399 (reduced 399 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se399

set_option maxRecDepth 100000 in
theorem se405 : (seWalk 405 217 29 405).1.length = 405 ∧
    (seWalk 405 217 29 405).2 = 1 := by decide

theorem single_405 : Single 405 (reduced 405 217 (List.range' 1 29)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se405

set_option maxRecDepth 100000 in
theorem se411 : (seWalk 411 217 5 411).1.length = 411 ∧
    (seWalk 411 217 5 411).2 = 1 := by decide

theorem single_411 : Single 411 (reduced 411 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se411

set_option maxRecDepth 100000 in
theorem se417 : (seWalk 417 217 5 417).1.length = 417 ∧
    (seWalk 417 217 5 417).2 = 1 := by decide

theorem single_417 : Single 417 (reduced 417 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se417

set_option maxRecDepth 100000 in
theorem se423 : (seWalk 423 217 10 423).1.length = 423 ∧
    (seWalk 423 217 10 423).2 = 1 := by decide

theorem single_423 : Single 423 (reduced 423 217 (List.range' 1 10)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se423

set_option maxRecDepth 100000 in
theorem se429 : (seWalk 429 217 5 429).1.length = 429 ∧
    (seWalk 429 217 5 429).2 = 1 := by decide

theorem single_429 : Single 429 (reduced 429 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se429

end Crazy_K217_Base2
