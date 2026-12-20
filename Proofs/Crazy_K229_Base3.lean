import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace Crazy_K229_Base3
open Crazy205Spec CrazyProbe

/-! k=229 基点模块 Crazy_K229_Base3: 基点 n0 与初段 m  -/

set_option maxRecDepth 100000 in
theorem se381 : (seWalk 381 229 8 381).1.length = 381 ∧
    (seWalk 381 229 8 381).2 = 1 := by decide

theorem single_381 : Single 381 (reduced 381 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se381

set_option maxRecDepth 100000 in
theorem se387 : (seWalk 387 229 8 387).1.length = 387 ∧
    (seWalk 387 229 8 387).2 = 1 := by decide

theorem single_387 : Single 387 (reduced 387 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se387

set_option maxRecDepth 100000 in
theorem se393 : (seWalk 393 229 8 393).1.length = 393 ∧
    (seWalk 393 229 8 393).2 = 1 := by decide

theorem single_393 : Single 393 (reduced 393 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se393

set_option maxRecDepth 100000 in
theorem se399 : (seWalk 399 229 58 399).1.length = 399 ∧
    (seWalk 399 229 58 399).2 = 1 := by decide

theorem single_399 : Single 399 (reduced 399 229 (List.range' 1 58)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se399

set_option maxRecDepth 100000 in
theorem se405 : (seWalk 405 229 8 405).1.length = 405 ∧
    (seWalk 405 229 8 405).2 = 1 := by decide

theorem single_405 : Single 405 (reduced 405 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se405

set_option maxRecDepth 100000 in
theorem se411 : (seWalk 411 229 8 411).1.length = 411 ∧
    (seWalk 411 229 8 411).2 = 1 := by decide

theorem single_411 : Single 411 (reduced 411 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se411

set_option maxRecDepth 100000 in
theorem se417 : (seWalk 417 229 8 417).1.length = 417 ∧
    (seWalk 417 229 8 417).2 = 1 := by decide

theorem single_417 : Single 417 (reduced 417 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se417

set_option maxRecDepth 100000 in
theorem se423 : (seWalk 423 229 8 423).1.length = 423 ∧
    (seWalk 423 229 8 423).2 = 1 := by decide

theorem single_423 : Single 423 (reduced 423 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se423

set_option maxRecDepth 100000 in
theorem se429 : (seWalk 429 229 8 429).1.length = 429 ∧
    (seWalk 429 229 8 429).2 = 1 := by decide

theorem single_429 : Single 429 (reduced 429 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se429

set_option maxRecDepth 100000 in
theorem se435 : (seWalk 435 229 8 435).1.length = 435 ∧
    (seWalk 435 229 8 435).2 = 1 := by decide

theorem single_435 : Single 435 (reduced 435 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se435

set_option maxRecDepth 100000 in
theorem se437 : (seWalk 437 229 21 437).1.length = 437 ∧
    (seWalk 437 229 21 437).2 = 1 := by decide

theorem single_437 : Single 437 (reduced 437 229 (List.range' 1 21)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se437

set_option maxRecDepth 100000 in
theorem se441 : (seWalk 441 229 8 441).1.length = 441 ∧
    (seWalk 441 229 8 441).2 = 1 := by decide

theorem single_441 : Single 441 (reduced 441 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se441

set_option maxRecDepth 100000 in
theorem se447 : (seWalk 447 229 8 447).1.length = 447 ∧
    (seWalk 447 229 8 447).2 = 1 := by decide

theorem single_447 : Single 447 (reduced 447 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se447

set_option maxRecDepth 100000 in
theorem se453 : (seWalk 453 229 8 453).1.length = 453 ∧
    (seWalk 453 229 8 453).2 = 1 := by decide

theorem single_453 : Single 453 (reduced 453 229 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se453

end Crazy_K229_Base3
