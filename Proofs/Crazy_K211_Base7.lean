import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK211Base7
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se387 : (seWalk 387 211 4 387).1.length = 387 ∧
    (seWalk 387 211 4 387).2 = 1 := by decide

theorem single_387 : Single 387 (reduced 387 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se387

set_option maxRecDepth 100000 in
theorem se393 : (seWalk 393 211 4 393).1.length = 393 ∧
    (seWalk 393 211 4 393).2 = 1 := by decide

theorem single_393 : Single 393 (reduced 393 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se393

set_option maxRecDepth 100000 in
theorem se395 : (seWalk 395 211 8 395).1.length = 395 ∧
    (seWalk 395 211 8 395).2 = 1 := by decide

theorem single_395 : Single 395 (reduced 395 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se395

set_option maxRecDepth 100000 in
theorem se399 : (seWalk 399 211 22 399).1.length = 399 ∧
    (seWalk 399 211 22 399).2 = 1 := by decide

theorem single_399 : Single 399 (reduced 399 211 (List.range' 1 22)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se399

set_option maxRecDepth 100000 in
theorem se405 : (seWalk 405 211 16 405).1.length = 405 ∧
    (seWalk 405 211 16 405).2 = 1 := by decide

theorem single_405 : Single 405 (reduced 405 211 (List.range' 1 16)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se405

set_option maxRecDepth 100000 in
theorem se411 : (seWalk 411 211 4 411).1.length = 411 ∧
    (seWalk 411 211 4 411).2 = 1 := by decide

theorem single_411 : Single 411 (reduced 411 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se411

set_option maxRecDepth 100000 in
theorem se413 : (seWalk 413 211 8 413).1.length = 413 ∧
    (seWalk 413 211 8 413).2 = 1 := by decide

theorem single_413 : Single 413 (reduced 413 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se413

set_option maxRecDepth 100000 in
theorem se415 : (seWalk 415 211 8 415).1.length = 415 ∧
    (seWalk 415 211 8 415).2 = 1 := by decide

theorem single_415 : Single 415 (reduced 415 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se415

#print axioms se387
#print axioms se393
#print axioms se395
#print axioms se399
#print axioms se405
#print axioms se411
#print axioms se413
#print axioms se415
end CrazyK211Base7
