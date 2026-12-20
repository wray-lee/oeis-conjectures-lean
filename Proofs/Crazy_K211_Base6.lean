import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK211Base6
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se357 : (seWalk 357 211 22 357).1.length = 357 ∧
    (seWalk 357 211 22 357).2 = 1 := by decide

theorem single_357 : Single 357 (reduced 357 211 (List.range' 1 22)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se357

set_option maxRecDepth 100000 in
theorem se363 : (seWalk 363 211 4 363).1.length = 363 ∧
    (seWalk 363 211 4 363).2 = 1 := by decide

theorem single_363 : Single 363 (reduced 363 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se363

set_option maxRecDepth 100000 in
theorem se365 : (seWalk 365 211 8 365).1.length = 365 ∧
    (seWalk 365 211 8 365).2 = 1 := by decide

theorem single_365 : Single 365 (reduced 365 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se365

set_option maxRecDepth 100000 in
theorem se369 : (seWalk 369 211 4 369).1.length = 369 ∧
    (seWalk 369 211 4 369).2 = 1 := by decide

theorem single_369 : Single 369 (reduced 369 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se369

set_option maxRecDepth 100000 in
theorem se371 : (seWalk 371 211 8 371).1.length = 371 ∧
    (seWalk 371 211 8 371).2 = 1 := by decide

theorem single_371 : Single 371 (reduced 371 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se371

set_option maxRecDepth 100000 in
theorem se375 : (seWalk 375 211 16 375).1.length = 375 ∧
    (seWalk 375 211 16 375).2 = 1 := by decide

theorem single_375 : Single 375 (reduced 375 211 (List.range' 1 16)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se375

set_option maxRecDepth 100000 in
theorem se381 : (seWalk 381 211 4 381).1.length = 381 ∧
    (seWalk 381 211 4 381).2 = 1 := by decide

theorem single_381 : Single 381 (reduced 381 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se381

set_option maxRecDepth 100000 in
theorem se385 : (seWalk 385 211 37 385).1.length = 385 ∧
    (seWalk 385 211 37 385).2 = 1 := by decide

theorem single_385 : Single 385 (reduced 385 211 (List.range' 1 37)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se385

#print axioms se357
#print axioms se363
#print axioms se365
#print axioms se369
#print axioms se371
#print axioms se375
#print axioms se381
#print axioms se385
end CrazyK211Base6
