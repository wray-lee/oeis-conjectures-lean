import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK241Base3
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se245 : (seWalk 245 241 9 245).1.length = 245 ∧
    (seWalk 245 241 9 245).2 = 1 := by decide

theorem single_245 : Single 245 (reduced 245 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se245

set_option maxRecDepth 100000 in
theorem se261 : (seWalk 261 241 7 261).1.length = 261 ∧
    (seWalk 261 241 7 261).2 = 1 := by decide

theorem single_261 : Single 261 (reduced 261 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se261

set_option maxRecDepth 100000 in
theorem se357 : (seWalk 357 241 7 357).1.length = 357 ∧
    (seWalk 357 241 7 357).2 = 1 := by decide

theorem single_357 : Single 357 (reduced 357 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se357

set_option maxRecDepth 100000 in
theorem se395 : (seWalk 395 241 9 395).1.length = 395 ∧
    (seWalk 395 241 9 395).2 = 1 := by decide

theorem single_395 : Single 395 (reduced 395 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se395

set_option maxRecDepth 100000 in
theorem se399 : (seWalk 399 241 7 399).1.length = 399 ∧
    (seWalk 399 241 7 399).2 = 1 := by decide

theorem single_399 : Single 399 (reduced 399 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se399

set_option maxRecDepth 100000 in
theorem se405 : (seWalk 405 241 19 405).1.length = 405 ∧
    (seWalk 405 241 19 405).2 = 1 := by decide

theorem single_405 : Single 405 (reduced 405 241 (List.range' 1 19)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se405

set_option maxRecDepth 100000 in
theorem se447 : (seWalk 447 241 7 447).1.length = 447 ∧
    (seWalk 447 241 7 447).2 = 1 := by decide

theorem single_447 : Single 447 (reduced 447 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se447

#print axioms se245
#print axioms single_245
#print axioms se261
#print axioms single_261
#print axioms se357
#print axioms single_357
#print axioms se395
#print axioms single_395
#print axioms se399
#print axioms single_399
#print axioms se405
#print axioms single_405
#print axioms se447
#print axioms single_447

end CrazyK241Base3
