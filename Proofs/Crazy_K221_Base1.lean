import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK221Base1
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se265 : (seWalk 265 221 6 265).1.length = 265 ∧
    (seWalk 265 221 6 265).2 = 1 := by decide

theorem single_265 : Single 265 (reduced 265 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se265

set_option maxRecDepth 100000 in
theorem se295 : (seWalk 295 221 6 295).1.length = 295 ∧
    (seWalk 295 221 6 295).2 = 1 := by decide

theorem single_295 : Single 295 (reduced 295 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se295

set_option maxRecDepth 100000 in
theorem se355 : (seWalk 355 221 6 355).1.length = 355 ∧
    (seWalk 355 221 6 355).2 = 1 := by decide

theorem single_355 : Single 355 (reduced 355 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se355

set_option maxRecDepth 100000 in
theorem se385 : (seWalk 385 221 57 385).1.length = 385 ∧
    (seWalk 385 221 57 385).2 = 1 := by decide

theorem single_385 : Single 385 (reduced 385 221 (List.range' 1 57)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se385

#print axioms se265
#print axioms single_265
#print axioms se295
#print axioms single_295
#print axioms se355
#print axioms single_355
#print axioms se385
#print axioms single_385

end CrazyK221Base1
