import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK221Base2
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se235 : (seWalk 235 221 6 235).1.length = 235 ∧
    (seWalk 235 221 6 235).2 = 1 := by decide

theorem single_235 : Single 235 (reduced 235 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se235

set_option maxRecDepth 100000 in
theorem se275 : (seWalk 275 221 57 275).1.length = 275 ∧
    (seWalk 275 221 57 275).2 = 1 := by decide

theorem single_275 : Single 275 (reduced 275 221 (List.range' 1 57)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se275

set_option maxRecDepth 100000 in
theorem se285 : (seWalk 285 221 6 285).1.length = 285 ∧
    (seWalk 285 221 6 285).2 = 1 := by decide

theorem single_285 : Single 285 (reduced 285 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se285

set_option maxRecDepth 100000 in
theorem se325 : (seWalk 325 221 6 325).1.length = 325 ∧
    (seWalk 325 221 6 325).2 = 1 := by decide

theorem single_325 : Single 325 (reduced 325 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se325

set_option maxRecDepth 100000 in
theorem se365 : (seWalk 365 221 6 365).1.length = 365 ∧
    (seWalk 365 221 6 365).2 = 1 := by decide

theorem single_365 : Single 365 (reduced 365 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se365

set_option maxRecDepth 100000 in
theorem se405 : (seWalk 405 221 6 405).1.length = 405 ∧
    (seWalk 405 221 6 405).2 = 1 := by decide

theorem single_405 : Single 405 (reduced 405 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se405

set_option maxRecDepth 100000 in
theorem se435 : (seWalk 435 221 6 435).1.length = 435 ∧
    (seWalk 435 221 6 435).2 = 1 := by decide

theorem single_435 : Single 435 (reduced 435 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se435

#print axioms se235
#print axioms single_235
#print axioms se275
#print axioms single_275
#print axioms se285
#print axioms single_285
#print axioms se325
#print axioms single_325
#print axioms se365
#print axioms single_365
#print axioms se405
#print axioms single_405
#print axioms se435
#print axioms single_435

end CrazyK221Base2
