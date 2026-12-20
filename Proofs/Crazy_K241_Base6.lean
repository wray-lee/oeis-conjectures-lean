import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK241Base6
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se279 : (seWalk 279 241 7 279).1.length = 279 ∧
    (seWalk 279 241 7 279).2 = 1 := by decide

theorem single_279 : Single 279 (reduced 279 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se279

set_option maxRecDepth 100000 in
theorem se295 : (seWalk 295 241 9 295).1.length = 295 ∧
    (seWalk 295 241 9 295).2 = 1 := by decide

theorem single_295 : Single 295 (reduced 295 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se295

set_option maxRecDepth 100000 in
theorem se315 : (seWalk 315 241 19 315).1.length = 315 ∧
    (seWalk 315 241 19 315).2 = 1 := by decide

theorem single_315 : Single 315 (reduced 315 241 (List.range' 1 19)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se315

set_option maxRecDepth 100000 in
theorem se325 : (seWalk 325 241 9 325).1.length = 325 ∧
    (seWalk 325 241 9 325).2 = 1 := by decide

theorem single_325 : Single 325 (reduced 325 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se325

set_option maxRecDepth 100000 in
theorem se333 : (seWalk 333 241 7 333).1.length = 333 ∧
    (seWalk 333 241 7 333).2 = 1 := by decide

theorem single_333 : Single 333 (reduced 333 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se333

set_option maxRecDepth 100000 in
theorem se445 : (seWalk 445 241 9 445).1.length = 445 ∧
    (seWalk 445 241 9 445).2 = 1 := by decide

theorem single_445 : Single 445 (reduced 445 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se445

set_option maxRecDepth 100000 in
theorem se459 : (seWalk 459 241 7 459).1.length = 459 ∧
    (seWalk 459 241 7 459).2 = 1 := by decide

theorem single_459 : Single 459 (reduced 459 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se459

#print axioms se279
#print axioms single_279
#print axioms se295
#print axioms single_295
#print axioms se315
#print axioms single_315
#print axioms se325
#print axioms single_325
#print axioms se333
#print axioms single_333
#print axioms se445
#print axioms single_445
#print axioms se459
#print axioms single_459

end CrazyK241Base6
