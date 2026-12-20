import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK241Base1
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se243 : (seWalk 243 241 7 243).1.length = 243 ∧
    (seWalk 243 241 7 243).2 = 1 := by decide

theorem single_243 : Single 243 (reduced 243 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se243

set_option maxRecDepth 100000 in
theorem se303 : (seWalk 303 241 7 303).1.length = 303 ∧
    (seWalk 303 241 7 303).2 = 1 := by decide

theorem single_303 : Single 303 (reduced 303 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se303

set_option maxRecDepth 100000 in
theorem se305 : (seWalk 305 241 9 305).1.length = 305 ∧
    (seWalk 305 241 9 305).2 = 1 := by decide

theorem single_305 : Single 305 (reduced 305 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se305

set_option maxRecDepth 100000 in
theorem se335 : (seWalk 335 241 9 335).1.length = 335 ∧
    (seWalk 335 241 9 335).2 = 1 := by decide

theorem single_335 : Single 335 (reduced 335 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se335

set_option maxRecDepth 100000 in
theorem se351 : (seWalk 351 241 7 351).1.length = 351 ∧
    (seWalk 351 241 7 351).2 = 1 := by decide

theorem single_351 : Single 351 (reduced 351 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se351

set_option maxRecDepth 100000 in
theorem se465 : (seWalk 465 241 19 465).1.length = 465 ∧
    (seWalk 465 241 19 465).2 = 1 := by decide

theorem single_465 : Single 465 (reduced 465 241 (List.range' 1 19)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se465

set_option maxRecDepth 100000 in
theorem se477 : (seWalk 477 241 7 477).1.length = 477 ∧
    (seWalk 477 241 7 477).2 = 1 := by decide

theorem single_477 : Single 477 (reduced 477 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se477

#print axioms se243
#print axioms single_243
#print axioms se303
#print axioms single_303
#print axioms se305
#print axioms single_305
#print axioms se335
#print axioms single_335
#print axioms se351
#print axioms single_351
#print axioms se465
#print axioms single_465
#print axioms se477
#print axioms single_477

end CrazyK241Base1
