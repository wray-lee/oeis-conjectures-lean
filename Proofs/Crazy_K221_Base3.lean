import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK221Base3
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se225 : (seWalk 225 221 6 225).1.length = 225 ∧
    (seWalk 225 221 6 225).2 = 1 := by decide

theorem single_225 : Single 225 (reduced 225 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se225

set_option maxRecDepth 100000 in
theorem se231 : (seWalk 231 221 13 231).1.length = 231 ∧
    (seWalk 231 221 13 231).2 = 1 := by decide

theorem single_231 : Single 231 (reduced 231 221 (List.range' 1 13)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se231

set_option maxRecDepth 100000 in
theorem se245 : (seWalk 245 221 6 245).1.length = 245 ∧
    (seWalk 245 221 6 245).2 = 1 := by decide

theorem single_245 : Single 245 (reduced 245 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se245

set_option maxRecDepth 100000 in
theorem se315 : (seWalk 315 221 6 315).1.length = 315 ∧
    (seWalk 315 221 6 315).2 = 1 := by decide

theorem single_315 : Single 315 (reduced 315 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se315

set_option maxRecDepth 100000 in
theorem se319 : (seWalk 319 221 13 319).1.length = 319 ∧
    (seWalk 319 221 13 319).2 = 1 := by decide

theorem single_319 : Single 319 (reduced 319 221 (List.range' 1 13)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se319

set_option maxRecDepth 100000 in
theorem se341 : (seWalk 341 221 13 341).1.length = 341 ∧
    (seWalk 341 221 13 341).2 = 1 := by decide

theorem single_341 : Single 341 (reduced 341 221 (List.range' 1 13)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se341

set_option maxRecDepth 100000 in
theorem se345 : (seWalk 345 221 6 345).1.length = 345 ∧
    (seWalk 345 221 6 345).2 = 1 := by decide

theorem single_345 : Single 345 (reduced 345 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se345

set_option maxRecDepth 100000 in
theorem se375 : (seWalk 375 221 6 375).1.length = 375 ∧
    (seWalk 375 221 6 375).2 = 1 := by decide

theorem single_375 : Single 375 (reduced 375 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se375

set_option maxRecDepth 100000 in
theorem se425 : (seWalk 425 221 6 425).1.length = 425 ∧
    (seWalk 425 221 6 425).2 = 1 := by decide

theorem single_425 : Single 425 (reduced 425 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se425

set_option maxRecDepth 100000 in
theorem se429 : (seWalk 429 221 13 429).1.length = 429 ∧
    (seWalk 429 221 13 429).2 = 1 := by decide

theorem single_429 : Single 429 (reduced 429 221 (List.range' 1 13)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se429

#print axioms se225
#print axioms single_225
#print axioms se231
#print axioms single_231
#print axioms se245
#print axioms single_245
#print axioms se315
#print axioms single_315
#print axioms se319
#print axioms single_319
#print axioms se341
#print axioms single_341
#print axioms se345
#print axioms single_345
#print axioms se375
#print axioms single_375
#print axioms se425
#print axioms single_425
#print axioms se429
#print axioms single_429

end CrazyK221Base3
