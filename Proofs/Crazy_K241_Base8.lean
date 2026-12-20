import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK241Base8
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se255 : (seWalk 255 241 19 255).1.length = 255 ∧
    (seWalk 255 241 19 255).2 = 1 := by decide

theorem single_255 : Single 255 (reduced 255 241 (List.range' 1 19)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se255

set_option maxRecDepth 100000 in
theorem se265 : (seWalk 265 241 9 265).1.length = 265 ∧
    (seWalk 265 241 9 265).2 = 1 := by decide

theorem single_265 : Single 265 (reduced 265 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se265

set_option maxRecDepth 100000 in
theorem se297 : (seWalk 297 241 7 297).1.length = 297 ∧
    (seWalk 297 241 7 297).2 = 1 := by decide

theorem single_297 : Single 297 (reduced 297 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se297

set_option maxRecDepth 100000 in
theorem se387 : (seWalk 387 241 7 387).1.length = 387 ∧
    (seWalk 387 241 7 387).2 = 1 := by decide

theorem single_387 : Single 387 (reduced 387 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se387

set_option maxRecDepth 100000 in
theorem se429 : (seWalk 429 241 7 429).1.length = 429 ∧
    (seWalk 429 241 7 429).2 = 1 := by decide

theorem single_429 : Single 429 (reduced 429 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se429

set_option maxRecDepth 100000 in
theorem se471 : (seWalk 471 241 7 471).1.length = 471 ∧
    (seWalk 471 241 7 471).2 = 1 := by decide

theorem single_471 : Single 471 (reduced 471 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se471

set_option maxRecDepth 100000 in
theorem se475 : (seWalk 475 241 9 475).1.length = 475 ∧
    (seWalk 475 241 9 475).2 = 1 := by decide

theorem single_475 : Single 475 (reduced 475 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se475

#print axioms se255
#print axioms single_255
#print axioms se265
#print axioms single_265
#print axioms se297
#print axioms single_297
#print axioms se387
#print axioms single_387
#print axioms se429
#print axioms single_429
#print axioms se471
#print axioms single_471
#print axioms se475
#print axioms single_475

end CrazyK241Base8
