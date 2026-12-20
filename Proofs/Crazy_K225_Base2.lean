import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK225Base2
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se343 : (seWalk 343 225 9 343).1.length = 343 ∧
    (seWalk 343 225 9 343).2 = 1 := by decide

theorem single_343 : Single 343 (reduced 343 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se343

set_option maxRecDepth 100000 in
theorem se357 : (seWalk 357 225 9 357).1.length = 357 ∧
    (seWalk 357 225 9 357).2 = 1 := by decide

theorem single_357 : Single 357 (reduced 357 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se357

set_option maxRecDepth 100000 in
theorem se371 : (seWalk 371 225 9 371).1.length = 371 ∧
    (seWalk 371 225 9 371).2 = 1 := by decide

theorem single_371 : Single 371 (reduced 371 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se371

set_option maxRecDepth 100000 in
theorem se385 : (seWalk 385 225 9 385).1.length = 385 ∧
    (seWalk 385 225 9 385).2 = 1 := by decide

theorem single_385 : Single 385 (reduced 385 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se385

set_option maxRecDepth 100000 in
theorem se399 : (seWalk 399 225 9 399).1.length = 399 ∧
    (seWalk 399 225 9 399).2 = 1 := by decide

theorem single_399 : Single 399 (reduced 399 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se399

set_option maxRecDepth 100000 in
theorem se413 : (seWalk 413 225 9 413).1.length = 413 ∧
    (seWalk 413 225 9 413).2 = 1 := by decide

theorem single_413 : Single 413 (reduced 413 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se413

set_option maxRecDepth 100000 in
theorem se427 : (seWalk 427 225 9 427).1.length = 427 ∧
    (seWalk 427 225 9 427).2 = 1 := by decide

theorem single_427 : Single 427 (reduced 427 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se427

set_option maxRecDepth 100000 in
theorem se441 : (seWalk 441 225 9 441).1.length = 441 ∧
    (seWalk 441 225 9 441).2 = 1 := by decide

theorem single_441 : Single 441 (reduced 441 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se441

#print axioms se343
#print axioms se357
#print axioms se371
#print axioms se385
#print axioms se399
#print axioms se413
#print axioms se427
#print axioms se441
end CrazyK225Base2
