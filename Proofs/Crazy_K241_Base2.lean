import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK241Base2
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se249 : (seWalk 249 241 7 249).1.length = 249 ∧
    (seWalk 249 241 7 249).2 = 1 := by decide

theorem single_249 : Single 249 (reduced 249 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se249

set_option maxRecDepth 100000 in
theorem se275 : (seWalk 275 241 9 275).1.length = 275 ∧
    (seWalk 275 241 9 275).2 = 1 := by decide

theorem single_275 : Single 275 (reduced 275 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se275

set_option maxRecDepth 100000 in
theorem se309 : (seWalk 309 241 7 309).1.length = 309 ∧
    (seWalk 309 241 7 309).2 = 1 := by decide

theorem single_309 : Single 309 (reduced 309 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se309

set_option maxRecDepth 100000 in
theorem se385 : (seWalk 385 241 9 385).1.length = 385 ∧
    (seWalk 385 241 9 385).2 = 1 := by decide

theorem single_385 : Single 385 (reduced 385 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se385

set_option maxRecDepth 100000 in
theorem se393 : (seWalk 393 241 7 393).1.length = 393 ∧
    (seWalk 393 241 7 393).2 = 1 := by decide

theorem single_393 : Single 393 (reduced 393 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se393

set_option maxRecDepth 100000 in
theorem se435 : (seWalk 435 241 19 435).1.length = 435 ∧
    (seWalk 435 241 19 435).2 = 1 := by decide

theorem single_435 : Single 435 (reduced 435 241 (List.range' 1 19)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se435

set_option maxRecDepth 100000 in
theorem se441 : (seWalk 441 241 7 441).1.length = 441 ∧
    (seWalk 441 241 7 441).2 = 1 := by decide

theorem single_441 : Single 441 (reduced 441 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se441

#print axioms se249
#print axioms single_249
#print axioms se275
#print axioms single_275
#print axioms se309
#print axioms single_309
#print axioms se385
#print axioms single_385
#print axioms se393
#print axioms single_393
#print axioms se435
#print axioms single_435
#print axioms se441
#print axioms single_441

end CrazyK241Base2
