import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK211Base1
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se213 : (seWalk 213 211 4 213).1.length = 213 ∧
    (seWalk 213 211 4 213).2 = 1 := by decide

theorem single_213 : Single 213 (reduced 213 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se213

set_option maxRecDepth 100000 in
theorem se215 : (seWalk 215 211 8 215).1.length = 215 ∧
    (seWalk 215 211 8 215).2 = 1 := by decide

theorem single_215 : Single 215 (reduced 215 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se215

set_option maxRecDepth 100000 in
theorem se217 : (seWalk 217 211 8 217).1.length = 217 ∧
    (seWalk 217 211 8 217).2 = 1 := by decide

theorem single_217 : Single 217 (reduced 217 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se217

set_option maxRecDepth 100000 in
theorem se219 : (seWalk 219 211 4 219).1.length = 219 ∧
    (seWalk 219 211 4 219).2 = 1 := by decide

theorem single_219 : Single 219 (reduced 219 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se219

set_option maxRecDepth 100000 in
theorem se225 : (seWalk 225 211 16 225).1.length = 225 ∧
    (seWalk 225 211 16 225).2 = 1 := by decide

theorem single_225 : Single 225 (reduced 225 211 (List.range' 1 16)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se225

set_option maxRecDepth 100000 in
theorem se231 : (seWalk 231 211 22 231).1.length = 231 ∧
    (seWalk 231 211 22 231).2 = 1 := by decide

theorem single_231 : Single 231 (reduced 231 211 (List.range' 1 22)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se231

set_option maxRecDepth 100000 in
theorem se235 : (seWalk 235 211 8 235).1.length = 235 ∧
    (seWalk 235 211 8 235).2 = 1 := by decide

theorem single_235 : Single 235 (reduced 235 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se235

set_option maxRecDepth 100000 in
theorem se237 : (seWalk 237 211 4 237).1.length = 237 ∧
    (seWalk 237 211 4 237).2 = 1 := by decide

theorem single_237 : Single 237 (reduced 237 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se237

#print axioms se213
#print axioms se215
#print axioms se217
#print axioms se219
#print axioms se225
#print axioms se231
#print axioms se235
#print axioms se237
end CrazyK211Base1
