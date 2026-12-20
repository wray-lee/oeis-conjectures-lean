import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK225Base1
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se231 : (seWalk 231 225 9 231).1.length = 231 ∧
    (seWalk 231 225 9 231).2 = 1 := by decide

theorem single_231 : Single 231 (reduced 231 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se231

set_option maxRecDepth 100000 in
theorem se245 : (seWalk 245 225 9 245).1.length = 245 ∧
    (seWalk 245 225 9 245).2 = 1 := by decide

theorem single_245 : Single 245 (reduced 245 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se245

set_option maxRecDepth 100000 in
theorem se259 : (seWalk 259 225 9 259).1.length = 259 ∧
    (seWalk 259 225 9 259).2 = 1 := by decide

theorem single_259 : Single 259 (reduced 259 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se259

set_option maxRecDepth 100000 in
theorem se273 : (seWalk 273 225 9 273).1.length = 273 ∧
    (seWalk 273 225 9 273).2 = 1 := by decide

theorem single_273 : Single 273 (reduced 273 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se273

set_option maxRecDepth 100000 in
theorem se287 : (seWalk 287 225 9 287).1.length = 287 ∧
    (seWalk 287 225 9 287).2 = 1 := by decide

theorem single_287 : Single 287 (reduced 287 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se287

set_option maxRecDepth 100000 in
theorem se301 : (seWalk 301 225 9 301).1.length = 301 ∧
    (seWalk 301 225 9 301).2 = 1 := by decide

theorem single_301 : Single 301 (reduced 301 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se301

set_option maxRecDepth 100000 in
theorem se315 : (seWalk 315 225 9 315).1.length = 315 ∧
    (seWalk 315 225 9 315).2 = 1 := by decide

theorem single_315 : Single 315 (reduced 315 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se315

set_option maxRecDepth 100000 in
theorem se329 : (seWalk 329 225 9 329).1.length = 329 ∧
    (seWalk 329 225 9 329).2 = 1 := by decide

theorem single_329 : Single 329 (reduced 329 225 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se329

#print axioms se231
#print axioms se245
#print axioms se259
#print axioms se273
#print axioms se287
#print axioms se301
#print axioms se315
#print axioms se329
end CrazyK225Base1
