import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK211Base2
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se243 : (seWalk 243 211 4 243).1.length = 243 ∧
    (seWalk 243 211 4 243).2 = 1 := by decide

theorem single_243 : Single 243 (reduced 243 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se243

set_option maxRecDepth 100000 in
theorem se245 : (seWalk 245 211 37 245).1.length = 245 ∧
    (seWalk 245 211 37 245).2 = 1 := by decide

theorem single_245 : Single 245 (reduced 245 211 (List.range' 1 37)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se245

set_option maxRecDepth 100000 in
theorem se249 : (seWalk 249 211 4 249).1.length = 249 ∧
    (seWalk 249 211 4 249).2 = 1 := by decide

theorem single_249 : Single 249 (reduced 249 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se249

set_option maxRecDepth 100000 in
theorem se255 : (seWalk 255 211 16 255).1.length = 255 ∧
    (seWalk 255 211 16 255).2 = 1 := by decide

theorem single_255 : Single 255 (reduced 255 211 (List.range' 1 16)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se255

set_option maxRecDepth 100000 in
theorem se259 : (seWalk 259 211 8 259).1.length = 259 ∧
    (seWalk 259 211 8 259).2 = 1 := by decide

theorem single_259 : Single 259 (reduced 259 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se259

set_option maxRecDepth 100000 in
theorem se261 : (seWalk 261 211 4 261).1.length = 261 ∧
    (seWalk 261 211 4 261).2 = 1 := by decide

theorem single_261 : Single 261 (reduced 261 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se261

set_option maxRecDepth 100000 in
theorem se265 : (seWalk 265 211 8 265).1.length = 265 ∧
    (seWalk 265 211 8 265).2 = 1 := by decide

theorem single_265 : Single 265 (reduced 265 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se265

set_option maxRecDepth 100000 in
theorem se267 : (seWalk 267 211 4 267).1.length = 267 ∧
    (seWalk 267 211 4 267).2 = 1 := by decide

theorem single_267 : Single 267 (reduced 267 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se267

#print axioms se243
#print axioms se245
#print axioms se249
#print axioms se255
#print axioms se259
#print axioms se261
#print axioms se265
#print axioms se267
end CrazyK211Base2
