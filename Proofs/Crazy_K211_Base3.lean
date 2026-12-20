import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK211Base3
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se273 : (seWalk 273 211 22 273).1.length = 273 ∧
    (seWalk 273 211 22 273).2 = 1 := by decide

theorem single_273 : Single 273 (reduced 273 211 (List.range' 1 22)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se273

set_option maxRecDepth 100000 in
theorem se275 : (seWalk 275 211 8 275).1.length = 275 ∧
    (seWalk 275 211 8 275).2 = 1 := by decide

theorem single_275 : Single 275 (reduced 275 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se275

set_option maxRecDepth 100000 in
theorem se279 : (seWalk 279 211 4 279).1.length = 279 ∧
    (seWalk 279 211 4 279).2 = 1 := by decide

theorem single_279 : Single 279 (reduced 279 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se279

set_option maxRecDepth 100000 in
theorem se285 : (seWalk 285 211 16 285).1.length = 285 ∧
    (seWalk 285 211 16 285).2 = 1 := by decide

theorem single_285 : Single 285 (reduced 285 211 (List.range' 1 16)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se285

set_option maxRecDepth 100000 in
theorem se287 : (seWalk 287 211 8 287).1.length = 287 ∧
    (seWalk 287 211 8 287).2 = 1 := by decide

theorem single_287 : Single 287 (reduced 287 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se287

set_option maxRecDepth 100000 in
theorem se291 : (seWalk 291 211 4 291).1.length = 291 ∧
    (seWalk 291 211 4 291).2 = 1 := by decide

theorem single_291 : Single 291 (reduced 291 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se291

set_option maxRecDepth 100000 in
theorem se295 : (seWalk 295 211 8 295).1.length = 295 ∧
    (seWalk 295 211 8 295).2 = 1 := by decide

theorem single_295 : Single 295 (reduced 295 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se295

set_option maxRecDepth 100000 in
theorem se297 : (seWalk 297 211 4 297).1.length = 297 ∧
    (seWalk 297 211 4 297).2 = 1 := by decide

theorem single_297 : Single 297 (reduced 297 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se297

#print axioms se273
#print axioms se275
#print axioms se279
#print axioms se285
#print axioms se287
#print axioms se291
#print axioms se295
#print axioms se297
end CrazyK211Base3
