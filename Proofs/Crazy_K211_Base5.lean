import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK211Base5
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se329 : (seWalk 329 211 8 329).1.length = 329 ∧
    (seWalk 329 211 8 329).2 = 1 := by decide

theorem single_329 : Single 329 (reduced 329 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se329

set_option maxRecDepth 100000 in
theorem se333 : (seWalk 333 211 4 333).1.length = 333 ∧
    (seWalk 333 211 4 333).2 = 1 := by decide

theorem single_333 : Single 333 (reduced 333 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se333

set_option maxRecDepth 100000 in
theorem se335 : (seWalk 335 211 8 335).1.length = 335 ∧
    (seWalk 335 211 8 335).2 = 1 := by decide

theorem single_335 : Single 335 (reduced 335 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se335

set_option maxRecDepth 100000 in
theorem se339 : (seWalk 339 211 4 339).1.length = 339 ∧
    (seWalk 339 211 4 339).2 = 1 := by decide

theorem single_339 : Single 339 (reduced 339 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se339

set_option maxRecDepth 100000 in
theorem se343 : (seWalk 343 211 8 343).1.length = 343 ∧
    (seWalk 343 211 8 343).2 = 1 := by decide

theorem single_343 : Single 343 (reduced 343 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se343

set_option maxRecDepth 100000 in
theorem se345 : (seWalk 345 211 16 345).1.length = 345 ∧
    (seWalk 345 211 16 345).2 = 1 := by decide

theorem single_345 : Single 345 (reduced 345 211 (List.range' 1 16)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se345

set_option maxRecDepth 100000 in
theorem se351 : (seWalk 351 211 4 351).1.length = 351 ∧
    (seWalk 351 211 4 351).2 = 1 := by decide

theorem single_351 : Single 351 (reduced 351 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se351

set_option maxRecDepth 100000 in
theorem se355 : (seWalk 355 211 8 355).1.length = 355 ∧
    (seWalk 355 211 8 355).2 = 1 := by decide

theorem single_355 : Single 355 (reduced 355 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se355

#print axioms se329
#print axioms se333
#print axioms se335
#print axioms se339
#print axioms se343
#print axioms se345
#print axioms se351
#print axioms se355
end CrazyK211Base5
