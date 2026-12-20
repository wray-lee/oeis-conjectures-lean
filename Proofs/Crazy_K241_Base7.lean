import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK241Base7
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se285 : (seWalk 285 241 19 285).1.length = 285 ∧
    (seWalk 285 241 19 285).2 = 1 := by decide

theorem single_285 : Single 285 (reduced 285 241 (List.range' 1 19)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se285

set_option maxRecDepth 100000 in
theorem se291 : (seWalk 291 241 7 291).1.length = 291 ∧
    (seWalk 291 241 7 291).2 = 1 := by decide

theorem single_291 : Single 291 (reduced 291 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se291

set_option maxRecDepth 100000 in
theorem se339 : (seWalk 339 241 7 339).1.length = 339 ∧
    (seWalk 339 241 7 339).2 = 1 := by decide

theorem single_339 : Single 339 (reduced 339 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se339

set_option maxRecDepth 100000 in
theorem se365 : (seWalk 365 241 9 365).1.length = 365 ∧
    (seWalk 365 241 9 365).2 = 1 := by decide

theorem single_365 : Single 365 (reduced 365 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se365

set_option maxRecDepth 100000 in
theorem se381 : (seWalk 381 241 7 381).1.length = 381 ∧
    (seWalk 381 241 7 381).2 = 1 := by decide

theorem single_381 : Single 381 (reduced 381 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se381

set_option maxRecDepth 100000 in
theorem se423 : (seWalk 423 241 7 423).1.length = 423 ∧
    (seWalk 423 241 7 423).2 = 1 := by decide

theorem single_423 : Single 423 (reduced 423 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se423

set_option maxRecDepth 100000 in
theorem se455 : (seWalk 455 241 9 455).1.length = 455 ∧
    (seWalk 455 241 9 455).2 = 1 := by decide

theorem single_455 : Single 455 (reduced 455 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se455

#print axioms se285
#print axioms single_285
#print axioms se291
#print axioms single_291
#print axioms se339
#print axioms single_339
#print axioms se365
#print axioms single_365
#print axioms se381
#print axioms single_381
#print axioms se423
#print axioms single_423
#print axioms se455
#print axioms single_455

end CrazyK241Base7
