import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK241Base4
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se267 : (seWalk 267 241 7 267).1.length = 267 ∧
    (seWalk 267 241 7 267).2 = 1 := by decide

theorem single_267 : Single 267 (reduced 267 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se267

set_option maxRecDepth 100000 in
theorem se321 : (seWalk 321 241 7 321).1.length = 321 ∧
    (seWalk 321 241 7 321).2 = 1 := by decide

theorem single_321 : Single 321 (reduced 321 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se321

set_option maxRecDepth 100000 in
theorem se363 : (seWalk 363 241 7 363).1.length = 363 ∧
    (seWalk 363 241 7 363).2 = 1 := by decide

theorem single_363 : Single 363 (reduced 363 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se363

set_option maxRecDepth 100000 in
theorem se375 : (seWalk 375 241 19 375).1.length = 375 ∧
    (seWalk 375 241 19 375).2 = 1 := by decide

theorem single_375 : Single 375 (reduced 375 241 (List.range' 1 19)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se375

set_option maxRecDepth 100000 in
theorem se411 : (seWalk 411 241 7 411).1.length = 411 ∧
    (seWalk 411 241 7 411).2 = 1 := by decide

theorem single_411 : Single 411 (reduced 411 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se411

set_option maxRecDepth 100000 in
theorem se415 : (seWalk 415 241 9 415).1.length = 415 ∧
    (seWalk 415 241 9 415).2 = 1 := by decide

theorem single_415 : Single 415 (reduced 415 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se415

set_option maxRecDepth 100000 in
theorem se453 : (seWalk 453 241 7 453).1.length = 453 ∧
    (seWalk 453 241 7 453).2 = 1 := by decide

theorem single_453 : Single 453 (reduced 453 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se453

#print axioms se267
#print axioms single_267
#print axioms se321
#print axioms single_321
#print axioms se363
#print axioms single_363
#print axioms se375
#print axioms single_375
#print axioms se411
#print axioms single_411
#print axioms se415
#print axioms single_415
#print axioms se453
#print axioms single_453

end CrazyK241Base4
