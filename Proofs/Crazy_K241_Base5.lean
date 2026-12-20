import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK241Base5
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se273 : (seWalk 273 241 7 273).1.length = 273 ∧
    (seWalk 273 241 7 273).2 = 1 := by decide

theorem single_273 : Single 273 (reduced 273 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se273

set_option maxRecDepth 100000 in
theorem se327 : (seWalk 327 241 7 327).1.length = 327 ∧
    (seWalk 327 241 7 327).2 = 1 := by decide

theorem single_327 : Single 327 (reduced 327 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se327

set_option maxRecDepth 100000 in
theorem se345 : (seWalk 345 241 19 345).1.length = 345 ∧
    (seWalk 345 241 19 345).2 = 1 := by decide

theorem single_345 : Single 345 (reduced 345 241 (List.range' 1 19)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se345

set_option maxRecDepth 100000 in
theorem se355 : (seWalk 355 241 9 355).1.length = 355 ∧
    (seWalk 355 241 9 355).2 = 1 := by decide

theorem single_355 : Single 355 (reduced 355 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se355

set_option maxRecDepth 100000 in
theorem se369 : (seWalk 369 241 7 369).1.length = 369 ∧
    (seWalk 369 241 7 369).2 = 1 := by decide

theorem single_369 : Single 369 (reduced 369 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se369

set_option maxRecDepth 100000 in
theorem se417 : (seWalk 417 241 7 417).1.length = 417 ∧
    (seWalk 417 241 7 417).2 = 1 := by decide

theorem single_417 : Single 417 (reduced 417 241 (List.range' 1 7)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se417

set_option maxRecDepth 100000 in
theorem se425 : (seWalk 425 241 9 425).1.length = 425 ∧
    (seWalk 425 241 9 425).2 = 1 := by decide

theorem single_425 : Single 425 (reduced 425 241 (List.range' 1 9)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se425

#print axioms se273
#print axioms single_273
#print axioms se327
#print axioms single_327
#print axioms se345
#print axioms single_345
#print axioms se355
#print axioms single_355
#print axioms se369
#print axioms single_369
#print axioms se417
#print axioms single_417
#print axioms se425
#print axioms single_425

end CrazyK241Base5
