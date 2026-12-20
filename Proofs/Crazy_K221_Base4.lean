import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK221Base4
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se253 : (seWalk 253 221 13 253).1.length = 253 ∧
    (seWalk 253 221 13 253).2 = 1 := by decide

theorem single_253 : Single 253 (reduced 253 221 (List.range' 1 13)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se253

set_option maxRecDepth 100000 in
theorem se255 : (seWalk 255 221 6 255).1.length = 255 ∧
    (seWalk 255 221 6 255).2 = 1 := by decide

theorem single_255 : Single 255 (reduced 255 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se255

set_option maxRecDepth 100000 in
theorem se297 : (seWalk 297 221 13 297).1.length = 297 ∧
    (seWalk 297 221 13 297).2 = 1 := by decide

theorem single_297 : Single 297 (reduced 297 221 (List.range' 1 13)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se297

set_option maxRecDepth 100000 in
theorem se305 : (seWalk 305 221 6 305).1.length = 305 ∧
    (seWalk 305 221 6 305).2 = 1 := by decide

theorem single_305 : Single 305 (reduced 305 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se305

set_option maxRecDepth 100000 in
theorem se335 : (seWalk 335 221 6 335).1.length = 335 ∧
    (seWalk 335 221 6 335).2 = 1 := by decide

theorem single_335 : Single 335 (reduced 335 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se335

set_option maxRecDepth 100000 in
theorem se363 : (seWalk 363 221 13 363).1.length = 363 ∧
    (seWalk 363 221 13 363).2 = 1 := by decide

theorem single_363 : Single 363 (reduced 363 221 (List.range' 1 13)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se363

set_option maxRecDepth 100000 in
theorem se395 : (seWalk 395 221 6 395).1.length = 395 ∧
    (seWalk 395 221 6 395).2 = 1 := by decide

theorem single_395 : Single 395 (reduced 395 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se395

set_option maxRecDepth 100000 in
theorem se407 : (seWalk 407 221 13 407).1.length = 407 ∧
    (seWalk 407 221 13 407).2 = 1 := by decide

theorem single_407 : Single 407 (reduced 407 221 (List.range' 1 13)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se407

set_option maxRecDepth 100000 in
theorem se415 : (seWalk 415 221 6 415).1.length = 415 ∧
    (seWalk 415 221 6 415).2 = 1 := by decide

theorem single_415 : Single 415 (reduced 415 221 (List.range' 1 6)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se415

#print axioms se253
#print axioms single_253
#print axioms se255
#print axioms single_255
#print axioms se297
#print axioms single_297
#print axioms se305
#print axioms single_305
#print axioms se335
#print axioms single_335
#print axioms se363
#print axioms single_363
#print axioms se395
#print axioms single_395
#print axioms se407
#print axioms single_407
#print axioms se415
#print axioms single_415

end CrazyK221Base4
