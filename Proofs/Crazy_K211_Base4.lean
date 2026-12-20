import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK211Base4
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se301 : (seWalk 301 211 8 301).1.length = 301 ∧
    (seWalk 301 211 8 301).2 = 1 := by decide

theorem single_301 : Single 301 (reduced 301 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se301

set_option maxRecDepth 100000 in
theorem se303 : (seWalk 303 211 4 303).1.length = 303 ∧
    (seWalk 303 211 4 303).2 = 1 := by decide

theorem single_303 : Single 303 (reduced 303 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se303

set_option maxRecDepth 100000 in
theorem se305 : (seWalk 305 211 8 305).1.length = 305 ∧
    (seWalk 305 211 8 305).2 = 1 := by decide

theorem single_305 : Single 305 (reduced 305 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se305

set_option maxRecDepth 100000 in
theorem se309 : (seWalk 309 211 4 309).1.length = 309 ∧
    (seWalk 309 211 4 309).2 = 1 := by decide

theorem single_309 : Single 309 (reduced 309 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se309

set_option maxRecDepth 100000 in
theorem se315 : (seWalk 315 211 106 315).1.length = 315 ∧
    (seWalk 315 211 106 315).2 = 1 := by decide

theorem single_315 : Single 315 (reduced 315 211 (List.range' 1 106)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se315

set_option maxRecDepth 100000 in
theorem se321 : (seWalk 321 211 4 321).1.length = 321 ∧
    (seWalk 321 211 4 321).2 = 1 := by decide

theorem single_321 : Single 321 (reduced 321 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se321

set_option maxRecDepth 100000 in
theorem se325 : (seWalk 325 211 8 325).1.length = 325 ∧
    (seWalk 325 211 8 325).2 = 1 := by decide

theorem single_325 : Single 325 (reduced 325 211 (List.range' 1 8)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se325

set_option maxRecDepth 100000 in
theorem se327 : (seWalk 327 211 4 327).1.length = 327 ∧
    (seWalk 327 211 4 327).2 = 1 := by decide

theorem single_327 : Single 327 (reduced 327 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se327

#print axioms se301
#print axioms se303
#print axioms se305
#print axioms se309
#print axioms se315
#print axioms se321
#print axioms se325
#print axioms se327
end CrazyK211Base4
