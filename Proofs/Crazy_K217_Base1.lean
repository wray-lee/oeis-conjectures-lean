import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace Crazy_K217_Base1
open Crazy205Spec CrazyProbe

/-! k=217 基点模块 Crazy_K217_Base1: 基点 n0 与初段 m  -/

set_option maxRecDepth 100000 in
theorem se219 : (seWalk 219 217 5 219).1.length = 219 ∧
    (seWalk 219 217 5 219).2 = 1 := by decide

theorem single_219 : Single 219 (reduced 219 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se219

set_option maxRecDepth 100000 in
theorem se225 : (seWalk 225 217 10 225).1.length = 225 ∧
    (seWalk 225 217 10 225).2 = 1 := by decide

theorem single_225 : Single 225 (reduced 225 217 (List.range' 1 10)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se225

set_option maxRecDepth 100000 in
theorem se231 : (seWalk 231 217 5 231).1.length = 231 ∧
    (seWalk 231 217 5 231).2 = 1 := by decide

theorem single_231 : Single 231 (reduced 231 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se231

set_option maxRecDepth 100000 in
theorem se237 : (seWalk 237 217 5 237).1.length = 237 ∧
    (seWalk 237 217 5 237).2 = 1 := by decide

theorem single_237 : Single 237 (reduced 237 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se237

set_option maxRecDepth 100000 in
theorem se243 : (seWalk 243 217 29 243).1.length = 243 ∧
    (seWalk 243 217 29 243).2 = 1 := by decide

theorem single_243 : Single 243 (reduced 243 217 (List.range' 1 29)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se243

set_option maxRecDepth 100000 in
theorem se249 : (seWalk 249 217 5 249).1.length = 249 ∧
    (seWalk 249 217 5 249).2 = 1 := by decide

theorem single_249 : Single 249 (reduced 249 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se249

set_option maxRecDepth 100000 in
theorem se255 : (seWalk 255 217 5 255).1.length = 255 ∧
    (seWalk 255 217 5 255).2 = 1 := by decide

theorem single_255 : Single 255 (reduced 255 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se255

set_option maxRecDepth 100000 in
theorem se261 : (seWalk 261 217 10 261).1.length = 261 ∧
    (seWalk 261 217 10 261).2 = 1 := by decide

theorem single_261 : Single 261 (reduced 261 217 (List.range' 1 10)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se261

set_option maxRecDepth 100000 in
theorem se267 : (seWalk 267 217 5 267).1.length = 267 ∧
    (seWalk 267 217 5 267).2 = 1 := by decide

theorem single_267 : Single 267 (reduced 267 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se267

set_option maxRecDepth 100000 in
theorem se273 : (seWalk 273 217 5 273).1.length = 273 ∧
    (seWalk 273 217 5 273).2 = 1 := by decide

theorem single_273 : Single 273 (reduced 273 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se273

set_option maxRecDepth 100000 in
theorem se279 : (seWalk 279 217 10 279).1.length = 279 ∧
    (seWalk 279 217 10 279).2 = 1 := by decide

theorem single_279 : Single 279 (reduced 279 217 (List.range' 1 10)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se279

set_option maxRecDepth 100000 in
theorem se285 : (seWalk 285 217 5 285).1.length = 285 ∧
    (seWalk 285 217 5 285).2 = 1 := by decide

theorem single_285 : Single 285 (reduced 285 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se285

set_option maxRecDepth 100000 in
theorem se291 : (seWalk 291 217 5 291).1.length = 291 ∧
    (seWalk 291 217 5 291).2 = 1 := by decide

theorem single_291 : Single 291 (reduced 291 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se291

set_option maxRecDepth 100000 in
theorem se297 : (seWalk 297 217 29 297).1.length = 297 ∧
    (seWalk 297 217 29 297).2 = 1 := by decide

theorem single_297 : Single 297 (reduced 297 217 (List.range' 1 29)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se297

set_option maxRecDepth 100000 in
theorem se303 : (seWalk 303 217 5 303).1.length = 303 ∧
    (seWalk 303 217 5 303).2 = 1 := by decide

theorem single_303 : Single 303 (reduced 303 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se303

set_option maxRecDepth 100000 in
theorem se309 : (seWalk 309 217 5 309).1.length = 309 ∧
    (seWalk 309 217 5 309).2 = 1 := by decide

theorem single_309 : Single 309 (reduced 309 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se309

set_option maxRecDepth 100000 in
theorem se315 : (seWalk 315 217 10 315).1.length = 315 ∧
    (seWalk 315 217 10 315).2 = 1 := by decide

theorem single_315 : Single 315 (reduced 315 217 (List.range' 1 10)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se315

set_option maxRecDepth 100000 in
theorem se321 : (seWalk 321 217 5 321).1.length = 321 ∧
    (seWalk 321 217 5 321).2 = 1 := by decide

theorem single_321 : Single 321 (reduced 321 217 (List.range' 1 5)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se321

end Crazy_K217_Base1
