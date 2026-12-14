import Proofs.Singmaster_Core
import Proofs.Singmaster_Cert1
import Proofs.Singmaster_Cert2
import Proofs.Singmaster_Cert3
import Proofs.Singmaster_Cert4

/-! Assembly: coresOf value from the level certificate. -/

namespace Singmaster

set_option maxRecDepth 100000 in
theorem coresAux_nilL : ∀ (fuel : ℕ), coresAux fuel 27744 L14 = [] := by
  intro fuel
  induction fuel with
  | zero => rfl
  | succ f ih =>
    have hnil : L14 = [] := rfl
    rw [hnil]
    simp only [coresAux, finishAll, nextLevel, List.flatMap_nil, List.append_nil]
    exact ih

set_option maxRecDepth 100000 in
theorem enum_27744 : coresOf 27744 = [[2, 27744], [2, 2, 2, 2, 2, 2, 5, 87]] := by
  show coresAux 30 27744 L0 = _
  have s0 : coresAux 30 27744 L0 = finishAll 27744 L0 ++ coresAux 29 27744 L1 := by
    rw [show coresAux 30 27744 L0 = finishAll 27744 L0 ++ coresAux 29 27744 (nextLevel 27744 L0) from rfl, step0]
  have s1 : coresAux 29 27744 L1 = finishAll 27744 L1 ++ coresAux 28 27744 L2 := by
    rw [show coresAux 29 27744 L1 = finishAll 27744 L1 ++ coresAux 28 27744 (nextLevel 27744 L1) from rfl, step1]
  have s2 : coresAux 28 27744 L2 = finishAll 27744 L2 ++ coresAux 27 27744 L3 := by
    rw [show coresAux 28 27744 L2 = finishAll 27744 L2 ++ coresAux 27 27744 (nextLevel 27744 L2) from rfl, step2]
  have s3 : coresAux 27 27744 L3 = finishAll 27744 L3 ++ coresAux 26 27744 L4 := by
    rw [show coresAux 27 27744 L3 = finishAll 27744 L3 ++ coresAux 26 27744 (nextLevel 27744 L3) from rfl, step3]
  have s4 : coresAux 26 27744 L4 = finishAll 27744 L4 ++ coresAux 25 27744 L5 := by
    rw [show coresAux 26 27744 L4 = finishAll 27744 L4 ++ coresAux 25 27744 (nextLevel 27744 L4) from rfl, step4]
  have s5 : coresAux 25 27744 L5 = finishAll 27744 L5 ++ coresAux 24 27744 L6 := by
    rw [show coresAux 25 27744 L5 = finishAll 27744 L5 ++ coresAux 24 27744 (nextLevel 27744 L5) from rfl, step5]
  have s6 : coresAux 24 27744 L6 = finishAll 27744 L6 ++ coresAux 23 27744 L7 := by
    rw [show coresAux 24 27744 L6 = finishAll 27744 L6 ++ coresAux 23 27744 (nextLevel 27744 L6) from rfl, step6]
  have s7 : coresAux 23 27744 L7 = finishAll 27744 L7 ++ coresAux 22 27744 L8 := by
    rw [show coresAux 23 27744 L7 = finishAll 27744 L7 ++ coresAux 22 27744 (nextLevel 27744 L7) from rfl, step7]
  have s8 : coresAux 22 27744 L8 = finishAll 27744 L8 ++ coresAux 21 27744 L9 := by
    rw [show coresAux 22 27744 L8 = finishAll 27744 L8 ++ coresAux 21 27744 (nextLevel 27744 L8) from rfl, step8]
  have s9 : coresAux 21 27744 L9 = finishAll 27744 L9 ++ coresAux 20 27744 L10 := by
    rw [show coresAux 21 27744 L9 = finishAll 27744 L9 ++ coresAux 20 27744 (nextLevel 27744 L9) from rfl, step9]
  have s10 : coresAux 20 27744 L10 = finishAll 27744 L10 ++ coresAux 19 27744 L11 := by
    rw [show coresAux 20 27744 L10 = finishAll 27744 L10 ++ coresAux 19 27744 (nextLevel 27744 L10) from rfl, step10]
  have s11 : coresAux 19 27744 L11 = finishAll 27744 L11 ++ coresAux 18 27744 L12 := by
    rw [show coresAux 19 27744 L11 = finishAll 27744 L11 ++ coresAux 18 27744 (nextLevel 27744 L11) from rfl, step11]
  have s12 : coresAux 18 27744 L12 = finishAll 27744 L12 ++ coresAux 17 27744 L13 := by
    rw [show coresAux 18 27744 L12 = finishAll 27744 L12 ++ coresAux 17 27744 (nextLevel 27744 L12) from rfl, step12]
  have s13 : coresAux 17 27744 L13 = finishAll 27744 L13 ++ coresAux 16 27744 L14 := by
    rw [show coresAux 17 27744 L13 = finishAll 27744 L13 ++ coresAux 16 27744 (nextLevel 27744 L13) from rfl, step13]
  rw [s0, fin0, s1, fin1, s2, fin2, s3, fin3, s4, fin4, s5, fin5, s6, fin6, s7, fin7, s8, fin8, s9, fin9, s10, fin10, s11, fin11, s12, fin12, s13, fin13, coresAux_nilL]
  rfl

end Singmaster
