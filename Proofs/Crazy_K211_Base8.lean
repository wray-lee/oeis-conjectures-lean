import Proofs.Crazy_Gen
import Proofs.Crazy205_Bridge
import Proofs.Crazy_Probe
import Mathlib.Tactic

namespace CrazyK211Base8
open Crazy205Spec CrazyProbe

set_option maxRecDepth 100000 in
theorem se417 : (seWalk 417 211 4 417).1.length = 417 ∧
    (seWalk 417 211 4 417).2 = 1 := by decide

theorem single_417 : Single 417 (reduced 417 211 (List.range' 1 4)) :=
  Crazy205Bridge.single_of_seWalk (by norm_num) (by norm_num) se417

#print axioms se417
end CrazyK211Base8
