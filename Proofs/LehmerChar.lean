import Proofs.LehmerChar_Basic
import Proofs.LehmerChar_Avg
import Proofs.LehmerChar_Count
import Proofs.LehmerChar_General
import Proofs.LehmerChar_Coef4
import Proofs.LehmerChar_Except
import Proofs.LehmerChar_Except7
import Proofs.LehmerChar_Except8
import Proofs.LehmerChar_Except9
import Proofs.LehmerChar_Table4
import Proofs.LehmerChar_T1
import Proofs.LehmerChar_LowK

/-!
# Single vincular patterns via an orbit character

Aggregate module: re-exports the five character modules `Basic`, `Avg`,
`Count`, `General`, `Table4` together with the coefficient table
(`Coef4`) and the exceptional-point computations (`Except*`). The main
theorems are `vincular4_single_not_homomesic` (T1, in `T1`) and, in
`General`, `endBlock4_single_not_homomesic` (T2),
`consecutive_single_not_homomesic` (T2'),
`vincular_single_homomesic_at_most_two` (T3) and
`classical_single_homomesic_at_most_two` (T3'). The modules `Integral`,
`RootBound`, `LargeK`, `MidK`, `RootEq`, `LowK` treat lengths `k ≥ 20`;
their main theorem is `vincular_single_not_homomesic_of_twenty_le`.
-/
