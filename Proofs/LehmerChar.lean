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

/-!
# Single vincular patterns via an orbit character

Aggregate module: re-exports the five character modules `Basic`, `Avg`,
`Count`, `General`, `Table4` together with the coefficient table
(`Coef4`) and the exceptional-point computations (`Except*`). The main
theorems are `vincular4_single_not_homomesic` (in `T1`) and, in
`General`, `endBlock4_single_not_homomesic`,
`consecutive_single_not_homomesic`,
`vincular_single_homomesic_at_most_two` and
`classical_single_homomesic_at_most_two`.
-/
