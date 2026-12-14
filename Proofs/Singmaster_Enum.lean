import Proofs.Singmaster_Core
import Proofs.Singmaster_EnumGen

/-! Finite enumeration certificate for N(27744), kernel-checked.

The value is proved in `Singmaster_EnumGen.enum_27744` from the explicit
per-layer tables in `Singmaster_CertL` and the chunked `decide +kernel`
steps in `Singmaster_Cert1`..`Cert4`. This module only re-exports it under
the historical name `coresOf_27744_enum`, which `Singmaster_Sol` refers to.
No native evaluation is used anywhere in the Singmaster line. -/

namespace Singmaster

theorem coresOf_27744_enum :
    coresOf 27744 = [[2, 27744], [2, 2, 2, 2, 2, 2, 5, 87]] :=
  enum_27744

end Singmaster
