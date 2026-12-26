import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_18 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 15728640 1048576 5898240 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 15204352 524288 15728640 1048576 9830400 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 6291456 2097152 10485760 2097152 3932160 1310720 = true) := by
  sorry

end BirkhoffGlobalSection
