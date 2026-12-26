import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_03 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 14680064 2097152 10485760 2097152 1310720 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 6291456 2097152 12582912 4194304 1310720 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 13631488 1048576 14417920 1310720 = true) := by
  sorry

end BirkhoffGlobalSection
