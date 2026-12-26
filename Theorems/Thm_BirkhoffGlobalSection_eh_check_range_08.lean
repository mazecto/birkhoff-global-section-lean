import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_08 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 14680064 2097152 1310720 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 14680064 2097152 3276800 655360 = true) := by
  sorry

end BirkhoffGlobalSection
