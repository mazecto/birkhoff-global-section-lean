import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_00 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 10485760 2097152 14680064 2097152 6553600 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 14680064 2097152 10485760 2097152 3932160 1310720 = true) := by
  sorry

end BirkhoffGlobalSection
