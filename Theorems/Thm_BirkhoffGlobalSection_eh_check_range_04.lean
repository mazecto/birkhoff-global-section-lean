import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_04 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 15728640 1048576 6553600 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 6291456 2097152 14680064 2097152 3932160 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 15728640 1048576 14417920 1310720 = true) := by
  sorry

end BirkhoffGlobalSection
