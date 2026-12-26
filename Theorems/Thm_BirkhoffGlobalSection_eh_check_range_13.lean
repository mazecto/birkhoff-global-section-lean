import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_13 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 13631488 1048576 9830400 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 15728640 1048576 4587520 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 14680064 2097152 1310720 1310720 = true) := by
  sorry

end BirkhoffGlobalSection
