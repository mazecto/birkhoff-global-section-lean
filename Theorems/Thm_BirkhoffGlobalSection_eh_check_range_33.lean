import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_33 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 6291456 2097152 2621440 2621440 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 6291456 2097152 10485760 2097152 6553600 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 9437184 1048576 14680064 2097152 9175040 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 15728640 1048576 14417920 1310720 = true) := by
  sorry

end BirkhoffGlobalSection
