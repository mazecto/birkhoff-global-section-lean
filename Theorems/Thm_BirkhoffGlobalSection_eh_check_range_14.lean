import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_14 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 10485760 2097152 6291456 2097152 7864320 2621440 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 11534336 1048576 14680064 2097152 9175040 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 14680064 2097152 6291456 2097152 6553600 1310720 = true) := by
  sorry

end BirkhoffGlobalSection
