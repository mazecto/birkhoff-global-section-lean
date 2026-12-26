import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_05 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 6291456 2097152 12582912 4194304 9175040 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 2097152 2097152 12582912 4194304 6553600 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 10485760 2097152 14680064 2097152 18350080 2621440 = true) := by
  sorry

end BirkhoffGlobalSection
