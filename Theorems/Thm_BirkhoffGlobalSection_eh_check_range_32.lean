import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_32 :
    (∃ T : EHCheck.T, EHCheck.chk2 T 4198400 839680 8388608 8388608 83886080 83886080 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 10485760 2097152 6553600 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 10485760 2097152 9175040 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 2097152 2097152 2097152 2097152 2621440 2621440 = true) := by
  sorry

end BirkhoffGlobalSection
