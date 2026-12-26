import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_17 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 16252928 524288 16252928 524288 11141120 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 10485760 2097152 6291456 2097152 2621440 2621440 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 10485760 2097152 10485760 2097152 6553600 1310720 = true) := by
  sorry

end BirkhoffGlobalSection
