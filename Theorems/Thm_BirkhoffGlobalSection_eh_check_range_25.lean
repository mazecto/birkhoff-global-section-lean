import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_25 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 16252928 524288 15204352 524288 9830400 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 16252928 524288 15728640 1048576 7208960 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk2 T 5877760 839680 8388608 8388608 83886080 83886080 = true) := by
  sorry

end BirkhoffGlobalSection
