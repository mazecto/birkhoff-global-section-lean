import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_02 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 13631488 1048576 6553600 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 16252928 524288 15204352 524288 11141120 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 14680064 2097152 18350080 2621440 = true) := by
  sorry

end BirkhoffGlobalSection
