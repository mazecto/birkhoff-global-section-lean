import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_12 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 13631488 1048576 11141120 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 16252928 524288 16252928 524288 10158080 327680 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 11534336 1048576 13631488 1048576 13107200 2621440 = true) := by
  sorry

end BirkhoffGlobalSection
