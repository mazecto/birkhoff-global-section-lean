import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_34 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 16252928 524288 15204352 524288 8519680 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 13631488 1048576 4587520 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 15204352 524288 15728640 1048576 7208960 655360 = true) := by
  sorry

end BirkhoffGlobalSection
