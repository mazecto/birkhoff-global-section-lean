import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_26 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 15204352 524288 15728640 1048576 11141120 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 15728640 1048576 8519680 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk2 T 1679360 1679360 8388608 8388608 83886080 83886080 = true) := by
  sorry

end BirkhoffGlobalSection
