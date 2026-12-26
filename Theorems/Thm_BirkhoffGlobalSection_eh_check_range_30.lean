import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_30 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 14680064 2097152 2097152 2097152 2621440 2621440 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 15204352 524288 15728640 1048576 8519680 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 10485760 2097152 13107200 2621440 = true) := by
  sorry

end BirkhoffGlobalSection
