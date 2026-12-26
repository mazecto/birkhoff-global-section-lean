import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_07 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 1048576 1048576 2097152 2097152 15728640 5242880 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 11534336 1048576 15728640 1048576 13107200 2621440 = true) := by
  sorry

end BirkhoffGlobalSection
