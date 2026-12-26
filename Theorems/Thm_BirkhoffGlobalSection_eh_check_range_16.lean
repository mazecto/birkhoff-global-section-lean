import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_16 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 13631488 1048576 13107200 2621440 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 9437184 1048576 14680064 2097152 13107200 2621440 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 2097152 2097152 14680064 2097152 15728640 5242880 = true) := by
  sorry

end BirkhoffGlobalSection
