import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_01 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 14680064 2097152 3932160 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 10485760 2097152 14680064 2097152 3932160 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 14680064 2097152 18350080 2621440 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 14680064 2097152 10485760 2097152 18350080 2621440 = true) := by
  sorry

end BirkhoffGlobalSection
