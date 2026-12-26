import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_06 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 6291456 2097152 4194304 4194304 2621440 2621440 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 6291456 2097152 14680064 2097152 15728640 5242880 = true) := by
  sorry

end BirkhoffGlobalSection
