import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_23 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 10485760 2097152 2097152 2097152 7864320 2621440 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 6291456 2097152 14680064 2097152 6553600 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 13631488 1048576 8519680 655360 = true) := by
  sorry

end BirkhoffGlobalSection
