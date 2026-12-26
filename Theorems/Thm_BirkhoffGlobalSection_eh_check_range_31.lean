import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_31 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 14680064 2097152 2097152 2097152 15728640 5242880 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 14680064 2097152 6291456 2097152 15728640 5242880 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 13631488 1048576 6553600 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 15728640 1048576 12451840 655360 = true) := by
  sorry

end BirkhoffGlobalSection
