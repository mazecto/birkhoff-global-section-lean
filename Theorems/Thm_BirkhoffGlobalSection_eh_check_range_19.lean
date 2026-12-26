import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_19 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 6291456 2097152 2097152 2097152 15728640 5242880 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 15728640 1048576 9830400 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 2097152 2097152 2097152 2097152 7864320 2621440 = true) := by
  sorry

end BirkhoffGlobalSection
