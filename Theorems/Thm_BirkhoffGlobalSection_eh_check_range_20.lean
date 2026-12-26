import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_20 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 16252928 524288 16252928 524288 8519680 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 2097152 2097152 6291456 2097152 15728640 5242880 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 2097152 2097152 10485760 2097152 15728640 5242880 = true) := by
  sorry

end BirkhoffGlobalSection
