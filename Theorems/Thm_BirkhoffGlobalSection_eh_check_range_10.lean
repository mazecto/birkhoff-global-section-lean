import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_10 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 10485760 2097152 9175040 1310720 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 2097152 2097152 6291456 2097152 2621440 2621440 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 10485760 2097152 6291456 2097152 15728640 5242880 = true) := by
  sorry

end BirkhoffGlobalSection
