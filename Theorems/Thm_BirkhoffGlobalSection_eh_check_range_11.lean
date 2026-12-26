import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_11 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 15728640 1048576 12451840 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 10485760 2097152 10485760 2097152 15728640 5242880 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 3145728 1048576 2097152 2097152 15728640 5242880 = true) := by
  sorry

end BirkhoffGlobalSection
