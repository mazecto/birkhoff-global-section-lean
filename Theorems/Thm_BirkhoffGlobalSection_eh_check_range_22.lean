import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

theorem eh_check_range_22 :
    (∃ T : EHCheck.T, EHCheck.chk1 T 13631488 1048576 15728640 1048576 11141120 655360 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 2097152 2097152 6291456 2097152 7864320 2621440 = true) ∧
    (∃ T : EHCheck.T, EHCheck.chk1 T 15728640 1048576 13631488 1048576 12451840 655360 = true) := by
  sorry

end BirkhoffGlobalSection
