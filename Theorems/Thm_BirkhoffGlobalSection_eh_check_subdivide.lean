import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

open EHCheck

/-- If both halves of a box have accepted subdivision trees, so does the box; one part for each side. -/
theorem eh_check_subdivide (fN fO : F3 → F3 → F3 → Bool) (fP : F3 → F3 → F3 → F3 → F3 → F3 → F3 → Bool)
    (a p b q c s l r w : Int) :
    (p = 2 * w → l = a - w → r = a + w → (∃ T, chk fN fO fP T l w b q c s = true) →
      (∃ T, chk fN fO fP T r w b q c s = true) → ∃ T, chk fN fO fP T a p b q c s = true) ∧
    (q = 2 * w → l = b - w → r = b + w → (∃ T, chk fN fO fP T a p l w c s = true) →
      (∃ T, chk fN fO fP T a p r w c s = true) → ∃ T, chk fN fO fP T a p b q c s = true) ∧
    (s = 2 * w → l = c - w → r = c + w → (∃ T, chk fN fO fP T a p b q l w = true) →
      (∃ T, chk fN fO fP T a p b q r w = true) → ∃ T, chk fN fO fP T a p b q c s = true) := by sorry

end BirkhoffGlobalSection
