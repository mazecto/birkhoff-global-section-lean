import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCriticalForm
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

namespace BirkhoffGlobalSection

open EHForm EHCheck

/-- Two accepted subdivision trees, one for each chart, imply the inequalities `CritForm` at all positions of the critical
level, for all values `0 ≤ h < 1` of the parameter. -/
theorem eh_critical_form_of_subdivision
    (h₁ : ∃ T : T, chk1 T 8388608 8388608 8388608 8388608 10485760 10485760 = true)
    (h₂ : ∃ T : T, chk2 T 3358720 3358720 8388608 8388608 83886080 83886080 = true)
    (h m k a b : ℝ) (h0 : 0 ≤ h) (h1 : h < 1) (hm : m * q0 h = h * ww h) (hk : k * q0 h = kq h)
    (hp : Pos h a b) (hN : 0 < nF m k a b) : CritForm m k a b := by sorry

end BirkhoffGlobalSection
