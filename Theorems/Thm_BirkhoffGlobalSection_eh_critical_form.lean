import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCriticalForm

namespace BirkhoffGlobalSection

open EHForm

/-- The inequalities `CritForm` hold at all positions of the critical level in the region `Pos`, for all values
`0 ≤ h < 1` of the parameter. -/
theorem eh_critical_form (h m k a b : ℝ) (h0 : 0 ≤ h) (h1 : h < 1) (hm : m * q0 h = h * ww h) (hk : k * q0 h = kq h)
    (hp : Pos h a b) (hN : 0 < nF m k a b) : CritForm m k a b := by sorry

end BirkhoffGlobalSection
