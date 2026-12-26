import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHSubcritical
import Definitions.Def_BirkhoffGlobalSection_EHCriticalForm

namespace BirkhoffGlobalSection

open EHForm

/-- If the inequalities `CritForm` hold at the critical level, then for `1/2 ≤ μ < 1` and every energy below the first
critical value the selected zero-level component of the elliptic-hyperbolic Hamiltonian is strictly convex and star-shaped
at each of its points. -/
theorem eh_left_strictly_convex_of_critical_form
    (HC : ∀ h m k a b : ℝ, 0 ≤ h → h < 1 → m * q0 h = h * ww h → k * q0 h = kq h → Pos h a b →
      0 < nF m k a b → CritForm m k a b)
    (μ c : ℝ) (hμ : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) :
    ∀ y ∈ ehLeftEnergyComponent μ c, IsStrictlyConvexStarShapedAt (ehLeftHamiltonian μ c) y := by sorry

end BirkhoffGlobalSection
