import Definitions.Def_BirkhoffGlobalSection_EHSubcritical

namespace BirkhoffGlobalSection

/-- Strict convexity of the elliptic-hyperbolic component around the light primary, at every subcritical
energy with `c < 14/5`: for `1/2 ≤ μ < 1`, the selected zero-level component of the elliptic-hyperbolic
Hamiltonian is strictly convex and star-shaped at each of its points. -/
theorem eh_left_strictly_convex_of_half_le (μ c : ℝ)
    (hμhalf : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) (hc1 : c < 14 / 5) :
    ∀ y ∈ ehLeftEnergyComponent μ c, IsStrictlyConvexStarShapedAt (ehLeftHamiltonian μ c) y := by sorry

end BirkhoffGlobalSection
