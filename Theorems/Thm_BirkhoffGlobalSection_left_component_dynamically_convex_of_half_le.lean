import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity

namespace BirkhoffGlobalSection

/-- Dynamical convexity around the light primary at every subcritical energy: for every mass ratio
`1/2 ≤ μ < 1` and every `c` below the first critical value, the Levi-Civita flow on the selected component is
dynamically convex. -/
theorem left_component_dynamically_convex_of_half_le (μ c : ℝ) (hμ : 1 / 2 ≤ μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by sorry

end BirkhoffGlobalSection
