import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity

namespace BirkhoffGlobalSection

/-- Dynamical convexity around the heavy primary away from the critical energy: for every mass ratio `0 < μ ≤ 1/2`
and every `c` with `c + firstCriticalValue μ ≥ 1/50`, the Levi-Civita flow on the selected component is dynamically
convex. -/
theorem left_component_dynamically_convex_heavy_away_from_critical (μ c : ℝ) (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2)
    (hc : 1 / 50 - firstCriticalValue μ ≤ c) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by sorry

end BirkhoffGlobalSection
