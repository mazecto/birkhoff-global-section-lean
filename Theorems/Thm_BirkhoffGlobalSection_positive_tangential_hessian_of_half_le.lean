import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- Convexity on the light-primary side: for `1/2 ≤ μ < 1` and every `c ≥ 14/5`, the Levi-Civita
Hamiltonian has positive tangential Hessian along the selected component. -/
theorem positive_tangential_hessian_of_half_le (μ c : ℝ)
    (hμhalf : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : 14 / 5 ≤ c) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by sorry

end BirkhoffGlobalSection
