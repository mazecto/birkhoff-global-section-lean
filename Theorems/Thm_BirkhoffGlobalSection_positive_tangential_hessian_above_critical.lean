import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- Convexity on the heavy-primary side at a fixed distance from the critical energy: for
`0 < μ ≤ 1/2` and `c = 1/50 - firstCriticalValue μ`, the Levi-Civita Hamiltonian has positive tangential
Hessian along the selected component. -/
theorem positive_tangential_hessian_above_critical (μ : ℝ) (hμ0 : 0 < μ) (hμhalf : μ ≤ 1 / 2) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ (1 / 50 - firstCriticalValue μ))
      (leftEnergyComponent μ (1 / 50 - firstCriticalValue μ)) := by sorry

end BirkhoffGlobalSection
