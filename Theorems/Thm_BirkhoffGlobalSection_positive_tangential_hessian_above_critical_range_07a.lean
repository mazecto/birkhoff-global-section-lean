import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- Convexity of the selected component at energy `firstCriticalValue μ - 1/50`, for mass ratios in the
stated interval. -/
theorem positive_tangential_hessian_above_critical_range_07a (μ : ℝ) (hμ0 : 0 < μ)
    (hlo : 3313112 / 16777216 ≤ μ) (hhi : μ ≤ 3538092 / 16777216) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ (1 / 50 - firstCriticalValue μ))
      (leftEnergyComponent μ (1 / 50 - firstCriticalValue μ)) := by sorry

end BirkhoffGlobalSection
