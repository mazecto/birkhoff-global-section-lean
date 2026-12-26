import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- Convexity of the selected component at energy `firstCriticalValue μ - 1/50`, for mass ratios in the
stated interval. -/
theorem positive_tangential_hessian_above_critical_range_05a (μ : ℝ) (hμ0 : 0 < μ)
    (hlo : 4327113 / 16777216 ≤ μ) (hhi : μ ≤ 4622601 / 16777216) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ (1 / 50 - firstCriticalValue μ))
      (leftEnergyComponent μ (1 / 50 - firstCriticalValue μ)) := by sorry

end BirkhoffGlobalSection
