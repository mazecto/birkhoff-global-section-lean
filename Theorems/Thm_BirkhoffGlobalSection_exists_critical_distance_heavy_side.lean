import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- For `0 < μ ≤ 1/2` the first critical value is given by the distance `d ∈ [1/2, 1)` of the inner equilibrium from the primary of mass `1 - μ`. -/
theorem exists_critical_distance_heavy_side {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) :
    ∃ d : ℝ, 1 / 2 ≤ d ∧ d < 1 ∧ μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3) ∧
      (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + μ ^ 2 / 2 + μ = -firstCriticalValue μ := by sorry

end BirkhoffGlobalSection
