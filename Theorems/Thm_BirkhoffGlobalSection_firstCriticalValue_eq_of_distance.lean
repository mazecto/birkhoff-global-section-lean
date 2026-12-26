import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- The first critical value in terms of the distance `d` from the primary of mass `1 - μ` to the inner
Lagrange point. -/
theorem firstCriticalValue_eq_of_distance (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      -2 * firstCriticalValue μ + μ * (1 - μ) =
        (1 - μ) * (d ^ 2 + 2 / d) + μ * ((1 - d) ^ 2 + 2 / (1 - d)) := by sorry

end BirkhoffGlobalSection
