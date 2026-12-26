import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- If the energy is subcritical with respect to the distance `d`, then on the selected component the distance `2|z|²` to the primary is less
than `d`. -/
theorem left_component_position_lt {μ c a d : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hd : 0 < d) (hd1 : d < 1)
    (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a) {s : Phase} (hs : s ∈ leftEnergyComponent μ c) :
    2 * (s 0 ^ 2 + s 1 ^ 2) < d := by sorry

end BirkhoffGlobalSection
