import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- The point `(0, a, w₁, 0)` with `w₁` the larger root of the energy equation lies on the selected Levi-Civita component, provided the discriminant is positive for all `|s| ≤ |a|`. -/
theorem axis_launch_point_mem_leftEnergyComponent (μ c a : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hdisc : ∀ s : ℝ, |s| ≤ |a| →
      0 < (2 * s ^ 3 + μ * s) ^ 2 - 2 * c * s ^ 2 + (1 - μ) + 2 * μ * s ^ 2 / (2 * s ^ 2 + 1)) :
    (![0, a, 2 * a ^ 3 + μ * a + Real.sqrt ((2 * a ^ 3 + μ * a) ^ 2 - 2 * c * a ^ 2 + (1 - μ)
      + 2 * μ * a ^ 2 / (2 * a ^ 2 + 1)), 0] : Phase) ∈ leftEnergyComponent μ c := by sorry

end BirkhoffGlobalSection
