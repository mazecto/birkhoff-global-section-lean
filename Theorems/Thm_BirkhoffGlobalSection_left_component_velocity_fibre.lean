import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- The selected component over its Hill region. For a position `(x, y)` let
`A = (2 (x² + y²) y + μ y, -2 (x² + y²) x + μ x)`, and let
`W (x, y) = |A|² - 2 c (x² + y²) + (1 - μ) + 2 μ (x² + y²) / √D` with the squared second collision
distance `D`; on the zero level, `W` is the squared speed of the position. If a point of the selected
component is not at rest, then `D > 0` and `W > 0` on the whole segment from the origin to its position.
Conversely, if `D > 0` and `W > 0` on the segment from the origin to `(x, y)`, then
`(x, y, A + √W e)` lies on the selected component for every unit vector `e`. -/
theorem left_component_velocity_fibre (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (D W : ℝ → ℝ → ℝ)
    (hD : ∀ x y, D x y = (2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2)
    (hW : ∀ x y, W x y = (2 * (x ^ 2 + y ^ 2) * y + μ * y) ^ 2 +
      (-(2 * (x ^ 2 + y ^ 2) * x) + μ * x) ^ 2 - 2 * c * (x ^ 2 + y ^ 2) + (1 - μ) +
      2 * μ * (x ^ 2 + y ^ 2) / Real.sqrt (D x y)) :
    (∀ s ∈ leftEnergyComponent μ c,
      ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c) s 0 = 0 ∧
        hamiltonianVectorField (leviCivitaHamiltonian μ c) s 1 = 0) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < D (t * s 0) (t * s 1) ∧ 0 < W (t * s 0) (t * s 1)) ∧
    ∀ x y e₀ e₁ : ℝ, e₀ ^ 2 + e₁ ^ 2 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < D (t * x) (t * y) ∧ 0 < W (t * x) (t * y)) →
      (![x, y, 2 * (x ^ 2 + y ^ 2) * y + μ * y + Real.sqrt (W x y) * e₀,
        -(2 * (x ^ 2 + y ^ 2) * x) + μ * x + Real.sqrt (W x y) * e₁] : Phase) ∈
        leftEnergyComponent μ c := by sorry

end BirkhoffGlobalSection
