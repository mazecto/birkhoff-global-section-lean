import Definitions.Def_BirkhoffGlobalSection
import Mathlib.Order.Monotone.Defs

namespace BirkhoffGlobalSection

/-- Closing up a symmetric half orbit. Suppose that the trajectory of `x` starts perpendicularly on the
far half-axis, ends perpendicularly on the near half-axis at time `τ`, stays strictly below the axis in
between and moves strictly monotonically in the horizontal direction. Then it is a geometric Birkhoff
retrograde trajectory with base point `x` and quotient period `2 τ`, and it satisfies
`φ (t + 2 τ) x = -φ t x` and `φ (-t) x = -ρ (φ t x)`, where `ρ` is the reflection. -/
theorem geometric_trajectory_of_half_orbit (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (x : LeftEnergyState μ c) (τ : ℝ) (hτ : 0 < τ)
    (hx0 : (x : Phase) 0 = 0) (hx3 : (x : Phase) 3 = 0) (hx1 : (x : Phase) 1 ≠ 0)
    (he1 : ((φ τ x : LeftEnergyState μ c) : Phase) 1 = 0)
    (he2 : ((φ τ x : LeftEnergyState μ c) : Phase) 2 = 0)
    (he0 : ((φ τ x : LeftEnergyState μ c) : Phase) 0 ≠ 0)
    (hlow : ∀ t ∈ Set.Ioo 0 τ, relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 1 < 0)
    (hmono : StrictMonoOn
      (fun t : ℝ => relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 0) (Set.Icc 0 τ)) :
    (∃ δ : AntipodalPeriodicTrajectory φ, δ.point = x ∧ δ.period = 2 * τ ∧
      IsGeometricBirkhoffRetrogradeTrajectory φ δ) ∧
    (∀ t, ((φ (t + 2 * τ) x : LeftEnergyState μ c) : Phase) =
      -((φ t x : LeftEnergyState μ c) : Phase)) ∧
    ∀ t, ((φ (-t) x : LeftEnergyState μ c) : Phase) =
      -jacobiQ₂Reflection ((φ t x : LeftEnergyState μ c) : Phase) := by sorry

end BirkhoffGlobalSection
