import Definitions.Def_BirkhoffGlobalSection
import Mathlib.Order.Monotone.Defs

namespace BirkhoffGlobalSection

/-- Birkhoff's symmetric half orbit, without rest points. Below the first critical value there is a
trajectory on the selected component which starts perpendicularly on the far half-axis, ends
perpendicularly on the near half-axis, stays strictly below the axis in between, moves strictly
monotonically in the horizontal direction, and whose position velocity never vanishes, the two
endpoints included. -/
theorem birkhoff_shooting_half_orbit_no_rest (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ x : LeftEnergyState μ c, ∃ τ : ℝ, 0 < τ ∧
      (x : Phase) 0 = 0 ∧ (x : Phase) 3 = 0 ∧ (x : Phase) 1 ≠ 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 1 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 2 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 0 ≠ 0 ∧
      (∀ t ∈ Set.Ioo 0 τ,
        relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 1 < 0) ∧
      StrictMonoOn
        (fun t : ℝ => relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 0)
        (Set.Icc 0 τ) ∧
      ∀ t ∈ Set.Icc 0 τ,
        ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c)
              ((φ t x : LeftEnergyState μ c) : Phase) 0 = 0 ∧
            hamiltonianVectorField (leviCivitaHamiltonian μ c)
              ((φ t x : LeftEnergyState μ c) : Phase) 1 = 0) := by sorry

end BirkhoffGlobalSection
