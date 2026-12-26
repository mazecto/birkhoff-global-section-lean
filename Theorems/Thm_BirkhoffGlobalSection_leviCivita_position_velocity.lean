import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- The position velocity of the Levi-Civita Hamiltonian field away from the second collision. -/
theorem leviCivita_position_velocity (μ c : ℝ) (s : Phase) (hD : 0 < secondCollisionDistanceSq s) :
    hamiltonianVectorField (leviCivitaHamiltonian μ c) s 0 =
        s 2 - (2 * (s 0 ^ 2 + s 1 ^ 2) * s 1 + μ * s 1) ∧
      hamiltonianVectorField (leviCivitaHamiltonian μ c) s 1 =
        s 3 - (-(2 * (s 0 ^ 2 + s 1 ^ 2) * s 0) + μ * s 0) := by sorry

end BirkhoffGlobalSection
