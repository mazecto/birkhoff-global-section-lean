import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity

namespace BirkhoffGlobalSection

/-- Retrograde rational sections under dynamical convexity. Let `0 < μ < 1` and let the energy be below
the first critical value. If the Levi-Civita flow on the selected component is dynamically convex, then
there is a geometric Birkhoff retrograde trajectory whose closed double lift binds a rational disk-like
global surface of section in the antipodal quotient. -/
theorem exists_rational_global_section_of_dynamically_convex (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (hdc : IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c))
    (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ,
      IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
        RationalDiskLikeGlobalSurfaceOfSection φ hanti
          (antipodalTrajectoryDoubleLift φ hanti δ) := by sorry

end BirkhoffGlobalSection
