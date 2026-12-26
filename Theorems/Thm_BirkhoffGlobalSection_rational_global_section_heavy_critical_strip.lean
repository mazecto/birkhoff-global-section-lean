import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- Around the primary of mass `1 - μ ≥ 1/2`, at every subcritical energy less than `1/50` from the critical one, some geometric retrograde
trajectory has a double lift that bounds a rational disk-like global surface of section. -/
theorem rational_global_section_heavy_critical_strip (μ c : ℝ) (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
      RationalDiskLikeGlobalSurfaceOfSection φ hanti (antipodalTrajectoryDoubleLift φ hanti δ) := by sorry

end BirkhoffGlobalSection
