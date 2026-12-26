import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- A prime antipodally closed trajectory becomes a least-period closed orbit
after traversing it twice on a free Levi-Civita cover. -/
theorem antipodal_trajectory_double_lift_is_double_cover {μ c : ℝ}
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hanti : IsAntipodallyEquivariantFlow μ c φ)
    (hfree : IsAntipodallyFreeComponent μ c)
    (δ : AntipodalPeriodicTrajectory φ) :
    IsAntipodalDoubleCover φ
      (antipodalTrajectoryDoubleLift φ hanti δ) := by sorry

end BirkhoffGlobalSection
