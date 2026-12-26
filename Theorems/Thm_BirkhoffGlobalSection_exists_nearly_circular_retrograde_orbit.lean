import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- Around the primary of mass `1 - μ ≥ 1/2`, at subcritical energies less than `1/50` from the critical one, there is a geometric retrograde
trajectory whose velocity differs from that of the circular motion with speed `a` by at most `a/25`, relative to the position. -/
theorem exists_nearly_circular_retrograde_orbit {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ a X : ℝ, 0 < a ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧ a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ ∧
      ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧ (δ.point : Phase) 0 = 0 ∧
        ∀ (t : ℝ) (s : Phase), s = ((φ t δ.point : LeftEnergyState μ c) : Phase) →
          ‖((⟨s 2 - μ * s 1, s 3 - μ * s 0⟩ : ℂ) / ⟨s 0, s 1⟩ - Complex.I * a) / a‖ ≤ 1 / 25 ∧ 2 * (s 0 ^ 2 + s 1 ^ 2) / a ≤ X := by sorry

end BirkhoffGlobalSection
