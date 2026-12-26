import Definitions.Def_BirkhoffGlobalSection

open scoped ContDiff

namespace BirkhoffGlobalSection

/-- Around the primary of mass `1 - μ ≥ 1/2`, at subcritical energies less than `1/50` from the critical one, there are a geometric retrograde
trajectory and a complex coordinate `W` on `ℝ⁴`, homogeneous and odd, smooth away from the origin, which together with the position `z` is a
smooth coordinate system there. On the component `W` vanishes exactly on the retrograde orbit, and along the flow it turns clockwise. -/
theorem exists_turning_coordinate_heavy_critical_strip {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ (δ : AntipodalPeriodicTrajectory φ) (a : ℝ) (W : Phase → ℂ) (S : ℂ × ℂ → Phase), IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧ 0 < a ∧
      (∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) ∧ (∀ q, q ≠ 0 → ContDiffAt ℝ ∞ S q) ∧
      (∀ q, (⟨S q 0, S q 1⟩ : ℂ) = q.1 ∧ W (S q) = q.2) ∧ (∀ s, S (⟨s 0, s 1⟩, W s) = s) ∧
      (∀ r : ℝ, 0 < r → ∀ s, W (r • s) = r * W s) ∧ (∀ s, W (-s) = -W s) ∧
      (∀ s ∈ leftEnergyComponent μ c, W s = 0 ↔ ∃ t, ((φ t δ.point : LeftEnergyState μ c) : Phase) = s) ∧
      ∀ (s : ℝ → Phase) (t : ℝ), HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t → s t ∈ leftEnergyComponent μ c →
        ∃ W', HasDerivAt (fun t => W (s t)) W' t ∧ (W (s t) ≠ 0 → (starRingEnd ℂ (W (s t)) * W').im < 0) ∧
          ((⟨s t 0, s t 1⟩ : ℂ) ≠ 0 → ‖W (s t)‖ ≤ 2 / 5 * (a * ‖(⟨s t 0, s t 1⟩ : ℂ)‖) →
            (starRingEnd ℂ (W (s t)) * W').im ≤ -(a / 10 * ‖W (s t)‖ ^ 2)) := by sorry

end BirkhoffGlobalSection
