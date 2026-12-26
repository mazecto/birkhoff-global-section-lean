import Definitions.Def_BirkhoffGlobalSection

open scoped ContDiff

namespace BirkhoffGlobalSection

/-- Along a geometric retrograde trajectory whose scaled velocity `ν` relative to the circular motion with speed `a` satisfies `|ν| ≤ 1/25`, the
velocity `ν` is a smooth function `p` of the angle `θ` of the position `z`, with period `π`, and `p` solves the equation of motion in `θ`. -/
theorem retrograde_orbit_angle_profile {μ c a : ℝ} (ha : 0 < a) (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    {φ : Flow ℝ (LeftEnergyState μ c)} (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (hanti : IsAntipodallyEquivariantFlow μ c φ)
    {δ : AntipodalPeriodicTrajectory φ} (hδ : IsGeometricBirkhoffRetrogradeTrajectory φ δ) {z ν : ℝ → ℂ} {x : ℝ → ℝ}
    (hz : ∀ t, z t = ⟨((φ t δ.point : LeftEnergyState μ c) : Phase) 0, ((φ t δ.point : LeftEnergyState μ c) : Phase) 1⟩)
    (hν : ∀ t, ν t = ((⟨((φ t δ.point : LeftEnergyState μ c) : Phase) 2 - μ * ((φ t δ.point : LeftEnergyState μ c) : Phase) 1,
      ((φ t δ.point : LeftEnergyState μ c) : Phase) 3 - μ * ((φ t δ.point : LeftEnergyState μ c) : Phase) 0⟩ : ℂ) / z t - Complex.I * a) / a)
    (hx : ∀ t, x t = 2 * (((φ t δ.point : LeftEnergyState μ c) : Phase) 0 ^ 2 + ((φ t δ.point : LeftEnergyState μ c) : Phase) 1 ^ 2) / a)
    (hsmall : ∀ t, ‖ν t‖ ≤ 1 / 25) :
    ∃ p : ℝ → ℂ, ContDiff ℝ ∞ p ∧ Function.Periodic p Real.pi ∧ (∀ θ : ℝ, ‖p θ‖ ≤ 1 / 25) ∧
      (∀ θ : ℝ, ∃ τ ρ : ℝ, 0 < ρ ∧ z τ = ρ * Complex.exp (θ * Complex.I) ∧ ν τ = p θ ∧
        ∀ (q H : ℂ) (T : ℝ), q = ((a * x τ : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) → T = ‖1 - q‖⁻¹ - 1 - q.re →
          H = starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹ - 1) + ((T / (1 + x τ) : ℝ) : ℂ) →
          deriv p θ = (-2 * Complex.I * p θ - p θ ^ 2 + ((x τ * ‖p θ‖ ^ 2 / (1 + x τ) : ℝ) : ℂ) + 2 * μ * (H / (a : ℂ) ^ 2)) /
            ((1 + x τ + (p θ).im : ℝ) : ℂ)) ∧
      ∀ τ, ∃ θ ρ : ℝ, 0 < ρ ∧ z τ = ρ * Complex.exp (θ * Complex.I) ∧ ν τ = p θ := by sorry

end BirkhoffGlobalSection
