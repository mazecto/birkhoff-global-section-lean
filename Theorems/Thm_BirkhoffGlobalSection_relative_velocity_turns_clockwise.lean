import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- The vector `P - i a z`, where `P = (w₁ - μ z₂) + i (w₂ - μ z₁)`, turns strictly clockwise along the Levi-Civita flow at the collision and at
every point of the component where `|P - i a z| ≥ (2/5) a |z|`, for energies less than `1/50` from the critical one. -/
theorem relative_velocity_turns_clockwise {μ a c d : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (hd : 1 / 2 ≤ d) (hd1 : d < 1)
    (hdμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    {s : ℝ → Phase} {t : ℝ} (hs : HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t)
    (hm : s t ∈ leftEnergyComponent μ c)
    (hv : (⟨s t 0, s t 1⟩ : ℂ) = 0 ∨
      2 / 5 ≤ ‖((⟨s t 2 - μ * s t 1, s t 3 - μ * s t 0⟩ : ℂ) / ⟨s t 0, s t 1⟩ - Complex.I * a) / a‖) :
    ∃ W' : ℂ, HasDerivAt (fun t => (⟨s t 2 - μ * s t 1, s t 3 - μ * s t 0⟩ : ℂ) - Complex.I * a * ⟨s t 0, s t 1⟩) W' t ∧
      (starRingEnd ℂ ((⟨s t 2 - μ * s t 1, s t 3 - μ * s t 0⟩ : ℂ) - Complex.I * a * ⟨s t 0, s t 1⟩) * W').im < 0 := by sorry

end BirkhoffGlobalSection
