import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- Convexity of the selected Levi-Civita component persists when the energy is lowered: if the
Levi-Civita Hamiltonian at `(μ, c₀)` has positive tangential Hessian along the selected component, then so
does the one at `(μ, c)` for every `c ≥ c₀`. -/
theorem positive_tangential_hessian_mono (μ c₀ c : ℝ) (hμ1 : μ < 1) (hc : c₀ ≤ c)
    (h : HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c₀) (leftEnergyComponent μ c₀)) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by sorry

end BirkhoffGlobalSection
