import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- Below the first critical value, the selected Levi-Civita component is
strictly star-shaped: the radial vector field is positively transverse to it,
in the form `dH_s(s) > 0`. -/
theorem left_energy_component_radial_derivative_pos (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) :
    ∀ s ∈ leftEnergyComponent μ c,
      0 < fderiv ℝ (leviCivitaHamiltonian μ c) s s := by sorry

end BirkhoffGlobalSection
