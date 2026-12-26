import Definitions.Def_BirkhoffGlobalSection_EHSubcritical

namespace BirkhoffGlobalSection

/-- The centered-left elliptic-hyperbolic regularization model exists at every
subcritical mass ratio and energy, with no window around a reference energy. -/
theorem eh_left_regularization_subcritical (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) :
    ∃ M : RegularizationModel μ c,
      M.modelHamiltonian = ehLeftHamiltonian μ c ∧
      M.toModel '' leftEnergyComponent μ c = ehLeftEnergyComponent μ c := by sorry

end BirkhoffGlobalSection
