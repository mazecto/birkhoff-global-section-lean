import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- The action of a periodic orbit `R` of `HryniewiczCriterion` is the same whether computed with
`HryniewiczCriterion.liouvilleForm` or, after the identification `ofR4`, with the Liouville form of
`FiniteEnergyPlane`. -/
theorem integral_liouvilleForm_eq (H₀ : HryniewiczCriterion.R4 → ℝ)
    (R : HryniewiczCriterion.PeriodicOrbit H₀) :
    (∫ t in (0 : ℝ)..R.T, HryniewiczCriterion.liouvilleForm (R.x t) (deriv R.x t)) =
      ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) := by
  sorry

end FiniteEnergyPlane
