import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Every smooth `1`-periodic map `μ : ℝ → F` into a real normed space has the form
`μ t = h (e^{2πit})` for a smooth `h : ℂ → F`. -/
theorem exists_contDiff_comp_ccwLoop_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : ℝ → F) (hμ : ContDiff ℝ ∞ μ) (hper : Function.Periodic μ 1) :
    ∃ h : ℂ → F, ContDiff ℝ ∞ h ∧ ∀ t : ℝ, h (ccwLoop 1 t) = μ t := by
  sorry

end FiniteEnergyPlane
