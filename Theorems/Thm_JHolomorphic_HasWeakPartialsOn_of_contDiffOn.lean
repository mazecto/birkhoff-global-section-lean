import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory
open scoped ContDiff

/-- If `u : ℂ → E` is `C¹` on an open set `U`, then its classical partial derivatives
`Du(z) 1` and `Du(z) i` are weak partial derivatives of `u` on `U`. -/
theorem HasWeakPartialsOn.of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set ℂ} (hU : IsOpen U) {u : ℂ → E} (hu : ContDiffOn ℝ 1 u U) :
    HasWeakPartialsOn U u (fun z => fderiv ℝ u z 1) (fun z => fderiv ℝ u z Complex.I) := by
  sorry

end JHolomorphic
