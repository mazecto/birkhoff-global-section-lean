import Definitions.Def_FiniteEnergyPlane_TubeFamily

open MeasureTheory CauchyRiemannIndex
open scoped BoundedContinuousFunction

namespace FiniteEnergyPlane

/-- There is a continuous linear map `U` from `QDom = W^{1,4} × ℂ × W^{1,4}` to bounded continuous
functions on `ℝ × ℝ` with values in `ℂ × ℂ × ℂ` such that, for every `x = (ζT, c, ζN)`,
`U x = (ζT, ζN, c)` almost everywhere (first components of the `W^{1,4}` triples, read in `ℂ`). -/
theorem exists_clm_boundedContinuous_rep :
    ∃ U : QDom →L[ℝ] (ℝ × ℝ →ᵇ ℂ × ℂ × ℂ), ∀ x : QDom, ∀ᵐ q ∂cylMeasure,
      U x q = (vecToC ((x.1 : Triple 1 4).1 q), vecToC ((x.2.2 : Triple 1 4).1 q), x.2.1) := by
  sorry

end FiniteEnergyPlane
