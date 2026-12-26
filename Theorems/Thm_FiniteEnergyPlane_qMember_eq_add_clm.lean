import Definitions.Def_FiniteEnergyPlane_QMember

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- For fixed `z`, the plane map `qMember χT χN β x` at `z` is `(z, 0)` plus a continuous linear
function of `x`. -/
theorem qMember_eq_add_clm (χT χN β : ℝ → ℝ) (z : ℂ) :
    ∃ L : QDom →L[ℝ] ℂ × ℂ, ∀ x : QDom, qMember χT χN β x z = (z, 0) + L x := by
  sorry

end FiniteEnergyPlane
