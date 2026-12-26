import Mathlib.Analysis.ODE.ExistUnique

namespace FiniteEnergyPlane

open Set Filter Topology
open scoped NNReal

/-- A bounded, globally Lipschitz vector field `f` on a real Banach space has, through every point
`x`, exactly one integral curve defined on all of `ℝ` with value `x` at time `0`. -/
theorem existsUnique_integralCurve_of_lipschitzWith_of_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {L : ℝ≥0}
    (hL : LipschitzWith L f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (x : E) :
    ∃! γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (f (γ t)) t := by
  sorry

end FiniteEnergyPlane
