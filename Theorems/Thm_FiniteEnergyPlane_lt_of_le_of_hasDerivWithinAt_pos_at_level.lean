import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

namespace FiniteEnergyPlane

open Set Filter Topology

/-- A real function, continuous on `[s, t]`, whose derivative within `[s, t]` is positive at every
point where it takes the value `q`, cannot go from a value `≥ q` at `s` to a value `≤ q` at `t`. -/
theorem lt_of_le_of_hasDerivWithinAt_pos_at_level {g : ℝ → ℝ} {s t q : ℝ} (hst : s < t)
    (hg : ContinuousOn g (Icc s t))
    (hd : ∀ u ∈ Icc s t, g u = q → ∃ d, 0 < d ∧ HasDerivWithinAt g d (Icc s t) u)
    (hs : q ≤ g s) : q < g t := by
  sorry

end FiniteEnergyPlane
