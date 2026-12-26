import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A `C¹` map `ℝ → F` of period `1` is Lipschitz. -/
theorem exists_norm_sub_le_mul_abs_of_periodic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f 1) :
    ∃ L, 0 ≤ L ∧ ∀ x y, ‖f x - f y‖ ≤ L * |x - y| := by
  sorry

end FiniteEnergyPlane
