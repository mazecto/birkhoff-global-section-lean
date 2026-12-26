import Mathlib

open scoped ContDiff

namespace FiniteEnergyPlane

/-- If `A : ℝ → (E →L[ℝ] E)` is smooth and `x' = A(t) x` on `ℝ`, then `x` is smooth. -/
theorem contDiff_of_hasDerivAt_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A) (x : ℝ → E)
    (hx : ∀ t, HasDerivAt x (A t (x t)) t) : ContDiff ℝ ∞ x := by
  sorry

end FiniteEnergyPlane
