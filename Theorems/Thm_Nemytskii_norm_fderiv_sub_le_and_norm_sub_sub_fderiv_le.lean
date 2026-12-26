import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Lipschitz derivative and quadratic Taylor bound.** Let `f` be `C²` on an open convex set `s`
of a real normed space, with `‖D² f‖ ≤ M` on `s`. Then for `x, y ∈ s`,
`‖Df(y) - Df(x)‖ ≤ M ‖y - x‖` and `‖f y - f x - Df(x)(y - x)‖ ≤ M ‖y - x‖²`. -/
theorem norm_fderiv_sub_le_and_norm_sub_sub_fderiv_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : IsOpen s)
    (hc : Convex ℝ s) {f : E → F} (hf : ContDiffOn ℝ 2 f s) {M : ℝ}
    (hM : ∀ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y - x‖ ∧
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  sorry

end Nemytskii
