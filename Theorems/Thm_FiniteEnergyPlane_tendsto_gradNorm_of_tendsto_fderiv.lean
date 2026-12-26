import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The gradient size `|∇f| = ‖D(a ∘ f)‖ + ‖D(pr ∘ f)‖` is continuous under pointwise `C¹`
convergence at a point where the limit does not vanish: if `f k z → w z ≠ 0` and
`Df k (z) → Dw (z)`, with `f k` (for large `k`) and `w` differentiable at `z`, then
`|∇f k|(z) → |∇w|(z)`. -/
theorem tendsto_gradNorm_of_tendsto_fderiv {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (f : ℕ → ℂ → V n) (w : ℂ → V n) (z : ℂ)
    (hf : ∀ᶠ k in atTop, DifferentiableAt ℝ (f k) z)
    (hw : DifferentiableAt ℝ w z) (hw₀ : w z ≠ 0)
    (hlim : Tendsto (fun k => f k z) atTop (𝓝 (w z)))
    (hdlim : Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ w z))) :
    Tendsto (fun k => gradNorm H (f k) z) atTop (𝓝 (gradNorm H w z)) := by
  sorry

end FiniteEnergyPlane
