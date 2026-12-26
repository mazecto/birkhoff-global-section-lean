import Mathlib

open scoped ContDiff
namespace ContWeatherall

/-- Smoothness under the integral sign: if `(x, t) ↦ f x t` is jointly `C^∞`, then
`x ↦ ∫ t in a..b, f x t` is `C^∞`. -/
theorem contDiff_parametric_intervalIntegral {H G : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : H → ℝ → G} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (a b : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, f x t) := by
  sorry

end ContWeatherall
