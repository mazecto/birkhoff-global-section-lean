import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace CauchyRiemannIndex

/-- If `θ` is a continuous argument of a nowhere-vanishing `1`-periodic loop `β`
(`β = |β| e^{iθ}`) and `θ(1) - θ(0) = 2πw`, then `θ(t + 1) - θ(t) = 2πw` for every `t`. -/
theorem arg_add_one_sub_eq (β : ℝ → ℂ) (hper : Function.Periodic β 1) (hnz : ∀ t, β t ≠ 0)
    (θ : ℝ → ℝ) (hθ : Continuous θ)
    (harg : ∀ t, β t = ‖β t‖ * Complex.exp (θ t * Complex.I))
    (w : ℤ) (hw : θ 1 - θ 0 = 2 * Real.pi * w) (t : ℝ) :
    θ (t + 1) - θ t = 2 * Real.pi * w := by
  sorry

end CauchyRiemannIndex
