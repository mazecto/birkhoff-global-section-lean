import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic

/-- Chain rule for evaluating a time-dependent family of maps at a variable time and point: if
`(t, y) ↦ Φ t y` is differentiable at `(f x, g x)` and `f`, `g` are differentiable at `x`, then
the derivative of `x ↦ Φ (f x) (g x)` in the direction `w` is
`Df(x) w • ∂ₜΦ(f x, g x) + D_yΦ_{f x}(g x) (Dg(x) w)`. -/
theorem FlowCalculus.fderiv_comp_time_space_apply {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ → E → E) (f : X → ℝ) (g : X → E) (x : X)
    (hΦ : DifferentiableAt ℝ (fun p : ℝ × E => Φ p.1 p.2) (f x, g x))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (w : X) :
    fderiv ℝ (fun y => Φ (f y) (g y)) x w =
      fderiv ℝ f x w • deriv (fun s => Φ s (g x)) (f x) +
        fderiv ℝ (Φ (f x)) (g x) (fderiv ℝ g x w) := by
  sorry
