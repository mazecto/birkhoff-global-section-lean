import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- The Cauchy–Riemann operator `∂ₛ + i ∂ₜ` applied to the derivative of `f` along a vector field `V`:
`∂̄(x ↦ Df(x) V(x))(z) = D(∂̄f)(z) V(z) + Df(z)(DV(z) 1) + i Df(z)(DV(z) i)`, for `f` of class `C²` near `z`
and `V` differentiable at `z`. -/
theorem dbar_fderiv_apply (f V : ℂ → ℂ) (z : ℂ) (hf : ContDiffAt ℝ 2 f z)
    (hV : DifferentiableAt ℝ V z) :
    ds (fun x => fderiv ℝ f x (V x)) z + Complex.I * dt (fun x => fderiv ℝ f x (V x)) z =
      fderiv ℝ (fun x => ds f x + Complex.I * dt f x) z (V z) +
        (fderiv ℝ f z (fderiv ℝ V z 1) + Complex.I * fderiv ℝ f z (fderiv ℝ V z Complex.I)) := by
  sorry

end FiniteEnergyPlane
