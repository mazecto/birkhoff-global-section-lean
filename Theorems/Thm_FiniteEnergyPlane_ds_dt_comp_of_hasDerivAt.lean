import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Partial derivatives `∂ₛ`, `∂ₜ` of `g ∘ f` for a complex-differentiable change of variables
`f` with `f'(z) = c`: `∂ₛ(g ∘ f)(z) = (Re c) ∂ₛg(f z) + (Im c) ∂ₜg(f z)` and
`∂ₜ(g ∘ f)(z) = -(Im c) ∂ₛg(f z) + (Re c) ∂ₜg(f z)`. -/
theorem ds_dt_comp_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ → F) (f : ℂ → ℂ) (z c : ℂ) (hf : HasDerivAt f c z)
    (hg : DifferentiableAt ℝ g (f z)) :
    ds (fun w => g (f w)) z = c.re • ds g (f z) + c.im • dt g (f z) ∧
      dt (fun w => g (f w)) z = -c.im • ds g (f z) + c.re • dt g (f z) := by
  sorry

end FiniteEnergyPlane
