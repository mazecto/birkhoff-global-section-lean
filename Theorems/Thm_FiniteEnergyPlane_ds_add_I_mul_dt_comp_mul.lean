import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- For `g : ℂ → ℂ` real-differentiable at `c z`, the Cauchy–Riemann operator `∂ₛ + i ∂ₜ` of `ζ ↦ g (c ζ)`
at `z` equals `c̄` times `(∂ₛ g + i ∂ₜ g)(c z)`. -/
theorem ds_add_I_mul_dt_comp_mul (g : ℂ → ℂ) (c z : ℂ) (hg : DifferentiableAt ℝ g (c * z)) :
    ds (fun ζ => g (c * ζ)) z + Complex.I * dt (fun ζ => g (c * ζ)) z =
      (starRingEnd ℂ) c * (ds g (c * z) + Complex.I * dt g (c * z)) := by
  sorry

end FiniteEnergyPlane
