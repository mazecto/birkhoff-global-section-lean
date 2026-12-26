import Mathlib

namespace FiniteEnergyPlane

/-- Solutions of a scalar linear differential equation: if `f : ℝ → ℝ` satisfies `f' = d · f`
everywhere, with `d` continuous, then `f T = f 0 · exp (∫₀ᵀ d)` for every `T`. -/
theorem eq_mul_exp_integral_of_hasDerivAt_mul {f d : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (d s * f s) s) (hd : Continuous d) (T : ℝ) :
    f T = f 0 * Real.exp (∫ s in (0 : ℝ)..T, d s) := by
  sorry

end FiniteEnergyPlane
