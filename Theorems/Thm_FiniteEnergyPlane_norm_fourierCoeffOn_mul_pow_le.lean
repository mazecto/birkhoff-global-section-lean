import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open scoped ContDiff

/-- The Fourier coefficients on `[0, 1]` of a smooth `1`-periodic function `γ : ℝ → ℂ` decay
faster than every power of `n`. -/
theorem norm_fourierCoeffOn_mul_pow_le (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ 1) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℤ, ‖fourierCoeffOn zero_lt_one γ n‖ * |(n : ℝ)| ^ m ≤ C := by
  sorry

end FiniteEnergyPlane
