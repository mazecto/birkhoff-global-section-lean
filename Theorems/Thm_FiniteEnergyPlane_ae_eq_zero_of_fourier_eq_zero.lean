import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Filter Topology Set
open scoped ContDiff Real

/-- An integrable `H : ℝ → ℂ` on `[0, 1)` all of whose Fourier coefficients
`∫₀¹ e^{2πikt} H(t) dt`, `k ∈ ℤ`, vanish is zero almost everywhere on `[0, 1)`. -/
theorem ae_eq_zero_of_fourier_eq_zero (H : ℝ → ℂ) (hH : IntegrableOn H (Ico 0 1))
    (h : ∀ k : ℤ, ∫ t in Ico (0 : ℝ) 1, Complex.exp (2 * π * Complex.I * k * t) * H t = 0) :
    ∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)), H t = 0 := by
  sorry

end FiniteEnergyPlane
