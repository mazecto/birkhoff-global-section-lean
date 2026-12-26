import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open scoped ContDiff Real

/-- A harmonic function on the strip `{0 < Im z < π}` with bounded gradient, `C¹` up to both edges
and vanishing on both edges, is identically zero. Let `a : ℂ → ℝ` be `C¹` on the closed strip
`{0 ≤ Im z ≤ π}`, harmonic on the open strip, with `a x = a (x + iπ) = 0` for real `x` and
`‖Da(z)‖ ≤ C` on the open strip. Then `a = 0` on the closed strip. -/
theorem eq_zero_of_harmonicOnNhd_strip (a : ℂ → ℝ)
    (ha : ContDiffOn ℝ 1 a {z | 0 ≤ z.im ∧ z.im ≤ π})
    (hharm : InnerProductSpace.HarmonicOnNhd a {z | 0 < z.im ∧ z.im < π})
    (h0 : ∀ x : ℝ, a x = 0 ∧ a (x + π * Complex.I) = 0) (C : ℝ)
    (hC : ∀ z : ℂ, 0 < z.im → z.im < π → ‖fderiv ℝ a z‖ ≤ C) :
    ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → a z = 0 := by
  sorry

end FiniteEnergyPlane
