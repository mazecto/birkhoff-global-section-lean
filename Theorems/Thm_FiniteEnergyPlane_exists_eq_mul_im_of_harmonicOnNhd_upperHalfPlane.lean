import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open scoped ContDiff

/-- A harmonic function on the upper half-plane with bounded gradient, `C¹` up to the real axis
and vanishing there, is a multiple of `Im z`. Let `a : ℂ → ℝ` be `C¹` on the closed upper
half-plane, harmonic on the open upper half-plane, zero on `ℝ`, with `‖Da(z)‖ ≤ C` for
`Im z > 0`. Then there is `β ∈ ℝ` with `a z = β Im z` for all `z` with `Im z ≥ 0`. -/
theorem exists_eq_mul_im_of_harmonicOnNhd_upperHalfPlane (a : ℂ → ℝ)
    (ha : ContDiffOn ℝ 1 a {z | 0 ≤ z.im})
    (hharm : InnerProductSpace.HarmonicOnNhd a {z | 0 < z.im}) (h0 : ∀ x : ℝ, a x = 0) (C : ℝ)
    (hC : ∀ z : ℂ, 0 < z.im → ‖fderiv ℝ a z‖ ≤ C) :
    ∃ β : ℝ, ∀ z : ℂ, 0 ≤ z.im → a z = β * z.im := by
  sorry

end FiniteEnergyPlane
