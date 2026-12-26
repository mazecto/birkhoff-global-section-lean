import Definitions.Def_FiniteEnergyPlane_Setting

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- An orientation-preserving diffeomorphism of the circle, given by a smooth lift `h` with
`h (s + 1) = h s + 1` and `h' > 0`, extends to a diffeomorphism of the plane that preserves the
norm. -/
theorem exists_norm_preserving_extension_of_circle_diffeo {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (h1 : ∀ s, h (s + 1) = h s + 1) (hd : ∀ s, 0 < deriv h s) :
    ∃ δ : ℂ → ℂ, ContDiff ℝ ∞ δ ∧ (∀ z, ‖δ z‖ = ‖z‖) ∧ Function.Bijective δ ∧
      (∀ z, Function.Injective (fderiv ℝ δ z)) ∧
      ∀ t : ℝ, δ (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((2 * Real.pi * h t : ℝ) : ℂ) * Complex.I) := by
  sorry

end FiniteEnergyPlane
