import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Boundary zeros are stable under uniform limits. Let `z₁` lie on the unit circle, `r > 0`, and
`D = closedBall 0 1 ∩ ball z₁ r`. Let `g` be smooth on `D` with `|∂ₛg + i ∂ₜg| ≤ M |g|` at the interior points
`ball 0 1 ∩ ball z₁ r`, nonzero there, real on the arc `sphere 0 1 ∩ ball z₁ r`, and with `g z₁ = 0`. Then `g` is
not the uniform limit on `D` of continuous functions `gₙ` that have no zero on `D` and are real on the arc. -/
theorem false_of_tendstoUniformlyOn_of_boundary_zero (g : ℂ → ℂ) (gn : ℕ → ℂ → ℂ) (z₁ : ℂ)
    (hz₁ : z₁ ∈ sphere (0 : ℂ) 1) (r : ℝ) (hr : 0 < r)
    (hg : ContDiffOn ℝ ∞ g (closedBall 0 1 ∩ ball z₁ r)) (M : ℝ)
    (hM : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball z₁ r,
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖)
    (hne : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball z₁ r, g z ≠ 0)
    (hreal : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z₁ r, (g z).im = 0) (hg₁ : g z₁ = 0)
    (hgn : ∀ n, ContinuousOn (gn n) (closedBall 0 1 ∩ ball z₁ r))
    (hgn_ne : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1 ∩ ball z₁ r, gn n z ≠ 0)
    (hgn_real : ∀ n, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z₁ r, (gn n z).im = 0)
    (hconv : TendstoUniformlyOn gn g Filter.atTop (closedBall 0 1 ∩ ball z₁ r)) :
    False := by
  sorry

end FiniteEnergyPlane
