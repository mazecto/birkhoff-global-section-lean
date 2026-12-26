import Definitions.Def_FiniteEnergyPlane_Setting

open Metric MeasureTheory
open scoped NNReal

namespace FiniteEnergyPlane

/-- Let `z₁` lie on the unit circle, `r > 0`, and let `g` be `C¹` on `closedBall 0 1 ∩ ball z₁ r`, with
`|∂ₛg + i ∂ₜg| ≤ M |g|` at the interior points and `g` real on the arc `sphere 0 1 ∩ ball z₁ r`. Then the
reflection `G z = g z` for `‖z‖ ≤ 1`, `G z = conj (g (conj z)⁻¹)` for `‖z‖ > 1`, is Lipschitz on some ball
around `z₁` and satisfies `|∂ₛG + i ∂ₜG| ≤ M' |G|` almost everywhere there. -/
theorem exists_lipschitzOnWith_reflect_of_norm_dbar_le (g : ℂ → ℂ) (z₁ : ℂ)
    (hz₁ : z₁ ∈ sphere (0 : ℂ) 1) (r : ℝ) (hr : 0 < r)
    (hg : ContDiffOn ℝ 1 g (closedBall 0 1 ∩ ball z₁ r)) (M : ℝ)
    (hM : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball z₁ r,
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖)
    (hreal : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z₁ r, (g z).im = 0) :
    ∃ ρ > (0 : ℝ), ∃ K : ℝ≥0, ∃ M' : ℝ,
      LipschitzOnWith K
        (fun z => if ‖z‖ ≤ 1 then g z else starRingEnd ℂ (g (starRingEnd ℂ z)⁻¹)) (ball z₁ ρ) ∧
      ∀ᵐ z ∂(volume.restrict (ball z₁ ρ)),
        ‖fderiv ℝ (fun z => if ‖z‖ ≤ 1 then g z else starRingEnd ℂ (g (starRingEnd ℂ z)⁻¹)) z 1 +
            Complex.I * fderiv ℝ
              (fun z => if ‖z‖ ≤ 1 then g z else starRingEnd ℂ (g (starRingEnd ℂ z)⁻¹)) z
              Complex.I‖ ≤
          M' * ‖(fun z => if ‖z‖ ≤ 1 then g z else starRingEnd ℂ (g (starRingEnd ℂ z)⁻¹)) z‖ := by
  sorry

end FiniteEnergyPlane
