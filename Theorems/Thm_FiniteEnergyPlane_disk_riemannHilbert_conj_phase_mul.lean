import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Set Complex
open scoped ContDiff Real

/-- Multiplying a solution `w` of the disk Riemann–Hilbert problem by the conjugate of the angular
extension `Φ(z) = φ(arg z / 2π)` of the boundary loop: the product is smooth on the punctured closed
disk, real on the unit circle, and satisfies `|∂ₛg + i ∂ₜg| ≤ C |g|` on every annulus
`a ≤ |z| < 1`. -/
theorem disk_riemannHilbert_conj_phase_mul (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hper : Function.Periodic φ 1) (h0 : ∀ t, φ t ≠ 0) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z + A z (w z) = 0)
    (hbd : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t) :
    ContDiffOn ℝ ∞ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z)
        (closedBall 0 1 \ {0}) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, (starRingEnd ℂ (φ (arg z / (2 * π))) * w z).im = 0) ∧
      ∀ a > (0 : ℝ), ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, a ≤ ‖z‖ →
        ‖fderiv ℝ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z) z 1 +
            Complex.I * fderiv ℝ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z) z
              Complex.I‖ ≤
          C * ‖starRingEnd ℂ (φ (arg z / (2 * π))) * w z‖ := by
  sorry

end FiniteEnergyPlane
