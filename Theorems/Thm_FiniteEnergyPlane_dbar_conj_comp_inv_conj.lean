import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Complex

/-- Let `w : ℂ → ℂ` be real-differentiable at `(conj z)⁻¹`, `z ≠ 0`. Then
`G ζ = conj (w ((conj ζ)⁻¹))` is real-differentiable at `z` and
`∂ₛG(z) + i ∂ₜG(z) = -((conj z)⁻¹)² · conj ((∂ₛw + i ∂ₜw)((conj z)⁻¹))`. -/
theorem dbar_conj_comp_inv_conj (w : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hw : DifferentiableAt ℝ w (starRingEnd ℂ z)⁻¹) :
    DifferentiableAt ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z ∧
      fderiv ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z 1 +
          I * fderiv ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z I =
        -((starRingEnd ℂ z)⁻¹) ^ 2 *
          starRingEnd ℂ (fderiv ℝ w (starRingEnd ℂ z)⁻¹ 1 +
            I * fderiv ℝ w (starRingEnd ℂ z)⁻¹ I) := by
  sorry

end FiniteEnergyPlane
