import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- For a test section `φ` of the cylinder and a `C¹` function `β : ℝ × S¹ → ℂ`, with
`A(β) = antilinearMat β` the matrix of `z ↦ β z̄`,
`∫ |-∂ₛφ + J₀ ∂ₜφ + σ A(β) φ|² = ∫ |∂ₛφ|² + ∫ |∂ₜφ|² + σ² ∫ |β|² |φ|² + σ ∫ ⟨φ, A(∂ₛβ + i ∂ₜβ) φ⟩`
over `ℝ × [0, 1)`. -/
theorem antilinear_adjoint_energy_identity (β : ℝ × ℝ → ℂ) (hβ : ContDiff ℝ 1 β)
    (hβper : ∀ s t, β (s, t + 1) = β (s, t)) (σ : ℝ) (φ : ℝ × ℝ → Vec 1)
    (hφ : IsTestSection φ) :
    ∫ x, ‖-partialS φ x + Matrix.toEuclideanLin (J₀ 1) (partialT φ x) +
        Matrix.toEuclideanLin (σ • antilinearMat (β x)) (φ x)‖ ^ 2 ∂cylMeasure =
      ∫ x, ‖partialS φ x‖ ^ 2 ∂cylMeasure + ∫ x, ‖partialT φ x‖ ^ 2 ∂cylMeasure +
        σ ^ 2 * ∫ x, ‖β x‖ ^ 2 * ‖φ x‖ ^ 2 ∂cylMeasure +
        σ * ∫ x, ⟪φ x, Matrix.toEuclideanLin
          (antilinearMat (fderiv ℝ β x (1, 0) + Complex.I * fderiv ℝ β x (0, 1)))
          (φ x)⟫ ∂cylMeasure := by
  sorry

end CauchyRiemannIndex
