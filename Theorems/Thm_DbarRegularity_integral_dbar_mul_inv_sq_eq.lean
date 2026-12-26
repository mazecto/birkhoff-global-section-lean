import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace DbarRegularity

open MeasureTheory Metric Set

/-- For `f ∈ C¹_c(ℝ²)`, `x ∈ ℝ²` and `ε > 0`, the integral of
`(∂₁f + i ∂₂f)(x - y) / (y₀ + i y₁)²` over `|y| ≥ ε` equals
`ε⁻¹ ∫_{S¹} f(x - ε ω) / (ω₀ + i ω₁) dσ(ω)`. -/
theorem integral_dbar_mul_inv_sq_eq (f : EuclideanSpace ℝ (Fin 2) → ℂ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (hε : 0 < ε) :
    ∫ y in {y : EuclideanSpace ℝ (Fin 2) | ε ≤ ‖y‖},
        (fderiv ℝ f (x - y) (EuclideanSpace.single 0 1) +
          Complex.I * fderiv ℝ f (x - y) (EuclideanSpace.single 1 1)) *
        (1 / ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) ^ 2) =
      ((ε⁻¹ : ℝ) : ℂ) * ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        f (x - ε • ω.1) / ((ω.1 0 : ℂ) + (ω.1 1 : ℂ) * Complex.I) ∂volume.toSphere := by sorry

end DbarRegularity
