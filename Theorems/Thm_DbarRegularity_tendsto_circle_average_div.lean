import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.HaarToSphere

namespace DbarRegularity

open MeasureTheory Metric Set Filter Topology

/-- For `f ∈ C¹(ℝ²)` and `x ∈ ℝ²`, the circle averages
`ε⁻¹ ∫_{S¹} f(x - ε ω) / (ω₀ + i ω₁) dσ(ω)` converge, as `ε → 0⁺`, to
`-π (∂₁f(x) - i ∂₂f(x))`. -/
theorem tendsto_circle_average_div (f : EuclideanSpace ℝ (Fin 2) → ℂ) (hf : ContDiff ℝ 1 f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ε : ℝ => ((ε⁻¹ : ℝ) : ℂ) * ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        f (x - ε • ω.1) / ((ω.1 0 : ℂ) + (ω.1 1 : ℂ) * Complex.I) ∂volume.toSphere)
      (𝓝[>] 0)
      (𝓝 (-(Real.pi : ℂ) * (fderiv ℝ f x (EuclideanSpace.single 0 1) -
        Complex.I * fderiv ℝ f x (EuclideanSpace.single 1 1)))) := by sorry

end DbarRegularity
