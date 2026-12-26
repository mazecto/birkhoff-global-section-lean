import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

/-- Let `σ` be an antisymmetric continuous bilinear form on `F`, `u` a `C²` map on an open set
`U ⊆ ℂ`, `q ∈ F`, and `ψ` a real `C¹` function with compact support in `U`. Writing
`∂ₛ = D(·) 1`, `∂ₜ = D(·) i`,
`∫ ψ σ(∂ₛu, ∂ₜu) = -½ ∫ (∂ₛψ σ(u - q, ∂ₜu) - ∂ₜψ σ(u - q, ∂ₛu))`. -/
theorem integral_mul_bilin_fderiv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ v w, σ v w = -σ w v) {U : Set ℂ} (hU : IsOpen U)
    {u : ℂ → F} (hu : ContDiffOn ℝ 2 u U) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (q : F) :
    ∫ z, ψ z * σ (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) =
      -(1 / 2) * ∫ z, (fderiv ℝ ψ z 1 * σ (u z - q) (fderiv ℝ u z Complex.I) -
        fderiv ℝ ψ z Complex.I * σ (u z - q) (fderiv ℝ u z 1)) := by
  sorry

end FiniteEnergyPlane
