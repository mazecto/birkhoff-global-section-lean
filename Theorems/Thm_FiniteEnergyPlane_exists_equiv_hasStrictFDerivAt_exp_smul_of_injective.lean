import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The derivative of an immersion into `S` is tangent to `S`, and the cone over an immersion of codimension zero has an invertible strict derivative. -/
theorem exists_equiv_hasStrictFDerivAt_exp_smul_of_injective {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2 * n + 1) (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (F : E → V n) (p : E) (hF : ContDiffAt ℝ 1 F p)
    (hFS : ∀ᶠ q in 𝓝 p, F q ∈ energySurface H) (hinj : Function.Injective (fderiv ℝ F p)) :
    (∀ v, fderiv ℝ H (F p) (fderiv ℝ F p v) = 0) ∧
    ∃ L : (ℝ × E) ≃L[ℝ] V n, (∀ q, L q = q.1 • F p + fderiv ℝ F p q.2) ∧
      HasStrictFDerivAt (fun q : ℝ × E => Real.exp q.1 • F q.2) (L : (ℝ × E) →L[ℝ] V n)
        ((0 : ℝ), p) := by
  sorry

end FiniteEnergyPlane
