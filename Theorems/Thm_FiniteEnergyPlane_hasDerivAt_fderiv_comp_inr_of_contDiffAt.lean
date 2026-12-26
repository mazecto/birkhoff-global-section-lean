import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace FiniteEnergyPlane

open Filter Topology

/-- Mixed partial derivatives of a `C²` map `A : ℝ × E → G` commute: the `τ`-derivative at `0` of
the partial derivative `D_z A(τ, z)` is the derivative in `z` of `z' ↦ ∂_τ A(0, z')`. -/
theorem hasDerivAt_fderiv_comp_inr_of_contDiffAt {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (A : ℝ × E → G) (z : E)
    (hA : ContDiffAt ℝ 2 A (0, z)) :
    HasDerivAt (fun τ : ℝ => (fderiv ℝ A (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (fderiv ℝ (fun z' => fderiv ℝ A (0, z') (1, 0)) z) 0 := by
  sorry

end FiniteEnergyPlane
