import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace DbarRegularity

/-- Derivative of the pointwise inverse of a differentiable family of continuous linear maps. Let
`D : E → F →L[ℝ] G` have derivative `dD` at `x`, with `D x = e` a continuous linear equivalence and `F`
complete. Then `q ↦ (D q).inverse` is differentiable at `x`, and its derivative in the direction `h` is
`-(e⁻¹ ∘ dD h ∘ e⁻¹)`. -/
theorem fderiv_inverse_comp_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (D : E → F →L[ℝ] G) (x : E) (dD : E →L[ℝ] (F →L[ℝ] G))
    (hD : HasFDerivAt D dD x) (e : F ≃L[ℝ] G) (he : D x = e) :
    DifferentiableAt ℝ (fun q => (D q).inverse) x ∧
      ∀ h : E, fderiv ℝ (fun q => (D q).inverse) x h =
        -((e.symm : G →L[ℝ] F).comp ((dD h).comp (e.symm : G →L[ℝ] F))) := by
  sorry

end DbarRegularity
