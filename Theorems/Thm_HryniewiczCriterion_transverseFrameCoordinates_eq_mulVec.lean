import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity

namespace HryniewiczCriterion

/-- Change of frame between the quaternionic frame of the gradient and the global frame `Z₁, Z₂` of the contact
structure, at a point `y` with `dH(y) y > 0`. On vectors tangent to the level of `H` the two systems of
transverse coordinates are related by a matrix `M` with positive determinant, whose columns are the first
coordinates of `Z₁, Z₂`, and `M` turns every vector by an angle within `π / 2` of `-π / 2`. Here
`(z₁, z₂, w₁, w₂) = (p₁, p₂, q₁, q₂)`. -/
theorem transverseFrameCoordinates_eq_mulVec (H : R4 → ℝ) (hH : Differentiable ℝ H) (y : R4)
    (hy : 0 < fderiv ℝ H y y) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M = (Matrix.of fun i j : Fin 2 => BirkhoffGlobalSection.transverseFrameCoordinates
      (BirkhoffGlobalSection.TangentialHessian.grad
        (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1]) ![y 1, y 3, y 0, y 2])
      ![(![xiFrame1 H y, xiFrame2 H y] j) 1, (![xiFrame1 H y, xiFrame2 H y] j) 3,
        (![xiFrame1 H y, xiFrame2 H y] j) 0, (![xiFrame1 H y, xiFrame2 H y] j) 2] i)) :
    0 < M.det ∧
    (∀ β : ℝ, 0 < dotProduct (rotationVector (-(Real.pi / 2) + β))
      (M.mulVec (rotationVector β))) ∧
    ∀ w : R4, fderiv ℝ H y w = 0 →
      BirkhoffGlobalSection.transverseFrameCoordinates
        (BirkhoffGlobalSection.TangentialHessian.grad
          (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1]) ![y 1, y 3, y 0, y 2])
        ![w 1, w 3, w 0, w 2] = M.mulVec (xiCoords H y (reebProjection H y w)) := by sorry

end HryniewiczCriterion
