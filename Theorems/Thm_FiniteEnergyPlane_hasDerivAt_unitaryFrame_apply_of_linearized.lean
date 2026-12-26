import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Solutions of the linearized equation in a unitary frame. Let `Z` be a unitary frame of `ξ`
along the periodic Reeb orbit `P = (x, T)`, and let `S∞` be the loop of symmetric matrices that
represents the asymptotic operator in this frame. If `ζ` solves `ζ' = J₀ S∞(t) ζ`, then
`h(τ) = Z(τ/T) ζ(τ/T)` solves the linearized Reeb equation `h'(τ) = DR(x(τ)) h(τ)`. -/
theorem hasDerivAt_unitaryFrame_apply_of_linearized (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H)
    (Z : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1) (hZ : IsUnitaryXiFrame J P Z)
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSym : CauchyRiemannIndex.IsSymLoop Sinf)
    (hA : ∀ η : ℝ → CauchyRiemannIndex.Vec 1, ContDiff ℝ ∞ η → Function.Periodic η 1 →
        ∀ t : ℝ, asympOp J P (fun t => Z t (η t)) t =
          Z t (-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (deriv η t)) -
            Matrix.toEuclideanLin (Sinf t) (η t)))
    (ζ : ℝ → CauchyRiemannIndex.Vec 1)
    (hζ : ∀ t, HasDerivAt ζ (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1 * Sinf t) (ζ t)) t)
    (τ : ℝ) :
    HasDerivAt (fun τ => Z (τ / P.T) (ζ (τ / P.T)))
      (fderiv ℝ (reeb H) (P.x τ) (Z (τ / P.T) (ζ (τ / P.T)))) τ := by
  sorry

end FiniteEnergyPlane
