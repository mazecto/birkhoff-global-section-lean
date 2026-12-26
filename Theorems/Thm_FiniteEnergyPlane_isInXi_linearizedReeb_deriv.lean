import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

/-- Let `P = (x, T)` be a periodic Reeb orbit and `η` a differentiable family with
`η(t) ∈ ξ_{x(Tt)}` for all `t`. Then `-η'(t) + T DR(x(Tt)) η(t) ∈ ξ_{x(Tt)}` for all `t`. -/
theorem isInXi_linearizedReeb_deriv {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (η : ℝ → V n) (hη : Differentiable ℝ η)
    (hξ : ∀ t : ℝ, IsInXi H (P.x (P.T * t)) (η t)) (t : ℝ) :
    IsInXi H (P.x (P.T * t)) (-(deriv η t) + P.T • fderiv ℝ (reeb H) (P.x (P.T * t)) (η t)) := by
  sorry

end FiniteEnergyPlane
