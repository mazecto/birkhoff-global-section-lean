import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open scoped ContDiff

/-- For every `k ∈ ℤ` there are eigenfunctions `e₁, e₂` of `A = -J₀ ∂ₜ - S∞`, with (possibly
equal) eigenvalues `μ₁, μ₂` both of winding number `k`, whose initial values `e₁ 0, e₂ 0` are
linearly independent in `ℝ²`. -/
theorem exists_isLoopEigen_hasLoopEigenWind_linearIndependent
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) (k : ℤ) :
    ∃ μ₁ μ₂ : ℝ, ∃ e₁ e₂ : ℝ → CauchyRiemannIndex.Vec 1,
      IsLoopEigen Sinf μ₁ e₁ ∧ IsLoopEigen Sinf μ₂ e₂ ∧ HasLoopEigenWind Sinf μ₁ k ∧
        HasLoopEigenWind Sinf μ₂ k ∧ LinearIndependent ℝ ![e₁ 0, e₂ 0] := by
  sorry

end FiniteEnergyPlane
