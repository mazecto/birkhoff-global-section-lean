import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `S∞` be a smooth symmetric loop, not necessarily nondegenerate, whose fundamental solution
has Conley–Zehnder index at least `3` in the sense of `czIndexOfPath`. Then there is `δ < 0` which
is not an eigenvalue of `-J₀ ∂ₜ - S∞`, such that every eigenvalue below `δ` has winding number at
most `1` and every eigenvalue above `δ` has winding number at least `2`. -/
theorem exists_hasLoopEigenWind_window (Sinf : ℝ → CauchyRiemannIndex.Mat 1)
    (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (Ψ : ℝ → CauchyRiemannIndex.Mat 1) (hΨ : CauchyRiemannIndex.IsFundamentalSolution Sinf Ψ)
    (hcz : 3 ≤ HryniewiczCriterion.czIndexOfPath
      (fun τ => Matrix.reindex finSumFinEquiv finSumFinEquiv (Ψ τ))) :
    ∃ δ < 0, (∀ e, ¬ IsLoopEigen Sinf δ e) ∧
      ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → (μ < δ ∧ k ≤ 1) ∨ (δ < μ ∧ 2 ≤ k) := by
  sorry

end FiniteEnergyPlane
