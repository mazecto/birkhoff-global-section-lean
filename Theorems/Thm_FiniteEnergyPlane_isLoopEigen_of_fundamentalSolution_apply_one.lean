import Definitions.Def_FiniteEnergyPlane_Winding
import Theorems.Thm_CauchyRiemannIndex_fundamentalSolution_existsUnique

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `Ψ` be the fundamental solution of `S∞ + μ`. If `v ≠ 0` is fixed by `Ψ(1)`, then
`t ↦ Ψ(t) v` is an eigenfunction of `A = -J₀ ∂ₜ - S∞` with eigenvalue `μ`. -/
theorem isLoopEigen_of_fundamentalSolution_apply_one {n : ℕ}
    (Sinf : ℝ → CauchyRiemannIndex.Mat n) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) (μ : ℝ)
    (Ψ : ℝ → CauchyRiemannIndex.Mat n)
    (hΨ : CauchyRiemannIndex.IsFundamentalSolution
      (fun t => Sinf t + μ • (1 : CauchyRiemannIndex.Mat n)) Ψ)
    (v : CauchyRiemannIndex.Vec n) (hv : v ≠ 0) (h1 : Matrix.toEuclideanLin (Ψ 1) v = v) :
    IsLoopEigen Sinf μ (fun t => Matrix.toEuclideanLin (Ψ t) v) := by
  sorry

end FiniteEnergyPlane
