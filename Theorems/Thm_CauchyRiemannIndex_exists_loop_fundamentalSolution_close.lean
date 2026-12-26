import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Every path `ψ` in `SP(n)` is uniformly approximated on `[0, 1]` by the fundamental solution
of a nondegenerate loop of symmetric matrices vanishing at `0`. -/
theorem exists_loop_fundamentalSolution_close (n : ℕ) (ψ : C(unitInterval, Mat n))
    (hψ : ∀ t, IsSymplectic (ψ t)) (hψ0 : ψ 0 = 1) (hψ1 : (1 - ψ 1).det ≠ 0) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ S Ψ : ℝ → Mat n, IsSymLoop S ∧ IsNondegenerate S ∧ S 0 = 0 ∧
      IsFundamentalSolution S Ψ ∧ ∀ t : unitInterval, ∀ i j, |Ψ t i j - ψ t i j| < ε := by
  sorry

end CauchyRiemannIndex
