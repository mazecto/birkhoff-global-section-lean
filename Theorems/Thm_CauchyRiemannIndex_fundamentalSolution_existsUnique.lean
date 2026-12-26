import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Every continuous `S : ℝ → Mat n` has exactly one fundamental solution `Ψ`:
`Ψ(0) = Id` and `Ψ' = J₀ S Ψ` on `ℝ`. -/
theorem fundamentalSolution_existsUnique (n : ℕ) (S : ℝ → Mat n) (hS : Continuous S) :
    ∃! Ψ : ℝ → Mat n, IsFundamentalSolution S Ψ := by
  sorry

end CauchyRiemannIndex
