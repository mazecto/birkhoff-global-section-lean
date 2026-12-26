import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl §3.4, p. 61: if `S(t)` is symmetric for every `t`, the fundamental solution of `S`
takes values in the symplectic group. -/
theorem fundamentalSolution_symplectic (n : ℕ) (S : ℝ → Mat n) (hS : ∀ t, (S t).IsSymm)
    (Ψ : ℝ → Mat n) (hΨ : IsFundamentalSolution S Ψ) (t : ℝ) : IsSymplectic (Ψ t) := by
  sorry

end CauchyRiemannIndex
