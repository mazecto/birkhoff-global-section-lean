import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Algebra.Ring.Periodic

namespace CauchyRiemannIndex

open scoped ContDiff

/-- A continuous `1`-periodic real function is uniformly approximated, to any `ε > 0`, by a
smooth `1`-periodic function. -/
theorem exists_contDiff_periodic_approx (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Periodic g 1 ∧ ∀ t, |g t - f t| ≤ ε := by
  sorry

end CauchyRiemannIndex
