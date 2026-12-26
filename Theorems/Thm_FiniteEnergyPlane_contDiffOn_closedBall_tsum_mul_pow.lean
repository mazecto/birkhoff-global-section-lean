import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- If the coefficients `aₙ` decay faster than every power of `n`, the power series `∑ aₙ zⁿ` is
smooth on the closed unit disk and holomorphic in the open disk. -/
theorem contDiffOn_closedBall_tsum_mul_pow (a : ℕ → ℂ)
    (ha : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ * (n : ℝ) ^ m ≤ C) :
    ContDiffOn ℝ ∞ (fun z : ℂ => ∑' n, a n * z ^ n) (closedBall 0 1) ∧
      DifferentiableOn ℂ (fun z : ℂ => ∑' n, a n * z ^ n) (ball 0 1) := by
  sorry

end FiniteEnergyPlane
