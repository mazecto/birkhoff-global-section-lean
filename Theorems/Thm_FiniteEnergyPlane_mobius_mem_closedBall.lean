import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- For `‖a‖ < 1`, `α` real and `z` in the closed unit disk, the denominator `1 - ā z` does not vanish and the disk automorphism `e^{iα} (z - a) / (1 - ā z)` maps `z` into the closed unit disk. -/
theorem mobius_mem_closedBall (a : ℂ) (ha : ‖a‖ < 1) (α : ℝ) (z : ℂ)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - (starRingEnd ℂ) a * z ≠ 0 ∧
      Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z)) ∈
        closedBall (0 : ℂ) 1 := by
  sorry

end FiniteEnergyPlane
