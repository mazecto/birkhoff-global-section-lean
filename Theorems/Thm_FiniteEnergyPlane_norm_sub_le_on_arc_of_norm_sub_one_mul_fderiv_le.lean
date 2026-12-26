import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.MeanValue

namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- Oscillation on arcs around a boundary point of the unit disk. Let `s > 0`, `η ≥ 0`, and let
`f : ℂ → E` be continuous on the arc `A = {z : |z - 1| = s, |z| ≤ 1}`, differentiable at the points
of `A` in the open unit disk with `|z - 1| ‖Df(z)‖ ≤ η` there. Then `‖f z - f w‖ ≤ π η` for all
`z, w ∈ A`. -/
theorem norm_sub_le_on_arc_of_norm_sub_one_mul_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (s η : ℝ) (hs : 0 < s) (hη : 0 ≤ η)
    (hc : ContinuousOn f (sphere 1 s ∩ closedBall 0 1))
    (hf : ∀ z ∈ sphere (1 : ℂ) s ∩ ball 0 1,
      DifferentiableAt ℝ f z ∧ ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ η) :
    ∀ z ∈ sphere (1 : ℂ) s ∩ closedBall 0 1, ∀ w ∈ sphere (1 : ℂ) s ∩ closedBall 0 1,
      ‖f z - f w‖ ≤ π * η := by
  sorry

end FiniteEnergyPlane
