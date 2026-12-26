import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- Bounds near a boundary point of the unit disk from boundary bounds and a weighted gradient
bound. Let `r > 0`, `η ≥ 0`, and let `f : ℂ → E` be continuous on `D̄ \ {1}`, differentiable at
the points `z` of the open disk with `|z - 1| < r`, with `|z - 1| ‖Df(z)‖ ≤ η` there, and with
`‖f‖ ≤ B` at the points `z ≠ 1` of the unit circle with `|z - 1| < r`. Then `‖f z‖ ≤ B + π η` for
every `z` of the open disk with `|z - 1| < r`. -/
theorem norm_le_add_of_norm_sub_one_mul_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (r η B : ℝ) (hr : 0 < r) (hη : 0 ≤ η)
    (hc : ContinuousOn f (closedBall 0 1 \ {1}))
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      DifferentiableAt ℝ f z ∧ ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ η)
    (hB : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → ‖z - 1‖ < r → ‖f z‖ ≤ B) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r → ‖f z‖ ≤ B + π * η := by
  sorry

end FiniteEnergyPlane
