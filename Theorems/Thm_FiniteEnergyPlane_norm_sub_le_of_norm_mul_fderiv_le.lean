import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped Real

/-- Oscillation on circles: let `f : ℂ → E` be differentiable on the punctured disc `0 < |z| < R`
with `|z| ‖Df(z)‖ ≤ η` there. Then any two points `z, w` on a common circle `|z| = |w| < R`
around the origin satisfy `‖f z - f w‖ ≤ π η`. -/
theorem norm_sub_le_of_norm_mul_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (R η : ℝ)
    (hf : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → DifferentiableAt ℝ f z ∧ ‖z‖ * ‖fderiv ℝ f z‖ ≤ η) :
    ∀ z w : ℂ, z ≠ 0 → ‖z‖ < R → ‖w‖ = ‖z‖ → ‖f z - f w‖ ≤ π * η := by
  sorry

end FiniteEnergyPlane
