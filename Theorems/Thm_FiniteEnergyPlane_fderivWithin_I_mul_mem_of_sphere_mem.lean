import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Tangential derivative along the unit circle of a map with boundary values in a subspace. Let `F`
be a real normed space, `L ⊆ F` a closed linear subspace, `U ⊆ ℂ` open, and `u` differentiable
within `U ∩ D` (`D` the closed unit disk) at a point `z ∈ U ∩ ∂D`, with `u(w) ∈ L` for every
`w ∈ U ∩ ∂D`. Then the derivative of `u` within `U ∩ D` at `z` in the tangent direction `i z` lies
in `L`. -/
theorem fderivWithin_I_mul_mem_of_sphere_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℝ F) (hL : IsClosed (L : Set F)) {U : Set ℂ} (hU : IsOpen U) {u : ℂ → F}
    {z : ℂ} (hz : z ∈ U ∩ Metric.sphere (0 : ℂ) 1)
    (hd : DifferentiableWithinAt ℝ u (U ∩ closedBall 0 1) z)
    (hbd : ∀ w ∈ U ∩ Metric.sphere (0 : ℂ) 1, u w ∈ L) :
    fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z) ∈ L := by
  sorry

end FiniteEnergyPlane
