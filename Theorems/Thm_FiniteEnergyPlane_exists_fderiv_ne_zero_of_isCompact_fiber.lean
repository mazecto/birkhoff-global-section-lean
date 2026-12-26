import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Clopen

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- Let `u` be differentiable on an open set `U ⊆ ℂ` and let `p ∈ u(U)` have compact fibre
`U ∩ u⁻¹(p)`. Then every neighbourhood `B_ε(p)` contains a value `u(z)`, `z ∈ U`, at which the
derivative of `u` is nonzero. -/
theorem exists_fderiv_ne_zero_of_isCompact_fiber {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set ℂ} (hU : IsOpen U) {u : ℂ → F} (hu : DifferentiableOn ℝ u U)
    {p : F} (hp : p ∈ u '' U) (hK : IsCompact (U ∩ u ⁻¹' {p})) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ U, ‖u z - p‖ < ε ∧ fderiv ℝ u z ≠ 0 := by
  sorry

end FiniteEnergyPlane
