import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

/-- Let `u` be a map from the half-disk `D⁺ = {|z| < 1, Im z ≥ 0}` to a real normed space `E`,
differentiable within `D⁺` at every point, and taking values in a closed subspace `L ⊆ E` at every
real point of `D⁺`. Then at every real point `z` of `D⁺` the derivative of `u` within `D⁺` in the
real direction lies in `L`. -/
theorem fderivWithin_halfDisk_one_mem_of_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E)
    (hu : DifferentiableOn ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hbdry : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L) (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z.im = 0) :
    fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1 ∈ L := by
  sorry

end FiniteEnergyPlane
