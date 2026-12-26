import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Behaviour of iterated derivatives within a set under a real affine change of variables
`z ↦ c + r • z` with `r ≠ 0`: if `s` has unique derivatives and `c + r • x ∈ s`, the `m`-th derivative of
`z ↦ f (c + r • z)` within the preimage of `s` at `x` has norm `|r| ^ m` times the norm of the `m`-th
derivative of `f` within `s` at `c + r • x`. -/
theorem norm_iteratedFDerivWithin_comp_add_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E)
    (hs : UniqueDiffOn ℝ s) (c : E) (r : ℝ) (hr : r ≠ 0) (m : ℕ) (x : E) (hx : c + r • x ∈ s) :
    ‖iteratedFDerivWithin ℝ m (fun z => f (c + r • z)) {z | c + r • z ∈ s} x‖ =
      |r| ^ m * ‖iteratedFDerivWithin ℝ m f s (c + r • x)‖ := by
  sorry

end FiniteEnergyPlane
