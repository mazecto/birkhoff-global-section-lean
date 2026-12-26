import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace SmoothInverse

open scoped ContDiff

/-- **Smooth inverse function theorem on an open set, in Banach spaces.** Let `f` be `C^∞` on an open
subset `U` of a real Banach space `X`, with values in a real normed space `Y`, and suppose that the
derivative of `f` at `x ∈ U` is a continuous linear equivalence. Then `f` restricts to an open partial
homeomorphism `e` whose source contains `x` and lies in `U`, whose inverse is `C^∞` on its target, and
such that the derivative of `f` is a continuous linear equivalence at every point of the source. -/
theorem exists_openPartialHomeomorph_of_contDiffOn {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    {U : Set X} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : X} (hx : x ∈ U) (e' : X ≃L[ℝ] Y)
    (he : HasFDerivAt f (e' : X →L[ℝ] Y) x) :
    ∃ e : OpenPartialHomeomorph X Y, ⇑e = f ∧ x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, ∃ L : X ≃L[ℝ] Y, HasFDerivAt f (L : X →L[ℝ] Y) y := by
  sorry

end SmoothInverse
