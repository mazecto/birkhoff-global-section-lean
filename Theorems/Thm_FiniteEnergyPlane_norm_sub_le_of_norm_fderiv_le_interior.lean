import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology

namespace FiniteEnergyPlane

/-- Lipschitz bound on a convex set from a derivative bound in its interior. Let `s` be convex with
nonempty interior and `f` continuous on `s`, differentiable at each interior point with `‖Df‖ ≤ C` there.
Then `‖f x - f y‖ ≤ C ‖x - y‖` for all `x, y ∈ s`. -/
theorem norm_sub_le_of_norm_fderiv_le_interior {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E)
    (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (hf : ContinuousOn f s) (C : ℝ)
    (hd : ∀ x ∈ interior s, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ C) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  sorry

end FiniteEnergyPlane
