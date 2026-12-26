import Mathlib

namespace BirkhoffGlobalSection

/-- Radial transversality of a level set that is convex along tangent directions: a preconnected piece `S` of the
zero level of a `C²` function `G` with `G 0 < 0`, contained in a set `R` star-shaped about the origin, on whose
zero-level points the second derivative is positive in every tangent direction, is transverse to the radial direction
as soon as one point of `S` is visible from the origin. -/
theorem radial_derivative_pos_of_tangential_hessian_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} (hG : ContDiff ℝ 2 G) {R S : Set E} (hR : StarConvex ℝ 0 R) (hG0 : G 0 < 0)
    (hH : ∀ z ∈ R, G z = 0 → ∀ v : E, v ≠ 0 → fderiv ℝ G z v = 0 →
      0 < fderiv ℝ (fun x => fderiv ℝ G x v) z v)
    (hS : IsPreconnected S) (hSR : S ⊆ R) (hSz : ∀ z ∈ S, G z = 0) {z₀ : E} (hz₀ : z₀ ∈ S)
    (hvis : ∀ t ∈ Set.Ico (0 : ℝ) 1, G (t • z₀) < 0) :
    ∀ z ∈ S, 0 < fderiv ℝ G z z := by sorry

end BirkhoffGlobalSection
