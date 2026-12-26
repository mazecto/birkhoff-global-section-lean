import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A smooth map between Banach spaces whose derivative at `q₀` is invertible has, on the image of
some small ball around `q₀` (of radius at most a prescribed `ε`), a smooth inverse: the image is
open, the inverse is `C^∞` on it, inverts the map on the ball, and its derivative at `Φ q` is a left
inverse of `DΦ(q)`. -/
theorem exists_contDiffOn_leftInverse_on_image_ball {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Φ : E → F) (U : Set E) (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) (q₀ : E) (hq₀ : q₀ ∈ U)
    (L : E ≃L[ℝ] F) (hL : HasFDerivAt Φ (L : E →L[ℝ] F) q₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ Ψ : F → E, IsOpen (Φ '' ball q₀ δ) ∧ ContDiffOn ℝ ∞ Ψ (Φ '' ball q₀ δ) ∧
      ∀ q ∈ ball q₀ δ, Ψ (Φ q) = q ∧
        (fderiv ℝ Ψ (Φ q)).comp (fderiv ℝ Φ q) = ContinuousLinearMap.id ℝ E := by
  sorry

end FiniteEnergyPlane
