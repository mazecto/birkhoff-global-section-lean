import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

/-- Integration by parts for a constant antisymmetric form on the unit disk with a boundary term that
vanishes. Let `σ` be an antisymmetric bounded bilinear form on a real Banach space `F`, `U ⊆ ℂ` open,
`u` a `C²` map on `U ∩ D` (`D` the closed unit disk), `ψ` a real `C¹` function on `U ∩ D` that
vanishes on `D` outside a compact subset of `U`, and `q ∈ F`, such that
`σ(u z - q, ∂_θ u(z)) = 0` at every `z ∈ U ∩ ∂D`, where `∂_θ u(z) = Du(z)(i z)` is the derivative of `u`
within `U ∩ D` along the circle. Then, with `s + i t` the coordinate of `ℂ`,
`∫_{D°} ψ σ(∂ₛu, ∂ₜu) = -½ ∫_{D°} (∂ₛψ σ(u - q, ∂ₜu) - ∂ₜψ σ(u - q, ∂ₛu))`. -/
theorem setIntegral_mul_bilin_fderiv_eq_of_sphere {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ v w, σ v w = -σ w v) {U : Set ℂ}
    (hU : IsOpen U) {u : ℂ → F} (hu : ContDiffOn ℝ 2 u (U ∩ closedBall 0 1)) {ψ : ℂ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (U ∩ closedBall 0 1)) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U)
    (hψC : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ C → ψ z = 0) (q : F)
    (hbd : ∀ z ∈ U ∩ sphere (0 : ℂ) 1,
      σ (u z - q) (fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z)) = 0) :
    ∫ z in ball (0 : ℂ) 1, ψ z * σ (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) =
      -(1 / 2) * ∫ z in ball (0 : ℂ) 1, (fderiv ℝ ψ z 1 * σ (u z - q) (fderiv ℝ u z Complex.I) -
        fderiv ℝ ψ z Complex.I * σ (u z - q) (fderiv ℝ u z 1)) := by
  sorry

end FiniteEnergyPlane
