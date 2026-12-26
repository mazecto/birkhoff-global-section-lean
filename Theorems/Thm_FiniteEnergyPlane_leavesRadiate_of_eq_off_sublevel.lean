import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Radiating leaves survive a change of the field inside a sublevel set. Let `X, Y` be vector fields
on `ℂ`, `Y` of class `C¹`, and let `Q` be `C¹` with `q > 0` such that `N = {Q ≤ q}` is compact and
contained in the open unit disk, `Q z₀ = 0`, `Y z₀ = 0`, `Q > 0` on `N \ {z₀}`, and the derivatives of
`Q` along `X` and along `Y` are positive on `N \ {z₀}`. If `X = Y` on `{Q ≥ q}` and every point
`z ≠ z₀` of the closed unit disk lies on an integral curve of `X` that issues from `z₀` and reaches the
unit circle (as in `LeavesRadiateFrom`), then the same holds for `Y`. -/
theorem leavesRadiate_of_eq_off_sublevel (X Y : ℂ → ℂ) (hY : ContDiff ℝ 1 Y) (Q : ℂ → ℝ)
    (hQ : ContDiff ℝ 1 Q) (q : ℝ) (hq : 0 < q) (z₀ : ℂ) (hN : IsCompact {z | Q z ≤ q})
    (hN1 : {z | Q z ≤ q} ⊆ ball 0 1) (hQ0 : Q z₀ = 0) (hY0 : Y z₀ = 0)
    (hpos : ∀ z, Q z ≤ q → z ≠ z₀ →
      0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧ 0 < fderiv ℝ Q z (Y z))
    (hXY : ∀ z, q ≤ Q z → X z = Y z)
    (hX : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → ∃ (σ : ℝ → ℂ) (b : ℝ), 0 ≤ b ∧ σ 0 = z ∧
      Tendsto σ atBot (𝓝 z₀) ∧ (∀ τ ≤ b, HasDerivWithinAt σ (X (σ τ)) (Set.Iic b) τ) ∧
      (∀ τ < b, σ τ ∈ ball (0 : ℂ) 1) ∧ σ b ∈ sphere (0 : ℂ) 1) :
    ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → ∃ (σ : ℝ → ℂ) (b : ℝ), 0 ≤ b ∧ σ 0 = z ∧
      Tendsto σ atBot (𝓝 z₀) ∧ (∀ τ ≤ b, HasDerivWithinAt σ (Y (σ τ)) (Set.Iic b) τ) ∧
      (∀ τ < b, σ τ ∈ ball (0 : ℂ) 1) ∧ σ b ∈ sphere (0 : ℂ) 1 := by
  sorry

end FiniteEnergyPlane
