import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open HryniewiczCriterion
open scoped ContDiff

/-- Rotation of a single solution of the linearized equation. Let `Y` be the linearized flow along a
periodic orbit `P = (x, T)` on a strictly star-shaped level, let `w` be tangent to the level at
`x(0)`, and suppose that the `ξ`-coordinates of `Y(Tτ) w` in the frame `Z₁, Z₂` are
`ρ(τ) (cos θ(τ), sin θ(τ))` for `τ ∈ [0, 1]`, with `θ` continuous, `ρ ≥ 0` and `ρ(0) ≠ 0`. Then
`(θ(1) - θ(0)) / 2π` belongs to the winding interval of the linearized flow on `ξ`. -/
theorem HryniewiczCriterion.div_two_pi_mem_windingInterval_linearizedXiPath (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (w : R4) (hw : fderiv ℝ H (P.x 0) w = 0) (θ ρ : ℝ → ℝ)
    (hθ : ContinuousOn θ (Set.Icc 0 1)) (hρ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ τ) (hρ0 : ρ 0 ≠ 0)
    (hcoord : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      xiCoords H (P.x (P.T * τ)) (reebProjection H (P.x (P.T * τ)) (Y (P.T * τ) w)) =
        ρ τ • rotationVector (θ τ)) :
    (θ 1 - θ 0) / (2 * Real.pi) ∈ windingInterval (linearizedXiPath H P Y) := by sorry
