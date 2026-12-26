import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Setting as in `FiniteEnergyPlane.exists_boundary_chart_of_isEmbeddedHoloDisk`.
There is a smooth family of local charts `v ↦ Φ (z, v)` around `u₀ z`, `z` in the closed unit disk and
`v` in the ball of radius `r`, with `Φ (z, 0) = u₀ z`, derivative in `v` at `0` the identity, and
`‖Φ (z, v') - Φ (z, v) - (v' - v)‖ ≤ K (‖v‖ + ‖v'‖) ‖v' - v‖`, which represents every nearby disk with
boundary on `e`: if `w` is smooth on the closed unit disk, its boundary loop lies in `e` of the open unit
disk, and `w` is `δ`-close to `u₀` in `C¹` on the closed disk with `δ ≤ δ₀`, then `w = Φ (·, ξ)` on the
closed disk for some `ξ` smooth on the closed disk, tangent to `e` at `c₀ t` at the boundary point
`e^{2πit}`, with `‖ξ‖ ≤ K δ` and `‖Dξ‖ ≤ K δ` there (derivatives within the closed disk); and `K δ₀ < r`. -/
theorem exists_boundary_chart_inverse_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ (r K δ₀ : ℝ) (Φ : ℂ × V 1 → V 1), 0 < r ∧ 0 ≤ K ∧ 0 < δ₀ ∧ K * δ₀ < r ∧
      ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
        fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v ∈ ball (0 : V 1) r, ∀ v' ∈ ball (0 : V 1) r,
        ‖Φ (z, v') - Φ (z, v) - (v' - v)‖ ≤ K * (‖v‖ + ‖v'‖) * ‖v' - v‖) ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ w : ℂ → V 1, ContDiffOn ℝ ∞ w (closedBall 0 1) →
        (∀ t, w (ccwLoop 1 t) ∈ e '' ball 0 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u₀ z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ) →
        ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
          (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, w z = Φ (z, ξ z) ∧ ‖ξ z‖ ≤ K * δ ∧
            ‖fderivWithin ℝ ξ (closedBall 0 1) z‖ ≤ K * δ := by
  sorry

end FiniteEnergyPlane
