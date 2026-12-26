import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Setting as in
`FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`. There is a smooth family of local
charts `v ↦ Φ (z, v)` around `u₀ z`, `z` in the closed unit disk and `v` in the ball of radius `r`, with
`Φ (z, 0) = u₀ z` and derivative in `v` at `0` the identity, that carries vectors tangent to the surface
`e` at the boundary into the surface: for `v` tangent to `e` at `c₀ t` and `‖v‖ < r`,
`Φ (e^{2πit}, v) = e (γ t v)` with `γ t v` in the open unit disk, where `γ` is continuous,
`γ t 0 = c₀ t` and `‖γ t v - c₀ t‖ ≤ K ‖v‖`. Moreover composing with a smooth field `ξ` with
`‖ξ‖ < r` gives a map smooth on the closed disk whose distance to `u₀` is at most `K ‖ξ‖` and whose
derivative (within the closed disk) differs from that of `u₀` by at most `K (‖ξ‖ + ‖Dξ‖)` pointwise. -/
theorem exists_boundary_chart_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ (r K : ℝ) (Φ : ℂ × V 1 → V 1) (γ : ℝ → V 1 → ℂ), 0 < r ∧ 0 ≤ K ∧
      ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
        fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1)) ∧
      Continuous (fun q : ℝ × V 1 => γ q.1 q.2) ∧
      (∀ t v, ‖γ t v - c₀ t‖ ≤ K * ‖v‖) ∧
      (∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
        γ t v ∈ ball (0 : ℂ) 1 ∧ Φ (ccwLoop 1 t, v) = e (γ t v)) ∧
      ∀ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ < r) →
        ContDiffOn ℝ ∞ (fun z => Φ (z, ξ z)) (closedBall 0 1) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖Φ (z, ξ z) - u₀ z‖ ≤ K * ‖ξ z‖ ∧
          ‖fderivWithin ℝ (fun w => Φ (w, ξ w)) (closedBall 0 1) z -
              fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤
            K * (‖ξ z‖ + ‖fderivWithin ℝ ξ (closedBall 0 1) z‖) := by
  sorry

end FiniteEnergyPlane
