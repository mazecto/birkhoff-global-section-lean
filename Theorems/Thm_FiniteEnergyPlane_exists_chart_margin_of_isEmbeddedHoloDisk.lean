import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform margins for a fibrewise chart along an embedded holomorphic disk. Setting as in
`FiniteEnergyPlane.exists_holo_chart_section_of_geometric_residuals`: `u₀` is an embedded
`J₀`-holomorphic disk with boundary loop `e ∘ c₀`, and `Φ` is smooth on
`S = closedBall 0 1 ×ˢ ball 0 r` with `Φ (z, 0) = u₀ z`, derivative in `v` at `0` the identity, and
`Φ (e^{2πit}, v) ∈ e(D)` for `v` tangent to `e` at `c₀ t` with `‖v‖ < r`. Then there are `δ ∈ (0, r)`
and a compact set `K` in the disk of radius `ρ` not containing `z₀` such that for every `z` in the
closed unit disk and every `v` with `‖v‖ ≤ δ`: `Φ (z, v) ≠ 0`, and the partial derivative of `Φ` in the
`v`-direction at `(z, v)` (within `S`) is bijective; and for every `t` and every `v` tangent to `e` at
`c₀ t` with `‖v‖ ≤ δ`, `Φ (e^{2πit}, v) ∈ e(K)`. -/
theorem exists_chart_margin_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hΦbd : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
      Φ (ccwLoop 1 t, v) ∈ e '' ball 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball 0 ρ ∧ z₀ ∉ K ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : V 1, ‖v‖ ≤ δ → Φ (z, v) ≠ 0 ∧
        Function.Bijective
          ((fderivWithin ℝ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) (z, v)).comp
            (ContinuousLinearMap.inr ℝ ℂ (V 1)))) ∧
      ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ ≤ δ → Φ (ccwLoop 1 t, v) ∈ e '' K := by
  sorry

end FiniteEnergyPlane
