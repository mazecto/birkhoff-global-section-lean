import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Decay of the normal coordinate of a graph in a tube. Suppose that for `|ζ| ≥ R₀` and
`|w| ≤ r₀` the normal coordinate satisfies
`|w| ≤ C₀ (dist(proj (u ζ + N ζ w), P) + dist(proj (u ζ), P))`, that `u` and `f` approach `P`
like `(1 + |z|)^{μ/2π}` for some `μ < δ` (one exponent each), with `δ < 0`, and that
`f z = u (ψ z) + N (ψ z) (v z)` with `|v| ≤ r₀` and `‖Dψ - id‖ ≤ 1/2`. Then
`|v z| ≤ C (1 + |z|)^{μ/2π}` for some `μ < δ` and `C`. -/
theorem tubeCoords_norm_le_rpow (H : V 1 → ℝ) (P : ReebOrbit H) (u : ℂ → V 1)
    (N : ℂ → ℂ →L[ℝ] V 1) (f : ℂ → V 1) (r₀ C₀ R₀ : ℝ)
    (hnorm : ∀ ζ w : ℂ, R₀ ≤ ‖ζ‖ → ‖w‖ ≤ r₀ →
      ‖w‖ ≤ C₀ * (infDist (proj H (u ζ + N ζ w)) (Set.range P.x) +
        infDist (proj H (u ζ)) (Set.range P.x)))
    (δ : ℝ) (hδ : δ < 0)
    (hδu : ∃ μ < δ, ∃ C : ℝ, ∀ z : ℂ, infDist (proj H (u z)) (Set.range P.x) ≤
      C * (1 + ‖z‖) ^ (μ / (2 * π)))
    (hδf : ∃ μ < δ, ∃ C : ℝ, ∀ z : ℂ, infDist (proj H (f z)) (Set.range P.x) ≤
      C * (1 + ‖z‖) ^ (μ / (2 * π)))
    (ψ : ℂ → ℂ) (hψ : Differentiable ℝ ψ) (v : ℂ → ℂ) (hvr : ∀ z, ‖v z‖ ≤ r₀)
    (hf : ∀ z, f z = u (ψ z) + N (ψ z) (v z))
    (hDψ : ∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    ∃ μ < δ, ∃ C : ℝ, ∀ z : ℂ, ‖v z‖ ≤ C * (1 + ‖z‖) ^ (μ / (2 * π)) := by
  sorry

end FiniteEnergyPlane
