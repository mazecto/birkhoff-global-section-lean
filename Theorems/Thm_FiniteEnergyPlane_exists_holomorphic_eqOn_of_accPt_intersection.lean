import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Non-isolated intersections of pseudoholomorphic immersions (McDuff, J. Differential Geom. 34
(1991), Lemma 2.7, immersed case). Let `u` on `U` and `v` on `W` be finite-energy
`J̃`-holomorphic curves which are immersions, with `u(z₀) = v(w₀)`, and suppose this intersection
is not isolated: there are pairs `(zₖ, wₖ) ≠ (z₀, w₀)` with `u(zₖ) = v(wₖ)` and
`(zₖ, wₖ) → (z₀, w₀)`. Then near `z₀` the curve `u` is a holomorphic reparametrization of `v`:
there are `ε > 0` and a map `φ`, complex differentiable on `B_ε(z₀)`, with `φ(z₀) = w₀`,
`φ'(z₀) ≠ 0`, `φ(B_ε(z₀)) ⊆ W` and `u = v ∘ φ` on `B_ε(z₀)`. -/
theorem exists_holomorphic_eqOn_of_accPt_intersection (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (U W : Set ℂ) (hU : IsOpen U) (hW : IsOpen W) (u v : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J U u) (hv : IsFiniteEnergyCurve H J W v)
    (hui : ∀ z ∈ U, Function.Injective (fderiv ℝ u z))
    (hvi : ∀ w ∈ W, Function.Injective (fderiv ℝ v w))
    (z₀ w₀ : ℂ) (hz₀ : z₀ ∈ U) (hw₀ : w₀ ∈ W) (z w : ℕ → ℂ)
    (hz : Tendsto z atTop (𝓝 z₀)) (hw : Tendsto w atTop (𝓝 w₀))
    (hne : ∀ k, (z k, w k) ≠ (z₀, w₀)) (heq : ∀ k, u (z k) = v (w k)) :
    ∃ ε > 0, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball z₀ ε) ∧ φ z₀ = w₀ ∧ deriv φ z₀ ≠ 0 ∧
      Set.MapsTo φ (ball z₀ ε) W ∧ Set.EqOn u (v ∘ φ) (ball z₀ ε) := by
  sorry

end FiniteEnergyPlane
