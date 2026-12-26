import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Persistence of isolated intersections of pseudoholomorphic immersions in dimension four
(McDuff, J. Differential Geom. 34 (1991), Theorem 1.1, immersed case). Let `u` on `U` and `v` on
`W` be finite-energy `J̃`-holomorphic curves which are immersions, and let `u(z₀) = v(w₀)` be an
isolated intersection: near `(z₀, w₀)` there is no other pair `(z, w)` with `u(z) = v(w)`. If
`J̃`-holomorphic curves `uₖ → u` in `C^∞_loc(U)` and `vₖ → v` in `C^∞_loc(W)`, then for all large
`k` the curves `uₖ` and `vₖ` intersect, at points `zₖ → z₀` and `wₖ → w₀`. -/
theorem exists_intersection_of_tendstoCInftyLocOn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (U W : Set ℂ) (hU : IsOpen U) (hW : IsOpen W) (u v : ℂ → V 1) (uk vk : ℕ → ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J U u) (hv : IsFiniteEnergyCurve H J W v)
    (hui : ∀ z ∈ U, Function.Injective (fderiv ℝ u z))
    (hvi : ∀ w ∈ W, Function.Injective (fderiv ℝ v w))
    (huk : ∀ k, IsFiniteEnergyCurve H J U (uk k)) (hvk : ∀ k, IsFiniteEnergyCurve H J W (vk k))
    (hcu : JHolomorphic.TendstoCInftyLocOn uk u U) (hcv : JHolomorphic.TendstoCInftyLocOn vk v W)
    (z₀ w₀ : ℂ) (hz₀ : z₀ ∈ U) (hw₀ : w₀ ∈ W) (h₀ : u z₀ = v w₀)
    (hiso : ∃ ε > 0, ∀ z ∈ ball z₀ ε, ∀ w ∈ ball w₀ ε, u z = v w → z = z₀ ∧ w = w₀) :
    ∃ z w : ℕ → ℂ, Tendsto z atTop (𝓝 z₀) ∧ Tendsto w atTop (𝓝 w₀) ∧
      ∀ᶠ k in atTop, uk k (z k) = vk k (w k) := by
  sorry

end FiniteEnergyPlane
