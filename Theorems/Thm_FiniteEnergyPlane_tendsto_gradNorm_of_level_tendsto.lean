import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The size of the derivative passes to limits, for converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc`, with
strictly star-shaped levels, and let nonvanishing smooth maps `v k` converge to `w` in `C^∞_loc(W)`. If `κ i → ∞` and
`z i → z₀ ∈ W` along a filter, then `aCoord (Hs (κ i)) (v (κ i) (z i)) → aCoord H (w z₀)` and
`gradNorm (Hs (κ i)) (v (κ i)) (z i) → gradNorm H w z₀`. -/
theorem tendsto_gradNorm_of_level_tendsto {ι : Type*} {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (W : Set ℂ) (hW : IsOpen W)
    (v : ℕ → ℂ → V n) (w : ℂ → V n) (hv : ∀ᶠ k in atTop, ∀ z ∈ W, DifferentiableAt ℝ (v k) z ∧ v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0) (hvw : JHolomorphic.TendstoCInftyLocOn v w W)
    (l : Filter ι) (κ : ι → ℕ) (hκ : Tendsto κ l atTop) (z : ι → ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ W) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => aCoord (Hs (κ i)) (v (κ i) (z i))) l (𝓝 (aCoord H (w z₀))) ∧
      Tendsto (fun i => gradNorm (Hs (κ i)) (v (κ i)) (z i)) l (𝓝 (gradNorm H w z₀)) := by
  sorry

end FiniteEnergyPlane
