import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Vanishing `dλ`-energy passes to `C¹` limits. Let `U ⊆ ℂ` be open, and let `f k`, `w` be maps
`ℂ → ℝ^{2n+2}` such that eventually every `f k` is differentiable on `U`, `w` is differentiable and
nonvanishing on `U`, and `f k (z) → w z`, `Df k (z) → Dw(z)` at every `z ∈ U`. If the `dλ`-energies
of `f k` on `U` tend to `0`, then the `dλ`-energy of `w` on `U` is `0`. -/
theorem dlambdaEnergy_eq_zero_of_tendsto_fderiv {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (U : Set ℂ) (hU : IsOpen U)
    (f : ℕ → ℂ → V n) (w : ℂ → V n)
    (hf : ∀ᶠ k in atTop, ∀ z ∈ U, DifferentiableAt ℝ (f k) z)
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) (hw₀ : ∀ z ∈ U, w z ≠ 0)
    (hlim : ∀ z ∈ U, Tendsto (fun k => f k z) atTop (𝓝 (w z)))
    (hdlim : ∀ z ∈ U, Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ w z)))
    (hE : Tendsto (fun k => dlambdaEnergy H U (f k)) atTop (𝓝 0)) :
    dlambdaEnergy H U w = 0 := by
  sorry

end FiniteEnergyPlane
