import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `S = H⁻¹(1)` be strictly star-shaped, `U ⊆ ℂ` open, and `u k → u₀` in `C^∞_loc(U)`, where
all maps are `C^∞` on `U` and avoid `0` there. Then for every smooth loop `γ : ℝ → ℂ` with image
in `U`, the loop actions `loopAction H (u k) γ` converge to `loopAction H u₀ γ`. -/
theorem tendsto_loopAction_of_tendstoCInftyLocOn {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (U : Set ℂ) (hU : IsOpen U) (u : ℕ → ℂ → V n)
    (u₀ : ℂ → V n) (hu : ∀ k, ContDiffOn ℝ ∞ (u k) U) (hu₀ : ContDiffOn ℝ ∞ u₀ U)
    (hne : ∀ k, ∀ z ∈ U, u k z ≠ 0) (hne₀ : ∀ z ∈ U, u₀ z ≠ 0)
    (hconv : JHolomorphic.TendstoCInftyLocOn u u₀ U) (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hγU : ∀ t, γ t ∈ U) :
    Tendsto (fun k => loopAction H (u k) γ) atTop (𝓝 (loopAction H u₀ γ)) := by
  sorry

end FiniteEnergyPlane
