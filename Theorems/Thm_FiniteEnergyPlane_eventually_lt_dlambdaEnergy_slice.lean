import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `U` be `C¹` and nonvanishing on `I × ℂ` (`I` open), `t₀ ∈ I`, `τ k ∈ I` with
`τ k → t₀`, and `s ⊆ ℂ`. If `x` is less than the `dλ`-energy of `U(t₀, ·)` on `s`, then `x` is
eventually less than the `dλ`-energy of `U(τ k, ·)` on `s`. -/
theorem eventually_lt_dlambdaEnergy_slice (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (U : ℝ × ℂ → V 1) (I : Set ℝ) (hI : IsOpen I) (hU : ContDiffOn ℝ 1 U (I ×ˢ Set.univ))
    (hne : ∀ p ∈ I ×ˢ (Set.univ : Set ℂ), U p ≠ 0) (t₀ : ℝ) (ht₀ : t₀ ∈ I)
    (τ : ℕ → ℝ) (hτI : ∀ k, τ k ∈ I) (hτ : Tendsto τ atTop (𝓝 t₀)) (s : Set ℂ)
    (x : ℝ≥0∞) (hx : x < dlambdaEnergy H s (fun z => U (t₀, z))) :
    ∀ᶠ k in atTop, x < dlambdaEnergy H s (fun z => U (τ k, z)) := by
  sorry

end FiniteEnergyPlane
