import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `G` is continuous on `I × ℂ` with `I` open, `t₀ ∈ I` and `τ k → t₀`, then
`G(τ k, ·) → G(t₀, ·)` uniformly on every closed disc `closedBall 0 R`. -/
theorem tendstoUniformlyOn_slice_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (G : ℝ × ℂ → F) (I : Set ℝ) (hI : IsOpen I)
    (hG : ContinuousOn G (I ×ˢ Set.univ)) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (R : ℝ) (τ : ℕ → ℝ)
    (hτ : Tendsto τ atTop (𝓝 t₀)) :
    TendstoUniformlyOn (fun k z => G (τ k, z)) (fun z => G (t₀, z)) atTop
      (closedBall (0 : ℂ) R) := by
  sorry

end FiniteEnergyPlane
