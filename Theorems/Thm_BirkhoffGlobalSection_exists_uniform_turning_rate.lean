import Definitions.Def_BirkhoffGlobalSection

open scoped ContDiff

namespace BirkhoffGlobalSection

/-- Let `K ⊂ ℝ⁴` be compact without the origin and let `W` be a complex function such that `(z, W)` vanishes only at the origin. If `W` turns
clockwise along a vector field `V` on `K` where `W ≠ 0`, with a uniform rate where `|W|` is small compared with `|z|`, then the rate is uniform
on `K`. -/
theorem exists_uniform_turning_rate {K : Set Phase} (hK : IsCompact K) (h0 : (0 : Phase) ∉ K) {W : Phase → ℂ} {V : Phase → Phase} {a : ℝ}
    (ha : 0 < a) (hW : ∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) (hV : ∀ s ∈ K, ContinuousAt V s)
    (hz0 : ∀ s : Phase, (⟨s 0, s 1⟩ : ℂ) = 0 → W s = 0 → s = 0)
    (neg : ∀ s ∈ K, W s ≠ 0 → (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im < 0)
    (near : ∀ s ∈ K, (⟨s 0, s 1⟩ : ℂ) ≠ 0 → ‖W s‖ ≤ 2 / 5 * (a * ‖(⟨s 0, s 1⟩ : ℂ)‖) →
      (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im ≤ -(a / 10 * ‖W s‖ ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ K, (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im ≤ -(ε * ‖W s‖ ^ 2) := by sorry

end BirkhoffGlobalSection
