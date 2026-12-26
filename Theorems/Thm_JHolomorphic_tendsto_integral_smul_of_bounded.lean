import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace JHolomorphic

open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution

/-- Dominated convergence for `∫ Gₙ • w` when the `Gₙ` are uniformly bounded, eventually
supported in a fixed set `K` on which `w` is integrable, and converge pointwise. -/
theorem tendsto_integral_smul_of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set ℂ} (hK : MeasurableSet K) {w : ℂ → E} (hw : IntegrableOn w K)
    (G : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (hG : ∀ n, Continuous (G n))
    (hsupp : ∀ᶠ n in atTop, ∀ z ∉ K, G n z = 0) {C : ℝ} (hC : ∀ n z, ‖G n z‖ ≤ C)
    (hlim : ∀ z, Tendsto (fun n => G n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => ∫ z, G n z • w z) atTop (𝓝 (∫ z, g z • w z)) := by
  sorry

end JHolomorphic
