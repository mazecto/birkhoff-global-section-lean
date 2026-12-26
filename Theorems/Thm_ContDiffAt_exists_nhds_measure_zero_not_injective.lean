import Mathlib

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace ContDiffAt

/-- Let `F : E × U → W` be `C¹` at `p₀` with surjective differential there, where `E`, `U`, `W` are
finite-dimensional and `dim U = dim W`. Then `p₀` has a neighbourhood `O` such that for almost every
parameter `e` the partial differential of `F` in `U` is injective at every point `(e, u) ∈ O` of the level
set of `F` through `p₀`. -/
theorem exists_nhds_measure_zero_not_injective {E U W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hUW : Module.finrank ℝ U = Module.finrank ℝ W) {F : E × U → W} {p₀ : E × U}
    (hF : ContDiffAt ℝ 1 F p₀) (hs : Function.Surjective (fderiv ℝ F p₀)) :
    ∃ O ∈ 𝓝 p₀, μ {e | ∃ u, (e, u) ∈ O ∧ F (e, u) = F p₀ ∧
      ¬ Function.Injective fun w : U => fderiv ℝ F (e, u) (0, w)} = 0 := by sorry

end ContDiffAt
