import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace BoundedMultiplier

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal

/-- **Bounded continuous operator-valued functions act on `L^p`.** For `1 ≤ p ≤ ∞` there is a bounded
bilinear map `m` which sends a bounded continuous `b : X → L(F, G)` and `g ∈ L^p(μ; F)` to the class in
`L^p(μ; G)` of `x ↦ b x (g x)`. -/
theorem exists_isBoundedBilinearMap_lp {X F G : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ m : (X →ᵇ (F →L[ℝ] G)) × Lp F p μ → Lp G p μ, IsBoundedBilinearMap ℝ m ∧
      ∀ (b : X →ᵇ (F →L[ℝ] G)) (g : Lp F p μ), ∀ᵐ x ∂μ, m (b, g) x = b x (g x) := by
  sorry

end BoundedMultiplier
