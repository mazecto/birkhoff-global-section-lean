import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Lemma 4.12 (p. 73): let `X`, `Y`, `Z` be Banach spaces, `T : X → Y` bounded,
`K : X → Z` compact, and `‖x‖ ≤ c ‖T x‖ + c ‖K x‖` for all `x`. Then `ker T` is
finite-dimensional and `im T` is closed. -/
theorem finiteDimensional_ker_isClosed_range_of_estimate {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (T : X →L[ℝ] Y) (K : X →L[ℝ] Z) (hK : IsCompactOperator K) (c : ℝ)
    (hc : ∀ x, ‖x‖ ≤ c * ‖T x‖ + c * ‖K x‖) :
    FiniteDimensional ℝ (LinearMap.ker (T : X →ₗ[ℝ] Y)) ∧ IsClosed (Set.range T) := by
  sorry

end CauchyRiemannIndex
