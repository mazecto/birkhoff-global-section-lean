import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FredholmBanach

/-- **Approximate solvability modulo a compact operator gives finite codimension.** Let `T : X → Y` be a continuous
linear map of real Banach spaces with closed range and `K : Y → Z` a compact operator. If every `y : Y` admits `x : X`
with `‖T x - y‖ ≤ ‖y‖ / 8 + C ‖K y‖`, then the range of `T` has finite codimension. -/
theorem finiteDimensional_coker_of_approx {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : X →L[ℝ] Y) (hT : IsClosed (Set.range T))
    (K : Y →L[ℝ] Z) (hK : IsCompactOperator K) (C : ℝ)
    (h : ∀ y : Y, ∃ x : X, ‖T x - y‖ ≤ ‖y‖ / 8 + C * ‖K y‖) :
    FiniteDimensional ℝ (Y ⧸ T.range) := by
  sorry

end FredholmBanach
