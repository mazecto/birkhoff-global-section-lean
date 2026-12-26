import Mathlib

open Set

namespace CurveTheory

/-- The first zero of a function that depends continuously on a parameter is a continuous function of the parameter, if the function crosses zero
there with positive slope. -/
theorem continuous_first_zero {G : ℝ → ℝ → ℝ} (cG : Continuous (Function.uncurry G)) {T : ℝ → ℝ} (T0 : ∀ l, 0 < T l)
    (G0 : ∀ l, G l (T l) = 0) (Gn : ∀ l, ∀ t ∈ Ico 0 (T l), G l t < 0) (Gd : ∀ l, ∃ g, 0 < g ∧ HasDerivAt (G l) g (T l)) :
    Continuous T := by sorry

end CurveTheory
