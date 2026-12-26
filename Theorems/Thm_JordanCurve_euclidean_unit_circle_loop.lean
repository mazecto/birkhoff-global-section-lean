import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace JordanCurve

/-- A continuous once-around traversal of the Euclidean unit circle. -/
theorem euclidean_unit_circle_loop :
    ∃ e : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ContinuousOn e (Set.Icc 0 1) ∧ e 0 = e 1 ∧
      Set.InjOn e (Set.Ico 0 1) ∧ e '' Set.Icc 0 1 = Set.univ := by sorry

end JordanCurve
