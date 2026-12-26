import Definitions.Def_Schoenflies_Jordan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace JordanCurve

/-- A continuous injective image of the unit circle is a Jordan curve in the interval-parametrized sense. -/
theorem circle_embedding_is_schoenflies_jordan
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (hγ : Continuous γ) (hinj : Function.Injective γ) :
    Schoenflies.IsJordanCurve (Set.range γ) := by sorry

end JordanCurve
