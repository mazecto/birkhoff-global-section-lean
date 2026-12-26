import Definitions.Def_HunterPDE_Harmonic_MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

open MeasureTheory Set
open HunterPDE.Harmonic

namespace HunterPDE.Harmonic

theorem sphereAverage_continuousOn {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r)
    (hu : ContinuousOn u (Metric.closedBall x r)) :
    ContinuousOn (sphereAverage u x) (Icc 0 r) := by sorry

end HunterPDE.Harmonic
