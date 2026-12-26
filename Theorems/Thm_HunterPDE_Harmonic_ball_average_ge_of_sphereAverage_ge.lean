import Definitions.Def_HunterPDE_Harmonic_MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory Set Metric
open HunterPDE.Harmonic

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem HunterPDE.Harmonic.ball_average_ge_of_sphereAverage_ge {n : ℕ} (hn : 0 < n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {r c : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (Metric.closedBall x r))
    (havg : ∀ t ∈ Ioc 0 r, c ≤ sphereAverage u x t) :
    c ≤ (⨍ y in Metric.ball x r, u y) := by sorry
