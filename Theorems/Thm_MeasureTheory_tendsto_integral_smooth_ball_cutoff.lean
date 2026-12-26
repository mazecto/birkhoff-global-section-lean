import Definitions.Def_HunterPDE_Harmonic_MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory MeasureTheory.Measure Set Metric Filter Function
open scoped Topology
set_option autoImplicit false

theorem MeasureTheory.tendsto_integral_smooth_ball_cutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsAddHaarMeasure μ]
    {x : E} {r : ℝ} (hr : 0 < r)
    {h : E → ℝ} (hh : ContinuousOn h (closedBall x r))
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hεlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y,
      Real.smoothTransition ((r ^ 2 - ‖y - x‖ ^ 2) / ε k) * h y ∂μ)
      atTop (𝓝 (∫ y in ball x r, h y ∂μ)) := by sorry
