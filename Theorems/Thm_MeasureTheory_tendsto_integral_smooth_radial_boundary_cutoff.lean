import Definitions.Def_HunterPDE_Harmonic_MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory MeasureTheory.Measure Set Metric Filter Function
open scoped Topology
set_option autoImplicit false

theorem MeasureTheory.tendsto_integral_smooth_radial_boundary_cutoff {r : ℝ} (hr : 0 < r) {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 r))
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hεr : ∀ k, ε k ≤ r ^ 2)
    (hεlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => ∫ t in 0..r,
      -deriv (fun s : ℝ => Real.smoothTransition ((r ^ 2 - s ^ 2) / ε k)) t * H t)
      atTop (𝓝 (H r)) := by sorry
