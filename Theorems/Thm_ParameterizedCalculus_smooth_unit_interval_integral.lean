import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open scoped ContDiff
open MeasureTheory


theorem ParameterizedCalculus.smooth_unit_interval_integral
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : P → ℝ → ℝ) (hh : ContDiff ℝ ∞ (Function.uncurry h)) :
    ContDiff ℝ ∞ (fun p => ∫ s in (0 : ℝ)..1, h p s) := by sorry
