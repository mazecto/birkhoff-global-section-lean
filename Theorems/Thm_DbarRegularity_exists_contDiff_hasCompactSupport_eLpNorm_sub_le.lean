import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory Set Metric ContinuousLinearMap
open scoped ENNReal Convolution

/-- Smooth compactly supported functions are dense in `L^p(ℝ^d; ℂ)`, `1 ≤ p < ∞`. -/
theorem exists_contDiff_hasCompactSupport_eLpNorm_sub_le {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f p volume) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ h : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧ HasCompactSupport h ∧
      eLpNorm (f - h) p volume ≤ ENNReal.ofReal δ := by sorry

end DbarRegularity
