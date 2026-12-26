import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

namespace JHolomorphic

open MeasureTheory

/-- Complex conjugation `z ↦ z̄` preserves Lebesgue measure on `ℂ`. -/
theorem measurePreserving_starRingEnd :
    MeasurePreserving (starRingEnd ℂ) (volume : Measure ℂ) volume := by
  sorry

end JHolomorphic
