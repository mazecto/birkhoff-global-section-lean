import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

namespace JHolomorphic

open MeasureTheory

/-- The real axis `{z : ℂ | Im z = 0}` has Lebesgue measure zero. -/
theorem volume_setOf_im_eq_zero : volume {z : ℂ | z.im = 0} = 0 := by
  sorry

end JHolomorphic
