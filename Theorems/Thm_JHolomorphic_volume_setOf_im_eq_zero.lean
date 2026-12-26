import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

section




namespace JHolomorphic

open MeasureTheory Set

private theorem volume_setOf_im_eq_zero_aux : volume {z : ℂ | z.im = 0} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod
  have e : {z : ℂ | z.im = 0} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {0}) := by
    ext z; simp [Complex.measurableEquivRealProd, Complex.equivRealProd]
  rw [e, h.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

end JHolomorphic

open JHolomorphic

open MeasureTheory

private theorem solution : volume {z : ℂ | z.im = 0} = 0 :=
  volume_setOf_im_eq_zero_aux

end

namespace JHolomorphic

open MeasureTheory

/-- The real axis `{z : ℂ | Im z = 0}` has Lebesgue measure zero. -/
theorem volume_setOf_im_eq_zero : volume {z : ℂ | z.im = 0} = 0 := by
  first
  | exact _root_.solution
  | (apply _root_.solution <;> assumption)

end JHolomorphic
