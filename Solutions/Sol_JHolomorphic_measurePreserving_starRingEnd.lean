import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving



namespace JHolomorphic

open MeasureTheory Set

theorem measurePreserving_starRingEnd_aux :
    MeasurePreserving (starRingEnd ℂ) (volume : Measure ℂ) volume := by
  have h := Complex.volume_preserving_equiv_real_prod
  have h2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (fun y : ℝ => -y))
      (volume : Measure (ℝ × ℝ)) volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have h3 := (h.symm.comp h2).comp h
  have e : (starRingEnd ℂ : ℂ → ℂ) = (Complex.measurableEquivRealProd.symm ∘
      Prod.map (id : ℝ → ℝ) (fun y : ℝ => -y)) ∘ Complex.measurableEquivRealProd := by
    funext z
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd, Complex.equivRealProd]
  rw [e]; exact h3

end JHolomorphic

open JHolomorphic

open MeasureTheory

theorem solution :
    MeasurePreserving (starRingEnd ℂ) (volume : Measure ℂ) volume :=
  measurePreserving_starRingEnd_aux
