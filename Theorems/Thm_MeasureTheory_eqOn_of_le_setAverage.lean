import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
set_option autoImplicit false

theorem MeasureTheory.eqOn_of_le_setAverage {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsOpenPosMeasure μ]
    {s : Set X} {f : X → ℝ} (hs : IsOpen s) (hfinite : μ s ≠ ∞)
    (hc : ContinuousOn f s) (hi : IntegrableOn f s μ)
    (hle : ∀ x ∈ s, f x ≤ ⨍ y in s, f y ∂μ) :
    EqOn f (fun _ => ⨍ y in s, f y ∂μ) s  := by sorry
