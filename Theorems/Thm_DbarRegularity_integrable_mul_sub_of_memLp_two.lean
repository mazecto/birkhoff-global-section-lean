import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

section




namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- Integrability of `y ↦ K (x - y) * f y` for `K, f ∈ L²`. -/
private theorem integrable_mul_sub_of_memLp_two_proof {d : ℕ} {K f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hK : MemLp K 2 volume) (hf : MemLp f 2 volume) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => K (x - y) * f y) volume :=
  (hK.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).integrable_mul hf

end DbarRegularity

open DbarRegularity

open MeasureTheory
open scoped ENNReal

private theorem solution {d : ℕ} {K f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hK : MemLp K 2 volume) (hf : MemLp f 2 volume) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => K (x - y) * f y) volume :=
  integrable_mul_sub_of_memLp_two_proof hK hf x

end

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- Integrability of `y ↦ K (x - y) * f y` for `K, f ∈ L²`. -/
theorem integrable_mul_sub_of_memLp_two {d : ℕ} {K f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hK : MemLp K 2 volume) (hf : MemLp f 2 volume) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => K (x - y) * f y) volume := by
  first
  | exact _root_.solution hK hf x
  | (apply _root_.solution <;> assumption)

end DbarRegularity
