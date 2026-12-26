import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

section




namespace DbarRegularity

open MeasureTheory Set

/-- The truncated singular integral as a convolution with the truncated kernel. -/
private theorem setIntegral_mul_eq_integral_indicator_proof {d : ℕ} (K f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in {y | ε ≤ ‖y‖}, f (x - y) * K y =
      ∫ y, {y | ε ≤ ‖y‖}.indicator K (x - y) * f y := by
  rw [← integral_indicator (measurableSet_le measurable_const measurable_norm)]
  have h1 : ({y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖}.indicator fun y => f (x - y) * K y) =
      fun y => f (x - y) * {y | ε ≤ ‖y‖}.indicator K y := by
    ext y; simp only [indicator]; split_ifs <;> simp
  rw [h1, ← integral_sub_left_eq_self _ volume x]
  congr 1; ext y
  rw [sub_sub_cancel, mul_comm]

end DbarRegularity

open DbarRegularity

open MeasureTheory Set

private theorem solution {d : ℕ} (K f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in {y | ε ≤ ‖y‖}, f (x - y) * K y =
      ∫ y, {y | ε ≤ ‖y‖}.indicator K (x - y) * f y :=
  DbarRegularity.setIntegral_mul_eq_integral_indicator_proof K f ε x

end

namespace DbarRegularity

open MeasureTheory Set

/-- The truncated singular integral as a convolution with the truncated kernel. -/
theorem setIntegral_mul_eq_integral_indicator {d : ℕ} (K f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in {y | ε ≤ ‖y‖}, f (x - y) * K y =
      ∫ y, {y | ε ≤ ‖y‖}.indicator K (x - y) * f y := by
  first
  | exact _root_.solution K f ε x
  | (apply _root_.solution <;> assumption)

end DbarRegularity
