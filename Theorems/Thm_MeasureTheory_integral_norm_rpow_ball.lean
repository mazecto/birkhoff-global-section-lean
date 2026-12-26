import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
set_option autoImplicit false

theorem MeasureTheory.integral_norm_rpow_ball (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα : 0 < α)
    (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ (α - n)) (ball 0 R) ∧
      (∫ z : EuclideanSpace ℝ (Fin n) in ball 0 R, ‖z‖ ^ (α - n)) =
        (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * R ^ α / α := by sorry
