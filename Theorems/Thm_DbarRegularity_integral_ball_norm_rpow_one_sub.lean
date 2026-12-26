import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace DbarRegularity

open MeasureTheory Set Metric
open scoped ENNReal

/-- `∫_{|x| < r} |x|^{1-d} dx = d |B(0,1)| r` on `ℝ^d`, `d ≥ 1`. -/
theorem integral_ball_norm_rpow_one_sub {d : ℕ} (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ (1 - d : ℝ)) (ball 0 r) volume ∧
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r, ‖x‖ ^ (1 - d : ℝ) =
        d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r := by sorry

end DbarRegularity
