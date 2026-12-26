import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic

namespace DbarRegularity

open MeasureTheory Metric Set

/-- Boundary integration formula on a spherical annulus in a constant direction, for a
complex-valued function that is `C¹` on the closed ball punctured at its centre. -/
theorem integral_fderiv_annulus_complex {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hf : ∀ y ∈ closedBall x R, y ≠ x → ContDiffAt ℝ 1 f y)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∫ y in ball x R \ closedBall x r, fderiv ℝ f y v) =
      ((R ^ (n - 1) : ℝ) : ℂ) *
          (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            f (x + R • ω.1) * ((inner ℝ v ω.1 : ℝ) : ℂ) ∂volume.toSphere)
        - ((r ^ (n - 1) : ℝ) : ℂ) *
          (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            f (x + r • ω.1) * ((inner ℝ v ω.1 : ℝ) : ℂ) ∂volume.toSphere) := by sorry

end DbarRegularity
