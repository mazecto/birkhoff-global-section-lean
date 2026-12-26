import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory Metric Set

/-- First and second moments of the arc-length measure on the unit circle of `ℝ²`:
`∫ ωᵢ dσ = 0` and `∫ ωᵢ ωⱼ dσ = π δᵢⱼ`. -/
theorem integral_sphere_two_moments :
    (∀ i : Fin 2, ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ω.1 i ∂volume.toSphere = 0) ∧
    (∀ i j : Fin 2, ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ω.1 i * ω.1 j
      ∂volume.toSphere = if i = j then Real.pi else 0) := by sorry

end DbarRegularity
