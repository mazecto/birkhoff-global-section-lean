import Mathlib

open MeasureTheory

namespace HunterPDE.Harmonic

/-- The average of `u` over the sphere `∂B_r(x) = {y : |y - x| = r}` with respect to surface
measure (Hunter, *Notes on PDEs*, Eq. (1.3)):
`⨍_{∂B_r(x)} u dS = (1 / (n αₙ r^{n-1})) ∫_{∂B_r(x)} u dS`.
It is written, via polar coordinates, as the normalized integral of `y ↦ u (x + r • y)` over the
unit sphere against Mathlib's surface measure `volume.toSphere` (whose total mass is
`n · vol(B₁(0)) = n αₙ`, the area of the unit sphere); the factor `r^{n-1}` cancels in the
average. -/
noncomputable def sphereAverage {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ :=
  ⨍ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (x + r • y.1) ∂(volume.toSphere)

/-- The mean-value property (2.3) of Hunter, *Notes on PDEs*, p. 20: for every ball whose closure
lies in `Ω` (`B_r(x) ⋐ Ω`, `r > 0`), the value of `u` at the centre equals both its average over
the ball `B_r(x)` and its average over the sphere `∂B_r(x)`. -/
def HasMeanValueProperty {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → Metric.closedBall x r ⊆ Ω →
    u x = (⨍ y in Metric.ball x r, u y) ∧ u x = sphereAverage u x r

end HunterPDE.Harmonic
