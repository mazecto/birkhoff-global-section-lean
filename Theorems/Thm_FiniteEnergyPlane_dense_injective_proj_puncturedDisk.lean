import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, Theorem 1.14, for an embedded punctured disk
with boundary on a spanning disk: if `∫ u*dλ > 0`, then the points `z` of the open punctured disk at
which `u*dλ ≠ 0` and `proj H ∘ u` takes the value `proj H (u z)` only at `z` (on the closed unit disk
minus the punctures) are dense in the open punctured disk. -/
theorem dense_injective_proj_puncturedDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) (hemb : IsEmbeddedOnDisk Γ u)
    (hpos : 0 < dlambdaEnergy H (ball 0 1 \ Γ) u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) :
    ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆
      closure {z | z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) ∧ dlambdaDensity H u z ≠ 0 ∧
        ∀ z' ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), proj H (u z') = proj H (u z) → z' = z} := by
  sorry

end FiniteEnergyPlane
