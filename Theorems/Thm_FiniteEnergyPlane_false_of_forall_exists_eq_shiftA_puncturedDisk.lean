import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- An embedded punctured disk with positive `dλ`-energy is not translated downward into itself. -/
theorem false_of_forall_exists_eq_shiftA_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) (hemb : IsEmbeddedOnDisk Γ u)
    (hpos : 0 < dlambdaEnergy H (ball 0 1 \ Γ) u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧
      IsNondegenerateEnd H u (cylEndAt z) Q (-1))
    (τ : ℝ) (hτ : τ < 0)
    (hall : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ∃ ζ ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ),
      u ζ = shiftA τ u z) : False := by
  sorry

end FiniteEnergyPlane
