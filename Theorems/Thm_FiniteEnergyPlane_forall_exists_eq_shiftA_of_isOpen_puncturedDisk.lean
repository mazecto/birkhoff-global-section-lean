import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Partners of an open piece of an embedded punctured disk under a downward translation
spread to the whole punctured disk. -/
theorem forall_exists_eq_shiftA_of_isOpen_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) (hemb : IsEmbeddedOnDisk Γ u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧
      IsNondegenerateEnd H u (cylEndAt z) Q (-1))
    (τ : ℝ) (hτ : τ < 0) (W : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty)
    (hWD : W ⊆ ball 0 1 \ (Γ : Set ℂ))
    (hpart : ∀ z ∈ W, ∃ ζ ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), u ζ = shiftA τ u z) :
    ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ∃ ζ ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), u ζ = shiftA τ u z := by
  sorry

end FiniteEnergyPlane
