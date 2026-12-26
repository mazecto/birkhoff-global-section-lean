import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Bounded continuous representatives in the cylindrical `W^{2,4}` space.** For a finite set
`Γ₀` of punctures in the open unit disk, there are a linear map `U` from `cylW2p Γ₀` to functions
`ℂ → ℂ × (ℂ [×1]→L[ℝ] ℂ)` and a constant `C` such that, for every `x = (v, w Dv, w² D²v)`, the
function `U x` is continuous on the punctured open disk, bounded there by `C ‖x‖`, and agrees
`cylDiskMeasure Γ₀`-almost everywhere with `(v, w Dv)`. -/
theorem exists_continuousOn_rep_cylW2p (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ (U : cylW2p Γ₀ →ₗ[ℝ] (ℂ → ℂ × (ℂ [×1]→L[ℝ] ℂ))) (C : ℝ),
      (∀ x, ContinuousOn (U x) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))) ∧
      (∀ x, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖U x z‖ ≤ C * ‖x‖) ∧
      ∀ x, ∀ᵐ z ∂cylDiskMeasure Γ₀,
        U x z = ((x : CylJet2 Γ₀).1 z, (x : CylJet2 Γ₀).2.1 z) := by
  sorry

end FiniteEnergyPlane
