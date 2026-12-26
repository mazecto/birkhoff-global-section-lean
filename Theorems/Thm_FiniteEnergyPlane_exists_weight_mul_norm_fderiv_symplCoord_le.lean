import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Weighted derivative bound for the symplectization coordinates of a punctured disk. Let `(Γ₀, u₀)` be a finite-energy punctured
`J̃`-holomorphic disk with boundary on `e` whose ends are negative and nondegenerate, and `w = cylWeight Γ₀`. Then `w ‖D(symplCoord H ∘ u₀)‖`
is bounded on the open unit disk minus `Γ₀`. -/
theorem exists_weight_mul_norm_fderiv_symplCoord_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (z₀ : ℂ) (A : Set ℂ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H J e z₀ A Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z * ‖fderiv ℝ (fun y => symplCoord H (u₀ y)) z‖ ≤ B := by
  sorry

end FiniteEnergyPlane
