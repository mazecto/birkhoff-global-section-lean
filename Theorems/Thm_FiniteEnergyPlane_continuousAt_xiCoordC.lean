import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `S = H⁻¹(1)` be a strictly star-shaped level. If `X, Y : ℂ → V 1` are continuous at `z₀`
and `X(z₀) ∈ S`, then `z ↦ xiCoordC H (X z) (Y z)`, the coordinates of `Y(z)` in the global frame of
`ξ_{X(z)}`, is continuous at `z₀`. -/
theorem continuousAt_xiCoordC (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    {X Y : ℂ → V 1} {z₀ : ℂ} (hX : ContinuousAt X z₀) (hY : ContinuousAt Y z₀)
    (hX1 : H (X z₀) = 1) : ContinuousAt (fun z => xiCoordC H (X z) (Y z)) z₀ := by
  sorry

end FiniteEnergyPlane
