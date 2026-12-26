import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The `dλ`-energy of a fast finite-energy plane on discs grows at a positive rate in the radius:
if `ρ ↦ E_{dλ}(u; B_ρ(ζ))` has derivative `d` at `ρ > 0`, then `d > 0`. -/
theorem pos_of_hasDerivAt_dlambdaEnergy_ball (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (ζ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (d : ℝ)
    (hd : HasDerivAt (fun s => (dlambdaEnergy H (ball ζ s) u).toReal) d ρ) : 0 < d := by
  sorry

end FiniteEnergyPlane
