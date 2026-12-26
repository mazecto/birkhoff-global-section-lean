import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Two planes of sets `Λ` whose projections share a point have the same projected image. -/
theorem range_eq_of_proj_eq_of_mem_embeddedFastPlaneSet (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ γ' : ℝ) (K K' : Set (V 1)) (u v : ℂ → V 1)
    (hu : u ∈ embeddedFastPlaneSet H J P K γ) (hv : v ∈ embeddedFastPlaneSet H J P K' γ')
    (z z' : ℂ) (h : proj H (u z) = proj H (v z')) :
    Set.range (fun z => proj H (u z)) = Set.range (fun z => proj H (v z)) := by
  sorry

end FiniteEnergyPlane
