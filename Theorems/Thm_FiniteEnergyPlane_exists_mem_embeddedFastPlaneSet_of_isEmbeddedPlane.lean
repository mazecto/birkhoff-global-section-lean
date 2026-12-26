import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u` be an embedded fast finite-energy plane asymptotic to `P` at `∞`, let `0 < γ < P.T` and
`ζ ∈ ℂ`. There is a plane `v ∈ Λ({proj H (u ζ)}, P)` whose projection to `S` has the same image as
the projection of `u`. -/
theorem exists_mem_embeddedFastPlaneSet_of_isEmbeddedPlane (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u)
    (ζ : ℂ) :
    ∃ v ∈ embeddedFastPlaneSet H J P {proj H (u ζ)} γ,
      Set.range (fun z => proj H (v z)) = Set.range (fun z => proj H (u z)) := by
  sorry

end FiniteEnergyPlane
