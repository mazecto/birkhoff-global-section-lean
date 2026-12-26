import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The `S`-component of an embedded fast plane is injective. Let `u` be an embedded fast
finite-energy plane asymptotic to `P` at `∞`. Then `z ↦ proj H (u z)` is injective, i.e. no two
distinct points of `u(ℂ)` lie on the same ray from the origin. -/
theorem injective_proj_of_isEmbeddedPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1) (hu : IsFastPlane H J u)
    (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u) :
    Function.Injective (fun z => proj H (u z)) := by
  sorry

end FiniteEnergyPlane
