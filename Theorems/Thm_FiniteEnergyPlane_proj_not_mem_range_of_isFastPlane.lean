import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 6.24. Let `u` be an embedded fast finite-energy plane
asymptotic to `P` at `∞`, where the Conley–Zehnder index of `P` is at least `3`. Then `u` does not
meet the cone `ℝ × x(ℝ)`: `proj H (u z) ∉ x(ℝ)` for every `z`. -/
theorem proj_not_mem_range_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u) :
    ∀ z, proj H (u z) ∉ Set.range P.x := by
  sorry

end FiniteEnergyPlane
