import Definitions.Def_FiniteEnergyPlane_CylClose

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Maps close to an embedded fast plane are embedded. Let `u` be an embedded fast finite-energy
plane asymptotic to `P` at `∞`. Then there is `ε > 0` such that every `C¹` map `f : ℂ → V 1` that
avoids `0` and is `ε`-close to `u` in the sense of `IsCylCloseTo` is an embedded plane. -/
theorem isEmbeddedPlane_of_isCylCloseTo (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u) :
    ∃ ε > 0, ∀ f : ℂ → V 1, ContDiff ℝ 1 f → (∀ z, f z ≠ 0) → IsCylCloseTo H ε f u →
      IsEmbeddedPlane f := by
  sorry

end FiniteEnergyPlane
