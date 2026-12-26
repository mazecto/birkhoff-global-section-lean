import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), § 1: if `u` is a fast finite-energy plane, then `w = proj ∘ u :
ℂ → S` is an immersion transverse to the Reeb field: no nonzero tangent vector is mapped to a
multiple of `R`. -/
theorem isFastPlane_immersion_transverse (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hfast : IsFastPlane H J u) :
    ∀ z v : ℂ, v ≠ 0 → ∀ c : ℝ,
      fderiv ℝ (fun z => proj H (u z)) z v ≠ c • reeb H (proj H (u z)) := by
  sorry

end FiniteEnergyPlane
