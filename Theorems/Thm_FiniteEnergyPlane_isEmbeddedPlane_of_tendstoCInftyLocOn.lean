import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), § 4.7 (closedness of `Λ`). Let `uₖ` be embedded fast
finite-energy planes converging in `C^∞_loc(ℂ)` to a fast finite-energy plane `v`. Then `v` is
embedded. -/
theorem isEmbeddedPlane_of_tendstoCInftyLocOn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℕ → ℂ → V 1) (v : ℂ → V 1) (hu : ∀ k, IsFastPlane H J (u k))
    (hue : ∀ k, IsEmbeddedPlane (u k)) (hv : IsFastPlane H J v)
    (hconv : JHolomorphic.TendstoCInftyLocOn u v Set.univ) :
    IsEmbeddedPlane v := by
  sorry

end FiniteEnergyPlane
