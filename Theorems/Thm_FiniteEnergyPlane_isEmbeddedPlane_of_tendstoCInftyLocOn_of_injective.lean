import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A fast plane that is a limit of injective smooth maps is embedded (Hryniewicz (2012), § 6). Let `v` be a fast finite-energy plane
for `(H, J)` and let `u k : ℂ → ℝ⁴` be smooth injective maps, not assumed pseudoholomorphic, with `u k → v` in `C^∞_loc(ℂ)`. Then
`v` is an embedded plane. -/
theorem isEmbeddedPlane_of_tendstoCInftyLocOn_of_injective (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℕ → ℂ → V 1) (v : ℂ → V 1) (hu : ∀ k, ContDiff ℝ ∞ (u k))
    (hue : ∀ k, Function.Injective (u k)) (hv : IsFastPlane H J v)
    (hconv : JHolomorphic.TendstoCInftyLocOn u v Set.univ) :
    IsEmbeddedPlane v := by
  sorry

end FiniteEnergyPlane
