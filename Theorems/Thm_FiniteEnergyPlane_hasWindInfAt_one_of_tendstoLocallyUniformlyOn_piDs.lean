import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The winding number at `∞` of a plane whose `π ∂ₛw` is a limit of nowhere vanishing functions (Hryniewicz (2012), (14)–(16)). Let
`w` be a finite-energy plane with a nondegenerate end at `∞` asymptotic to `P`. If `π ∂ₛw`, in the global frame of `ξ`, is a locally
uniform limit of nowhere vanishing continuous functions `ℂ → ℂ`, then `π ∂ₛw` has winding number `1` at `∞`. -/
theorem hasWindInfAt_one_of_tendstoLocallyUniformlyOn_piDs (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J Set.univ w) (P : ReebOrbit H)
    (hinf : IsNondegenerateEnd H w cylInf P 1)
    (g : ℕ → ℂ → ℂ) (hg : ∀ k, Continuous (g k)) (hg0 : ∀ k z, g k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn g (piDs H w) atTop Set.univ) :
    HasWindInfAt H w cylInf 1 1 := by
  sorry

end FiniteEnergyPlane
