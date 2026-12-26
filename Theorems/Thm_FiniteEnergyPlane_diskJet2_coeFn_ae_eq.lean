import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- For `v` smooth on the closed unit disk, the three components of the `L⁴` 2-jet `diskJet2 v` are
almost everywhere equal on the open disk to `v`, `Dv` and `D²v`. -/
theorem diskJet2_coeFn_ae_eq (v : ℂ → V 1) (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) :
    ((diskJet2 v).1 : ℂ → V 1) =ᵐ[diskMeasure] v ∧
    ((diskJet2 v).2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 v ∧
    ((diskJet2 v).2.2 : ℂ → ℂ [×2]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 2 v := by
  sorry

end FiniteEnergyPlane
