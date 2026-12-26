import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Convergence of `π ∂ₛu` along converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc(ℝ⁴)`, with strictly
star-shaped levels, and let `v k → w` in `C^∞_loc(W)` be smooth maps into `ℝ⁴ \ {0}`. Then the functions `piDs (Hs k) (v k)` and
`piDs H w` are continuous on `W`, and `piDs (Hs k) (v k) → piDs H w` locally uniformly on `W`. -/
theorem tendstoLocallyUniformlyOn_piDs_of_level_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V 1) (w : ℂ → V 1)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : JHolomorphic.TendstoCInftyLocOn v w W) :
    (∀ k, ContinuousOn (piDs (Hs k) (v k)) W) ∧ ContinuousOn (piDs H w) W ∧
      TendstoLocallyUniformlyOn (fun k => piDs (Hs k) (v k)) (piDs H w) atTop W := by
  sorry

end FiniteEnergyPlane
