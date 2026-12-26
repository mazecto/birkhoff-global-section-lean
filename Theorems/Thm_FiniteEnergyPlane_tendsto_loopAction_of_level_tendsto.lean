import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Loops and actions for converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc`, with strictly star-shaped
levels, let `v k → w` in `C^∞_loc(W)` be smooth maps into `V n \ {0}`, and let `γ` be a smooth curve in `W`. Then the projected
curves `loopInS (Hs k) (v k) γ` converge to `loopInS H w γ` on `[0, 1]` with all derivatives, and their actions converge. -/
theorem tendsto_loopAction_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V n) (w : ℂ → V n)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : JHolomorphic.TendstoCInftyLocOn v w W)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (hγW : ∀ t, γ t ∈ W) :
    (∀ m : ℕ, TendstoUniformlyOn (fun k => iteratedDeriv m (loopInS (Hs k) (v k) γ))
        (iteratedDeriv m (loopInS H w γ)) atTop (Set.Icc 0 1)) ∧
      Tendsto (fun k => loopAction (Hs k) (v k) γ) atTop (𝓝 (loopAction H w γ)) := by
  sorry

end FiniteEnergyPlane
