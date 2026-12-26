import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Lower semicontinuity of the energy integrals along converging levels. Let `Hs k → H` in `C^∞_loc`, with strictly star-shaped
levels, and let `v k → w` pointwise with first derivatives on the open set `W`, all maps `C¹` with values in `V n \ {0}`. For
`φ ∈ C¹(ℝ)`, `∫_W (w*d(φ(a)λ))⁺ ≤ liminf ∫_W (v_k*d(φ(a_k)λ))⁺`. -/
theorem lintegral_energyDensity_le_liminf_of_level_tendsto {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V n)
    (w : ℂ → V n) (hv : ∀ᶠ k in atTop, ContDiffOn ℝ 1 (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ 1 w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : ∀ z ∈ W, Tendsto (fun k => v k z) atTop (𝓝 (w z)) ∧
      Tendsto (fun k => fderiv ℝ (v k) z) atTop (𝓝 (fderiv ℝ w z)))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    ∫⁻ z in W, ENNReal.ofReal (energyDensity H φ w z) ≤
      liminf (fun k => ∫⁻ z in W, ENNReal.ofReal (energyDensity (Hs k) φ (v k) z)) atTop := by
  sorry

end FiniteEnergyPlane
