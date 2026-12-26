import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Lower semicontinuity of the energy integrals under pointwise `C¹` convergence. Let `S` be a
strictly star-shaped level, `W ⊆ ℂ` open, and let `v_k, w` be `C¹` maps on `W` with values in
`ℝ^{2n+2} \ {0}` (for `v_k`: for all large `k`), such that `v_k(z) → w(z)` and `Dv_k(z) → Dw(z)`
for every `z ∈ W`. Then for every `C¹` function `φ : ℝ → ℝ`,
`∫_W w*d(φ(a) λ)⁺ ≤ liminf_k ∫_W v_k*d(φ(a) λ)⁺`, where `⁺` is the positive part of the
integrand. -/
theorem lintegral_energyDensity_le_liminf {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V n)
    (w : ℂ → V n) (hv : ∀ᶠ k in atTop, ContDiffOn ℝ 1 (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ 1 w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hconv : ∀ z ∈ W, Tendsto (fun k => v k z) atTop (𝓝 (w z)) ∧
      Tendsto (fun k => fderiv ℝ (v k) z) atTop (𝓝 (fderiv ℝ w z)))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    ∫⁻ z in W, ENNReal.ofReal (energyDensity H φ w z) ≤
      liminf (fun k => ∫⁻ z in W, ENNReal.ofReal (energyDensity H φ (v k) z)) atTop := by
  sorry

end FiniteEnergyPlane
