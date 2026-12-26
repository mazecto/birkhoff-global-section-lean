import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Setting as in `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates`: `Φ` is
smooth on `closedBall 0 1 ×ˢ ball 0 r` with `Φ (z, 0) = u₀ z` and derivative in `v` at `0` the identity,
and `2 < p < ∞`. Write `L η = d/dτ|₀ ∂̄_{J̃₀}(u₀ + τ η)`. There are `ρ₁ > 0` and `K` such that for `ξ, ξ'`
smooth on the closed unit disk with `w ↦ Φ (w, ξ w)` and `w ↦ Φ (w, ξ' w)` both `J̃₀`-holomorphic on the
open disk `D`, and with `‖ξ‖, ‖ξ'‖ ≤ s` on the closed disk and `‖Dξ‖, ‖Dξ'‖ ≤ s` on `D` for some
`s ≤ ρ₁`,
`‖L (ξ' - ξ)‖_{W^{1,p}(D)} ≤ K (s + ‖ξ‖_{W^{2,p}(D)}) ‖ξ' - ξ‖_{W^{2,p}(D)}`. -/
theorem sobolevNorm_one_linearization_sub_le_of_dbarJ_chart_eq_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (ρ₁ : ℝ) (K : ℝ≥0), 0 < ρ₁ ∧ ∀ ξ ξ' : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      ContDiffOn ℝ ∞ ξ' (closedBall 0 1) → ∀ s : ℝ, s ≤ ρ₁ →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ ≤ s ∧ ‖ξ' z‖ ≤ s) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ ξ z‖ ≤ s ∧ ‖fderiv ℝ ξ' z‖ ≤ s) →
      (∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ w)) z = 0) →
      (∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ' w)) z = 0) →
      DbarRegularity.sobolevNorm 1 p (ball 0 1)
          (fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • (ξ' - ξ)) z) 0) ≤
        K * (ENNReal.ofReal s + DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ) *
          DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ' - ξ) := by
  sorry

end FiniteEnergyPlane
