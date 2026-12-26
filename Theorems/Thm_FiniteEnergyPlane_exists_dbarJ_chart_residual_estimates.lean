import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Setting as in
`FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`; `Φ` is smooth on
`closedBall 0 1 ×ˢ ball 0 r` with `Φ (z, 0) = u₀ z` and derivative in `v` at `0` the identity, and
`2 < p < ∞`. Write `F_J ξ = ∂̄_{J̃} (z ↦ Φ (z, ξ z))` and `L η = d/dτ|₀ ∂̄_{J̃₀}(u₀ + τ η)`. There are `k`,
`r₁ > 0`, `C` and `K` such that for every `0 < ε ≤ 1` and every compatible `J` that is `ε`-close to `J₀`
in `C^k`:
* `-F_J 0` agrees on the open disk with a map `g` smooth on the closed disk with
  `‖g‖_{W^{1,p}(D)} ≤ C ε`;
* for `ξ, η` smooth on the closed disk with `W^{2,p}(D)` norms at most `r₁` and `L η + F_J ξ = 0` on the
  open disk, `-F_J (ξ + η)` agrees on the open disk with a map `g'` smooth on the closed disk with
  `‖g'‖_{W^{1,p}(D)} ≤ K (ε + ‖ξ‖_{W^{2,p}(D)} + ‖η‖_{W^{2,p}(D)}) ‖η‖_{W^{2,p}(D)}`. -/
theorem exists_dbarJ_chart_residual_estimates (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (k : ℕ) (r₁ C K : ℝ≥0), 0 < r₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        (∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1,
            g z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, 0)) z = 0) ∧
          DbarRegularity.sobolevNorm 1 p (ball 0 1) g ≤ C * ENNReal.ofReal ε) ∧
        ∀ ξ η : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) → ContDiffOn ℝ ∞ η (closedBall 0 1) →
          DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤ r₁ →
          DbarRegularity.sobolevNorm 2 p (ball 0 1) η ≤ r₁ →
          (∀ z ∈ ball (0 : ℂ) 1,
            deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0 +
              JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ w)) z = 0) →
          ∃ g' : ℂ → V 1, ContDiffOn ℝ ∞ g' (closedBall 0 1) ∧
            (∀ z ∈ ball (0 : ℂ) 1,
              g' z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ w + η w)) z = 0) ∧
            DbarRegularity.sobolevNorm 1 p (ball 0 1) g' ≤
              K * (ENNReal.ofReal ε + DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ +
                DbarRegularity.sobolevNorm 2 p (ball 0 1) η) *
                DbarRegularity.sobolevNorm 2 p (ball 0 1) η := by
  sorry

end FiniteEnergyPlane
