import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Setting as in
`FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`, and `2 < p < ∞`. Write
`L ξ = d/dτ|₀ (∂ₛ + J̃₀ ∂ₜ)(u₀ + τ ξ)`. Let `ξ n` be smooth on the closed unit disk, tangent to `e` at
`c₀ t` at the boundary point `e^{2πit}`, with `‖ξ n‖_{W^{2,p}(D)}` bounded, and let `L (ξ n) = g n` on the
open disk with `g n` smooth on the closed disk and `‖g n‖_{W^{1,p}(D)} → 0`. Then a subsequence of
`ξ n` converges in `W^{2,p}(D)` to some `κ` smooth on the closed disk, tangent to `e` at the boundary,
with `L κ = 0` on the open disk. -/
theorem exists_subseq_tendsto_linearization_kernel (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤)
    (ξ g : ℕ → ℂ → V 1) (B : ℝ≥0)
    (hξ : ∀ n, ContDiffOn ℝ ∞ (ξ n) (closedBall 0 1))
    (hξb : ∀ n t, ξ n (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξB : ∀ n, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ n) ≤ B)
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) (closedBall 0 1))
    (hL : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ n) z) 0 = g n z)
    (hg0 : Tendsto (fun n => DbarRegularity.sobolevNorm 1 p (ball 0 1) (g n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) ∧
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • κ) z) 0 = 0) ∧
      Tendsto (fun n => DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ (φ n) - κ)) atTop (𝓝 0) := by
  sorry

end FiniteEnergyPlane
