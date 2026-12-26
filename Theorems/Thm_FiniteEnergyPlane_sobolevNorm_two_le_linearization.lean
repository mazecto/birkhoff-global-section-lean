import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Setting as in
`FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`, and `2 < p < ∞`. Write
`L ξ = d/dτ|₀ (∂ₛ + J̃₀ ∂ₜ)(u₀ + τ ξ)`. There is a constant `C` such that every `ξ` smooth on the
closed unit disk, tangent to `e` at `c₀ t` at the boundary point `e^{2πit}`, with `L ξ = g` on the
open disk `D` satisfies `‖ξ‖_{W^{2,p}(D)} ≤ C (‖g‖_{W^{1,p}(D)} + ‖ξ‖_{L^p(D)})`. -/
theorem sobolevNorm_two_le_linearization (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ ξ g : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = g z) →
      DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤
        C * (DbarRegularity.sobolevNorm 1 p (ball 0 1) g + eLpNorm ξ p (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
