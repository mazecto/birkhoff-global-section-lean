import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one characteristic
zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded `J̃`-holomorphic disk whose
boundary loop is `t ↦ e (c₀ t)` with `c₀` in `{|z| < r}`, `r < ρ`, winding once around `z₀`. Write
`L ξ = d/dτ|₀ (∂ₛ + J̃ ∂ₜ)(u + τ ξ)`. Then there is a map `κ₃` such that every `κ` smooth on the closed
unit disk `D̄`, tangent to `e` at `c₀ t` at the boundary point `e^{2πit}`, with `L κ = 0` on the open
disk, is on `D̄` a real linear combination of `Du · X₀`, `Du · X₁`, `Du · X₂` and `κ₃`, where
`X₀ = 1 - z²`, `X₁ = i (1 + z²)`, `X₂ = i z` and `Du` is the derivative within `D̄`. -/
theorem exists_linearizationKernel_subset_span_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 r) u c₀) :
    ∃ κ₃ : ℂ → V 1, ∀ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) →
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0) →
      ∃ a : Fin 4 → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, κ z = ∑ j, a j •
        ![fun z => fderivWithin ℝ u (closedBall 0 1) z (1 - z ^ 2),
          fun z => fderivWithin ℝ u (closedBall 0 1) z (Complex.I * (1 + z ^ 2)),
          fun z => fderivWithin ℝ u (closedBall 0 1) z (Complex.I * z), κ₃] j z := by
  sorry

end FiniteEnergyPlane
