import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Setting as in `FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`. Let `N z : ℂ → ℝ⁴`
be real-linear, smooth in `z` on the closed unit disk `D̄`, with `N z (i ν) = J̃₀(u₀ z) (N z ν)`, and let `a, b`
be smooth on `D̄`. For `z` in the open disk, the linearization
`L ξ = d/dτ|₀ (∂ₛ + J̃₀ ∂ₜ)(u₀ + τ ξ)` of the field `ξ = Du₀ a + N b` is
`L ξ (z) = Du₀(z)(∂ₛa + i ∂ₜa) + N z (∂ₛb + i ∂ₜb) + K z (b z)` with
`K z = ∂ₛN(z) + J̃₀(u₀ z) ∂ₜN(z) + DJ̃₀(u₀ z)[N z ·] ∂ₜu₀(z)`, derivatives within `D̄`. -/
theorem deriv_dbarJ_add_smul_frame (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (z₀ : ℂ) (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiffOn ℝ ∞ N (closedBall 0 1))
    (hNJ : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
        N z (Complex.I * ν) = Jtilde H J₀ (u₀ z) (N z ν))
    (a b : ℂ → ℂ) (has : ContDiffOn ℝ ∞ a (closedBall 0 1))
    (hbs : ContDiffOn ℝ ∞ b (closedBall 0 1)) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀)
        (u₀ + τ • fun w => fderivWithin ℝ u₀ (closedBall 0 1) w (a w) + N w (b w)) z) 0 =
      fderivWithin ℝ u₀ (closedBall 0 1) z (ds a z + Complex.I * dt a z) +
        N z (ds b z + Complex.I * dt b z) +
        (fderivWithin ℝ N (closedBall 0 1) z 1 +
          (Jtilde H J₀ (u₀ z)).comp (fderivWithin ℝ N (closedBall 0 1) z Complex.I) +
          ((fderiv ℝ (Jtilde H J₀) (u₀ z)).flip
            (fderivWithin ℝ u₀ (closedBall 0 1) z Complex.I)).comp (N z)) (b z) := by
  sorry

end FiniteEnergyPlane
