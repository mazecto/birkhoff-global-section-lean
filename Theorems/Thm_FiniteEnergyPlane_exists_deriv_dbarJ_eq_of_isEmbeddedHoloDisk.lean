import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3, Theorem 17. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one
characteristic zero `z₀` there, positive and nicely elliptic, and let `u₀` be an embedded
`J̃₀`-holomorphic disk whose boundary loop is `t ↦ e (c₀ t)` with `c₀` in the open unit disk, winding once
around `z₀`. Then the linearization of `u ↦ ∂ₛu + J̃₀(u) ∂ₜu` at `u₀`, acting on vector fields `ξ` along
`u₀` that are tangent to the surface `e` along the boundary, is onto at the smooth level: every `f` smooth
on the closed unit disk is the linearization applied to some `ξ` smooth on the closed unit disk with
`ξ (e^{2πit})` tangent to `e` at `c₀ t`. -/
theorem exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (f : ℂ → V 1)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z := by
  sorry

end FiniteEnergyPlane
