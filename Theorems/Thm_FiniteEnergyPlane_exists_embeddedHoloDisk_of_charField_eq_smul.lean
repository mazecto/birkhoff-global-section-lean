import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Embedded pseudoholomorphic disks over a radial patch (Hofer (1993), Theorem 36; Hryniewicz
(2014), § 3.2). Let `e` embed the disk of radius `ρ > 1` into `S`, and let `φ` be an orientation-preserving
smooth chart of `ball 0 r` into the open unit disk in which the characteristic field of `e` is the radial
field `ζ ↦ c ζ`, `c > 0`. Then for some compatible `J₀` there is an embedded `J̃₀`-holomorphic disk with
boundary loop in `{0} × e(ball 0 1)`, winding once around `φ 0`, whose projection to `S` lies in
`e(ball 0 1)`. -/
theorem exists_embeddedHoloDisk_of_charField_eq_smul (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (φ : ℂ → ℂ) (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (hφ : ContDiff ℝ ∞ φ)
    (hφi : Set.InjOn φ (ball 0 r)) (hφm : Set.MapsTo φ (ball 0 r) (ball 0 1))
    (hφd : ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ))
    (hchar : ∀ ζ ∈ ball (0 : ℂ) r, charField (fun ζ => e (φ ζ)) ζ = (c : ℂ) * ζ) :
    ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
      ∃ u₀ : ℂ → V 1, IsEmbeddedHoloDisk H J₀ e (φ 0) (ball 0 1) u₀ ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∈ e '' ball 0 1 := by
  sorry

end FiniteEnergyPlane
