import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), Lemma 3.9; Hryniewicz (2012), Lemma 5.9. Let `e` be a special spanning disk for `P`, and let
`u_n` be `J̃`-holomorphic disks with boundary in the interior of `e`, winding once around `e z₀`, that converge in
`C^∞_loc` on the closed disk minus `0` to the trivial cylinder over `P`. For all large `n`, the `ξ`-component of
the derivative of `u_n` vanishes nowhere in the open disk. -/
theorem piDs_ne_zero_of_tendsto_trivialCylinder (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsDiskCurve H J e z₀ (ball 0 1) ∅ (u n))
    (hconv : TendstoCInftyLocWithin u (trivialCylinder P) (closedBall 0 1) {0}) :
    ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1, piDs H (u n) z ≠ 0 := by
  sorry

end FiniteEnergyPlane
