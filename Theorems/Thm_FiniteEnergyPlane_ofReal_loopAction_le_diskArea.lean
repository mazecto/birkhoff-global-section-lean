import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), § 3.2; Hofer–Wysocki–Zehnder (1995), (26)–(27). Let `e` be a special spanning disk.
For a punctured `J̃`-holomorphic disk `u` with boundary on `e`, winding once around `e z₀`, with `a → -∞`
at every puncture, the action `∫ u*λ` of the boundary loop `t ↦ u(e^{2πit})` is at most the positive
part of the `dλ₀`-area of `e`. -/
theorem ofReal_loopAction_le_diskArea (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (Γ : Finset ℂ) (u : ℂ → V 1) (hu : IsDiskCurve H J e z₀ (closedBall 0 1) Γ u)
    (hΓ : ∀ z ∈ Γ, Tendsto (fun w => aCoord H (u w)) (𝓝[≠] z) atBot) :
    ENNReal.ofReal (loopAction H u (ccwLoop 1)) ≤ diskArea e := by
  sorry

end FiniteEnergyPlane
