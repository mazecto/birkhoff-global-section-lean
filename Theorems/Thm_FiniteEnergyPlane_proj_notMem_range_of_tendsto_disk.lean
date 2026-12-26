import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1995), Theorem 4.4; Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), Proposition 3.2
(iii). Let `e` be a special spanning disk for the prime orbit `P`. If embedded `J̃`-holomorphic disks `u_n` with
boundary in the interior of `e`, disjoint from `ℝ × x(ℝ)`, converge in `C^∞` on the closed disk to an embedded
`J̃`-holomorphic disk `u` with boundary on `e` (possibly meeting `x(ℝ)`), all winding once around `e z₀`, then
`u` is disjoint from `ℝ × x(ℝ)`. -/
theorem proj_notMem_range_of_tendsto_disk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (u : ℂ → V 1) (hu : IsEmbeddedHoloDisk H J e z₀ (closedBall 0 1) u)
    (un : ℕ → ℂ → V 1) (hun : ∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (un n))
    (hdis : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (un n z) ∉ Set.range P.x)
    (hconv : TendstoCInftyLocWithin un u (closedBall 0 1) ∅) :
    ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u z) ∉ Set.range P.x := by
  sorry

end FiniteEnergyPlane
