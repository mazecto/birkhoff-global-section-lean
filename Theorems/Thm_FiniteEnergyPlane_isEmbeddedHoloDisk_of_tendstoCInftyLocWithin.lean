import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `u ν` be embedded `J̃`-holomorphic disks with boundary on the embedded disk `e`, converging in `C^∞` on the closed unit
disk to a `J̃`-holomorphic disk `v` with boundary on `e`. If the boundary loop of `v` is injective on a period, then `v` is embedded. -/
theorem isEmbeddedHoloDisk_of_tendstoCInftyLocWithin (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (K : Set ℂ) (hKρ : K ⊆ ball 0 ρ)
    (u : ℕ → ℂ → V 1) (hu : ∀ ν, IsEmbeddedHoloDisk H J e z₀ K (u ν))
    (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ K ∅ v)
    (hconv : TendstoCInftyLocWithin u v (closedBall 0 1) ∅)
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ K v c) (hinj : Set.InjOn c (Set.Ico 0 1)) :
    IsEmbeddedHoloDisk H J e z₀ K v := by
  sorry

end FiniteEnergyPlane
