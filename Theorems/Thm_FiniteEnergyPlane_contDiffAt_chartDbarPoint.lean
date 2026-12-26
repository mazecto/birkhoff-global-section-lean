import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- `chartDbarPoint Φ J` is smooth at `q` when `Φ` is smooth on an open set containing
`(q.1, q.2.1)` and `J` is smooth at `Φ (q.1, q.2.1)`. -/
theorem contDiffAt_chartDbarPoint (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    {O : Set (ℂ × V 1)} (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1)) (hq : (q.1, q.2.1) ∈ O)
    (hJ : ContDiffAt ℝ ∞ J (Φ (q.1, q.2.1))) : ContDiffAt ℝ ∞ (chartDbarPoint Φ J) q := by
  sorry

end FiniteEnergyPlane
