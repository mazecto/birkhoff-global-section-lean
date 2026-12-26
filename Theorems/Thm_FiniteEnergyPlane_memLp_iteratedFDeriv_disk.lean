import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Derivatives of a map smooth on the closed disk are in `L⁴` of the open disk. -/
theorem memLp_iteratedFDeriv_disk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℂ → X} {n : WithTop ℕ∞} (hg : ContDiffOn ℝ n g (closedBall 0 1)) {m : ℕ}
    (hm : (m : WithTop ℕ∞) ≤ n) : MemLp (iteratedFDeriv ℝ m g) 4 diskMeasure := by
  sorry

end FiniteEnergyPlane
