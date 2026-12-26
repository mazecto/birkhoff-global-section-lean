import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- On the 2-jet of a map `v` smooth on the closed unit disk, the chart Cauchy–Riemann map is the
1-jet of a map `g` smooth on the closed unit disk, with `g z = chartDbarPoint Φ J (z, v z, Dv z)` on the
open disk. -/
theorem exists_chartDbarMap_diskJet2_eq (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hJ : ContDiffOn ℝ ∞ J O)
    (hΦO : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r, Φ q ∈ O) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) (hvr : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ < r) :
    ∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z = chartDbarPoint Φ J (z, v z, iteratedFDeriv ℝ 1 v z)) ∧
      chartDbarMap Φ J (diskJet2 v) = diskJet1 g := by
  sorry

end FiniteEnergyPlane
