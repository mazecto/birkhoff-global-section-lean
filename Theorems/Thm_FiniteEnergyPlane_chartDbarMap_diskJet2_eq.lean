import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- On the 2-jet of a map `v` smooth on the closed disk with values in `B_r(0)` and with
`Φ (z, v z) ≠ 0`, the chart operator `chartDbarMap Φ J` is the 1-jet of
`z ↦ ∂ₛu + J(u) ∂ₜu` (derivatives within the closed disk) for `u = Φ(·, v ·)`, and this 1-jet lies
in `diskW1p`; that map is smooth on the closed disk. -/
theorem chartDbarMap_diskJet2_eq (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1) (r : ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hJ : ContDiffOn ℝ ∞ J {y | y ≠ 0}) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1))
    (hvr : ∀ z ∈ closedBall (0 : ℂ) 1, v z ∈ ball (0 : V 1) r)
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, v z) ≠ 0) :
    chartDbarMap Φ J (diskJet2 v) = diskJet1 (fun z =>
      fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z 1 +
        J (Φ (z, v z)) (fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z Complex.I)) ∧
    ContDiffOn ℝ ∞ (fun z =>
      fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z 1 +
        J (Φ (z, v z)) (fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z Complex.I))
      (closedBall 0 1) ∧
    chartDbarMap Φ J (diskJet2 v) ∈ diskW1p := by
  sorry

end FiniteEnergyPlane
