import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- near `0`, the chart Cauchy–Riemann map sends `W^{2,4}_T` into `W^{1,4}`. Let `Φ` be smooth
on `D × B_r` (`D` the closed unit disk) and `J` smooth on an open set `O` containing `Φ(z, 0)` for every
`z ∈ D`. Then there is `δ > 0` with `chartDbarMap Φ J x ∈ W^{1,4}` for every `x ∈ W^{2,4}_T` with
`‖x‖ < δ`. -/
theorem exists_chartDbarMap_mem_diskW1p (e : ℂ → V 1) (c₀ : ℝ → ℂ) (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hr : 0 < r) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (hΦO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ∈ O) :
    ∃ δ > 0, ∀ x : diskW2p e c₀, ‖x‖ < δ → chartDbarMap Φ J (x : DiskJet2) ∈ diskW1p := by
  sorry

end FiniteEnergyPlane
