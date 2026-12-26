import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Near `0`, the chart Cauchy–Riemann map is `C^∞` from `W^{2,4}_T` to the space of `L⁴` 1-jets on
the unit disk. Here `Φ` is smooth on `D × B_r` (`D` the closed unit disk) and `J` is smooth on an open
set `O` containing `Φ(z, 0)` for every `z ∈ D`. -/
theorem exists_contDiffOn_chartDbarMap (e : ℂ → V 1) (c₀ : ℝ → ℂ) (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hr : 0 < r) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (hΦO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ∈ O) :
    ∃ δ > 0, ContDiffOn ℝ ∞ (fun x : diskW2p e c₀ => chartDbarMap Φ J (x : DiskJet2))
      (ball 0 δ) := by
  sorry

end FiniteEnergyPlane
