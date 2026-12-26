import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `ev z : W^{2,4}_T → ℝ⁴` and `dev z : W^{2,4}_T → L(ℂ, ℝ⁴)` be bounded linear maps, with
`‖dev z‖ ≤ C` on the closed unit disk `D̄`, such that for every `x = (x₀, x₁, x₂)` the maps
`z ↦ ev z x` and `z ↦ dev z x` are continuous on `D̄` and a.e. equal on the open disk to `x₀` and `x₁`.
Then for every `x` the map `z ↦ ev z x` has derivative `dev z x` within `D̄` at every `z ∈ D̄`, and its
value at `e^{2πit}` lies in `range De(c₀ t)`. -/
theorem hasFDerivWithinAt_of_ae_eq_diskW2p (e : ℂ → V 1) (c₀ : ℝ → ℂ) (C : ℝ)
    (ev : ℂ → diskW2p e c₀ →L[ℝ] V 1) (dev : ℂ → diskW2p e c₀ →L[ℝ] (ℂ →L[ℝ] V 1))
    (hdevn : ∀ z ∈ closedBall (0 : ℂ) 1, ‖dev z‖ ≤ C)
    (hevc : ∀ x, ContinuousOn (fun z => ev z x) (closedBall 0 1))
    (hdevc : ∀ x, ContinuousOn (fun z => dev z x) (closedBall 0 1))
    (hev : ∀ x : diskW2p e c₀, ∀ᵐ z ∂diskMeasure, (x : DiskJet2).1 z = ev z x)
    (hdev : ∀ x : diskW2p e c₀, ∀ᵐ z ∂diskMeasure,
      continuousMultilinearCurryFin1 ℝ ℂ (V 1) ((x : DiskJet2).2.1 z) = dev z x)
    (x : diskW2p e c₀) :
    (∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivWithinAt (fun z => ev z x) (dev z x) (closedBall 0 1) z) ∧
    ∀ t, ev (ccwLoop 1 t) x ∈ Set.range (fderiv ℝ e (c₀ t)) := by
  sorry

end FiniteEnergyPlane
