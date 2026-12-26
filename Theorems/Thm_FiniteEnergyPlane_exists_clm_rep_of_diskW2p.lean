import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- continuous `C¹` representatives on `W^{2,4}_T`. There are a constant `C ≥ 0` and, for every
`z`, bounded linear maps `ev z : W^{2,4}_T → ℝ⁴` and `dev z : W^{2,4}_T → L(ℂ, ℝ⁴)`, with norms at most
`C` for `z` in the closed unit disk `D`, such that for every `x = (x₀, x₁, x₂) ∈ W^{2,4}_T` the map
`z ↦ ev z x` is `C¹` on `D` with derivative within `D` equal to `dev z x`, it agrees a.e. on the open
disk with `x₀`, its first derivative agrees a.e. with `x₁`, and its boundary value at `e^{2πit}` lies in
`range De(c₀ t)`. -/
theorem exists_clm_rep_of_diskW2p (e : ℂ → V 1) (c₀ : ℝ → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ev : ℂ → diskW2p e c₀ →L[ℝ] V 1,
      ∃ dev : ℂ → diskW2p e c₀ →L[ℝ] (ℂ →L[ℝ] V 1),
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ev z‖ ≤ C ∧ ‖dev z‖ ≤ C) ∧
      ∀ x : diskW2p e c₀,
        ContDiffOn ℝ 1 (fun z => ev z x) (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          fderivWithin ℝ (fun z => ev z x) (closedBall 0 1) z = dev z x) ∧
        (((x : DiskJet2).1 : ℂ → V 1) =ᵐ[diskMeasure] fun z => ev z x) ∧
        (((x : DiskJet2).2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure]
          iteratedFDeriv ℝ 1 (fun z => ev z x)) ∧
        ∀ t, ev (ccwLoop 1 t) x ∈ Set.range (fderiv ℝ e (c₀ t)) := by
  sorry

end FiniteEnergyPlane
