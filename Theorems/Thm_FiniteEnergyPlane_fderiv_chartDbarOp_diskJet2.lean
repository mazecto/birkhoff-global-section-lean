import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- D-D: on the 2-jet of a smooth tangent section `η`, the derivative at `0` of the chart
operator is the 1-jet of the linearization `L η`. -/
theorem fderiv_chartDbarOp_diskJet2 (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (Φ : ℂ × V 1 → V 1) (r : ℝ) (hr : 0 < r)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hdiff : DifferentiableAt ℝ (chartDbarOp e c₀ Φ (Jtilde H J₀)) 0)
    (η : ℂ → V 1) (hη : η ∈ diskTangentSections e c₀) (hmem : diskJet2 η ∈ diskW2p e c₀) :
    (fderiv ℝ (chartDbarOp e c₀ Φ (Jtilde H J₀)) 0 ⟨_, hmem⟩ : DiskJet1) =
      diskJet1 fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0 := by
  sorry

end FiniteEnergyPlane
