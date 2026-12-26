import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- D-L: a continuous linear operator `W^{2,4}_T → W^{1,4}` that acts on the 2-jet of every smooth
tangent section `η` as the linearization `L η` is onto and has a finite-dimensional kernel, when `L`
is onto the maps smooth on the closed disk. -/
theorem surjective_of_apply_diskJet2_eq_linearization (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (T : diskW2p e c₀ →L[ℝ] diskW1p)
    (hT : ∀ (η : ℂ → V 1) (_ : η ∈ diskTangentSections e c₀) (hmem : diskJet2 η ∈ diskW2p e c₀),
      (T ⟨_, hmem⟩ : DiskJet1) =
        diskJet1 fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0) :
    Function.Surjective T ∧
      FiniteDimensional ℝ (LinearMap.ker (T : diskW2p e c₀ →ₗ[ℝ] diskW1p)) := by
  sorry

end FiniteEnergyPlane
