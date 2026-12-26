import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- D-R: a smooth curve of small zeros of the chart operator through `0`, with velocity the
2-jet of a smooth tangent section `ξ`, gives a `C^l` family of smooth holomorphic disks with
boundary on `e`, through `u₀` with velocity `ξ`. -/
theorem exists_holoDisk_family_of_chartDbarOp_curve (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (Φ : ℂ × V 1 → V 1) (γS : ℝ → V 1 → ℂ)
    (r K : ℝ) (hr : 0 < r) (hK : 0 ≤ K)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hγS : Continuous (fun q : ℝ × V 1 => γS q.1 q.2))
    (hγSK : ∀ t v, ‖γS t v - c₀ t‖ ≤ K * ‖v‖)
    (hγSb : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
        γS t v ∈ ball (0 : ℂ) 1 ∧ Φ (ccwLoop 1 t, v) = e (γS t v))
    (ξ : ℂ → V 1) (hξ : ξ ∈ diskTangentSections e c₀) (hmem : diskJet2 ξ ∈ diskW2p e c₀)
    (l : ℕ) :
    ∃ δ > 0, ∀ (s : ℝ) (γ : ℝ → diskW2p e c₀), 0 < s → ContDiffOn ℝ ∞ γ (Set.Ioo (-s) s) →
      γ 0 = 0 → HasDerivAt γ ⟨_, hmem⟩ 0 →
      (∀ t ∈ Set.Ioo (-s) s, γ t ∈ ball 0 δ ∧ chartDbarOp e c₀ Φ (Jtilde H J₀) (γ t) = 0) →
      ∃ ε > 0, ∃ Ψ : ℝ × ℂ → V 1,
        ContDiffOn ℝ l Ψ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, Ψ (0, z) = u₀ z) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          fderivWithin ℝ Ψ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0) = ξ z) ∧
        ∀ τ ∈ Set.Ioo (-ε) ε, ∃ c : ℝ → ℂ,
          ContDiffOn ℝ ∞ (fun z => Ψ (τ, z)) (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J₀) (ball 0 1) (fun z => Ψ (τ, z)) ∧
          Continuous c ∧ ∀ t, c t ∈ ball (0 : ℂ) 1 ∧ Ψ (τ, ccwLoop 1 t) = e (c t) := by
  sorry

end FiniteEnergyPlane
