import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Near the orbit, the end of `u` meets every ray of the tube in a direction that is
continuous and tends to the direction of the asymptotic eigenvector. -/
theorem exists_page_direction_of_hasAsymptoticEigenvector (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H)
    (u : ℂ → V 1) (μ : ℝ) (v : ℝ → V 1) (hv : HasAsymptoticEigenvector H J u cylInf P 1 μ v)
    (Z : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1) (hZ : IsUnitaryXiFrame J P Z) :
    ∃ E : ℝ → CauchyRiemannIndex.Vec 1, Continuous E ∧ Function.Periodic E 1 ∧
      (∀ t : ℝ, E t ≠ 0) ∧ (∀ t : ℝ, v t = Z t (E t)) ∧
      ∃ ρ₀ > 0, ∃ dir : ℝ × ℝ → CauchyRiemannIndex.Vec 1,
        ContinuousOn dir (Set.univ ×ˢ Set.Ioo 0 ρ₀) ∧
        (∀ τ : ℝ, ∀ ρ ∈ Set.Ioo 0 ρ₀, ‖dir (τ, ρ)‖ = 1 ∧
          proj H (P.x τ + Z (τ / P.T) (ρ • dir (τ, ρ))) ∈ Set.range (fun z => proj H (u z))) ∧
        ∀ ε > 0, ∃ ρ₁ > 0, ∃ δ > 0, ∀ τ τ' : ℝ, |τ - τ'| < δ → ∀ ρ ∈ Set.Ioo 0 ρ₁,
          ‖dir (τ, ρ) - ‖E (τ' / P.T)‖⁻¹ • E (τ' / P.T)‖ < ε := by
  sorry

end FiniteEnergyPlane
