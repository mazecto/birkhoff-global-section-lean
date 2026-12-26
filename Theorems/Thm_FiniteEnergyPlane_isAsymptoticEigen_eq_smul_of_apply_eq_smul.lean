import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Two eigenvectors `e₁, e₂` of the asymptotic operator `A_P` of a periodic Reeb orbit on a
strictly star-shaped level in `ℝ⁴`, with the same winding number in the global frame of `ξ`,
that are parallel at one point, `e₁(σ) = c e₂(σ)`, have the same eigenvalue and satisfy
`e₁ = c e₂` everywhere. -/
theorem isAsymptoticEigen_eq_smul_of_apply_eq_smul (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) {μ₁ μ₂ : ℝ} {e₁ e₂ : ℝ → V 1}
    (h₁ : IsAsymptoticEigen J P μ₁ e₁) (h₂ : IsAsymptoticEigen J P μ₂ e₂)
    {k : ℤ} (hk₁ : HasXiLoopWind P e₁ k) (hk₂ : HasXiLoopWind P e₂ k) {σ c : ℝ}
    (h : e₁ σ = c • e₂ σ) : μ₁ = μ₂ ∧ ∀ t, e₁ t = c • e₂ t := by
  sorry

end FiniteEnergyPlane
