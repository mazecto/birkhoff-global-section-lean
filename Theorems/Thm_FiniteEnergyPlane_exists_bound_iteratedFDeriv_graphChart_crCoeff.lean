import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: bounds near the punctures for the coefficients of the
linearized graph Cauchy–Riemann operator. Let `Φ` be a graph chart around `(Γ₀, u₀)`, `J` a smooth field,
`J̃ = Jtilde H J` and `w = cylWeight Γ₀`. Let `E z a` be the second component of `DΦ(z, 0)⁻¹ J̃(Φ (z, 0)) DΦ(z, 0) (0, a)`, and
`B z` the derivative at `b = 0` of the second component of `DΦ(z, b)⁻¹ J̃(Φ (z, b)) DΦ(z, b) (1, 0)`. Then, for every order `k`,
`w^k ‖D^k E‖` and `w^(k+1) ‖D^k B‖` are bounded on the closed unit disk minus `Γ₀`. -/
theorem exists_bound_iteratedFDeriv_graphChart_crCoeff (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : ContDiff ℝ ∞ J) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ)
    (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (k : ℕ) :
    ∃ K : ℝ, ∀ z₁ ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z₁ ^ k * ‖iteratedFDeriv ℝ k (fun z : ℂ => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        ((fderiv ℝ Φ (z, 0)).inverse.comp ((Jtilde H J (Φ (z, 0))).comp
          ((fderiv ℝ Φ (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))))) z₁‖ ≤ K ∧
      cylWeight Γ₀ z₁ ^ (k + 1) * ‖iteratedFDeriv ℝ k (fun z : ℂ => fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0) z₁‖ ≤ K := by
  sorry

end FiniteEnergyPlane
