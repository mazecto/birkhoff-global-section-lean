import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: the coefficients of the linearized graph
Cauchy–Riemann operator of a graph chart. Let `J` be a compatible structure on `ξ`, `J̃ = Jtilde H J`, and `Φ` a graph chart
around `(Γ₀, u₀)` with `u₀` `J̃`-holomorphic on the open unit disk minus `Γ₀`. There are smooth coefficients `E, B` of
a real Cauchy–Riemann operator, of some fibre orientation `σ`, such that on the closed unit disk minus `Γ₀`: `E z v` is the second
component of `DΦ(z, 0)⁻¹ J̃(Φ (z, 0)) DΦ(z, 0) (0, v)`; `B z` is the derivative at `b = 0` of the second
component of `DΦ(z, b)⁻¹ J̃(Φ (z, b)) DΦ(z, b) (1, 0)`; and `w^k ‖D^k E‖`, `w^(k+1) ‖D^k B‖` are bounded for
every order `k`, with `w = cylWeight Γ₀`. -/
theorem exists_isCRCoeff_graphChart (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ), IsCRCoeff Γ₀ σ E B ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse (Jtilde H J (Φ (z, 0))
        (fderiv ℝ Φ (z, 0) (0, v)))).2) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0) ∧
      ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
        cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K := by
  sorry

end FiniteEnergyPlane
