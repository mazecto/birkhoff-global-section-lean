import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: at the base point, the partial derivative
in the section variable of the graph Cauchy–Riemann operator of a graph chart around one punctured disk is a
real Cauchy–Riemann operator with explicit coefficients. Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in
`graphDbarOp_contDiffOn_puncturedDisk`, and `Φ` a graph chart of width `c` around `(Γ₀, u₀)`.
There are smooth coefficients `E, B` of some fibre orientation `σ` such that the partial derivative is the operator
`v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`. With `J̃ = Jtilde H (J p₀)`, on the closed unit disk minus `Γ₀`: `E z v` is the
second component of `DΦ(z, 0)⁻¹ J̃(Φ (z, 0)) DΦ(z, 0) (0, v)`; `B z` is the derivative at `b = 0` of the second
component of `DΦ(z, b)⁻¹ J̃(Φ (z, b)) DΦ(z, b) (1, 0)`; and `w^k ‖D^k E‖`, `w^(k+1) ‖D^k B‖` are bounded for every
order `k`. -/
theorem exists_isCROperator_graphDbarOp_section_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ), IsCRCoeff Γ₀ σ E B ∧
      IsCROperator Γ₀ E B ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse (Jtilde H (J p₀) (Φ (z, 0))
        (fderiv ℝ Φ (z, 0) (0, v)))).2) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H (J p₀) (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0) ∧
      ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
        cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K := by
  sorry

end FiniteEnergyPlane
