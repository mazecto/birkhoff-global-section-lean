import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11 (before Lemma 11.1): at the base point, the partial
derivative in the section variable of the graph Cauchy–Riemann operator of a graph chart around one punctured disk is a
real Cauchy–Riemann operator on the punctured disk. Setting, family `p ↦ J p`, base disk `(p₀, Γ₀, u₀)` and
graph chart `Φ` with a continuous lift of the boundary fibres as in `graphDbarOp_isFredholm_lift_puncturedDisk`.
Then the operator has smooth coefficients `E, B` of some fibre orientation `σ`, and at each
`w₀ ∈ Γ₀` it is asymptotic, in a frame `N_{w₀}`, to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)`. Every eigenvalue of
`-J₀ ∂ₜ - S_{w₀}` of winding number `-1` is positive, and the winding numbers `d w₀` of the first
vectors of the frames satisfy `∑ (σ d w₀ - 1) ≤ 0`. -/
theorem graphDbarOp_section_isCROperator_puncturedDisk (H : V 1 → ℝ)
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
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ∃ (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1)
      (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) (d : ℂ → ℤ),
      IsCRCoeff Γ₀ σ E B ∧
      IsCROperator Γ₀ E B ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))) ∧
      (∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀) ∧
        HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀) ∧
        ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (-1) → 0 < μ) ∧
      ∑ w₀ ∈ Γ₀, (σ * d w₀ - 1) ≤ 0 := by
  sorry

end FiniteEnergyPlane
