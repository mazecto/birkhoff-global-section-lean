import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: the derivative at `(p₀, 0)` of the graph
Cauchy–Riemann operator in a parameter direction `q`. Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in
`graphDbarOp_contDiffOn_puncturedDisk`, and `Φ` a graph chart of width `c` around `(Γ₀, u₀)`.
Then the `L⁴` component of the derivative in the direction `(q, 0)` is, almost everywhere,
`w(z)` times the second component of `DΦ(z, 0)⁻¹ ((∂_q J)(x) π)`, where `w = cylWeight Γ₀`,
`x = proj H (Φ (z, 0))` and `π = (J̃_{id} - J̃_0)(Φ (z, 0)) (DΦ(z, 0) (1, 0))` is the `ξ`-part of `∂ₛu₀`. -/
theorem graphDbarOp_fderiv_parameter_ae_eq_puncturedDisk (H : V 1 → ℝ)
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
    ∀ q : Λ, ⇑((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) (q, 0) : CylJet1 Γ₀).1
      =ᵐ[cylDiskMeasure Γ₀] fun z => cylWeight Γ₀ z •
        ((fderiv ℝ Φ (z, 0)).inverse (fderiv ℝ (fun p : Λ => J p (proj H (Φ (z, 0)))) p₀ q
          ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0))))).2 := by
  sorry

end FiniteEnergyPlane
