import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: the derivative at `(p₀, 0)` of the graph
Cauchy–Riemann operator in a section direction. Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in
`graphDbarOp_contDiffOn_puncturedDisk`, and `Φ` a graph chart of width `c` around `(Γ₀, u₀)`.
For `x = (v, w Dv, w² D²v) ∈ cylW2p Γ₀`, `w = cylWeight Γ₀`, the `L⁴` component of the derivative in the direction
`(0, x)` is, almost everywhere, `E z (w Dv 1) - w Dv i + w B z v`. Here `E z a` is the second component of
`DΦ(z, 0)⁻¹ J̃(Φ (z, 0)) DΦ(z, 0) (0, a)`, and `B z` is the derivative at `b = 0` of the second component
of `DΦ(z, b)⁻¹ J̃(Φ (z, b)) DΦ(z, b) (1, 0)`, with `J̃ = Jtilde H (J p₀)`. -/
theorem graphDbarOp_fderiv_section_ae_eq_puncturedDisk (H : V 1 → ℝ)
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
    ∀ x : cylW2p Γ₀, ⇑((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) (0, x) : CylJet1 Γ₀).1
      =ᵐ[cylDiskMeasure Γ₀] fun z =>
        ((fderiv ℝ Φ (z, 0)).inverse (Jtilde H (J p₀) (Φ (z, 0))
        (fderiv ℝ Φ (z, 0) (0, (x : CylJet2 Γ₀).2.1 z ![1])))).2 -
        (x : CylJet2 Γ₀).2.1 z ![Complex.I] +
      cylWeight Γ₀ z • (fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H (J p₀) (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
        ((x : CylJet2 Γ₀).1 z) := by
  sorry

end FiniteEnergyPlane
