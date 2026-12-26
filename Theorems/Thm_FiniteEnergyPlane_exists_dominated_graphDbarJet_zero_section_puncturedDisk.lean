import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: in the setting of
`graphDbarOp_contDiffOn_puncturedDisk`, the pointwise graph Cauchy–Riemann jet of the zero section,
`J(p, z) = graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0`, is dominated in `L⁴(cylDiskMeasure Γ₀)`
near `p₀` together with its first two `p`-derivatives: for some `r > 0` and `g ∈ L⁴`, `J(p, ·)` is
continuous on the open unit disk minus `Γ₀` for `p ∈ B(p₀, r)`, and at every such `z` the map
`p ↦ J(p, z)` is `C²` on `B(p₀, r)` with `‖D^k_p J(p, z)‖ ≤ g z` for `k ≤ 2`. -/
theorem exists_dominated_graphDbarJet_zero_section_puncturedDisk (H : V 1 → ℝ)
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
    ∃ r > 0, ∃ g : ℂ → ℝ, MemLp g 4 (cylDiskMeasure Γ₀) ∧
      (∀ p ∈ ball p₀ r, ContinuousOn (fun z => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0)
        (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ContDiffOn ℝ 2 (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) (ball p₀ r) ∧
        ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
          ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) p‖ ≤ g z := by
  sorry

end FiniteEnergyPlane
